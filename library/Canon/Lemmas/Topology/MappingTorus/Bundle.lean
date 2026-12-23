import Canon.Lemmas.Topology.MappingTorus.Presentation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.Flow
import Mathlib.Logic.Equiv.Bool
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Mapping tori as bundles over the circle, and concrete mapping tori

Let `q : X × ℝ → M` present `M` as the mapping torus of `φ`, and let `p : M → Circle` be the map
with `p (q (x, t)) = exp (2πit)`.  The first part of this file shows that `p` is a locally
trivial fibre bundle with fibre `X`.  The second part identifies the mapping torus in several
situations, by exhibiting a presentation onto a familiar space.

## Main results

* `MappingTorusB.isPresentation_circle`: the circle is the mapping torus of a one-point space.
* `MappingTorusB.IsPresentation.trivialization`, `MappingTorusB.IsPresentation.exists_trivialization`:
  the projection of a mapping torus to the circle is locally trivial, with fibre `X`.
* `MappingTorusB.IsPresentation.isEmbedding_slice`: the fibres are embedded copies of `X`.
* `MappingTorusB.isPresentation_prod_circle`, `MappingTorusB.isPresentation_flow`: the mapping
  torus of the identity, and of the time-one map of a flow, is the product with the circle.
* `MappingTorusB.exists_isPresentation_discRotation`: the mapping torus of a rotation of the
  closed unit disc is the solid torus.
* `MappingTorusB.isPresentation_boolNot`: the mapping torus of the swap of two points is the
  circle.
* `MappingTorusB.isPresentation_int`: the mapping torus of the translation of the integers is
  the real line.
-/

open Set Topology Real

universe u

namespace MappingTorusB

/-!
## The bundle over the circle

Let `q : X × ℝ → M` present `M` as the mapping torus of `φ`, and let `p : M → Circle` be the map
with `p (q (x, t)) = exp (2πit)`.  Then `p` is a locally trivial fibre bundle with fibre `X`:
over the complement of any point `exp (2πis)` of the circle it is trivialised by the
representatives in the strip `X × [s, s + 1)`.  The fibre of `p` over `exp (2πit)` is the
embedded copy `x ↦ q (x, t)` of `X`.

The circle itself is the mapping torus of the one-point space, presented by `t ↦ exp (2πit)`;
this supplies the inverse of the exponential on each arc.
-/

section Bundle

open Bundle

/-- The circle is the mapping torus of the identity of a one-point space, presented by
`t ↦ exp (2πit)`. -/
theorem isPresentation_circle :
    IsPresentation (Homeomorph.refl PUnit.{u + 1})
      fun a : PUnit.{u + 1} × ℝ => Circle.exp (2 * π * a.2) := by
  refine IsPresentation.of_isOpenMap (by fun_prop) ?_ ?_ ?_
  · have h1 : IsOpenMap fun t : ℝ => 2 * π * t :=
      (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenMap
    exact (isLocalHomeomorph_circleExp.isOpenMap.comp h1).comp isOpenMap_snd
  · intro z
    obtain ⟨r, rfl⟩ := Circle.exp_surjective z
    refine ⟨(PUnit.unit, r / (2 * π)), ?_⟩
    field_simp
  · intro a b
    rw [Circle.exp_eq_exp]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m, Prod.ext (Subsingleton.elim _ _) ?_⟩
      have h2 : 2 * π * (a.2 - b.2 - m) = 0 := by linarith
      have h3 : a.2 - b.2 - m = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd h (by positivity)
        · exact h
      change b.2 = a.2 + ((-m : ℤ) : ℝ)
      push_cast
      linarith
    · rintro ⟨n, hn⟩
      have h2 : b.2 = a.2 + n := congrArg Prod.snd hn
      exact ⟨-n, by rw [h2]; push_cast; ring⟩

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {φ : X ≃ₜ X} {q : X × ℝ → M}

namespace IsPresentation

/-- The representative in the strip `X × [s, s + 1)` of a point of the mapping torus. -/
noncomputable def rep (h : IsPresentation φ q) (s : ℝ) (m : M) : X × ℝ :=
  ((h.bijOn_Ico s).surjOn (mem_univ m)).choose

/-- The representative lies in its strip. -/
theorem rep_mem (h : IsPresentation φ q) (s : ℝ) (m : M) : (h.rep s m).2 ∈ Ico s (s + 1) :=
  ((h.bijOn_Ico s).surjOn (mem_univ m)).choose_spec.1

/-- The representative of a point is mapped to that point. -/
theorem apply_rep (h : IsPresentation φ q) (s : ℝ) (m : M) : q (h.rep s m) = m :=
  ((h.bijOn_Ico s).surjOn (mem_univ m)).choose_spec.2

/-- A point of the strip is the representative of its image. -/
theorem rep_apply (h : IsPresentation φ q) {s : ℝ} {a : X × ℝ} (ha : a.2 ∈ Ico s (s + 1)) :
    h.rep s (q a) = a :=
  h.injOn_Ico s (h.rep_mem s _) ha (h.apply_rep s _)

/-- The representative depends continuously on the point, away from the seam of the strip. -/
theorem continuousAt_rep (h : IsPresentation φ q) {s : ℝ} {a : X × ℝ}
    (ha : a.2 ∈ Ioo s (s + 1)) : ContinuousAt (h.rep s) (q a) := by
  rw [ContinuousAt, h.rep_apply ⟨ha.1.le, ha.2⟩]
  intro V hV
  rw [Filter.mem_map]
  have hU : {b : X × ℝ | b.2 ∈ Ioo s (s + 1)} ∈ 𝓝 a :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds ha
  refine Filter.mem_of_superset (h.isOpenMap.image_mem_nhds (Filter.inter_mem hV hU)) ?_
  rintro _ ⟨b, ⟨hbV, hbU⟩, rfl⟩
  rw [mem_preimage, h.rep_apply ⟨hbU.1.le, hbU.2⟩]
  exact hbV

/-- Each slice `x ↦ q (x, t)` is an embedding of `X` in the mapping torus. -/
theorem isEmbedding_slice (h : IsPresentation φ q) (t : ℝ) :
    IsEmbedding fun x : X => q (x, t) := by
  have ht : ∀ x : X, (x, t) ∈ {a : X × ℝ | a.2 ∈ Ioo (t - 1 / 2) (t - 1 / 2 + 1)} := fun x => by
    simp only [mem_ofPred_eq, mem_Ioo]
    constructor <;> linarith
  exact (h.isOpenEmbedding_restrict_Ioo (t - 1 / 2)).isEmbedding.comp
    ((isEmbedding_prodMkLeft t).codRestrict _ ht)

end IsPresentation

/-- The angle of a point of the circle, counted in turns and taken in `[s, s + 1)`. -/
noncomputable def circleTurn (s : ℝ) (z : Circle) : ℝ :=
  (isPresentation_circle.{0}.rep s z).2

/-- The angle in turns lies in `[s, s + 1)`. -/
theorem circleTurn_mem (s : ℝ) (z : Circle) : circleTurn s z ∈ Ico s (s + 1) :=
  isPresentation_circle.rep_mem s z

/-- A point of the circle is recovered from its angle in turns. -/
theorem exp_circleTurn (s : ℝ) (z : Circle) : Circle.exp (2 * π * circleTurn s z) = z :=
  isPresentation_circle.apply_rep s z

/-- The angle in turns of `exp (2πit)` is `t`, for `t` in `[s, s + 1)`. -/
theorem circleTurn_exp {s t : ℝ} (ht : t ∈ Ico s (s + 1)) :
    circleTurn s (Circle.exp (2 * π * t)) = t :=
  congrArg Prod.snd
    (isPresentation_circle.rep_apply (a := (PUnit.unit, t)) ht)

/-- The angle in turns is continuous away from the point `exp (2πis)`. -/
theorem continuousAt_circleTurn {s : ℝ} {z : Circle} (hz : z ≠ Circle.exp (2 * π * s)) :
    ContinuousAt (circleTurn s) z := by
  have hmem := circleTurn_mem s z
  have hne : circleTurn s z ≠ s := fun h => hz (by rw [← h, exp_circleTurn])
  have hIoo : ((PUnit.unit, circleTurn s z) : PUnit × ℝ).2 ∈ Ioo s (s + 1) :=
    ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne), hmem.2⟩
  have hc := isPresentation_circle.continuousAt_rep hIoo
  simp only [exp_circleTurn] at hc
  exact continuous_snd.continuousAt.comp hc

/-- Two real numbers have the same image under `t ↦ exp (2πit)` exactly when they differ by an
integer. -/
theorem exp_two_pi_mul_eq_iff {t s : ℝ} :
    Circle.exp (2 * π * t) = Circle.exp (2 * π * s) ↔ ∃ n : ℤ, s = t + n := by
  have h := isPresentation_circle.{0}.apply_eq_iff (a := (PUnit.unit, t)) (b := (PUnit.unit, s))
  rw [h]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, congrArg Prod.snd hn⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, Prod.ext (Subsingleton.elim _ _) rfl⟩

namespace IsPresentation

variable {p : M → Circle}

/-- The map to the circle induced by the real coordinate is continuous. -/
theorem continuous_circle (h : IsPresentation φ q)
    (hp : ∀ a : X × ℝ, p (q a) = Circle.exp (2 * π * a.2)) : Continuous p := by
  rw [h.isQuotientMap.continuous_iff]
  have : p ∘ q = fun a : X × ℝ => Circle.exp (2 * π * a.2) := funext hp
  rw [this]
  fun_prop

/-- The fibre of the projection to the circle over `exp (2πit)` is the slice `X × {t}`. -/
theorem preimage_singleton_exp (h : IsPresentation φ q)
    (hp : ∀ a : X × ℝ, p (q a) = Circle.exp (2 * π * a.2)) (t : ℝ) :
    p ⁻¹' {Circle.exp (2 * π * t)} = range fun x : X => q (x, t) := by
  ext m
  simp only [mem_preimage, mem_singleton_iff, mem_range]
  constructor
  · intro hm
    have h1 := h.apply_rep t m
    have h2 := h.rep_mem t m
    rw [← h1, hp] at hm
    have h3 : (h.rep t m).2 = t := by
      rw [← circleTurn_exp h2, hm, circleTurn_exp ⟨le_refl t, by linarith⟩]
    have h4 : ((h.rep t m).1, t) = h.rep t m := Prod.ext rfl h3.symm
    exact ⟨(h.rep t m).1, (congrArg q h4).trans h1⟩
  · rintro ⟨x, rfl⟩
    exact hp (x, t)

/-- The local trivialisation of the projection of the mapping torus to the circle over the
complement of the point `exp (2πis)`.  A point `q (x, t)` with `s < t < s + 1` is sent to
`(exp (2πit), x)`. -/
noncomputable def trivialization (h : IsPresentation φ q)
    (hp : ∀ a : X × ℝ, p (q a) = Circle.exp (2 * π * a.2)) (s : ℝ) : Trivialization X p where
  toFun m := (p m, (h.rep s m).1)
  invFun c := q (c.2, circleTurn s c.1)
  source := p ⁻¹' {z | z ≠ Circle.exp (2 * π * s)}
  target := {z | z ≠ Circle.exp (2 * π * s)} ×ˢ univ
  map_source' m hm := ⟨hm, mem_univ _⟩
  map_target' c hc := by
    have hc1 : c.1 ≠ Circle.exp (2 * π * s) := hc.1
    change p (q (c.2, circleTurn s c.1)) ≠ Circle.exp (2 * π * s)
    rw [hp, exp_circleTurn]
    exact hc1
  left_inv' m _ := by
    have h1 := h.apply_rep s m
    have h2 := h.rep_mem s m
    have h3 : p m = Circle.exp (2 * π * (h.rep s m).2) := by rw [← hp, h1]
    change q ((h.rep s m).1, circleTurn s (p m)) = m
    rw [h3, circleTurn_exp h2]
    exact h1
  right_inv' c _ := by
    have h1 : h.rep s (q (c.2, circleTurn s c.1)) = (c.2, circleTurn s c.1) :=
      h.rep_apply (circleTurn_mem s c.1)
    change (p (q (c.2, circleTurn s c.1)), (h.rep s (q (c.2, circleTurn s c.1))).1) = c
    rw [h1, hp, exp_circleTurn]
  open_source := (isOpen_ne).preimage (h.continuous_circle hp)
  open_target := (isOpen_ne).prod isOpen_univ
  continuousOn_toFun := by
    intro m hm
    have hm' : p m ≠ Circle.exp (2 * π * s) := hm
    have h1 := h.apply_rep s m
    have h2 := h.rep_mem s m
    have hne : (h.rep s m).2 ≠ s := fun h3 => hm' (by rw [← h1, hp, h3])
    have hc : ContinuousAt (h.rep s) (q (h.rep s m)) :=
      h.continuousAt_rep ⟨lt_of_le_of_ne h2.1 (Ne.symm hne), h2.2⟩
    rw [h1] at hc
    exact ((h.continuous_circle hp).continuousAt.prodMk
      (continuous_fst.continuousAt.comp hc)).continuousWithinAt
  continuousOn_invFun := by
    intro c hc
    have hc1 : c.1 ≠ Circle.exp (2 * π * s) := hc.1
    have hτ : ContinuousAt (fun c : Circle × X => circleTurn s c.1) c :=
      (continuousAt_circleTurn hc1).comp continuous_fst.continuousAt
    have hpair : ContinuousAt (fun c : Circle × X => (c.2, circleTurn s c.1)) c :=
      continuous_snd.continuousAt.prodMk hτ
    exact (h.continuous.continuousAt.comp hpair).continuousWithinAt
  baseSet := {z | z ≠ Circle.exp (2 * π * s)}
  open_baseSet := isOpen_ne
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The base set of the trivialisation is the complement of the point `exp (2πis)`. -/
theorem baseSet_trivialization (h : IsPresentation φ q)
    (hp : ∀ a : X × ℝ, p (q a) = Circle.exp (2 * π * a.2)) (s : ℝ) :
    (h.trivialization hp s).baseSet = {z | z ≠ Circle.exp (2 * π * s)} :=
  rfl

/-- The trivialisation sends `q (x, t)` with `t` in `[s, s + 1)` to `(exp (2πit), x)`. -/
theorem trivialization_apply (h : IsPresentation φ q)
    (hp : ∀ a : X × ℝ, p (q a) = Circle.exp (2 * π * a.2)) {s : ℝ} {a : X × ℝ}
    (ha : a.2 ∈ Ico s (s + 1)) :
    h.trivialization hp s (q a) = (Circle.exp (2 * π * a.2), a.1) := by
  change (p (q a), (h.rep s (q a)).1) = _
  rw [hp, h.rep_apply ha]

/-- The projection of a mapping torus to the circle is locally trivial with fibre `X`: every
point of the circle lies in the base set of a trivialisation. -/
theorem exists_trivialization (h : IsPresentation φ q)
    (hp : ∀ a : X × ℝ, p (q a) = Circle.exp (2 * π * a.2)) (z : Circle) :
    ∃ e : Trivialization X p, z ∈ e.baseSet := by
  refine ⟨h.trivialization hp (circleTurn 0 z + 1 / 2), ?_⟩
  change z ≠ Circle.exp (2 * π * (circleTurn 0 z + 1 / 2))
  intro hz
  nth_rewrite 1 [← exp_circleTurn 0 z] at hz
  obtain ⟨n, hn⟩ := exp_two_pi_mul_eq_iff.mp hz
  have h1 : (n : ℝ) = 1 / 2 := by linarith
  have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

end IsPresentation

end Bundle

/-!
## Concrete mapping tori

The mapping torus is identified in several situations, by exhibiting a presentation onto a
familiar space.

* The mapping torus of the identity of `X` is the product `X × Circle`.
* More generally, the mapping torus of the time-one map of a flow on `X` is `X × Circle`: the
  flow untwists the gluing.  Rotations of a disc or of the plane are of this kind, so the
  mapping torus of a rotation of the closed unit disc is the solid torus.
* The mapping torus of the swap of a two-point space is the circle, the projection to the
  circle becoming the squaring map.  Here the gluing matters: the product of the two-point space
  with the circle is not connected.
* The mapping torus of the translation of the integers is the real line.
-/

section Models

variable {X : Type*} [TopologicalSpace X]

/-- Every power of the identity homeomorphism is the identity. -/
theorem refl_zpow_apply (n : ℤ) (x : X) : (Homeomorph.refl X ^ n) x = x := by
  have h : Homeomorph.refl X = 1 := rfl
  rw [h, one_zpow]
  rfl

/-- The mapping torus of the identity of `X` is the product `X × Circle`, presented by
`(x, t) ↦ (x, exp (2πit))`. -/
theorem isPresentation_prod_circle (X : Type*) [TopologicalSpace X] :
    IsPresentation (Homeomorph.refl X) fun a : X × ℝ => (a.1, Circle.exp (2 * π * a.2)) := by
  refine IsPresentation.of_isOpenMap (by fun_prop) ?_ ?_ ?_
  · have h1 : IsOpenMap fun t : ℝ => Circle.exp (2 * π * t) :=
      isLocalHomeomorph_circleExp.isOpenMap.comp
        (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenMap
    exact IsOpenMap.prodMap IsOpenMap.id h1
  · rintro ⟨x, z⟩
    exact ⟨(x, circleTurn 0 z), Prod.ext rfl (exp_circleTurn 0 z)⟩
  · intro a b
    rw [Prod.ext_iff]
    change a.1 = b.1 ∧ Circle.exp (2 * π * a.2) = Circle.exp (2 * π * b.2) ↔ _
    rw [exp_two_pi_mul_eq_iff]
    constructor
    · rintro ⟨h1, n, hn⟩
      exact ⟨n, Prod.ext (by rw [shift_apply_fst, refl_zpow_apply, h1]) hn⟩
    · rintro ⟨n, hn⟩
      have h1 : b.1 = (Homeomorph.refl X ^ n) a.1 := congrArg Prod.fst hn
      rw [refl_zpow_apply] at h1
      exact ⟨h1.symm, n, congrArg Prod.snd hn⟩

/-- The integer powers of the time-one map of a flow are the integer times of the flow. -/
theorem flow_toHomeomorph_one_zpow_apply (ψ : Flow ℝ X) (n : ℤ) (x : X) :
    (ψ.toHomeomorph 1 ^ n) x = ψ n x := by
  induction n using Int.induction_on generalizing x with
  | zero =>
    rw [zpow_zero, Int.cast_zero, ψ.map_zero_apply]
    rfl
  | succ k ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, Flow.toHomeomorph_apply, ← ψ.map_add]
    push_cast
    rfl
  | pred k ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply, ih]
    change ψ ((-(k : ℤ) : ℤ) : ℝ) ((ψ.toHomeomorph 1).symm x) = ψ ((-(k : ℤ) - 1 : ℤ) : ℝ) x
    rw [Flow.toHomeomorph_symm_apply, ← ψ.map_add]
    congr 1
    push_cast
    ring

/-- The homeomorphism of `X × ℝ` that untwists a flow: `(x, t) ↦ (ψ (-t) x, t)`. -/
def untwist (ψ : Flow ℝ X) : X × ℝ ≃ₜ X × ℝ where
  toFun a := (ψ (-a.2) a.1, a.2)
  invFun a := (ψ a.2 a.1, a.2)
  left_inv a := by
    refine Prod.ext ?_ rfl
    change ψ a.2 (ψ (-a.2) a.1) = a.1
    rw [← ψ.map_add, add_neg_cancel, ψ.map_zero_apply]
  right_inv a := by
    refine Prod.ext ?_ rfl
    change ψ (-a.2) (ψ a.2 a.1) = a.1
    rw [← ψ.map_add, neg_add_cancel, ψ.map_zero_apply]
  continuous_toFun := (ψ.continuous (continuous_snd.neg) continuous_fst).prodMk continuous_snd
  continuous_invFun := (ψ.continuous continuous_snd continuous_fst).prodMk continuous_snd

/-- The mapping torus of the time-one map of a flow `ψ` on `X` is the product `X × Circle`,
presented by `(x, t) ↦ (ψ (-t) x, exp (2πit))`. -/
theorem isPresentation_flow (ψ : Flow ℝ X) :
    IsPresentation (ψ.toHomeomorph 1)
      fun a : X × ℝ => (ψ (-a.2) a.1, Circle.exp (2 * π * a.2)) := by
  refine (isPresentation_prod_circle X).comp_homeomorph (untwist ψ) fun n a => ?_
  refine Prod.ext ?_ rfl
  change ψ (-(a.2 + n)) ((ψ.toHomeomorph 1 ^ n) a.1) = (Homeomorph.refl X ^ n) (ψ (-a.2) a.1)
  rw [refl_zpow_apply, flow_toHomeomorph_one_zpow_apply, ← ψ.map_add]
  congr 1
  ring

/-- The rotation flow of the complex plane: at time `t` the plane is rotated through the angle
`t * θ`. -/
noncomputable def rotationFlow (θ : ℝ) : Flow ℝ ℂ where
  toFun t z := Circle.exp (t * θ) * z
  cont' := by
    have h : Continuous fun a : ℝ × ℂ => (Circle.exp (a.1 * θ) : ℂ) * a.2 := by fun_prop
    exact h
  map_add' t₁ t₂ z := by
    rw [add_mul, Circle.exp_add, Circle.coe_mul, mul_assoc]
  map_zero' z := by
    rw [zero_mul, Circle.exp_zero, Circle.coe_one, one_mul]

/-- Formula for the rotation flow. -/
theorem rotationFlow_apply (θ t : ℝ) (z : ℂ) : rotationFlow θ t z = Circle.exp (t * θ) * z := rfl

/-- Rotations preserve every closed disc centred at the origin. -/
theorem isInvariant_closedBall_rotationFlow (θ r : ℝ) :
    IsInvariant (rotationFlow θ) (Metric.closedBall (0 : ℂ) r) := by
  intro t z hz
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [rotationFlow_apply, norm_mul, Circle.norm_coe, one_mul]
  exact hz

/-- The rotation of the closed unit disc through the angle `θ`. -/
noncomputable def discRotation (θ : ℝ) : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
  ((rotationFlow θ).restrict (isInvariant_closedBall_rotationFlow θ 1)).toHomeomorph 1

/-- Formula for the rotation of the disc. -/
theorem coe_discRotation_apply (θ : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    (discRotation θ z : ℂ) = Circle.exp θ * z := by
  change (Circle.exp (1 * θ) : ℂ) * z = _
  rw [one_mul]

/-- The mapping torus of the rotation of the closed unit disc through the angle `θ` is the solid
torus: the product of the disc and the circle. -/
theorem exists_isPresentation_discRotation (θ : ℝ) :
    ∃ q : Metric.closedBall (0 : ℂ) 1 × ℝ → Metric.closedBall (0 : ℂ) 1 × Circle,
      IsPresentation (discRotation θ) q ∧
        ∀ (z : Metric.closedBall (0 : ℂ) 1) (t : ℝ),
          ((q (z, t)).1 : ℂ) = Circle.exp (-(t * θ)) * z ∧
            (q (z, t)).2 = Circle.exp (2 * π * t) := by
  refine ⟨_, isPresentation_flow ((rotationFlow θ).restrict
    (isInvariant_closedBall_rotationFlow θ 1)), fun z t => ⟨?_, rfl⟩⟩
  change (Circle.exp (-t * θ) : ℂ) * z = _
  rw [neg_mul]

/-- The square of the swap of the two-point space is the identity. -/
theorem boolNot_mul_self :
    (Equiv.boolNot.toHomeomorphOfDiscrete * Equiv.boolNot.toHomeomorphOfDiscrete : Bool ≃ₜ Bool)
      = 1 := by
  ext b
  cases b <;> rfl

/-- Even powers of the swap of the two-point space fix every point. -/
theorem boolNot_zpow_two_mul (k : ℤ) (b : Bool) :
    ((Equiv.boolNot.toHomeomorphOfDiscrete : Bool ≃ₜ Bool) ^ (2 * k)) b = b := by
  rw [zpow_mul, zpow_two, boolNot_mul_self, one_zpow]
  rfl

/-- Odd powers of the swap of the two-point space exchange the two points. -/
theorem boolNot_zpow_two_mul_add_one (k : ℤ) (b : Bool) :
    ((Equiv.boolNot.toHomeomorphOfDiscrete : Bool ≃ₜ Bool) ^ (2 * k + 1)) b = !b := by
  rw [zpow_add_one, Homeomorph.mul_apply, boolNot_zpow_two_mul]
  rfl

/-- The mapping torus of the swap of a two-point space is the circle, presented by
`(b, t) ↦ exp (πi (t + b))`, where the point `b` is read as `0` or `1`: the two lines
`{b} × ℝ` wrap around the circle at half speed, half a turn apart. -/
theorem isPresentation_boolNot :
    IsPresentation (Equiv.boolNot.toHomeomorphOfDiscrete : Bool ≃ₜ Bool)
      fun a : Bool × ℝ => Circle.exp (π * (a.2 + if a.1 then 1 else 0)) := by
  set q : Bool × ℝ → Circle := fun a => Circle.exp (π * (a.2 + if a.1 then 1 else 0)) with hq
  have hc : Continuous q := by
    have h1 : Continuous fun a : Bool × ℝ => (if a.1 then (1 : ℝ) else 0) :=
      (continuous_of_discreteTopology (f := fun b : Bool => (if b then (1 : ℝ) else 0))).comp
        continuous_fst
    exact Circle.exp.continuous.comp (continuous_const.mul (continuous_snd.add h1))
  refine ⟨?_, fun a b => ?_⟩
  · -- already the line `{false} × ℝ` is mapped onto the circle by a quotient map
    have hcomp : IsQuotientMap (q ∘ fun t : ℝ => ((false, t) : Bool × ℝ)) := by
      have h2 : (q ∘ fun t : ℝ => ((false, t) : Bool × ℝ)) =
          Circle.exp ∘ ((Homeomorph.addRight (0 : ℝ)).trans
            (Homeomorph.mulLeft₀ π pi_ne_zero)) := by
        funext t
        simp [hq]
      rw [h2]
      exact (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
        Circle.exp_surjective).comp (Homeomorph.isQuotientMap _)
    exact IsQuotientMap.of_comp (by fun_prop) hc hcomp
  · change Circle.exp (π * (a.2 + if a.1 then 1 else 0)) =
      Circle.exp (π * (b.2 + if b.1 then 1 else 0)) ↔ _
    rw [Circle.exp_eq_exp]
    obtain ⟨x, t⟩ := a
    obtain ⟨y, s⟩ := b
    constructor
    · rintro ⟨m, hm⟩
      have hπ : (0 : ℝ) < π := pi_pos
      have key : (t + if x then (1 : ℝ) else 0) = (s + if y then (1 : ℝ) else 0) + 2 * m := by
        have h3 : π * ((t + if x then (1 : ℝ) else 0) -
            ((s + if y then (1 : ℝ) else 0) + 2 * m)) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact absurd h4 hπ.ne'
        · linarith
      cases x <;> cases y <;> simp only [if_true, if_false, Bool.false_eq_true] at key
      · refine ⟨2 * (-m), Prod.ext (boolNot_zpow_two_mul _ _).symm ?_⟩
        change s = t + ((2 * (-m) : ℤ) : ℝ)
        push_cast
        linarith
      · refine ⟨2 * (-m - 1) + 1, Prod.ext (boolNot_zpow_two_mul_add_one (-m - 1) false).symm ?_⟩
        change s = t + ((2 * (-m - 1) + 1 : ℤ) : ℝ)
        push_cast
        linarith
      · refine ⟨2 * (-m) + 1, Prod.ext (boolNot_zpow_two_mul_add_one (-m) true).symm ?_⟩
        change s = t + ((2 * (-m) + 1 : ℤ) : ℝ)
        push_cast
        linarith
      · refine ⟨2 * (-m), Prod.ext (boolNot_zpow_two_mul _ _).symm ?_⟩
        change s = t + ((2 * (-m) : ℤ) : ℝ)
        push_cast
        linarith
    · rintro ⟨n, hn⟩
      have h1 : y = ((Equiv.boolNot.toHomeomorphOfDiscrete : Bool ≃ₜ Bool) ^ n) x :=
        congrArg Prod.fst hn
      have h2 : s = t + n := congrArg Prod.snd hn
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
      · rw [boolNot_zpow_two_mul] at h1
        subst h1
        refine ⟨-k, ?_⟩
        rw [h2]
        push_cast
        ring
      · rw [boolNot_zpow_two_mul_add_one] at h1
        subst h1
        cases x
        · refine ⟨-k - 1, ?_⟩
          rw [h2]
          push_cast
          simp
          ring
        · refine ⟨-k, ?_⟩
          rw [h2]
          push_cast
          simp
          ring

/-- In the circle model of the mapping torus of the swap, the projection to the circle is the
squaring map. -/
theorem boolNot_model_sq (a : Bool × ℝ) :
    Circle.exp (π * (a.2 + if a.1 then 1 else 0)) ^ 2 = Circle.exp (2 * π * a.2) := by
  rw [pow_two, ← Circle.exp_add]
  cases a.1
  · simp only [Bool.false_eq_true, if_false, add_zero]
    congr 1
    ring
  · simp only [if_true]
    have h : π * (a.2 + 1) + π * (a.2 + 1) = 2 * π * a.2 + 2 * π := by ring
    rw [h, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The mapping torus of the translation `n ↦ n + 1` of the integers is the real line,
presented by `(n, t) ↦ t - n`: the lines `{n} × ℝ` are laid end to end. -/
theorem isPresentation_int :
    IsPresentation (Homeomorph.addRight (1 : ℤ)) fun a : ℤ × ℝ => a.2 - (a.1 : ℝ) := by
  have hc : Continuous fun a : ℤ × ℝ => a.2 - (a.1 : ℝ) :=
    continuous_snd.sub
      ((continuous_of_discreteTopology (f := fun n : ℤ => (n : ℝ))).comp continuous_fst)
  refine ⟨?_, fun a b => ?_⟩
  · have hcomp : IsQuotientMap
        ((fun a : ℤ × ℝ => a.2 - (a.1 : ℝ)) ∘ fun t : ℝ => ((0 : ℤ), t)) := by
      have h : ((fun a : ℤ × ℝ => a.2 - (a.1 : ℝ)) ∘ fun t : ℝ => ((0 : ℤ), t)) = id := by
        funext t
        simp
      rw [h]
      exact IsQuotientMap.id
    exact IsQuotientMap.of_comp (by fun_prop) hc hcomp
  · constructor
    · intro h
      have h' : a.2 - (a.1 : ℝ) = b.2 - (b.1 : ℝ) := h
      refine ⟨b.1 - a.1, Prod.ext ?_ ?_⟩
      · change b.1 = (Homeomorph.addRight (1 : ℤ) ^ (b.1 - a.1)) a.1
        rw [addRight_zpow_apply_zsmul, smul_eq_mul, mul_one, add_sub_cancel]
      · change b.2 = a.2 + ((b.1 - a.1 : ℤ) : ℝ)
        push_cast
        linarith
    · rintro ⟨n, hn⟩
      have h1 : b.1 = (Homeomorph.addRight (1 : ℤ) ^ n) a.1 := congrArg Prod.fst hn
      have h2 : b.2 = a.2 + n := congrArg Prod.snd hn
      rw [addRight_zpow_apply_zsmul, smul_eq_mul, mul_one] at h1
      change a.2 - (a.1 : ℝ) = b.2 - (b.1 : ℝ)
      rw [h1, h2]
      push_cast
      ring

/-- The mapping torus of the swap of a two-point space is connected: the image of the single
line `{false} × ℝ` is everything. -/
theorem IsPresentation.connectedSpace_of_boolNot {M : Type*} [TopologicalSpace M]
    {q : Bool × ℝ → M}
    (h : IsPresentation (Equiv.boolNot.toHomeomorphOfDiscrete : Bool ≃ₜ Bool) q) :
    ConnectedSpace M := by
  have hsurj : Function.Surjective fun t : ℝ => q (false, t) := by
    intro m
    obtain ⟨⟨b, t⟩, rfl⟩ := h.surjective m
    cases b
    · exact ⟨t, rfl⟩
    · exact ⟨t + 1, h.apply_apply_add_one true t⟩
  exact hsurj.connectedSpace (h.continuous.comp (by fun_prop))

/-- The mapping torus of the identity of a two-point space is not connected: the two sheets
`{b} × ℝ` have disjoint images. -/
theorem IsPresentation.not_connectedSpace_of_refl_bool {M : Type*} [TopologicalSpace M]
    {q : Bool × ℝ → M} (h : IsPresentation (Homeomorph.refl Bool) q) : ¬ ConnectedSpace M := by
  intro hM
  have hinv : ∀ (n : ℤ) (a : Bool × ℝ), (shift (Homeomorph.refl Bool) n a).1 = a.1 :=
    fun n a => refl_zpow_apply n a.1
  have hc : Continuous (h.desc Prod.fst) := h.continuous_desc continuous_fst hinv
  have h1 : h.desc Prod.fst (q (false, 0)) = false := h.desc_apply hinv (false, 0)
  have h2 : h.desc Prod.fst (q (true, 0)) = true := h.desc_apply hinv (true, 0)
  have h3 := PreconnectedSpace.constant (hM.toPreconnectedSpace) hc
    (x := q (false, 0)) (y := q (true, 0))
  rw [h1, h2] at h3
  exact Bool.false_ne_true h3

end Models

end MappingTorusB
