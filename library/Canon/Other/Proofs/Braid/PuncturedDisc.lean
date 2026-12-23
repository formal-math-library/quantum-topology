import Canon.Other.Proofs.Lemmas.Combinatorics.AdjacentSwap
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.UnitInterval

/-!
# The mapping class group of the punctured disc

The closed unit disc carries `n` marked points (the punctures), evenly spaced on the real axis.
Its homeomorphisms that fix the boundary circle pointwise and permute the punctures, modulo those
isotopic to the identity relative to boundary and punctures, form the braid group in its
topological form. The half twists give the standard generators.
-/

noncomputable section

open scoped unitInterval Real

namespace Canon.PuncturedDisc

variable {n : ℕ}

/-- Half of the distance between neighbouring punctures. -/
def radius (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹

theorem radius_pos (n : ℕ) : 0 < radius n := by
  rw [radius]
  positivity

theorem succ_mul_radius (n : ℕ) : (n + 1 : ℝ) * radius n = 1 :=
  mul_inv_cancel₀ (by positivity)

/-- The `j`-th puncture of the unit disc: `n` points, evenly spaced on the real axis, numbered
from left to right.


-/
def puncture (n : ℕ) (j : Fin n) : ℂ := ((2 * ((j : ℝ) + 1) * radius n - 1 : ℝ) : ℂ)

theorem norm_puncture_lt_one (j : Fin n) : ‖puncture n j‖ < 1 := by
  have h1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have h2 := succ_mul_radius n
  have h3 := radius_pos n
  rw [puncture, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (j : ℕ)) h3.le]

theorem puncture_injective (n : ℕ) : Function.Injective (puncture n) := by
  intro i j h
  have h3 := radius_pos n
  have := Complex.ofReal_inj.1 h
  have : (i : ℝ) = j := by nlinarith
  exact Fin.ext (by exact_mod_cast this)

/-- The `j`-th puncture as a point of the closed disc. -/
def puncturePoint (n : ℕ) (j : Fin n) : ClosedDisc :=
  ⟨puncture n j, mem_closedBall_zero_iff.2 (norm_puncture_lt_one j).le⟩

theorem puncturePoint_injective (n : ℕ) : Function.Injective (puncturePoint n) := fun _ _ h =>
  puncture_injective n (congrArg Subtype.val h)

/-- The boundary circle of the disc, together with the punctures. -/
def fixedSet (n : ℕ) : Set ClosedDisc :=
  {x | ‖(x : ℂ)‖ = 1} ∪ Set.range (puncturePoint n)

/-- The group `H(D, P)` of homeomorphisms of the closed disc that fix the boundary circle
pointwise and map the set of punctures onto itself, with composition as product.


-/
def homeoGroup (n : ℕ) : Subgroup (ClosedDisc ≃ₜ ClosedDisc) where
  carrier := {h | (∀ x : ClosedDisc, ‖(x : ℂ)‖ = 1 → h x = x) ∧
    h '' Set.range (puncturePoint n) = Set.range (puncturePoint n)}
  one_mem' := ⟨fun _ _ => rfl, Set.image_id _⟩
  mul_mem' {g h} hg hh := by
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [Homeomorph.mul_apply, hh.1 x hx, hg.1 x hx]
    · rw [show (⇑(g * h) : ClosedDisc → ClosedDisc) = g ∘ h from rfl, Set.image_comp, hh.2, hg.2]
  inv_mem' {h} hh := by
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [Homeomorph.inv_apply, Homeomorph.symm_apply_eq, hh.1 x hx]
    · conv_lhs => rw [← hh.2]
      exact h.symm_image_image _

theorem apply_mem_fixedSet (h : homeoGroup n) {x : ClosedDisc} (hx : x ∈ fixedSet n) :
    h.1 x ∈ fixedSet n := by
  rcases hx with hx | hx
  · left
    rw [Set.mem_ofPred_eq, h.2.1 x hx]
    exact hx
  · right
    rw [← h.2.2]
    exact ⟨x, hx, rfl⟩

/-- The subgroup `I(D, P)` of the homeomorphisms that are isotopic to the identity relative to
the punctures and the boundary: the last slice of a level-preserving homeomorphism of `I × D`
which starts at the identity and fixes punctures and boundary at every time.

-/
def isotopicToId (n : ℕ) : Subgroup (homeoGroup n) where
  carrier := {h | ∃ F : I × ClosedDisc ≃ₜ I × ClosedDisc, (∀ p, (F p).1 = p.1) ∧
    (∀ x, F (0, x) = (0, x)) ∧ (∀ x, F (1, x) = (1, h.1 x)) ∧
    ∀ t x, x ∈ fixedSet n → F (t, x) = (t, x)}
  one_mem' := ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨G, hG, hG0, hG1, hGf⟩ ⟨F, hF, hF0, hF1, hFf⟩
    refine ⟨F.trans G, fun p => ?_, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
    · rw [Homeomorph.trans_apply, hG, hF]
    · rw [Homeomorph.trans_apply, hF0, hG0]
    · rw [Homeomorph.trans_apply, hF1, hG1]
      rfl
    · rw [Homeomorph.trans_apply, hFf t x hx, hGf t x hx]
  inv_mem' := by
    rintro h ⟨F, hF, hF0, hF1, hFf⟩
    refine ⟨F.symm, fun p => ?_, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
    · conv_rhs => rw [← F.apply_symm_apply p, hF]
    · rw [F.symm_apply_eq, hF0]
    · rw [F.symm_apply_eq, hF1]
      exact Prod.ext rfl (h.1.apply_symm_apply x).symm
    · rw [F.symm_apply_eq, hFf t x hx]

instance (n : ℕ) : (isotopicToId n).Normal where
  conj_mem := by
    rintro h ⟨F, hF, hF0, hF1, hFf⟩ g
    refine ⟨(((Homeomorph.refl I).prodCongr g.1.symm).trans F).trans
      ((Homeomorph.refl I).prodCongr g.1), fun p => ?_, fun x => ?_, fun x => ?_,
      fun t x hx => ?_⟩
    · exact hF _
    · show (((F (0, g.1.symm x))).1, g.1 (F (0, g.1.symm x)).2) = (0, x)
      rw [hF0, g.1.apply_symm_apply]
    · show (((F (1, g.1.symm x))).1, g.1 (F (1, g.1.symm x)).2) = (1, _)
      rw [hF1]
      rfl
    · show (((F (t, g.1.symm x))).1, g.1 (F (t, g.1.symm x)).2) = (t, x)
      rw [hFf t (g.1.symm x) (apply_mem_fixedSet g⁻¹ hx), g.1.apply_symm_apply]

/-- The braid group in its topological form: the mapping class group of the disc with `n`
punctures, the quotient `H(D, P)/I(D, P)`. Unlike the smooth `Canon.MappingClassGroup` of a
surface, it fixes the boundary circle pointwise, so for two or more punctures the twist along the
boundary is not trivial.


-/
def MappingClassGroup (n : ℕ) : Type := homeoGroup n ⧸ isotopicToId n
deriving Group

/-- The mapping class of a homeomorphism of the punctured disc. -/
def mappingClass (n : ℕ) : homeoGroup n →* MappingClassGroup n :=
  QuotientGroup.mk' _

theorem mappingClass_surjective (n : ℕ) : Function.Surjective (mappingClass n) :=
  QuotientGroup.mk'_surjective _

/-- The angle by which the twist turns a point at distance `u` from the centre, in units of the
twisting radius: `π` up to distance `1`, then linearly down to `0` at distance `2`. -/
def twistAngle (u : ℝ) : ℝ := π * max 0 (min 1 (2 - u))

/-- The homeomorphism of the plane that turns each point about `m` by `c` times the twist angle
at its distance from `m`. -/
def twistMap (m : ℂ) (r c : ℝ) (x : ℂ) : ℂ :=
  m + Complex.exp ((c * twistAngle (‖x - m‖ / r) : ℝ) * Complex.I) * (x - m)

theorem norm_twistMap_sub (m : ℂ) (r c : ℝ) (x : ℂ) : ‖twistMap m r c x - m‖ = ‖x - m‖ := by
  rw [twistMap, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem twistMap_comp (m : ℂ) (r c c' : ℝ) (x : ℂ) :
    twistMap m r c (twistMap m r c' x) = twistMap m r (c + c') x := by
  rw [twistMap, norm_twistMap_sub, twistMap, add_sub_cancel_left, twistMap, ← mul_assoc,
    ← Complex.exp_add]
  congr 3
  push_cast
  ring

theorem twistMap_zero (m : ℂ) (r : ℝ) (x : ℂ) : twistMap m r 0 x = x := by
  simp [twistMap]

theorem twistMap_eq_self {m x : ℂ} {r : ℝ} (hr : 0 < r) (c : ℝ) (h : 2 * r ≤ ‖x - m‖) :
    twistMap m r c x = x := by
  have h2 : min 1 (2 - ‖x - m‖ / r) ≤ 0 :=
    (min_le_right _ _).trans (sub_nonpos.2 ((le_div_iff₀ hr).2 h))
  simp [twistMap, twistAngle, max_eq_left h2]

theorem twistMap_of_near {m x : ℂ} {r : ℝ} (hr : 0 < r) (h : ‖x - m‖ ≤ r) :
    twistMap m r 1 x = m - (x - m) := by
  have h1 : (1 : ℝ) ≤ 2 - ‖x - m‖ / r := by linarith [(div_le_one hr).2 h]
  simp [twistMap, twistAngle, min_eq_left h1, Complex.exp_pi_mul_I]
  ring

theorem continuous_twistMap (m : ℂ) (r c : ℝ) : Continuous (twistMap m r c) := by
  unfold twistMap twistAngle
  fun_prop

/-- The twist of the plane about `m` as a homeomorphism. -/
def twistHomeo (m : ℂ) (r : ℝ) : ℂ ≃ₜ ℂ where
  toFun := twistMap m r 1
  invFun := twistMap m r (-1)
  left_inv x := by rw [twistMap_comp, neg_add_cancel, twistMap_zero]
  right_inv x := by rw [twistMap_comp, add_neg_cancel, twistMap_zero]
  continuous_toFun := continuous_twistMap m r 1
  continuous_invFun := continuous_twistMap m r (-1)

/-- The midpoint of the punctures `i` and `i + 1`. -/
def centre (i : Fin (n - 1)) : ℂ := ((2 * ((i : ℝ) + 1) * radius n - 1 + radius n : ℝ) : ℂ)

theorem norm_centre_add_le (i : Fin (n - 1)) : ‖centre i‖ + 2 * radius n ≤ 1 := by
  have h1 : (i : ℝ) + 2 ≤ n := by exact_mod_cast (show (i : ℕ) + 2 ≤ n by omega)
  have h2 := succ_mul_radius n
  have h3 := radius_pos n
  rw [centre, Complex.norm_real, Real.norm_eq_abs, ← le_sub_iff_add_le, abs_le]
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (i : ℕ)) h3.le]

theorem twistMap_norm_le_one (i : Fin (n - 1)) (c : ℝ) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖twistMap (centre i) (radius n) c x‖ ≤ 1 := by
  by_cases h : 2 * radius n ≤ ‖x - centre i‖
  · rwa [twistMap_eq_self (radius_pos n) c h]
  · calc ‖twistMap (centre i) (radius n) c x‖
        ≤ ‖centre i‖ + ‖twistMap (centre i) (radius n) c x - centre i‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖centre i‖ + 2 * radius n := by rw [norm_twistMap_sub]; linarith [not_le.1 h]
      _ ≤ 1 := norm_centre_add_le i

/-- The anticlockwise half twist about the punctures `i` and `i + 1`, as a homeomorphism of the
disc. -/
def halfTwistHomeo (i : Fin (n - 1)) : ClosedDisc ≃ₜ ClosedDisc :=
  (twistHomeo (centre i) (radius n)).subtype fun x => by
    simp only [mem_closedBall_zero_iff]
    refine ⟨fun hx => twistMap_norm_le_one i 1 hx, fun hx => ?_⟩
    rw [← (twistHomeo (centre i) (radius n)).symm_apply_apply x]
    exact twistMap_norm_le_one i (-1) hx

theorem puncture_sub_centre (i : Fin (n - 1)) (j : Fin n) :
    puncture n j - centre i = (((2 * ((j : ℝ) - i) - 1) * radius n : ℝ) : ℂ) := by
  simp only [puncture, centre]
  push_cast
  ring

theorem halfTwistHomeo_puncturePoint (i : Fin (n - 1)) (j : Fin n) :
    halfTwistHomeo i (puncturePoint n j) = puncturePoint n (adjacentSwap i j) := by
  apply Subtype.ext
  show twistMap (centre i) (radius n) 1 (puncture n j) = puncture n (adjacentSwap i j)
  have hr := radius_pos n
  by_cases hj : (j : ℕ) = i ∨ (j : ℕ) = i + 1
  · rw [twistMap_of_near hr]
    · have : ((adjacentSwap i j : ℕ) : ℝ) = 2 * i + 1 - j := by
        rcases hj with hj | hj
        · rw [show j = ⟨i, by omega⟩ from Fin.ext hj, adjacentSwap, Equiv.swap_apply_left]
          push_cast
          ring
        · rw [show j = ⟨i + 1, by omega⟩ from Fin.ext hj, adjacentSwap, Equiv.swap_apply_right]
          push_cast
          ring
      simp only [puncture, centre, this]
      push_cast
      ring
    · rw [puncture_sub_centre, Complex.norm_real, Real.norm_eq_abs]
      rcases hj with hj | hj <;> simp [hj, abs_of_pos hr]; ring_nf; simp
  · push Not at hj
    have hfix : adjacentSwap i j = j :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hj.1 (congrArg Fin.val h))
        (fun h => hj.2 (congrArg Fin.val h))
    rw [hfix, twistMap_eq_self hr]
    rw [puncture_sub_centre, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    gcongr
    rcases lt_or_gt_of_ne hj.1 with h | h
    · rw [le_abs]
      right
      have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
    · rw [le_abs]
      left
      have : (i : ℝ) + 2 ≤ j := by exact_mod_cast (show (i : ℕ) + 2 ≤ j by omega)
      linarith

theorem halfTwistHomeo_mem (i : Fin (n - 1)) : halfTwistHomeo i ∈ homeoGroup n := by
  refine ⟨fun x hx => Subtype.ext (twistMap_eq_self (radius_pos n) 1 ?_), ?_⟩
  · linarith [norm_centre_add_le i, norm_sub_norm_le (x : ℂ) (centre i)]
  · rw [← Set.range_comp]
    have : halfTwistHomeo i ∘ puncturePoint n = puncturePoint n ∘ adjacentSwap i :=
      funext (halfTwistHomeo_puncturePoint i)
    rw [this, (adjacentSwap i).surjective.range_comp]

/-- The standard generator: the class of the half twist which exchanges the punctures `i` and
`i + 1` anticlockwise, supported in a disc that contains no other puncture.


-/
def halfTwist (i : Fin (n - 1)) : MappingClassGroup n :=
  mappingClass n ⟨halfTwistHomeo i, halfTwistHomeo_mem i⟩

theorem exists_perm (h : homeoGroup n) (j : Fin n) :
    ∃ k, h.1 (puncturePoint n j) = puncturePoint n k := by
  have : h.1 (puncturePoint n j) ∈ Set.range (puncturePoint n) := by
    rw [← h.2.2]
    exact ⟨_, ⟨j, rfl⟩, rfl⟩
  obtain ⟨k, hk⟩ := this
  exact ⟨k, hk.symm⟩

/-- The index of the puncture to which a homeomorphism carries the `j`-th one. -/
def permFun (h : homeoGroup n) (j : Fin n) : Fin n := (exists_perm h j).choose

theorem puncturePoint_permFun (h : homeoGroup n) (j : Fin n) :
    puncturePoint n (permFun h j) = h.1 (puncturePoint n j) :=
  (exists_perm h j).choose_spec.symm

theorem permFun_eq_iff (h : homeoGroup n) (j k : Fin n) :
    permFun h j = k ↔ h.1 (puncturePoint n j) = puncturePoint n k := by
  rw [← puncturePoint_permFun]
  exact (puncturePoint_injective n).eq_iff.symm

theorem permFun_mul (g h : homeoGroup n) (j : Fin n) :
    permFun (g * h) j = permFun g (permFun h j) := by
  rw [permFun_eq_iff, puncturePoint_permFun, puncturePoint_permFun]
  rfl

theorem permFun_one (j : Fin n) : permFun (1 : homeoGroup n) j = j :=
  (permFun_eq_iff _ _ _).2 rfl

/-- The permutation that a homeomorphism induces on the punctures. -/
def permHom (n : ℕ) : homeoGroup n →* Equiv.Perm (Fin n) where
  toFun h :=
    { toFun := permFun h
      invFun := permFun h⁻¹
      left_inv := fun j => by rw [← permFun_mul, inv_mul_cancel, permFun_one]
      right_inv := fun j => by rw [← permFun_mul, mul_inv_cancel, permFun_one] }
  map_one' := Equiv.ext permFun_one
  map_mul' g h := Equiv.ext (permFun_mul g h)

theorem isotopicToId_le_ker_permHom : isotopicToId n ≤ (permHom n).ker := by
  rintro h ⟨F, -, -, h1, hf⟩
  rw [MonoidHom.mem_ker]
  refine Equiv.ext fun j => (permFun_eq_iff h j j).2 ?_
  have := (h1 _).symm.trans (hf 1 _ (Or.inr ⟨j, rfl⟩))
  exact (Prod.ext_iff.1 this).2

/-- The permutation of the punctures induced by a mapping class: a class sends the `j`-th
puncture to the one whose index is the image of `j`.

-/
def toPerm : MappingClassGroup n →* Equiv.Perm (Fin n) :=
  QuotientGroup.lift _ (permHom n) isotopicToId_le_ker_permHom

end Canon.PuncturedDisc
