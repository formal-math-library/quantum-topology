/-
Cutting a closed manifold along embedded spheres with shells and capping the ends by balls.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Cutting along spheres and capping

Finitely many disjoint embedded shells `R⁻¹ < ‖x‖ < R` in a closed manifold `P` have middle
spheres; the complement of these spheres is an open part of a closed manifold `A`, in which every
half shell is completed to a ball of radius `R`: the outer half directly, the inner half after the
inversion in the unit sphere.  This is the smooth manifold that a surgery on the necks leaves;
it need not be connected.  It is orientable when `P` is, since the half shells are connected.

* `Manifold.exists_cutCapped`: the capped manifold, its balls and its map back to `P`.
* `Manifold.isPreconnected_norm_sub_mem_Ioo`: shells are preconnected.
-/

open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

noncomputable section

universe v

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem isLocalDiffeomorphAt_of_inverse {f g : E → E} {s t : Set E} (hs : IsOpen s)
    (ht : IsOpen t) (hst : MapsTo f s t) (hts : MapsTo g t s) (hl : LeftInvOn g f s)
    (hr : LeftInvOn f g t) (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g t) {x : E}
    (hx : x ∈ s) : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x :=
  ⟨{ toFun := f
     invFun := g
     source := s
     target := t
     map_source' := fun _ h => hst h
     map_target' := fun _ h => hts h
     left_inv' := fun _ h => hl h
     right_inv' := fun _ h => hr h
     open_source := hs
     open_target := ht
     contMDiffOn_toFun := hf.contMDiffOn
     contMDiffOn_invFun := hg.contMDiffOn }, hx, fun _ _ => rfl⟩

private theorem isLocalDiffeomorphAt_add_left (c x : E) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c + ·) x :=
  isLocalDiffeomorphAt_of_inverse (g := (-c + ·)) isOpen_univ isOpen_univ (mapsTo_univ _ _)
    (mapsTo_univ _ _) (fun y _ => by simp) (fun y _ => by simp) (by fun_prop) (by fun_prop)
    (mem_univ x)

private theorem isLocalDiffeomorphAt_inversion {x : E} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (EuclideanGeometry.inversion (0 : E) 1) x := by
  have hne : MapsTo (EuclideanGeometry.inversion (0 : E) 1) {0}ᶜ {0}ᶜ := fun y hy h =>
    hy ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)
  have hsm : ContDiffOn ℝ ∞ (EuclideanGeometry.inversion (0 : E) 1) {0}ᶜ := fun y hy =>
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy).contDiffWithinAt
  exact isLocalDiffeomorphAt_of_inverse isOpen_compl_singleton isOpen_compl_singleton hne hne
    (fun y _ => EuclideanGeometry.inversion_inversion 0 one_ne_zero y)
    (fun y _ => EuclideanGeometry.inversion_inversion 0 one_ne_zero y) hsm hsm hx

private theorem norm_inversion (x : E) :
    ‖EuclideanGeometry.inversion (0 : E) 1 x‖ = ‖x‖⁻¹ := by
  simpa using EuclideanGeometry.dist_inversion_center (0 : E) x 1

/-- In dimension at least two an open shell about a point is preconnected. -/
theorem isPreconnected_norm_sub_mem_Ioo (hE : 1 < Module.rank ℝ E) (c : E) {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {x : E | a < ‖x - c‖ ∧ ‖x - c‖ < b} := by
  have h := ((isPathConnected_sphere hE (0 : E) zero_le_one).isConnected.isPreconnected.prod
    (isPreconnected_Ioo (a := a) (b := b))).image (fun p : E × ℝ => c + p.2 • p.1)
    (by fun_prop)
  convert h using 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(‖x - c‖⁻¹ • (x - c), ‖x - c‖), ⟨?_, h1, h2⟩, ?_⟩
    · simp [norm_smul, inv_mul_cancel₀ (ha.trans_lt h1).ne']
    · simp [smul_smul, mul_inv_cancel₀ (ha.trans_lt h1).ne']
  · rintro ⟨⟨u, t⟩, ⟨hu, h1, h2⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hu
    simpa [norm_smul, hu, abs_of_pos (ha.trans_lt h1)] using ⟨h1, h2⟩

variable [FiniteDimensional ℝ E] [Nontrivial E] {P : Type v} [TopologicalSpace P] [T2Space P]
  [CompactSpace P]
  [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P] {ι : Type} [Finite ι] {φ : ι → E → P} {R : ℝ}

/-- **Cutting along spheres and capping.**  The complement of the middle spheres of finitely many
disjoint shells in a closed manifold is an open part of a closed manifold in which the two halves
of every shell are completed to balls; in dimension at least two it is orientable if that is. -/
theorem exists_cutCapped (hR : 1 < R)
    (hφ : ∀ a, IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hinj : InjOn (fun p : ι × E => φ p.1 p.2) (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})) :
    ∃ (A : Type v) (_ : TopologicalSpace A) (_ : ChartedSpace E A)
      (_ : IsManifold 𝓘(ℝ, E) ∞ A) (j : A → P) (i : ι × Bool → E → A),
      T2Space A ∧ CompactSpace A ∧
        (∀ k, IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (i k) (ball 0 R)) ∧
        InjOn (fun p : (ι × Bool) × E => i p.1 p.2) (univ ×ˢ ball 0 R) ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j (⋃ k, i k '' closedBall 0 1)ᶜ ∧
        InjOn j (⋃ k, i k '' closedBall 0 1)ᶜ ∧
        j '' (⋃ k, i k '' closedBall 0 1)ᶜ = (⋃ a, φ a '' sphere 0 1)ᶜ ∧
        (∀ a x, 1 < ‖x‖ → ‖x‖ < R → j (i (a, true) x) = φ a x) ∧
        (∀ a x, 1 < ‖x‖ → ‖x‖ < R →
          j (i (a, false) x) = φ a (EuclideanGeometry.inversion 0 1 x)) ∧
        (1 < Module.rank ℝ E → Nonempty (Orientation 𝓘(ℝ, E) P) →
          Nonempty (Orientation 𝓘(ℝ, E) A)) := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hR0 : 0 < R := one_pos.trans hR
  have hRinv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  rcases isEmpty_or_nonempty (ι × Bool) with hι | hι
  · -- without shells the manifold is as it was
    refine ⟨P, inferInstance, inferInstance, inferInstance, id, isEmptyElim, inferInstance,
      inferInstance, isEmptyElim, fun p => isEmptyElim p.1,
      fun x => (Diffeomorph.refl 𝓘(ℝ, E) P ∞).isLocalDiffeomorph x, injOn_id _, ?_,
      fun a => isEmptyElim (a, true), fun a => isEmptyElim (a, true), fun _ h => h⟩
    have : IsEmpty ι := ⟨fun a => hι.false (a, true)⟩
    simp
  -- centres of balls which are far from one another
  obtain ⟨m, ⟨num⟩⟩ := Finite.exists_equiv_fin (ι × Bool)
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    exact ⟨‖e‖⁻¹ • e, by simp [norm_smul, he]⟩
  let c : ι × Bool → E := fun k => (3 * R * (num k : ℕ)) • e
  have huniq : ∀ {k l : ι × Bool} {z : E}, ‖z - c k‖ < R → ‖z - c l‖ < R → k = l := by
    intro k l z hk hl
    by_contra hkl
    have hne : ((num k : ℕ) : ℤ) ≠ (num l : ℕ) := fun h =>
      hkl (num.injective (Fin.ext (by exact_mod_cast h)))
    have h1 : (1 : ℝ) ≤ |((num k : ℕ) : ℝ) - (num l : ℕ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
    have h2 : ‖c k - c l‖ = 3 * R * |((num k : ℕ) : ℝ) - (num l : ℕ)| := by
      rw [show c k - c l = (3 * R * (((num k : ℕ) : ℝ) - (num l : ℕ))) • e by
        simp only [c, mul_sub, sub_smul], norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 3 * R)]
    have h3 : ‖c k - c l‖ ≤ ‖z - c l‖ + ‖z - c k‖ := by
      simpa using norm_sub_le (z - c l) (z - c k)
    nlinarith
  let B : Opens E := ⟨⋃ k, ball (c k) R, isOpen_iUnion fun _ => isOpen_ball⟩
  -- the half shells
  let ψ : ι × Bool → E → P := fun k x =>
    if k.2 then φ k.1 x else φ k.1 (EuclideanGeometry.inversion 0 1 x)
  have hshell : ∀ (k : ι × Bool) (x : E), 1 < ‖x‖ → ‖x‖ < R → ∃ y : E,
      (R⁻¹ < ‖y‖ ∧ ‖y‖ < R) ∧ ψ k x = φ k.1 y ∧ (k.2 = true → y = x) ∧
        (k.2 = false → y = EuclideanGeometry.inversion 0 1 x) := by
    rintro ⟨a, _ | _⟩ x h1 h2
    · refine ⟨_, ?_, rfl, fun h => absurd h (by simp), fun _ => rfl⟩
      rw [norm_inversion]
      exact ⟨inv_strictAnti₀ (one_pos.trans h1) h2,
        (inv_lt_one_of_one_lt₀ h1).trans hR⟩
    · exact ⟨x, ⟨hRinv.trans h1, h2⟩, rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
  have hψl : ∀ (k : ι × Bool) (x : E), 1 < ‖x‖ → ‖x‖ < R →
      IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ k) x := by
    intro k x h1 h2
    obtain ⟨y, hy, -, ht, hf⟩ := hshell k x h1 h2
    obtain ⟨a, _ | _⟩ := k
    · obtain rfl := hf rfl
      exact (isLocalDiffeomorphAt_inversion (norm_pos_iff.1 (one_pos.trans h1))).comp
        𝓘(ℝ, E) P (hφ a ⟨_, hy⟩)
    · obtain rfl := ht rfl
      exact hφ a ⟨_, hy⟩
  have hψi : ∀ (k l : ι × Bool) (x y : E), 1 < ‖x‖ → ‖x‖ < R → 1 < ‖y‖ → ‖y‖ < R →
      ψ k x = ψ l y → k = l ∧ x = y := by
    intro k l x y hx hx' hy hy' h
    obtain ⟨x₁, hx₁, hkx, hkt, hkf⟩ := hshell k x hx hx'
    obtain ⟨y₁, hy₁, hly, hlt, hlf⟩ := hshell l y hy hy'
    obtain ⟨hkl, rfl⟩ := Prod.mk.inj (hinj (x₁ := (k.1, x₁)) (x₂ := (l.1, y₁))
      ⟨trivial, hx₁⟩ ⟨trivial, hy₁⟩ (hkx.symm.trans (h.trans hly)))
    obtain ⟨a, _ | _⟩ := k <;> obtain ⟨b, _ | _⟩ := l <;> obtain rfl : a = b := hkl
    · exact ⟨rfl, EuclideanGeometry.inversion_injective 0 one_ne_zero
        ((hkf rfl).symm.trans (hlf rfl))⟩
    · have := congrArg norm ((hkf rfl).symm.trans (hlt rfl))
      rw [norm_inversion] at this
      linarith [inv_lt_one_of_one_lt₀ hx]
    · have := congrArg norm ((hkt rfl).symm.trans (hlf rfl))
      rw [norm_inversion] at this
      linarith [inv_lt_one_of_one_lt₀ hy]
    · exact ⟨rfl, (hkt rfl).symm.trans (hlt rfl)⟩
  set S : Set P := ⋃ a, φ a '' sphere 0 1
  have hsph : ∀ (_a : ι) (z : E), z ∈ sphere (0 : E) 1 → R⁻¹ < ‖z‖ ∧ ‖z‖ < R := fun a z hz => by
    rw [mem_sphere_zero_iff_norm.1 hz]; exact ⟨hRinv, hR⟩
  have hcts : ∀ a : ι, ContinuousOn (φ a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} := fun a x hx =>
    (hφ a ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hSc : IsClosed S := (isCompact_iUnion fun a =>
    (isCompact_sphere (0 : E) 1).image_of_continuousOn
    ((hcts a).mono (hsph a))).isClosed
  have hψS : ∀ k x, 1 < ‖x‖ → ‖x‖ < R → ψ k x ∉ S := by
    intro k x hx hx' hmem
    obtain ⟨a, z, hz, hzx⟩ := mem_iUnion.1 hmem
    obtain ⟨y, hy, hky, ht, hf⟩ := hshell k x hx hx'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (hinj (x₁ := (a, z)) (x₂ := (k.1, y))
      ⟨trivial, hsph a z hz⟩ ⟨trivial, hy⟩ (hzx.trans hky))
    obtain ⟨b, _ | _⟩ := k
    · have := congrArg norm (hf rfl)
      rw [norm_inversion, mem_sphere_zero_iff_norm.1 hz] at this
      linarith [inv_lt_one_of_one_lt₀ hx]
    · rw [ht rfl, mem_sphere_zero_iff_norm] at hz
      linarith
  let W : Opens P := ⟨Sᶜ, hSc.isOpen_compl⟩
  -- the gluing of the balls to the complement of the spheres
  let idx : B → ι × Bool := fun z => (mem_iUnion.1 z.2).choose
  have hidx : ∀ z : B, ‖(z : E) - c (idx z)‖ < R := fun z =>
    mem_ball_iff_norm.1 (mem_iUnion.1 z.2).choose_spec
  have hidx' : ∀ (z : B) k, ‖(z : E) - c k‖ < R → idx z = k := fun z k h => huniq (hidx z) h
  have hidxe : ∀ z : B, ∀ᶠ z' : B in 𝓝 z, idx z' = idx z := fun z => by
    filter_upwards [(isOpen_ball.preimage continuous_subtype_val).mem_nhds
      (mem_ball_iff_norm.2 (hidx z))] with z' hz' using hidx' z' _ (mem_ball_iff_norm.1 hz')
  let U₀ : Opens B := ⟨{z : B | ∃ k, 1 < ‖(z : E) - c k‖ ∧ ‖(z : E) - c k‖ < R}, by
    simp only [ofPred_exists]
    refine isOpen_iUnion fun k => ?_
    have hcont : Continuous fun z : B => ‖(z : E) - c k‖ := by fun_prop
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)⟩
  have hU₀ : ∀ z : B, z ∈ U₀ ↔ 1 < ‖(z : E) - c (idx z)‖ := fun z => by
    refine ⟨fun ⟨k, hk, hk'⟩ => ?_, fun h => ⟨_, h, hidx z⟩⟩
    rwa [hidx' z k hk']
  obtain ⟨k₀⟩ := hι
  let z₀ : B := ⟨c k₀, mem_iUnion.2 ⟨k₀, mem_ball_self hR0⟩⟩
  have : Nonempty B := ⟨z₀⟩
  obtain ⟨w₀⟩ : Nonempty W := by
    obtain ⟨r, hr, hr'⟩ := exists_between hR
    refine ⟨⟨ψ k₀ (r • e), hψS k₀ _ ?_ ?_⟩⟩ <;>
      rwa [norm_smul, he, mul_one, Real.norm_of_nonneg (zero_le_one.trans hr.le)]
  let σ : B → W := fun z =>
    if h : ψ (idx z) ((z : E) - c (idx z)) ∈ W then ⟨_, h⟩ else w₀
  have hσ : ∀ z ∈ U₀, (σ z : P) = ψ (idx z) ((z : E) - c (idx z)) := fun z hz => by
    have h : ψ (idx z) ((z : E) - c (idx z)) ∈ W := hψS _ _ ((hU₀ z).1 hz) (hidx z)
    simp only [σ, dif_pos h]
  have hσi : InjOn σ U₀ := fun z hz z' hz' h => by
    obtain ⟨hk, hzz⟩ := hψi _ _ _ _ ((hU₀ z).1 hz) (hidx z) ((hU₀ z').1 hz') (hidx z')
      ((hσ z hz).symm.trans ((congrArg Subtype.val h).trans (hσ z' hz')))
    rw [hk] at hzz
    exact Subtype.ext (sub_left_injective hzz)
  have hval := isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E)) (n := (∞ : WithTop ℕ∞)) W
  have hσl : ∀ z ∈ U₀, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ σ z := fun z hz => by
    refine isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hval _) ?_
    have h1 := ((isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E)) (n := (∞ : WithTop ℕ∞)) B z).comp
      𝓘(ℝ, E) E (isLocalDiffeomorphAt_add_left (-c (idx z)) _)).comp 𝓘(ℝ, E) P
      (hψl (idx z) (-c (idx z) + (z : E))
        (by rw [neg_add_eq_sub]; exact (hU₀ z).1 hz) (by rw [neg_add_eq_sub]; exact hidx z))
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
    filter_upwards [U₀.isOpen.mem_nhds hz, hidxe z] with z' hz' hk
    simp [hσ z' hz', hk, neg_add_eq_sub]
  obtain ⟨D, hU, hV, hDσ, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt U₀ σ hσi hσl
  have : IsManifold 𝓘(ℝ, E) ∞ D.Space := OpenGluing.isManifold hD
  have hmemU : ∀ z : B, z ∈ D.U ↔ 1 < ‖(z : E) - c (idx z)‖ := fun z => by rw [hU]; exact hU₀ z
  -- the two maps
  let tr : ι × Bool → E → B := fun k x => if h : c k + x ∈ B then ⟨_, h⟩ else z₀
  have htr : ∀ k x, ‖x‖ < R → (tr k x : E) = c k + x ∧ idx (tr k x) = k := fun k x hx => by
    have h : c k + x ∈ B := mem_iUnion.2 ⟨k, by simpa using hx⟩
    have h' : (tr k x : E) = c k + x := by simp only [tr, dif_pos h]
    exact ⟨h', hidx' _ _ (by simpa [h'] using hx)⟩
  let j : D.Space → P := fun y => if h : ∃ w, D.inr w = y then (h.choose : P) else w₀
  have hj : ∀ w : W, j (D.inr w) = w := fun w => by
    have h : ∃ w', D.inr w' = D.inr w := ⟨w, rfl⟩
    simp only [j, dif_pos h]
    exact congrArg Subtype.val (D.inr_injective h.choose_spec)
  let i : ι × Bool → E → D.Space := fun k x => D.inl (tr k x)
  have hcompl : (⋃ k, i k '' closedBall 0 1)ᶜ = range D.inr := by
    ext y
    constructor
    · intro hy
      obtain ⟨z | w, rfl⟩ := D.surjective_proj y
      · refine ⟨D.σ z, D.inr_σ ((hmemU z).2 (lt_of_not_ge fun h => hy ?_))⟩
        refine mem_iUnion.2 ⟨idx z, (z : E) - c (idx z), mem_closedBall_zero_iff.2 h, ?_⟩
        exact congrArg D.inl (Subtype.ext (by rw [(htr _ _ (hidx z)).1]; abel))
      · exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩ hy
      obtain ⟨k, x, hx, hxy⟩ := mem_iUnion.1 hy
      obtain ⟨hv, hi⟩ := htr k x ((mem_closedBall_zero_iff.1 hx).trans_lt hR)
      have h := (hmemU _).1 (D.inl_eq_inr_iff.1 hxy).1
      rw [hi, hv, add_sub_cancel_left] at h
      exact absurd (mem_closedBall_zero_iff.1 hx) h.not_ge
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, j, i, ?_, ?_, fun k => ?_, ?_,
    ?_, ?_, ?_, fun a x hx hx' => ?_, fun a x hx hx' => ?_, fun hE ⟨oP⟩ => ?_⟩
  · -- Hausdorff: a cap and a point of the rest
    refine D.t2Space fun z w hz hw => ?_
    obtain ⟨r, hr, hr'⟩ := exists_between hR
    set K : Set P := ⋃ a, φ a '' {x | r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r}
    have hband : ∀ {x : E}, r⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ r → R⁻¹ < ‖x‖ ∧ ‖x‖ < R := fun hx =>
      ⟨(inv_strictAnti₀ (one_pos.trans hr) hr').trans_le hx.1, hx.2.trans_lt hr'⟩
    have hKc : IsClosed K := (isCompact_iUnion fun a => IsCompact.image_of_continuousOn
      ((isCompact_closedBall (0 : E) r).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        fun x hx => mem_closedBall_zero_iff.2 hx.2)
      ((hcts a).mono fun x hx => hband hx)).isClosed
    have hz1 : ‖(z : E) - c (idx z)‖ ≤ 1 := not_lt.1 fun h => hz ((hmemU z).2 h)
    have hwK : (w : P) ∉ K := fun hwK => by
      obtain ⟨a, x, hx, hxw⟩ := mem_iUnion.1 hwK
      rcases lt_trichotomy ‖x‖ 1 with h | h | h
      · have hx0 : x ≠ 0 := fun h0 => by
          have := (hband hx).1; rw [h0, norm_zero] at this; linarith [inv_pos.2 hR0]
        set y := EuclideanGeometry.inversion (0 : E) 1 x
        have hy : 1 < ‖y‖ ∧ ‖y‖ < R := by
          rw [norm_inversion]
          exact ⟨(one_lt_inv₀ (norm_pos_iff.2 hx0)).2 h,
            inv_lt_of_inv_lt₀ hR0 (hband hx).1⟩
        obtain ⟨hv, hi⟩ := htr (a, false) y hy.2
        refine hw ((SetLike.mem_coe).1 ?_)
        rw [hV]
        have hzU : tr (a, false) y ∈ U₀ :=
          (hU₀ _).2 (by rw [hi, hv, add_sub_cancel_left]; exact hy.1)
        refine ⟨_, hzU, Subtype.ext ?_⟩
        rw [hσ _ hzU, hi, hv, add_sub_cancel_left]
        simp only [ψ, y, EuclideanGeometry.inversion_inversion (0 : E) one_ne_zero]
        simpa using hxw
      · exact w.2 (mem_iUnion.2 ⟨a, x, mem_sphere_zero_iff_norm.2 h, hxw⟩)
      · obtain ⟨hv, hi⟩ := htr (a, true) x (hband hx).2
        refine hw ((SetLike.mem_coe).1 ?_)
        rw [hV]
        have hzU : tr (a, true) x ∈ U₀ := (hU₀ _).2 (by rw [hi, hv, add_sub_cancel_left]; exact h)
        refine ⟨_, hzU, Subtype.ext ?_⟩
        rw [hσ _ hzU, hi, hv, add_sub_cancel_left]
        simpa [ψ] using hxw
    refine ⟨Subtype.val ⁻¹' ball (c (idx z)) r, Subtype.val ⁻¹' Kᶜ,
      isOpen_ball.preimage continuous_subtype_val, hKc.isOpen_compl.preimage continuous_subtype_val,
      mem_ball_iff_norm.2 (hz1.trans_lt hr), hwK, fun z' hz' hzU hmem => hmem ?_⟩
    have h1 := mem_ball_iff_norm.1 hz'
    have hk := hidx' z' _ (h1.trans hr')
    rw [hDσ, hσ z' (hU ▸ hzU)]
    have h2 := (hmemU z').1 hzU
    rw [hk] at h2 ⊢
    set x := (z' : E) - c (idx z)
    obtain ⟨a, _ | _⟩ := idx z
    · refine mem_iUnion.2 ⟨a, _, ⟨?_, ?_⟩, rfl⟩ <;> rw [norm_inversion]
      · exact inv_anti₀ (one_pos.trans h2) h1.le
      · exact (inv_lt_one_of_one_lt₀ h2).le.trans hr.le
    · exact mem_iUnion.2 ⟨a, x, ⟨(inv_lt_one_of_one_lt₀ hr).le.trans h2.le, h1.le⟩, rfl⟩
  · -- compact: smaller closed balls and the part of the rest outside smaller shells
    obtain ⟨r, hr, hr'⟩ := exists_between hR
    have hband : ∀ {x : E}, r⁻¹ < ‖x‖ ∧ ‖x‖ < r → R⁻¹ < ‖x‖ ∧ ‖x‖ < R := fun hx =>
      ⟨(inv_strictAnti₀ (one_pos.trans hr) hr').trans hx.1, hx.2.trans hr'⟩
    set O : Set P := ⋃ a, φ a '' {x | r⁻¹ < ‖x‖ ∧ ‖x‖ < r}
    have hO : IsOpen O := isOpen_iUnion fun a => by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨Φ, hxΦ, hΦ⟩ := hφ a ⟨x, hband hx⟩
      have hopen : IsOpen (Φ.source ∩ {x | r⁻¹ < ‖x‖ ∧ ‖x‖ < r}) := Φ.open_source.inter
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const))
      refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hopen
        inter_subset_left).mem_nhds ⟨x, ⟨hxΦ, hx⟩, (hΦ hxΦ).symm⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hy.2, hΦ hy.1⟩
    have hK₂ : IsCompact (Subtype.val ⁻¹' Oᶜ : Set W) :=
      IsInducing.subtypeVal.isCompact_preimage' hO.isClosed_compl.isCompact fun p hp =>
        ⟨⟨p, fun hpS => hp (iUnion_mono (fun a => image_mono fun x hx => by
          rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hx]
          exact ⟨inv_lt_one_of_one_lt₀ hr, hr⟩) hpS)⟩, rfl⟩
    have hK₁ : IsCompact (Subtype.val ⁻¹' (⋃ k, closedBall (c k) r) : Set B) :=
      IsInducing.subtypeVal.isCompact_preimage' (isCompact_iUnion fun k => isCompact_closedBall _ _)
        fun p hp => ⟨⟨p, iUnion_mono (fun k => closedBall_subset_ball hr') hp⟩, rfl⟩
    refine D.compactSpace hK₁ hK₂ (fun z => ?_) fun w => ?_
    · by_cases h : ‖(z : E) - c (idx z)‖ ≤ r
      · exact .inl (mem_iUnion.2 ⟨_, mem_closedBall_iff_norm.2 h⟩)
      · have hzU := (hmemU z).2 (hr.trans (not_le.1 h))
        refine .inr ⟨hzU, fun hmem => ?_⟩
        rw [hDσ, hσ z (hU ▸ hzU)] at hmem
        obtain ⟨a, x, hx, hxz⟩ := mem_iUnion.1 hmem
        obtain ⟨y, hy, hky, ht, hf⟩ := hshell (idx z) _ (hr.trans (not_le.1 h)) (hidx z)
        obtain ⟨-, rfl⟩ := Prod.mk.inj (hinj (x₁ := (a, x)) (x₂ := ((idx z).1, y))
          ⟨trivial, hband hx⟩ ⟨trivial, hy⟩ (hxz.trans hky))
        rcases Bool.eq_false_or_eq_true (idx z).2 with hb | hb
        · rw [ht hb] at hx; linarith [hx.2, not_le.1 h]
        · rw [hf hb] at hx
          have := hx.1
          rw [norm_inversion] at this
          linarith [inv_strictAnti₀ (one_pos.trans hr) (not_le.1 h)]
    · by_cases hwO : (w : P) ∈ O
      · obtain ⟨a, x, hx, hxw⟩ := mem_iUnion.1 hwO
        rcases lt_trichotomy ‖x‖ 1 with h | h | h
        · have hx0 : 0 < ‖x‖ := (inv_pos.2 (one_pos.trans hr)).trans hx.1
          set y := EuclideanGeometry.inversion (0 : E) 1 x
          have hy : 1 < ‖y‖ ∧ ‖y‖ < r := by
            rw [norm_inversion]
            exact ⟨(one_lt_inv₀ hx0).2 h, inv_lt_of_inv_lt₀ (one_pos.trans hr) hx.1⟩
          obtain ⟨hv, hi⟩ := htr (a, false) y (hy.2.trans hr')
          have hzU : tr (a, false) y ∈ D.U := (hmemU _).2
            (by rw [hi, hv, add_sub_cancel_left]; exact hy.1)
          have hσz : D.σ (tr (a, false) y) = w := Subtype.ext (by
            rw [hDσ, hσ _ (hU ▸ hzU), hi, hv, add_sub_cancel_left]
            simpa [ψ, y, EuclideanGeometry.inversion_inversion (0 : E) one_ne_zero] using hxw)
          refine .inr ⟨hσz ▸ D.σ_mem _ hzU, ?_⟩
          rw [← hσz, D.τ_σ _ hzU]
          refine mem_iUnion.2 ⟨(a, false), ?_⟩
          simpa [hv] using hy.2.le
        · have hwS : (w : P) ∈ S := mem_iUnion.2 ⟨a, x, mem_sphere_zero_iff_norm.2 h, hxw⟩
          exact absurd hwS w.2
        · obtain ⟨hv, hi⟩ := htr (a, true) x (hx.2.trans hr')
          have hzU : tr (a, true) x ∈ D.U := (hmemU _).2
            (by rw [hi, hv, add_sub_cancel_left]; exact h)
          have hσz : D.σ (tr (a, true) x) = w := Subtype.ext (by
            rw [hDσ, hσ _ (hU ▸ hzU), hi, hv, add_sub_cancel_left]
            simpa [ψ] using hxw)
          refine .inr ⟨hσz ▸ D.σ_mem _ hzU, ?_⟩
          rw [← hσz, D.τ_σ _ hzU]
          refine mem_iUnion.2 ⟨(a, true), ?_⟩
          simpa [hv] using hx.2.le
      · exact .inl hwO
  · -- the caps
    rintro ⟨x, hx⟩
    rw [mem_ball_zero_iff] at hx
    change IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.inl ∘ tr k) x
    refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) D.Space ?_ (OpenGluing.isLocalDiffeomorphAt_inl hD _)
    refine isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E)) (n := (∞ : WithTop ℕ∞)) B _) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_add_left (c k) x) ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
    exact (htr k y (mem_ball_zero_iff.1 hy)).1.symm
  · rintro ⟨k, x⟩ ⟨-, hx⟩ ⟨l, y⟩ ⟨-, hy⟩ h
    obtain ⟨hkv, hk⟩ := htr k x (mem_ball_zero_iff.1 hx)
    obtain ⟨hlv, hl⟩ := htr l y (mem_ball_zero_iff.1 hy)
    have h' : tr k x = tr l y := D.inl_injective h
    obtain rfl : k = l := by rw [← hk, h', hl]
    rw [h', hlv] at hkv
    rw [add_left_cancel hkv.symm]
  · rintro ⟨y, hy⟩
    rw [hcompl] at hy
    obtain ⟨w, rfl⟩ := hy
    change IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j (D.inr w)
    refine isLocalDiffeomorphAt_of_comp_right (OpenGluing.isLocalDiffeomorphAt_inr hD w) ?_
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq (hval w)
      (Eventually.of_forall fun y => (hj y).symm)
  · rw [hcompl]
    rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ h
    rw [hj, hj] at h
    rw [Subtype.ext h]
  · rw [hcompl, ← range_comp]
    exact (congrArg range (funext hj)).trans Subtype.range_coe
  rotate_right
  · -- orientability: on each half shell the gluing map has one sign
    have hg : ∀ k, ∀ x ∈ {x : E | 1 < ‖x - c k‖ ∧ ‖x - c k‖ < R},
        IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ k ∘ fun x => -c k + x) x := fun k x hx =>
      (isLocalDiffeomorphAt_add_left (-c k) x).comp 𝓘(ℝ, E) P (hψl k _
        (by rw [neg_add_eq_sub]; exact hx.1) (by rw [neg_add_eq_sub]; exact hx.2))
    have hw : ∀ k, ∃ w, ∀ x ∈ {x : E | 1 < ‖x - c k‖ ∧ ‖x - c k‖ < R},
        (Orientation.ofModel 𝓘(ℝ, E) w).PreservesAt oP (ψ k ∘ fun x => -c k + x) x := fun k => by
      rcases Orientation.forall_preservesAt_or_forall_neg
        (Orientation.ofModel 𝓘(ℝ, E) (Module.finBasis ℝ E).orientation) oP
        (by simp : (1 : WithTop ℕ∞) ≤ ∞) (isPreconnected_norm_sub_mem_Ioo hE (c k) zero_le_one)
        (hg k) with h | h
      · exact ⟨_, h⟩
      · exact ⟨-(Module.finBasis ℝ E).orientation, fun x hx => by
          rw [← Orientation.neg_ofModel]
          exact Orientation.preservesAt_neg_left_iff.2 (h x hx)⟩
    choose w hw using hw
    let o : ∀ z : B, Orientation 𝓘(ℝ, E) B := fun z =>
      (Orientation.ofModel 𝓘(ℝ, E) (w (idx z))).restrictOpens B
    let oB : Orientation 𝓘(ℝ, E) B :=
      { toFun := fun z => (o z).toFun z
        locally_const := fun z₁ => by
          filter_upwards [(o z₁).locally_const z₁, hidxe z₁] with z hz hk
          simpa only [o, hk] using hz }
    have hDs : D.IsSmooth 𝓘(ℝ, E) 1 :=
      ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
    refine (OpenGluing.exists_orientation hDs oB (oP.restrictOpens W) fun z hz => ?_).nonempty
    have hzU : z ∈ U₀ := hU ▸ hz
    have hz' := And.intro ((hU₀ z).1 hzU) (hidx z)
    have hv := Orientation.restrictOpens_preserves (Orientation.ofModel 𝓘(ℝ, E) (w (idx z))) B z
    have hd := ((isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E)) (n := (∞ : WithTop ℕ∞)) B) z)
    have h1 : oB.PreservesAt oP
        ((ψ (idx z) ∘ fun x => -c (idx z) + x) ∘ Subtype.val) z :=
      (hw (idx z) (z : E) hz').comp hv ((hg _ _ hz').mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (by simp))
    rw [hDσ]
    refine Orientation.PreservesAt.of_comp_left (g := (Subtype.val : W → P))
      (Orientation.restrictOpens_preserves oP W _) (h1.congr_of_eventuallyEq ?_)
      ((hval _).mdifferentiableAt (by simp)) ((hσl z hzU).mdifferentiableAt (by simp))
    filter_upwards [U₀.isOpen.mem_nhds hzU, hidxe z] with z' hz₁ hk
    simp [hσ z' hz₁, hk, neg_add_eq_sub]
  all_goals
    obtain ⟨hv, hi⟩ := htr (a, _) x hx'
    have hzU : tr (a, _) x ∈ D.U := (hmemU _).2 (by rw [hi, hv, add_sub_cancel_left]; exact hx)
    change j (D.inl _) = _
    rw [← D.inr_σ hzU, hj, hDσ, hσ _ (hU ▸ hzU), hi, hv, add_sub_cancel_left]
    simp [ψ]

end Manifold
