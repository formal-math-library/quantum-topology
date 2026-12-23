/-
A real factor along which an infinite cyclic group translates.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Core
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Splitting
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Models with infinite cyclic deck group split

An infinite cyclic group that acts properly by isometries on a proper non-negatively curved space
translates the coordinate of a real factor of the space
(`LocalModels.exists_splitting_translated`).  The orbit of a point stays at a bounded distance
from one copy of the maximal Euclidean factor, as it lies in a cocompact core whose own Euclidean
factor is cocompact; so the group moves the Euclidean coordinate without a fixed point, and the
axis of that motion is the new coordinate.
-/

open Metric Set
open scoped RealInnerProductSpace

namespace LocalModels

namespace EuclideanFactor

variable {X : Type*} [MetricSpace X] {o : X} {k : ℕ} (F : EuclideanFactor X o k)

/-- Two points of one copy of the Euclidean factor lie on a line. -/
theorem exists_line_of_π_eq {x y : X} (h : F.π x = F.π y) (hne : x ≠ y) :
    ∃ σ : ℝ → X, Isometry σ ∧ σ 0 = x ∧ σ ‖F.P y - F.P x‖ = y := by
  have hP : F.P x ≠ F.P y := fun hP => hne (F.ext hP h)
  have hn : 0 < ‖F.P y - F.P x‖ := norm_pos_iff.2 (sub_ne_zero.2 hP.symm)
  set e := ‖F.P y - F.P x‖⁻¹ • (F.P y - F.P x)
  choose σ hσP hσπ using fun s : ℝ => F.surj x (F.P x + s • e)
  refine ⟨σ, Isometry.of_dist_eq fun s t => ?_, F.ext (by rw [hσP]; simp) (hσπ 0), F.ext
    (by rw [hσP]; simp only [e, smul_smul, mul_inv_cancel₀ hn.ne', one_smul, add_sub_cancel])
    ((hσπ _).trans h)⟩
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  rw [F.dist_sq, hσπ, hσπ, dist_self, hσP, hσP, dist_add_left, dist_eq_norm, ← sub_smul,
    norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', Real.dist_eq,
    Real.norm_eq_abs]
  ring

end EuclideanFactor

variable {X : Type*} [MetricSpace X] [ProperSpace X] {Γ : Type*} [Group Γ] [MulAction Γ X]
  [IsIsometricSMul Γ X]

/-- If the fibre of a Euclidean factor has no line, an orbit has bounded projection to it. -/
theorem exists_dist_π_orbit_le (hX : IsNonnegCurved X) {o : X} {k : ℕ}
    (F : EuclideanFactor X o k) (hF : ¬ ∃ σ : ℝ → X, Isometry σ ∧ ∀ t, σ t ∈ F.fiber) :
    ∃ D : ℝ, ∀ g : Γ, dist (F.π (g • o)) (F.π o) ≤ D := by
  obtain ⟨C, hC, hconv, hinv, ho, R, hR⟩ := exists_cocompact_core (Γ := Γ) hX o
  have : ProperSpace C := properSpace_of_isClosed hC
  let _ : MulAction Γ C :=
    { smul := fun g x => ⟨g • (x : X), hinv g x x.2⟩
      one_smul := fun x => Subtype.ext (one_smul Γ (x : X))
      mul_smul := fun g h x => Subtype.ext (mul_smul g h (x : X)) }
  have : IsIsometricSMul Γ C := ⟨fun g => Isometry.of_dist_eq fun x y => dist_smul g (x : X) y⟩
  obtain ⟨m, E, hE⟩ := exists_euclideanFactor_no_line (hX.subtype hconv) (⟨o, ho⟩ : C)
  obtain ⟨D, hD⟩ := E.exists_fiber_bound (Γ := Γ) hE (hX.subtype hconv) (R := R) fun x => hR x x.2
  refine ⟨D, fun g => ?_⟩
  let z : C := ⟨g • o, hinv g o ho⟩
  obtain ⟨d, hdP, hdπ⟩ := E.surj ⟨o, ho⟩ (E.P z)
  have h1 : F.π (d : X) = F.π o := by
    rcases eq_or_ne d ⟨o, ho⟩ with rfl | hne
    · rfl
    obtain ⟨σ, hσ, hσ0, hσ1⟩ := E.exists_line_of_π_eq hdπ hne
    have := F.π_line_eq hF (isometry_subtype_coe.comp hσ) 0 ‖E.P ⟨o, ho⟩ - E.P d‖
    simpa [hσ0, hσ1] using this
  have h2 : dist z d ≤ D := by
    have h := E.dist_sq z d
    rw [hdP, dist_self, zero_pow two_ne_zero, zero_add,
      pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero] at h
    rw [h, hdπ, E.π_of_P_eq_zero _ E.P_base, dist_comm]
    exact hD _ (E.P_π _)
  rw [← h1]
  exact (F.dist_le _ _).2.trans h2

/-- **A translated real factor.**  An infinite cyclic group acting properly by isometries on a
proper non-negatively curved space translates, non-trivially, the coordinate of a real factor. -/
theorem exists_splitting_translated [IsCyclic Γ] [Infinite Γ] (hX : IsNonnegCurved X) (o : X)
    (hfin : ∀ R : ℝ, {g : Γ | dist (g • o) o ≤ R}.Finite) :
    ∃ (b : X → ℝ) (π : X → X), b o = 0 ∧ (∀ x, b (π x) = 0) ∧ (∀ x, b x = 0 → π x = x) ∧
      (∀ x y, dist x y ^ 2 = (b x - b y) ^ 2 + dist (π x) (π y) ^ 2) ∧
      (∀ x s, ∃ y, b y = s ∧ π y = π x) ∧ (∀ (g : Γ) x, b (g • x) = b x + b (g • o)) ∧
      ∀ g : Γ, b (g • o) = 0 → g = 1 := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Γ)
  obtain ⟨k, F, hF⟩ := exists_euclideanFactor_no_line hX o
  obtain ⟨D, hD⟩ := exists_dist_π_orbit_le (Γ := Γ) hX F hF
  choose p hpP hpπ using fun v => F.surj o v
  let φ : Γ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun g v => F.P (g • p v)
  have hind : ∀ (g : Γ) (x : X), F.P (g • x) = φ g (F.P x) := fun g x => by
    rw [← dist_eq_zero, F.dist_P_smul hF, hpP, dist_self]
  have hinv : ∀ (g : Γ) v, φ g⁻¹ (φ g v) = v := fun g v => by
    rw [← hind]; simp [hpP]
  let ψ : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) :=
    { toEquiv := ⟨φ γ, φ γ⁻¹, hinv γ, fun v => by simpa using hinv γ⁻¹ v⟩
      isometry_toFun := Isometry.of_dist_eq fun v w => by
        show dist (F.P (γ • p v)) (F.P (γ • p w)) = _
        rw [F.dist_P_smul hF, hpP, hpP] }
  set L := ψ.toRealLinearIsometryEquiv
  set a := φ γ 0
  have hφ : ∀ v, φ γ v = L v + a := fun v => by
    simp only [L, IsometryEquiv.toRealLinearIsometryEquiv_apply]
    show φ γ v = φ γ v - φ γ 0 + φ γ 0
    abel
  -- the translation part is not orthogonal to the fixed vectors of the linear part
  obtain ⟨u, hu, hLu, hua⟩ : ∃ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 ∧ L u = u ∧ ⟪u, a⟫ ≠ 0 := by
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
      LinearMap.range ((L.toLinearEquiv : _ →ₗ[ℝ] _) - LinearMap.id)
    by_cases ha : a ∈ W
    · exfalso
      obtain ⟨z, hz⟩ := ha
      have hz' : φ γ (-z) = -z := by
        have : L z - z = a := by simpa using hz
        rw [hφ, map_neg, ← this]; abel
      let S : Subgroup Γ :=
        { carrier := {g | φ g (-z) = -z}
          one_mem' := by simp [φ, hpP]
          mul_mem' := fun {g h} hg hh => by
            show φ (g * h) (-z) = -z
            rw [show φ (g * h) (-z) = F.P (g • h • p (-z)) by simp [φ, mul_smul], hind, hind h,
              hpP, hh, hg]
          inv_mem' := fun {g} hg => by
            show φ g⁻¹ (-z) = -z
            conv_lhs => rw [← (show φ g (-z) = -z from hg)]
            exact hinv g (-z) }
      have hS : ∀ g, g ∈ S := fun g => Subgroup.zpowers_le.2 (show γ ∈ S from hz') (hγ g)
      refine Set.infinite_univ (α := Γ) ((hfin (2 * ‖z‖ + |D|)).subset fun g _ => ?_)
      have h1 : dist (F.P (g • o)) (F.P o) ≤ 2 * ‖z‖ := by
        have h := F.dist_P_smul hF g o (p (-z))
        rw [F.P_base, hpP, show F.P (g • p (-z)) = -z from hS g, dist_zero_left, norm_neg] at h
        rw [F.P_base]
        linarith [dist_triangle (F.P (g • o)) (-z) 0, dist_zero_right (-z), norm_neg z]
      have h2 : dist (F.π (g • o)) (F.π o) ≤ |D| := (hD g).trans (le_abs_self D)
      refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
      rw [F.dist_sq]
      nlinarith [pow_le_pow_left₀ dist_nonneg h1 2, pow_le_pow_left₀ dist_nonneg h2 2,
        norm_nonneg z, abs_nonneg D]
    · have hWW : ¬ ∀ u ∈ Wᗮ, ⟪u, a⟫ = 0 := fun h => ha (by
        rw [← Submodule.orthogonal_orthogonal W]; exact h)
      push Not at hWW
      obtain ⟨u, huW, hua⟩ := hWW
      have hu0 : u ≠ 0 := fun h => hua (by simp [h])
      have hLu : L u = u := by
        refine ext_inner_right ℝ fun v => ?_
        obtain ⟨w, rfl⟩ := L.surjective v
        have h := huW (L w - w) ⟨w, by simp⟩
        rw [inner_sub_left, real_inner_comm u, real_inner_comm u] at h
        rw [L.inner_map_map]
        linarith
      refine ⟨‖u‖⁻¹ • u, norm_smul_inv_norm hu0, by rw [map_smul, hLu], ?_⟩
      rw [real_inner_smul_left]
      exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hu0)) hua
  choose π hπP hππ using fun x => F.surj x (F.P x - ⟪u, F.P x⟫ • u)
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hb : ∀ x, ⟪u, F.P (γ • x)⟫ = ⟪u, F.P x⟫ + ⟪u, a⟫ := fun x => by
    rw [hind, hφ, inner_add_right]
    nth_rw 1 [← hLu]
    rw [L.inner_map_map]
  let S : Subgroup Γ :=
    { carrier := {g | ∀ x, ⟪u, F.P (g • x)⟫ = ⟪u, F.P x⟫ + ⟪u, F.P (g • o)⟫}
      one_mem' := by simp [F.P_base]
      mul_mem' := fun {g h} hg hh x => by
        rw [mul_smul, mul_smul, hg, hh, hg (h • o)]
        ring
      inv_mem' := fun {g} hg x => by
        have h1 := hg (g⁻¹ • x)
        have h2 := hg (g⁻¹ • o)
        simp only [smul_inv_smul, F.P_base, inner_zero_right] at h1 h2
        linarith }
  have hγS : γ ∈ S := fun x => by
    have h := hb o
    rw [F.P_base, inner_zero_right, zero_add] at h
    rw [hb x, h]
  have hS : ∀ g, g ∈ S := fun g => Subgroup.zpowers_le.2 hγS (hγ g)
  refine ⟨fun x => ⟪u, F.P x⟫, π, by simp [F.P_base], fun x => ?_, fun x hx => ?_, fun x y => ?_,
    fun x s => ?_, fun g x => hS g x, fun g hg => ?_⟩
  · simp only [hπP, inner_sub_right, inner_smul_right, huu, mul_one, sub_self]
  · exact F.ext (by rw [hπP, show ⟪u, F.P x⟫ = 0 from hx, zero_smul, sub_zero]) (hππ x)
  · rw [F.dist_sq, F.dist_sq (π x), hππ, hππ, hπP, hπP, dist_eq_norm, dist_eq_norm,
      show F.P x - ⟪u, F.P x⟫ • u - (F.P y - ⟪u, F.P y⟫ • u) =
        (F.P x - F.P y) - ⟪u, F.P x - F.P y⟫ • u by rw [inner_sub_right, sub_smul]; abel,
      norm_sub_sq_real (F.P x - F.P y), inner_smul_right, real_inner_comm u (F.P x - F.P y),
      norm_smul, hu, mul_one,
      Real.norm_eq_abs, sq_abs, inner_sub_right]
    ring
  · obtain ⟨y, hyP, hyπ⟩ := F.surj x (F.P x + (s - ⟪u, F.P x⟫) • u)
    have hby : ⟪u, F.P y⟫ = s := by
      rw [hyP, inner_add_right, inner_smul_right, huu]; ring
    refine ⟨y, hby, F.ext ?_ (by rw [hππ, hππ, hyπ])⟩
    rw [hπP, hπP, hby, hyP, sub_smul]
    abel
  · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hγ g)
    have hn : ∀ n : ℤ, ⟪u, F.P (γ ^ n • o)⟫ = n * ⟪u, a⟫ := fun n => by
      induction n using Int.induction_on with
      | zero => simp [F.P_base]
      | succ i ih => rw [zpow_add_one, (Commute.zpow_self γ i).eq, mul_smul, hb, ih]; push_cast; ring
      | pred i ih =>
        have h := hb (γ ^ (-(i : ℤ) - 1) • o)
        rw [← mul_smul, ← zpow_one_add, show 1 + (-(i : ℤ) - 1) = -i by ring, ih] at h
        push_cast at h ⊢
        linarith
    have h0 := (hn n).symm.trans hg
    obtain rfl : n = 0 := by simpa [hua] using h0
    simp

end LocalModels
