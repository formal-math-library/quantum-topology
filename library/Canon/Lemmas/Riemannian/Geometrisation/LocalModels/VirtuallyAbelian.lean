/-
Groups acting properly on non-negatively curved spaces are virtually abelian.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Bieberbach
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Core
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Splitting
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# The fundamental groups of non-negatively curved models

`LocalModels.exists_abelian_finiteIndex`: a group that acts properly by isometries on a proper
non-negatively curved space is finitely generated and has an abelian subgroup of finite index.
With `X` the universal cover of a complete non-negatively curved manifold this is the theorem of
Cheeger and Gromoll on its fundamental group; the action need be neither free nor cocompact and
`X` need not be smooth, so it applies to limits of rescaled collapsing manifolds as well.

The proof passes to a convex cocompact core, splits off the maximal Euclidean factor, whose
complement is bounded, and applies Bieberbach's theorem to the factor.
`LocalModels.exists_abelian_finiteIndex_range` transfers the conclusion to any homomorphic image.
-/

open Metric Set

namespace LocalModels

variable {X : Type*} [MetricSpace X] [ProperSpace X] {Γ : Type*} [Group Γ] [MulAction Γ X]
  [IsIsometricSMul Γ X]

/-- The theorem in the cocompact case. -/
theorem exists_abelian_finiteIndex_of_cocompact (hX : IsNonnegCurved X) (o : X)
    (hfin : ∀ R : ℝ, {g : Γ | dist (g • o) o ≤ R}.Finite) {R : ℝ}
    (hR : ∀ x, ∃ g : Γ, dist (g • o) x ≤ R) :
    Group.FG Γ ∧ ∃ H : Subgroup Γ, H.FiniteIndex ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
  obtain ⟨k, F, hF⟩ := exists_euclideanFactor_no_line hX o
  obtain ⟨D, hD⟩ := F.exists_fiber_bound hF hX hR
  choose p hpP hpπ using fun v => F.surj o v
  let φ : Γ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun g v => F.P (g • p v)
  have hind : ∀ (g : Γ) (x : X), F.P (g • x) = φ g (F.P x) := fun g x => by
    rw [← dist_eq_zero, F.dist_P_smul hF, hpP, dist_self]
  have hmul : ∀ (g h : Γ) v, φ (g * h) v = φ g (φ h v) := fun g h v => by
    rw [← hind]; simp only [φ, mul_smul]
  have hone : ∀ v, φ 1 v = v := fun v => by simp [φ, hpP]
  let ψ : Γ → EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) := fun g =>
    { toEquiv := ⟨φ g, φ g⁻¹, fun v => by rw [← hmul, inv_mul_cancel, hone],
        fun v => by rw [← hmul, mul_inv_cancel, hone]⟩
      isometry_toFun := Isometry.of_dist_eq fun v w => by
        show dist (F.P (g • p v)) (F.P (g • p w)) = _
        rw [F.dist_P_smul hF, hpP, hpP] }
  let L : Γ → (EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) := fun g =>
    (ψ g).toRealLinearIsometryEquiv
  let a : Γ → EuclideanSpace ℝ (Fin k) := fun g => φ g 0
  have hφ : ∀ g v, φ g v = L g v + a g := fun g v => by
    simp only [L, IsometryEquiv.toRealLinearIsometryEquiv_apply]
    show φ g v = φ g v - φ g 0 + φ g 0
    abel
  let L' : Γ →* (EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) := MonoidHom.mk' L
    fun g h => by
      refine LinearIsometryEquiv.ext fun v => ?_
      have h1 := hmul g h v
      have h2 := hmul g h 0
      simp only [hφ, map_add, map_zero] at h1 h2
      simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
      rw [zero_add, zero_add] at h2
      rw [h2, ← add_assoc] at h1
      exact add_right_cancel (add_right_cancel h1)
  refine exists_abelian_finiteIndex_of_euclidean (L := L') (a := a) ?_ ?_ (R := R) ?_
  · intro g h
    show φ (g * h) 0 = φ g 0 + L g (φ h 0)
    rw [hmul, hφ g (φ h 0), add_comm]
  · intro S
    refine (hfin (|S| + |D|)).subset fun g hg => ?_
    have hg' : dist (F.P (g • o)) (F.P o) ≤ |S| := by
      rw [hind, F.P_base, dist_zero_right]
      exact le_trans hg (le_abs_self S)
    have hg'' : dist (F.π (g • o)) (F.π o) ≤ |D| := by
      rw [F.π_of_P_eq_zero o F.P_base, dist_comm]
      exact (hD _ (F.P_π _)).trans (le_abs_self D)
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [F.dist_sq]
    nlinarith [pow_le_pow_left₀ dist_nonneg hg' 2, pow_le_pow_left₀ dist_nonneg hg'' 2,
      abs_nonneg S, abs_nonneg D]
  · intro v
    obtain ⟨g, hg⟩ := hR (p v)
    refine ⟨g, ?_⟩
    rw [← dist_eq_norm]
    have := (F.dist_le (g • o) (p v)).1
    rw [hind, F.P_base, hpP] at this
    exact this.trans hg

/-- **Cheeger–Gromoll.**  A group acting properly by isometries on a proper non-negatively
curved space is finitely generated and virtually abelian. -/
theorem exists_abelian_finiteIndex (hX : IsNonnegCurved X) (o : X)
    (hfin : ∀ R : ℝ, {g : Γ | dist (g • o) o ≤ R}.Finite) :
    Group.FG Γ ∧ ∃ H : Subgroup Γ, H.FiniteIndex ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
  obtain ⟨C, hC, hconv, hinv, ho, R, hR⟩ := exists_cocompact_core (Γ := Γ) hX o
  have : ProperSpace C := properSpace_of_isClosed hC
  let _ : MulAction Γ C :=
    { smul := fun g x => ⟨g • (x : X), hinv g x x.2⟩
      one_smul := fun x => Subtype.ext (one_smul Γ (x : X))
      mul_smul := fun g h x => Subtype.ext (mul_smul g h (x : X)) }
  have : IsIsometricSMul Γ C := ⟨fun g => Isometry.of_dist_eq fun x y => dist_smul g (x : X) y⟩
  refine exists_abelian_finiteIndex_of_cocompact (hX.subtype hconv) (⟨o, ho⟩ : C) hfin (R := R) ?_
  rintro ⟨x, hx⟩
  exact hR x hx

/-- The image of such a group under a homomorphism is finitely generated and virtually abelian. -/
theorem exists_abelian_finiteIndex_range {G : Type*} [Group G] (hX : IsNonnegCurved X) (o : X)
    (hfin : ∀ R : ℝ, {g : Γ | dist (g • o) o ≤ R}.Finite) (f : Γ →* G) :
    f.range.FG ∧ ∃ H : Subgroup f.range, H.FiniteIndex ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
  obtain ⟨hfg, H, hH, hcomm⟩ := exists_abelian_finiteIndex hX o hfin
  have := hfg
  have := hH
  refine ⟨(Group.fg_iff_subgroup_fg f.range).1
      (Group.fg_of_surjective f.rangeRestrict_surjective),
    H.map f.rangeRestrict, ⟨fun h => Subgroup.FiniteIndex.index_ne_zero (H := H) ?_⟩, ?_⟩
  · exact Nat.eq_zero_of_zero_dvd (h ▸ H.index_map_dvd f.rangeRestrict_surjective)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, hcomm x hx y hy, map_mul]

end LocalModels
