/-
Lemmas only: symplectic forms that tame one almost complex structure have one orientation.
-/
import Canon.Geometry.SkeinCount.Brane
import Canon.Lemmas.Casson.Sign.PairSumSkew
import Mathlib.LinearAlgebra.Orientation

/-!
# The orientation of a tamed almost complex structure

Two forms on a real vector space that are positive on all pairs `v`, `J v` have one orientation, as
the segment between them consists of such forms.  So a diffeomorphism which carries a tamed almost
complex structure to a tamed one carries the orientation of the one symplectic form to that of the
other (`SymplecticForm.IsPositiveOrientation.preserves`).
-/

open Module Matrix Set
open scoped Manifold ContDiff

noncomputable section

/-- **Forms taming one structure have one orientation.**  Bases in which two alternating forms have
the standard matrix have one orientation, when both forms are positive on all pairs `v`, `J v`. -/
theorem LinearMap.BilinForm.det_pos_of_tame {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    {β β' : LinearMap.BilinForm ℝ V} {J : V → V} (hβ : β.IsAlt) (hβ' : β'.IsAlt)
    (hJ : ∀ v, v ≠ 0 → 0 < β v (J v)) (hJ' : ∀ v, v ≠ 0 → 0 < β' v (J v)) {b b' : Basis (Fin n) ℝ V}
    (hb : BilinForm.toMatrix b β = Casson.IsCassonOrientation.symplecticMatrix n)
    (hb' : BilinForm.toMatrix b' β' = Casson.IsCassonOrientation.symplecticMatrix n) :
    0 < b'.det b := by
  set S := Casson.IsCassonOrientation.symplecticMatrix n
  have hn : Even n := by
    by_contra h
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 h
    have h0 : β (b (Fin.last _)) = 0 := b.ext fun j => by
      rw [← BilinForm.toMatrix_apply, hb, LinearMap.zero_apply]
      simp only [S, Casson.IsCassonOrientation.symplecticMatrix, of_apply, Fin.val_last]
      rw [if_neg (by omega), if_neg (by omega)]
    exact (hJ _ (b.ne_zero (Fin.last _))).ne' (by rw [h0, LinearMap.zero_apply])
  let γ : ℝ → LinearMap.BilinForm ℝ V := fun t => (1 - t) • β + t • β'
  have hγ : ∀ t u v, γ t u v = (1 - t) * β u v + t * β' u v := fun _ _ _ => rfl
  have halt : ∀ t, (γ t).IsAlt := fun t v => by rw [hγ, hβ v, hβ' v, mul_zero, mul_zero, add_zero]
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => BilinForm.toMatrix b (γ t)
  have hA0 : A 0 = S := by simp [A, γ, hb]
  have hdet : ∀ t ∈ Icc (0 : ℝ) 1, (A t).det ≠ 0 := fun t ht => by
    have hpos : ∀ v, v ≠ 0 → 0 < γ t v (J v) := fun v hv =>
      convex_Ioi (0 : ℝ) (hJ v hv) (hJ' v hv) (sub_nonneg.2 ht.2) ht.1 (by ring)
    refine (BilinForm.nondegenerate_iff_det_ne_zero b).1 ⟨fun v hv => ?_, fun v hv => ?_⟩ <;>
      by_contra h
    · exact (hpos v h).ne' (hv _)
    · exact (hpos v h).ne' (by rw [← (halt t).neg_eq, hv, neg_zero])
  have hskew : ∀ t, (A t)ᵀ = -A t := fun t => by
    ext i j
    simp only [A, transpose_apply, Matrix.neg_apply, BilinForm.toMatrix_apply, (halt t).neg_eq]
  have hS := Casson.HeegaardSign.pairSum_symplecticMatrix_pos hn
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (A t).pairSum ≠ 0 := fun t ht h => by
    have h1 := Casson.HeegaardSign.pairSum_sq_mul_det hn (hskew t) (hskew 0) (hdet t ht)
      (hdet 0 (left_mem_Icc.2 zero_le_one))
    rw [h, hA0, zero_pow two_ne_zero, zero_mul] at h1
    exact (mul_ne_zero (pow_ne_zero 2 hS.ne') (hdet t ht)) h1.symm
  have hcont : Continuous fun t => (A t).pairSum := by
    have hent : ∀ i j, Continuous fun t => A t i j := fun i j => by
      simp only [A, BilinForm.toMatrix_apply, hγ]
      fun_prop
    unfold Matrix.pairSum
    fun_prop
  have h1 : 0 < (A 1).pairSum := by
    by_contra h
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 h, by rw [hA0]; exact hS.le⟩)
    exact hne t ht h0
  have hA1 : A 1 = (b'.toMatrix b)ᵀ * S * b'.toMatrix b := by
    rw [← hb', BilinForm.toMatrix_mul_basis_toMatrix]
    simp [A, γ]
  rw [hA1, pairSum_transpose_mul_mul hn] at h1
  rw [Basis.det_apply]
  exact pos_of_mul_pos_left h1 hS.le

/-- The matrix of an alternating form in a basis in which its pairings are the standard ones. -/
theorem LinearMap.BilinForm.toMatrix_eq_symplecticMatrix {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} {β : LinearMap.BilinForm ℝ V} (hβ : β.IsAlt) {b : Basis (Fin n) ℝ V}
    (hb : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) →
      β (b i) (b j) = if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0) :
    BilinForm.toMatrix b β = Casson.IsCassonOrientation.symplecticMatrix n := by
  ext i j
  rw [BilinForm.toMatrix_apply, Casson.IsCassonOrientation.symplecticMatrix, of_apply]
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · rw [hb i j h, if_neg (c := (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1) (by omega)]
    simp only [Nat.even_iff]
  · rw [Fin.ext h, hβ, if_neg (by omega), if_neg (by omega)]
  · rw [← hβ.neg_eq, hb j i h, if_neg (c := (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1) (by omega)]
    simp only [Nat.even_iff]
    split_ifs <;> simp

/-- The bilinear form of an alternating form of degree two. -/
def AlternatingMap.bilinForm {V : Type*} [AddCommGroup V] [Module ℝ V] (α : V [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v => α ![u, v]) (fun u u' v => α.map_vecCons_add ![v] u u')
    (fun c u v => α.map_vecCons_smul ![v] c u)
    (fun u v v' => (α.curryLeft u).map_vecCons_add ![] v v')
    (fun c u v => (α.curryLeft u).map_vecCons_smul ![] c v)

/-- It is alternating. -/
theorem AlternatingMap.isAlt_bilinForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (α : V [⋀^Fin 2]→ₗ[ℝ] ℝ) : α.bilinForm.IsAlt := fun v =>
  α.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl zero_ne_one

namespace SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Tamed structures determine the orientation.**  A diffeomorphism which carries an almost
complex structure tamed by one symplectic form to one tamed by another form carries the orientation
of the one form to that of the other. -/
theorem IsPositiveOrientation.preserves {σ σ' : SymplecticForm 𝓘(ℝ, E) X}
    {o o' : Manifold.Orientation 𝓘(ℝ, E) X} (ho : σ.IsPositiveOrientation o)
    (ho' : σ'.IsPositiveOrientation o')
    {J J' : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : σ.IsTamed J) (hJ' : σ'.IsTamed J') (ψ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X)
    (hψ : ∀ x v, J' (ψ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x (J x v)) : o.Preserves o' ψ := by
  intro x
  obtain ⟨b, hb, hbo⟩ := ho x
  obtain ⟨b', hb', hbo'⟩ := ho' (ψ x)
  let D : TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (ψ x) :=
    (ψ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hD : ∀ v, D v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ x v := fun v => rfl
  let β : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E) x) := (σ.toFun x).toAlternatingMap.bilinForm
  let β' : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E) (ψ x)) :=
    (σ'.toFun (ψ x)).toAlternatingMap.bilinForm
  refine ⟨D, hD, ?_⟩
  have key : 0 < b'.det (b.map D) := by
    have hβ : (β.congr D).IsAlt := fun v => (σ.toFun x).toAlternatingMap.isAlt_bilinForm (D.symm v)
    have hβ' : β'.IsAlt := (σ'.toFun (ψ x)).toAlternatingMap.isAlt_bilinForm
    refine LinearMap.BilinForm.det_pos_of_tame (J := J' (ψ x)) hβ hβ' (fun v hv => ?_)
      (fun v hv => hJ' (ψ x) v hv) (LinearMap.BilinForm.toMatrix_eq_symplecticMatrix hβ
        fun i j hij => ?_) (LinearMap.BilinForm.toMatrix_eq_symplecticMatrix hβ' hb')
    · obtain ⟨w, rfl⟩ := D.surjective v
      rw [LinearMap.BilinForm.congr_apply, D.symm_apply_apply, hD, hψ, ← hD, D.symm_apply_apply]
      exact hJ x w fun h => hv (by rw [h, map_zero])
    · rw [LinearMap.BilinForm.congr_apply, Basis.map_apply, Basis.map_apply, D.symm_apply_apply,
        D.symm_apply_apply]
      exact hb i j hij
  rw [← hbo, ← Basis.orientation_map, ← hbo', (Basis.orientation_eq_iff_det_pos _ _).2 key]
  exact DFunLike.congr_fun (Orientation.reindex_refl ℝ (TangentSpace 𝓘(ℝ, E) (ψ x))) _

end SymplecticForm

end
