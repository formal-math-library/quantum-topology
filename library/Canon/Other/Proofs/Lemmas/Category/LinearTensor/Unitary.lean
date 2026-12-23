import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Existence
import Canon.Other.Proofs.Lemmas.Category.LinearTensor.Dagger
import Canon.Other.Proofs.Lemmas.Category.Unitary.Decomposition
import Canon.Other.Proofs.Lemmas.Category.Unitary.PositiveDefinite

/-!
# The unitary structure on pairs of objects of unitary fusion categories

For positive definite daggers the componentwise adjoint is a unitary structure on pairs with
definite sums, and every pair is an orthogonal sum of pairs of simple objects.
-/

open CategoryTheory MonoidalCategory ComplexConjugate

noncomputable section

namespace Canon.LinearTensor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [IsFusionCategory ℂ D]
  {U : MonoidalUnitaryStructure C} {V : MonoidalUnitaryStructure D}
  (hU : U.IsPositiveDefinite) (hV : V.IsPositiveDefinite)

include hU hV

/-- A pair is an orthogonal sum of pairs of members of splitting families. -/
theorem exists_isometric_total {L L' : Type} {s : L → C} {t : L' → D}
    (hs : IsSplittingFamily ℂ s) (ht : IsSplittingFamily ℂ t) (Z : LinearTensor ℂ C D) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (idx : ι → L × L')
      (u : ∀ a, (LinearTensor.mk (s (idx a).1) (t (idx a).2) : LinearTensor ℂ C D) ⟶ Z),
      ∑ a, dagger U V (u a) ≫ u a = 𝟙 Z ∧ ∀ a b, u a ≫ dagger U V (u b) =
        if h : a = b then eqToHom (congrArg
          ((fun l => (LinearTensor.mk (s l.1) (t l.2) : LinearTensor ℂ C D)) ∘ idx) h) else 0 := by
  obtain ⟨ι, _, _, idx, u, hu, hu'⟩ := hU.exists_isometric_total hs Z.fst
  obtain ⟨κ, _, _, jdx, v, hv, hv'⟩ := hV.exists_isometric_total ht Z.snd
  refine ⟨ι × κ, inferInstance, inferInstance, fun a => (idx a.1, jdx a.2),
    fun a => homMk (u a.1) (v a.2), ?_, fun a b => ?_⟩
  · simp only [dagger_homMk, homMk_comp_homMk]
    rw [id_eq, ← hu, ← hv, Fintype.sum_prod_type]
    refine Eq.symm ((TensorProduct.sum_tmul (R := ℂ) Finset.univ
      (fun x => U.dagger (u x) ≫ u x) (∑ y, V.dagger (v y) ≫ v y)).trans ?_)
    exact Finset.sum_congr rfl fun x _ => TensorProduct.tmul_sum _ _ _
  · rw [dagger_homMk, homMk_comp_homMk, hu', hv']
    by_cases h : a = b
    · subst h
      rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
      simp [id_eq]
    · rw [dif_neg h]
      by_cases h₁ : a.1 = b.1
      · rw [dif_neg fun h₂ => h (Prod.ext h₁ h₂)]
        exact TensorProduct.tmul_zero _ _
      · rw [dif_neg h₁]
        exact TensorProduct.zero_tmul _ _

/-- Sums `∑ fᵢ ≫ fᵢ†` of morphisms of pairs vanish only when all terms do. -/
theorem eq_zero_of_sum_comp_dagger (X : LinearTensor ℂ C D) (ι : Type) [Fintype ι]
    (Y : ι → LinearTensor ℂ C D) (f : ∀ i, X ⟶ Y i)
    (h : ∑ i, f i ≫ dagger U V (f i) = 0) (i : ι) : f i = 0 := by
  classical
  obtain ⟨m, s, -, hs, -⟩ := IsFusionCategory.exists_fin_splittingFamily ℂ C
  obtain ⟨n, t, -, ht, -⟩ := IsFusionCategory.exists_fin_splittingFamily ℂ D
  have hp := isSplittingFamily hs ht
  let p : Fin m × Fin n → LinearTensor ℂ C D := fun l => ⟨s l.1, t l.2⟩
  have hr : ∀ {x y} (g : p x ⟶ p y), ∃ r : ℝ, 0 ≤ r ∧
      g ≫ dagger U V g = (r : ℂ) • 𝟙 (p x) ∧ (r = 0 → g = 0) := fun {x y} g => by
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨c, rfl⟩ := hp.exists_smul x g
      refine ⟨Complex.normSq c, Complex.normSq_nonneg c, ?_, fun h0 => ?_⟩
      · rw [dagger_smul, id_eq, dagger_homMk, U.dagger_id', V.dagger_id', ← id_eq,
          Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, ← Complex.mul_conj]
      · rw [Complex.normSq_eq_zero.1 h0, zero_smul]
    · exact ⟨0, le_rfl, by simp [show g = 0 from hp.eq_zero x y hxy g],
        fun _ => hp.eq_zero x y hxy g⟩
  obtain ⟨α, _, _, idx, u, hu, -⟩ := exists_isometric_total hU hV hs ht X
  choose β fβ dβ jdx w hw hw' using fun j => exists_isometric_total hU hV hs ht (Y j)
  rw [← Category.id_comp (f i), ← hu, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun a _ => ?_
  suffices ha : u a ≫ f i = 0 by rw [Category.assoc, ha, Limits.comp_zero]
  choose r hr0 hreq hrz using fun (j : ι) (b : β j) => hr (u a ≫ f j ≫ dagger U V (w j b))
  have hj : ∀ j, ((∑ b, r j b : ℝ) : ℂ) • 𝟙 (p (idx a)) =
      u a ≫ (f j ≫ dagger U V (f j)) ≫ dagger U V (u a) := fun j => by
    have e : u a ≫ (f j ≫ dagger U V (f j)) ≫ dagger U V (u a) =
        (u a ≫ f j) ≫ 𝟙 (Y j) ≫ dagger U V (u a ≫ f j) := by simp [dagger_comp]
    rw [e, ← hw j, Complex.ofReal_sum, Finset.sum_smul, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hreq j b]
    simp only [dagger_comp, dagger_dagger, Category.assoc]
  have hsum : ((∑ j, ∑ b, r j b : ℝ) : ℂ) • 𝟙 (p (idx a)) = 0 := by
    rw [Complex.ofReal_sum, Finset.sum_smul, Finset.sum_congr rfl fun j _ => hj j,
      ← Preadditive.comp_sum, ← Preadditive.sum_comp, h, Limits.zero_comp, Limits.comp_zero]
  have hz : ∀ b, u a ≫ f i ≫ dagger U V (w i b) = 0 := fun b => by
    refine hrz i b ?_
    have e := Complex.ofReal_eq_zero.1 ((smul_eq_zero.1 hsum).resolve_right (hp.id_ne_zero _))
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun b _ => hr0 j b] at e
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hr0 i b).1 (e i (Finset.mem_univ _)) b
      (Finset.mem_univ _)
  rw [← Category.comp_id (u a ≫ f i), ← hw i, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Category.assoc, Category.assoc (u a), hz, Limits.zero_comp]

/-- The componentwise unitary structure on pairs. -/
def unitaryStructure : MonoidalUnitaryStructure (LinearTensor ℂ C D) where
  dagger := dagger U V
  dagger_comp := dagger_comp U V
  dagger_dagger := dagger_dagger U V
  dagger_add := dagger_add U V
  dagger_smul := dagger_smul U V
  eq_zero_of_dagger_comp_self {X Y} f h := by
    have e := eq_zero_of_sum_comp_dagger hU hV Y Unit (fun _ => X) (fun _ => dagger U V f)
      (by simpa [dagger_dagger] using h) ()
    rw [← dagger_dagger U V f, e, dagger_zero]
  dagger_tensorHom := dagger_tensorHom U V
  dagger_associator := dagger_associator U V
  dagger_leftUnitor := dagger_leftUnitor U V
  dagger_rightUnitor := dagger_rightUnitor U V

/-- The componentwise unitary structure has definite sums. -/
theorem unitaryStructure_isSumPositive : (unitaryStructure hU hV).IsSumPositive :=
  fun X ι _ Y f h i => eq_zero_of_sum_comp_dagger hU hV X ι Y f h i

end Canon.LinearTensor

end
