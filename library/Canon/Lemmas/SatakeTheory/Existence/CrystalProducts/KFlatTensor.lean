import Canon.ClassicalLanglands.DModule.Resolution
import Canon.DerivedGeometry.DModuleTuples
import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.UniversalResolution
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.HorizontalUniversal
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.TotalProducts

/-!
# Tensor products of K-flat complexes of D-modules

A tensor product of D-modules is a functor of two D-modules with natural products of sections that
obey the Leibniz rule and identify the module that underlies its value at quasi-coherent D-modules
with the tensor product of the underlying modules.  Its total complexes are the targets of natural
universal horizontal bilinear maps, so they are K-flat for K-flat complexes.

The tensor product is kept abstract because the definition of the usual one is expensive to unfold.

## Main definitions and results

* `SatakeTheory.DModuleProduct`: tensor products of D-modules.
* `SatakeTheory.DModuleProduct.exists_kFlatTensor`: tensor products of K-flat complexes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands HomologicalComplex
open ComplexShape (up)
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap isKFlatQuasicoherent)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))}

instance preservesSums_forgetAction (J : Type) :
    PreservesColimitsOfShape (Discrete J) (forgetAction Z) :=
  have := preservesColimitsOfSize_shrink.{0, u, 0, u} (forgetAction Z)
  inferInstance

variable {T : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- The product of two sections of D-modules. -/
def TensorMap.mul (t : TensorMap (forgetAction Z) T)
    (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) (U : Z.left.Opens) :
    DSections M U →+ DSections N U →+ DSections ((T.obj M).obj N) U :=
  sectionProduct (t.hom M N) U

variable (T) in
/-- A tensor product of D-modules: products of sections that obey the Leibniz rule and identify the
underlying modules of quasi-coherent D-modules. -/
structure DModuleProduct extends TensorMap (forgetAction Z) T where
  /-- Vector fields obey the Leibniz rule. -/
  leibniz (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) (U : Z.left.Opens)
    (v : differentialOperatorsOn Z U) (hv : IsVectorField v) (m : DSections M U)
    (n : DSections N U) : operatorSMul ((T.obj M).obj N) v (toTensorMap.mul M N U m n) =
      toTensorMap.mul M N U (operatorSMul M v m) n + toTensorMap.mul M N U m (operatorSMul N v n)
  /-- The underlying modules of quasi-coherent D-modules. -/
  isIso (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) (hM : isQuasicoherentDModule Z M)
    (hN : isQuasicoherentDModule Z N) : IsIso (toTensorMap.hom M N)

namespace DModuleProduct

variable (t : DModuleProduct T) {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {U : Z.left.Opens}

/-- The covariant derivative of a product of sections. -/
theorem representsDerivative {m : DSections M U}
    {n : DSections N U} {r s : ℕ} {a : Fin r → Γ(Z.left, U)} {m' : Fin r → DSections M U}
    {b : Fin s → Γ(Z.left, U)} {n' : Fin s → DSections N U} (hm : RepresentsDerivative M U m a m')
    (hn : RepresentsDerivative N U n b n') :
    RepresentsDerivative ((T.obj M).obj N) U (t.mul M N U m n) (Fin.append a b)
      (Fin.append (fun i => t.mul M N U (m' i) n) fun j => t.mul M N U m (n' j)) := by
  intro U' h v hv
  have hr (m : DSections M U) (n : DSections N U) : restrictDSection _ h (t.mul M N U m n) =
      t.mul M N U' (restrictDSection M h m) (restrictDSection N h n) :=
    res_sectionProduct (t.hom M N) h m n
  rw [hr, t.leibniz _ _ _ v hv, hm U' h v hv, hn U' h v hv, map_sum, map_sum,
    AddMonoidHom.finsetSum_apply]
  refine Eq.trans ?_ (Fin.sum_univ_add _).symm
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun j _ => ?_)
  · rw [Fin.append_left, Fin.append_left, hr]
    exact sectionProduct_smul_left (t.hom M N) _ _ _
  · rw [Fin.append_right, Fin.append_right, hr]
    exact sectionProduct_smul_right (t.hom M N) _ _ _

variable {K : Fin 2 → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ}

/-- A bilinear map of complexes given by products of sections is horizontal. -/
theorem isHorizontalMultilinear_multilinear
    {L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ}
    (μ : TermProducts (fun a => (forgetActionComplex Z).obj (K a)) ((forgetActionComplex Z).obj L))
    (hμ : ∀ p q n h, ∃ j : (T.obj ((K 0).X p)).obj ((K 1).X q) ⟶ L.X n,
      μ.hom p q n h = t.hom ((K 0).X p) ((K 1).X q) ≫ (forgetAction Z).map j) :
    IsHorizontalMultilinear (f := 𝟙 Z) (K := K) (L := L) μ.multilinear := by
  choose j hj using hμ
  have hv (U : Z.left.Opens) (x : ∀ a, GradedSection ((forgetActionComplex Z).obj (K a)) U)
      (n : ℤ) (h : (x 0).1 + (x 1).1 = n) : μ.multilinear.app U x n =
        (DModuleMap.ofHom (j (x 0).1 (x 1).1 n h)).app U
          (t.mul ((K 0).X (x 0).1) ((K 1).X (x 1).1) U (x 0).2 (x 1).2) :=
    (μ.value_of_eq h _ _).trans congr(sectionProduct $(hj _ _ n h) U (x 0).2 (x 1).2)
  intro U x n r c m hx U' h v' hv'
  rw [Fin.sum_univ_two]
  by_cases hn : (x 0).1 + (x 1).1 = n
  · have key (z : ∀ a, GradedSection ((forgetActionComplex Z).obj (K a)) U)
        (m₀ : DSections ((K 0).X (x 0).1) U) (m₁ : DSections ((K 1).X (x 1).1) U)
        (h₀ : z 0 = ⟨(x 0).1, m₀⟩) (h₁ : z 1 = ⟨(x 1).1, m₁⟩) : μ.multilinear.app U z n =
          (DModuleMap.ofHom (j (x 0).1 (x 1).1 n hn)).app U (t.mul _ _ U m₀ m₁) := by
      have e : ∀ (y₀ : GradedSection ((forgetActionComplex Z).obj (K 0)) U)
          (y₁ : GradedSection ((forgetActionComplex Z).obj (K 1)) U) (_ : z 0 = y₀) (_ : z 1 = y₁)
          (hy : y₀.1 + y₁.1 = n), μ.multilinear.app U z n =
            (DModuleMap.ofHom (j y₀.1 y₁.1 n hy)).app U
              (t.mul ((K 0).X y₀.1) ((K 1).X y₁.1) U y₀.2 y₁.2) := by
        rintro _ _ rfl rfl hy
        exact hv U z n hy
      exact e _ _ h₀ h₁ hn
    rw [hv U x n hn]
    refine ((DModuleMap.ofHom (j (x 0).1 (x 1).1 n hn)).app_derivative U _ _ _
      (t.representsDerivative (hx 0) (hx 1)) U' h v' hv').trans ?_
    let G (a : Γ(Z.left, U)) (z : DSections (L.X n) ((𝟙 Z : Z ⟶ Z).left ⁻¹ᵁ U)) :
        DSections (L.X n) U' := functionSMul _ (v'.1 ⟨U', le_rfl⟩
          (restrictSections Z h (((𝟙 Z : Z ⟶ Z).left.app U).hom a))) (restrictDSection _ h z)
    refine (Fin.sum_univ_add _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_))
    · exact congrArg₂ G (Fin.append_left _ _ i)
        ((congrArg (DModuleMap.app _ U) (Fin.append_left _ _ i)).trans
          (key _ (m 0 i) (x 1).2 (Function.update_self ..)
            (Function.update_of_ne one_ne_zero ..)).symm)
    · exact congrArg₂ G (Fin.append_right _ _ i)
        ((congrArg (DModuleMap.app _ U) (Fin.append_right _ _ i)).trans
          (key _ (x 0).2 (m 1 i) (Function.update_of_ne zero_ne_one ..)
            (Function.update_self ..)).symm)
  · have h0 (z : ∀ a, GradedSection ((forgetActionComplex Z).obj (K a)) U)
        (hz : (z 0).1 + (z 1).1 ≠ n) : restrictDSection (L.X n) h (μ.multilinear.app U z n) = 0 :=
      (congrArg _ (μ.multilinear.app_eq_zero U z n ((Fin.sum_univ_two _).trans_ne hz))).trans
        (map_zero _)
    rw [h0 x hn]
    refine (operatorSMul_zero _ v').trans (Eq.symm ((congrArg₂ (· + ·)
      (Finset.sum_eq_zero fun i _ => ?_) (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero _)))
    · rw [h0 _ (by simpa using hn)]
      exact functionSMul_zero _ _
    · rw [h0 _ (by simpa using hn)]
      exact functionSMul_zero _ _

variable [T.Additive] [∀ M, (T.obj M).Additive]

include t in
/-- Total complexes of K-flat complexes are K-flat. -/
theorem isKFlatDModuleComplex_total (h₀ : isKFlatDModuleComplex Z (K 0))
    (h₁ : isKFlatDModuleComplex Z (K 1)) :
    isKFlatDModuleComplex Z (mapBifunctor (K 0) (K 1) T (up ℤ)) := by
  obtain ⟨S, u, hS, hu⟩ := ComplexMultilinearMap.exists_isUniversal (𝟙 Z.left)
    (fun a => (forgetActionComplex Z).obj (K a)) (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  obtain ⟨e, -⟩ := hu.exists_iso (t.toTensorMap.isUniversal_products (K := K) fun p q =>
    t.isIso _ _ (h₀.1 p) (h₁.1 q))
  exact isKFlatQuasicoherent_of_iso e hS

end DModuleProduct

variable [T.Additive] [∀ M, (T.obj M).Additive]

/-- **Total complexes are tensor products of K-flat complexes**: they are the targets of natural
universal horizontal bilinear maps. -/
theorem DModuleProduct.exists_kFlatTensor (t : DModuleProduct T) :
    ∃ R : (Fin 2 → (isKFlatDModuleComplex Z).FullSubcategory) ⥤
        (isKFlatDModuleComplex Z).FullSubcategory, Nonempty (R ⋙ (isKFlatDModuleComplex Z).ι ≅
      (Pi.eval _ 0 ⋙ (isKFlatDModuleComplex Z).ι).prod'
        (Pi.eval _ 1 ⋙ (isKFlatDModuleComplex Z).ι) ⋙ totalPairs T) ∧
      ∃ v : ∀ K, ComplexMultilinearMap (𝟙 Z.left) (fun a => (forgetActionComplex Z).obj (K a).obj)
          ((forgetActionComplex Z).obj (R.obj K).obj),
        (∀ K, IsHorizontalMultilinear (f := 𝟙 Z) (K := fun a => (K a).obj) (L := (R.obj K).obj)
          (v K)) ∧ (∀ K, (v K).IsUniversal) ∧
        ∀ {K L : Fin 2 → (isKFlatDModuleComplex Z).FullSubcategory} (φ : K ⟶ L) (U : Z.left.Opens)
          (x : ∀ a, GradedSection ((forgetActionComplex Z).obj (K a).obj) U) (n : ℤ),
          (((forgetActionComplex Z).map (R.map φ).hom).f n).app U ((v K).app U x n) =
            (v L).app U (fun a => (x a).mapHom ((forgetActionComplex Z).map (φ a).hom)) n :=
  t.exists_products (P := isKFlatDModuleComplex Z) (H := forgetActionComplex Z)
    (fun K => t.isKFlatDModuleComplex_total (K := fun a => (K a).obj) (K 0).property
      (K 1).property)
    (fun K p q => t.isIso _ _ ((K 0).property.1 p) ((K 1).property.1 q)) rfl
    (Q := fun K L v => IsHorizontalMultilinear (f := 𝟙 Z) (K := K) (L := L) v)
    fun K L μ h => t.isHorizontalMultilinear_multilinear (K := K) (L := L) μ fun p q n hn =>
      (h p q n hn).imp fun _ => eq_of_heq

end SatakeTheory

end
