import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Exists
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.TensorComplexes

/-!
# Tensors of sections as a bilinear map of complexes of D-modules

Let `T` be a tensor product of D-modules whose tensors of sections obey the Leibniz rule.  They are
a bilinear map of complexes into the total complex of `T`; it is horizontal, and universal for
K-flat complexes.

## Main definitions and results

* `SatakeTheory.tensorOf`, `SatakeTheory.HasLeibnizRule`: the tensors of sections.
* `SatakeTheory.tensorMultilinear`: the bilinear map.
* `SatakeTheory.tensorMultilinear_naturality`, `SatakeTheory.isUniversal_tensorMultilinear`,
  `SatakeTheory.isHorizontalMultilinear_tensorMultilinear`: its properties.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsSatake
  TopologicalSpace Opposite HomologicalComplex TensorProduct
open ComplexShape (up)
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap)
open AlgebraicGeometry.Scheme.Modules (tensorProductSection tensorProductSection_smul)

noncomputable section

namespace SatakeTheory

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))}
  {T : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z)}
  (τ : forgetAction Z ⋙ Scheme.Modules.tensorFunctor Z.left ⋙
      (Functor.whiskeringLeft _ _ _).obj (forgetAction Z) ⟶
    T ⋙ (Functor.whiskeringRight _ _ _).obj (forgetAction Z))

section Sections

variable {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)} {U : Z.left.Opens}

/-- The tensor of two sections. -/
def tensorOf : DSections M U →+ DSections N U →+ DSections ((T.obj M).obj N) U :=
  AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun n => ((τ.app M).app N).app U
      (tensorProductSection ((forgetAction Z).obj M) ((forgetAction Z).obj N) U (m ⊗ₜ n)))
      fun n n' => by rw [TensorProduct.tmul_add, map_add, map_add])
    fun m m' => AddMonoidHom.ext fun n => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [TensorProduct.add_tmul, map_add, map_add]

/-- Tensors of sections commute with restriction. -/
theorem tensorOf_restrict {U' : Z.left.Opens} (h : U' ≤ U) (m : DSections M U)
    (n : DSections N U) : restrictDSection _ h (tensorOf τ m n) =
      tensorOf τ (restrictDSection M h m) (restrictDSection N h n) :=
  (Scheme.Modules.res_app ((τ.app M).app N) h _).trans
    (congrArg (((τ.app M).app N).app U') (Scheme.Modules.res_tensorProductSection_tmul
      ((forgetAction Z).obj M) ((forgetAction Z).obj N) h m n))

/-- Functions move out of the first factor. -/
theorem tensorOf_smul_left (a : Γ(Z.left, U)) (m : DSections M U) (n : DSections N U) :
    tensorOf τ (functionSMul M a m) n = functionSMul _ a (tensorOf τ m n) := by
  refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul ((τ.app M).app N) a _)
  exact congrArg (((τ.app M).app N).app U) (tensorProductSection_smul ((forgetAction Z).obj M)
    ((forgetAction Z).obj N) U a (m ⊗ₜ n))

/-- Functions move out of the second factor. -/
theorem tensorOf_smul_right (a : Γ(Z.left, U)) (m : DSections M U) (n : DSections N U) :
    tensorOf τ m (functionSMul N a n) = functionSMul _ a (tensorOf τ m n) := by
  refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul ((τ.app M).app N) a _)
  refine congrArg (((τ.app M).app N).app U) (Eq.trans ?_ (tensorProductSection_smul
    ((forgetAction Z).obj M) ((forgetAction Z).obj N) U a (m ⊗ₜ n)))
  exact congrArg _ (TensorProduct.tmul_smul a (show Γ((forgetAction Z).obj M, U) from m)
    (show Γ((forgetAction Z).obj N, U) from n))

/-- Vector fields obey the Leibniz rule on tensors of sections. -/
def HasLeibnizRule : Prop :=
  ∀ (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) (U : Z.left.Opens)
    (v : differentialOperatorsOn Z U), IsVectorField v → ∀ (m : DSections M U) (n : DSections N U),
      operatorSMul ((T.obj M).obj N) v (tensorOf τ m n) =
        tensorOf τ (operatorSMul M v m) n + tensorOf τ m (operatorSMul N v n)

variable {τ}

/-- The covariant derivative of a tensor of two sections. -/
theorem HasLeibnizRule.representsDerivative (hd : HasLeibnizRule τ) {m : DSections M U}
    {n : DSections N U} {r s : ℕ} {a : Fin r → Γ(Z.left, U)} {m' : Fin r → DSections M U}
    {b : Fin s → Γ(Z.left, U)} {n' : Fin s → DSections N U} (hm : RepresentsDerivative M U m a m')
    (hn : RepresentsDerivative N U n b n') :
    RepresentsDerivative ((T.obj M).obj N) U (tensorOf τ m n) (Fin.append a b)
      (Fin.append (fun i => tensorOf τ (m' i) n) fun j => tensorOf τ m (n' j)) := by
  intro U' h v hv
  rw [tensorOf_restrict, hd _ _ _ v hv, hm U' h v hv, hn U' h v hv, map_sum, map_sum,
    AddMonoidHom.finsetSum_apply]
  refine Eq.trans ?_ (Fin.sum_univ_add _).symm
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun j _ => ?_)
  · rw [Fin.append_left, Fin.append_left, tensorOf_smul_left, tensorOf_restrict]
  · rw [Fin.append_right, Fin.append_right, tensorOf_smul_right, tensorOf_restrict]

end Sections

variable [T.Additive] [∀ M, (T.obj M).Additive]
  (K : Fin 2 → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ)

/-- The tensors of sections, as a bilinear map of complexes. -/
def tensorMultilinear :
    ComplexMultilinearMap (𝟙 Z.left) (fun a => (forgetActionComplex Z).obj (K a))
      ((forgetActionComplex Z).obj (mapBifunctor (K 0) (K 1) T (up ℤ))) :=
  mapTarget (ComplexMultilinearMap.toTensor fun a => (forgetActionComplex Z).obj (K a))
    (tensorComplexUnderlying τ (K 0) (K 1))

/-- It is universal for complexes of quasi-coherent D-modules. -/
theorem isUniversal_tensorMultilinear (hτ : ∀ M N, isQuasicoherentDModule Z M →
    isQuasicoherentDModule Z N → IsIso ((τ.app M).app N))
    (hK : ∀ a n, isQuasicoherentDModule Z ((K a).X n)) : (tensorMultilinear τ K).IsUniversal := by
  have := isIso_tensorComplexUnderlying τ hτ (hK 0) (hK 1)
  unfold tensorMultilinear
  exact isUniversal_mapTarget (ComplexMultilinearMap.isUniversal_toTensor
    fun a => (forgetActionComplex Z).obj (K a)) (asIso (tensorComplexUnderlying τ (K 0) (K 1)))

variable {K}

/-- The inclusion of a summand of the total complex, as a map of D-modules. -/
def inclusionAt (p q n : ℤ) (h : p + q = n) :
    DModuleMap (𝟙 Z) ((T.obj ((K 0).X p)).obj ((K 1).X q))
      ((mapBifunctor (K 0) (K 1) T (up ℤ)).X n) :=
  DModuleMap.ofHom (ιMapBifunctor (K 0) (K 1) T (up ℤ) p q n h)

/-- The product of two homogeneous sections, in its degree. -/
theorem tensorComplexUnderlying_tensorValue {U : Z.left.Opens}
    (x : GradedSection ((forgetActionComplex Z).obj (K 0)) U)
    (y : GradedSection ((forgetActionComplex Z).obj (K 1)) U) (n : ℤ) (h : x.1 + y.1 = n) :
    ((tensorComplexUnderlying τ (K 0) (K 1)).f n).app U
        (ComplexMultilinearMap.tensorValue x y n) =
      (inclusionAt x.1 y.1 n h).app U
        (tensorOf τ (M := (K 0).X x.1) (N := (K 1).X y.1) x.2 y.2) := by
  refine (congrArg (((tensorComplexUnderlying τ (K 0) (K 1)).f n).app U) (dif_pos h)).trans ?_
  exact congr(($(ι_totalComparison τ (K 0) (K 1) x.1 y.1 n h)).app U
    (tensorProductSection ((forgetAction Z).obj ((K 0).X x.1))
      ((forgetAction Z).obj ((K 1).X y.1)) U (x.2 ⊗ₜ y.2)))

/-- The values of the bilinear map. -/
theorem tensorMultilinear_app {U : Z.left.Opens}
    (x : ∀ a, GradedSection ((forgetActionComplex Z).obj (K a)) U) (n : ℤ) :
    (tensorMultilinear τ K).app U x n = ((tensorComplexUnderlying τ (K 0) (K 1)).f n).app U
      (ComplexMultilinearMap.tensorValue (x 0) (x 1) n) :=
  rfl

/-- The value of a composite of maps of complexes on a section. -/
theorem comp_f_app {X : Scheme.{u}} {A B C : CochainComplex X.Modules ℤ} (f : A ⟶ B) (g : B ⟶ C)
    (n : ℤ) (U : X.Opens) (x : Γ(A.X n, U)) :
    ((f ≫ g).f n).app U x = (g.f n).app U ((f.f n).app U x) :=
  rfl

/-- The bilinear map is natural. -/
theorem tensorMultilinear_naturality
    {L : Fin 2 → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ}
    (φ : ∀ a, K a ⟶ L a) (U : Z.left.Opens)
    (x : ∀ a, GradedSection ((forgetActionComplex Z).obj (K a)) U) (n : ℤ) :
    (((forgetActionComplex Z).map (mapBifunctorMap (φ 0) (φ 1) T (up ℤ))).f n).app U
        ((tensorMultilinear τ K).app U x n) =
      (tensorMultilinear τ L).app U
        (fun a => (x a).mapHom ((forgetActionComplex Z).map (φ a))) n := by
  rw [tensorMultilinear_app, tensorMultilinear_app,
    ← ComplexMultilinearMap.tensorComplexMap_tensorValue, ← comp_f_app, ← comp_f_app,
    tensorComplexUnderlying_naturality]

/-- The tensors of sections respect the connections. -/
theorem isHorizontalMultilinear_tensorMultilinear (hd : HasLeibnizRule τ) :
    IsHorizontalMultilinear (f := 𝟙 Z) (K := K) (L := mapBifunctor (K 0) (K 1) T (up ℤ))
      (tensorMultilinear τ K) := by
  intro U x n r c m hx U' h v hv
  rw [Fin.sum_univ_two]
  simp only [tensorMultilinear_app, Function.update_self,
    Function.update_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1)]
  by_cases hn : (x 0).1 + (x 1).1 = n
  · rw [tensorComplexUnderlying_tensorValue τ _ _ n hn]
    refine ((inclusionAt (x 0).1 (x 1).1 n hn).app_derivative U _ _ _
      (hd.representsDerivative (hx 0) (hx 1)) U' h v hv).trans ?_
    refine (Fin.sum_univ_add _).trans ?_
    let G (a : Γ(Z.left, U)) (z : DSections ((mapBifunctor (K 0) (K 1) T (up ℤ)).X n)
        ((𝟙 Z : Z ⟶ Z).left ⁻¹ᵁ U)) : DSections ((mapBifunctor (K 0) (K 1) T (up ℤ)).X n) U' :=
      functionSMul _ (v.1 ⟨U', le_rfl⟩
        (restrictSections Z h (((𝟙 Z : Z ⟶ Z).left.app U).hom a))) (restrictDSection _ h z)
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · refine congrArg₂ G (Fin.append_left _ _ i)
        (Eq.trans ?_ (tensorComplexUnderlying_tensorValue τ ⟨(x 0).1, m 0 i⟩ (x 1) n hn).symm)
      exact congrArg (DModuleMap.app _ U) (Fin.append_left _ _ i)
    · refine congrArg₂ G (Fin.append_right _ _ i)
        (Eq.trans ?_ (tensorComplexUnderlying_tensorValue τ (x 0) ⟨(x 1).1, m 1 i⟩ n hn).symm)
      exact congrArg (DModuleMap.app _ U) (Fin.append_right _ _ i)
  · have h0 : ∀ (y : GradedSection ((forgetActionComplex Z).obj (K 0)) U)
        (y' : GradedSection ((forgetActionComplex Z).obj (K 1)) U), y.1 + y'.1 ≠ n →
        restrictDSection ((mapBifunctor (K 0) (K 1) T (up ℤ)).X n) h
          (((tensorComplexUnderlying τ (K 0) (K 1)).f n).app U
            (ComplexMultilinearMap.tensorValue y y' n)) = 0 := fun y y' hy =>
      (congrArg _ ((congrArg _ (dif_neg hy)).trans (map_zero _))).trans (map_zero _)
    refine ((congrArg (operatorSMul _ v) (h0 _ _ hn)).trans (operatorSMul_zero _ v)).trans
      (Eq.symm ?_)
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => ?_)
      (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero _)
    · exact (congrArg (functionSMul _ _) (h0 ⟨(x 0).1, m 0 i⟩ (x 1) hn)).trans
        (functionSMul_zero _ _)
    · exact (congrArg (functionSMul _ _) (h0 (x 0) ⟨(x 1).1, m 1 i⟩ hn)).trans
        (functionSMul_zero _ _)

end SatakeTheory

end
