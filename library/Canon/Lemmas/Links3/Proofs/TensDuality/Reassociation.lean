import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.BraidedDualizability.Base.Proofs.TripleProduct
import Canon.Lemmas.BraidedDualizability.MopDual.ExternalProductLinear
import Canon.Lemmas.Links3.Proofs.TensDuality.Generators
import Canon.Lemmas.Links3.Proofs.TensDuality.Linear

/-!
# External products of three bimodule categories

The two ways to bracket an external product of three bimodule categories agree, over triple
products of the acting tensor categories that are bracketed in the two ways by associated products.

* `Published3.Links.TensDuals.nonempty_equivalence_of_linear`,
  `Published3.Links.TensDuals.nonempty_equivalence_of_generators`: an equivalence of the underlying
  categories that commutes with the actions, or does so on dense generators, is one of bimodule
  categories.
* `Published3.Links.TensDuals.nonempty_equivalence_triple`: the statement.
-/

open CategoryTheory MonoidalCategory PrTensor TensorCat BraidedDualizability
  BraidedDualizability.TensDual

namespace Published3.Links.TensDuals

universe u

variable {k : Type u} [Field k]

section Generators

variable {A B : TensCat k} {Q R : BimodCatB A B}

/-- An equivalence of the categories underlying two bimodule categories is one of bimodule
categories if it commutes with the actions. -/
theorem nonempty_equivalence_of_linear {Φ : Q.carrier ⥤ R.carrier} [Φ.IsEquivalence]
    (hΦ : IsCocontinuousLinear k Φ) {l : LeftLinearOver (𝟭 A.carrier) Φ}
    {r : RightLinearOver (𝟭 B.carrier) Φ} (h : IsBilinearOver l r) :
    Nonempty (Bicategory.Equivalence Q R) := by
  let F : Q ⟶ R :=
    { toBimoduleFunctor :=
        { toFunctor := Φ
          leftLinear := leftLinearOfLineator Φ (fun a m => l.iso a m)
            (fun f m => l.naturality_left f m) (fun a _ _ g => l.naturality_right a g)
            (fun a a' m => by simpa using l.associativity a a' m)
            (fun m => by simpa using l.unitality m)
          rightLinear := rightLinearOfLineator Φ (fun m b => r.iso m b)
            (fun m _ _ f => r.naturality_right m f) (fun g b => r.naturality_left g b)
            (fun m b b' => by simpa using r.associativity m b b')
            (fun m => by simpa using r.unitality m)
          isRightExactLinear := hΦ.isRightExactLinear k
          middle := fun a m b => h a m b }
      preservesColimits := hΦ.2.2 }
  have : F.toBimoduleFunctor.toFunctor.IsEquivalence := inferInstanceAs Φ.IsEquivalence
  exact nonempty_equivalence_of_isEquivalence F

variable {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {X' : Type (u + 1)} [Category.{u} X'] [MonoidalCategory X']
  {Y : Type (u + 1)} [Category.{u} Y] [MonoidalLeftAction X Y] [MonoidalRightAction X' Y]
  [BimoduleCategory X X' Y] {U : X ⥤ A.carrier} [U.Monoidal] {U' : X' ⥤ B.carrier} [U'.Monoidal]

/-- An equivalence of the categories underlying two bimodule categories is one of bimodule
categories if it commutes with the actions on dense generators. -/
theorem nonempty_equivalence_of_generators (hU : IsCocontDense k U) (hU' : IsCocontDense k U')
    {V : Y ⥤ Q.carrier} (hV : IsCocontDense k V) {Φ : Q.carrier ⥤ R.carrier} [Φ.IsEquivalence]
    (hΦ : IsCocontinuousLinear k Φ) {V' : Y ⥤ R.carrier} (ι : V ⋙ Φ ≅ V')
    {l : LeftLinearOver U V} {r : RightLinearOver U' V} (h : IsBilinearOver l r)
    {l' : LeftLinearOver U V'} {r' : RightLinearOver U' V'} (h' : IsBilinearOver l' r') :
    Nonempty (Bicategory.Equivalence Q R) := by
  have := R.isLocallyPresentable
  obtain ⟨L, hL⟩ := exists_leftLinearOver A.isPrTensor.isCocontinuousBilinear_curriedTensor
    Q.leftAction_bilinear R.leftAction_bilinear hU hV hΦ l (l'.ofNatIso ι)
  obtain ⟨S, hS⟩ := exists_rightLinearOver B.isPrTensor.isCocontinuousBilinear_curriedTensor
    Q.rightAction_bilinear R.rightAction_bilinear hU' hV hΦ r (rightOfNatIso r' ι)
  exact nonempty_equivalence_of_linear hΦ (isBilinearOver_of_generators Q.leftAction_bilinear
    R.leftAction_bilinear Q.rightAction_bilinear R.rightAction_bilinear hU hU' hV hΦ h
    (isBilinearOver_ofNatIso h' ι) hL hS)

end Generators

section Triple

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory
  prodAssociatorMonoidal

/-- Associated products bracket a triple product of tensor categories in two ways that differ by a
monoidal isomorphism. -/
theorem exists_iso_of_isAssociatedProduct {C₁ C₂ C₃ E₁₂ E₂₃ W : TensCat k}
    {T₁₂ : TensCat.Product C₁ C₂ E₁₂} {T₂₃ : TensCat.Product C₂ C₃ E₂₃}
    {T : TensCat.Product C₁ E₂₃ W} {T' : TensCat.Product E₁₂ C₃ W}
    (h : IsAssociatedProduct T₁₂.functor T₂₃.functor T.functor T'.functor) :
    ∃ φ : prod.associator C₁.carrier C₂.carrier C₃.carrier ⋙
        (𝟭 C₁.carrier).prod T₂₃.functor ⋙ T.functor ≅
          T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ T'.functor, NatTrans.IsMonoidal φ.hom := by
  obtain ⟨φ, hφ₁, hφ₂, hφ₃⟩ := h
  refine ⟨NatIso.ofComponents (fun c => φ c.1.1 c.1.2 c.2) fun f => hφ₁ f.1.1 f.1.2 f.2, ?_, ?_⟩
  · rw [ε_prodAssociator_comp, Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε]
    exact (Category.assoc _ _ _).trans hφ₃
  · intro c c'
    rw [μ_prodAssociator_comp, Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    exact (Category.assoc _ _ _).trans (hφ₂ c.1.1 c'.1.1 c.1.2 c'.1.2 c.2 c'.2)

variable {A₁ A₂ A₃ A₁₂ A₂₃ A B₁ B₂ B₃ B₁₂ B₂₃ B : TensCat k}
  {TA₁₂ : TensCat.Product A₁ A₂ A₁₂} {TA₂₃ : TensCat.Product A₂ A₃ A₂₃}
  {TA : TensCat.Product A₁ A₂₃ A} {TA' : TensCat.Product A₁₂ A₃ A}
  {TB₁₂ : TensCat.Product B₁ B₂ B₁₂} {TB₂₃ : TensCat.Product B₂ B₃ B₂₃}
  {TB : TensCat.Product B₁ B₂₃ B} {TB' : TensCat.Product B₁₂ B₃ B}
  {M₁ : BimodCatB A₁ B₁} {M₂ : BimodCatB A₂ B₂} {M₃ : BimodCatB A₃ B₃} {R₁₂ : BimodCatB A₁₂ B₁₂}
  {Q₂₃ : BimodCatB A₂₃ B₂₃} {R Q : BimodCatB A B}

/-- The two bracketings of an external product of three bimodule categories agree. -/
theorem nonempty_equivalence_triple
    (hA : IsAssociatedProduct TA₁₂.functor TA₂₃.functor TA.functor TA'.functor)
    (hB : IsAssociatedProduct TB₁₂.functor TB₂₃.functor TB.functor TB'.functor)
    (e₁₂ : BimodCatB.ExternalProduct M₁ M₂ TA₁₂ TB₁₂ R₁₂)
    (e' : BimodCatB.ExternalProduct R₁₂ M₃ TA' TB' R)
    (e₂₃ : BimodCatB.ExternalProduct M₂ M₃ TA₂₃ TB₂₃ Q₂₃)
    (e : BimodCatB.ExternalProduct M₁ Q₂₃ TA TB Q) : Nonempty (Bicategory.Equivalence R Q) := by
  have d {N₁ N₂ N : Type (u + 1)} [Category.{u} N₁] [Preadditive N₁] [Linear k N₁]
      [Category.{u} N₂] [Preadditive N₂] [Linear k N₂] [Category.{u} N] [Preadditive N]
      [Linear k N] {F : N₁ ⥤ N₂ ⥤ N} (h : IsDeligneKellyProduct k F) :
      IsDeligneKellyProduct k (Functor.curry.obj (Functor.uncurry.obj F)) := by
    rwa [Functor.curry_obj_uncurry_obj]
  obtain ⟨Φ, _, hΦ, ⟨ι⟩⟩ := exists_equivalence_associator (d e₁₂.isDeligneKellyProduct)
    (d e₂₃.isDeligneKellyProduct) (d e'.isDeligneKellyProduct) (d e.isDeligneKellyProduct)
  obtain ⟨φA, _⟩ := exists_iso_of_isAssociatedProduct hA
  obtain ⟨φB, _⟩ := exists_iso_of_isAssociatedProduct hB
  exact nonempty_equivalence_of_generators
    (isCocontDense_prod_left TA₁₂.isDeligneKellyProduct TA'.isDeligneKellyProduct)
    (isCocontDense_prod_left TB₁₂.isDeligneKellyProduct TB'.isDeligneKellyProduct)
    (isCocontDense_prod_left (d e₁₂.isDeligneKellyProduct) (d e'.isDeligneKellyProduct)) hΦ ι
    ((isBilinearOver_prod (isBilinearOver_external e₁₂) isBilinearOver_id).comp
      (isBilinearOver_external e'))
    (((isBilinearOver_assoc).comp ((isBilinearOver_prod isBilinearOver_id
      (isBilinearOver_external e₂₃)).comp (isBilinearOver_external e))).ofIso φA φB)

end Triple

end Published3.Links.TensDuals
