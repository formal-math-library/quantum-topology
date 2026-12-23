/-
The tensor category that two finite tensor categories have as product: unique up to monoidal
equivalence, with the tensor product of Etingof, Gelaki, Nikshych and Ostrik.
-/
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.BraidedUnique
import Canon.TensorCat.TC.Product

/-!
# The product of two finite tensor categories as a tensor category

Let `C` and `D` be finite tensor categories over a field `k`. A presentation of a finite tensor
category `E` as their product (`TensorCat.FinTensorCat.Product`) is a universal right exact
bilinear functor `T : C × D ⥤ E`, `(c, d) ↦ c ⊠ d`, with a monoidal structure. Proposition 4.6.1 of
*Tensor categories* by Etingof, Gelaki, Nikshych and Ostrik starts instead from a Deligne tensor
product `C ⊠ D` of the two linear categories and constructs a tensor product on it, from the
functors `T_C : C ⊠ C ⥤ C` and `T_D : D ⊠ D ⥤ D` that are induced by the tensor products of `C` and
`D`. The two agree:

* `TensorCat.FinTensorCat.Product.exists_equivalence_product`: two presentations `T : C × D ⥤ E`
  and `T' : C × D ⥤ E'` differ by a right exact linear monoidal equivalence `e : E ⥤ E'`, with a
  monoidal isomorphism `T ⋙ e ≅ T'`.
* `TensorCat.FinTensorCat.Product.exists_tensorIso_of_product`: the tensor product of `E` is the
  functor `(T_C ⊠ T_D) ∘ (23)` constructed there, where `(23)` exchanges the two middle factors of
  `(C ⊠ D) ⊠ (C ⊠ D)`; on the objects `(c ⊠ d, c' ⊠ d')` the isomorphism is the monoidal structure
  of `T`, so that the constraints of `E` come from those of `C` and `D`.
* `TensorCat.FinTensorCat.Product.exists_functors`: the functors `T_C`, `T_D`, `(23)` and
  `T_C ⊠ T_D` exist.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

variable {k : Type w} [Field k]

/-- The exchange of the two middle factors of `(A × B) × (A × B)`. -/
abbrev exchange (A B : Type u) [Category.{v} A] [Category.{v} B] :
    (A × B) × (A × B) ⥤ (A × A) × (B × B) :=
  ((CategoryTheory.Prod.fst A B).prod (CategoryTheory.Prod.fst A B)).prod'
    ((CategoryTheory.Prod.snd A B).prod (CategoryTheory.Prod.snd A B))

namespace FinTensorCat.Product

variable {C D E : FinTensorCat.{w, v, u} k}

/-- **The product of two finite tensor categories is unique as a tensor category.** Two
presentations `T : C × D ⥤ E` and `T' : C × D ⥤ E'` differ by a monoidal equivalence `e : E ⥤ E'`
that is right exact and linear, with a monoidal isomorphism `T ⋙ e ≅ T'`. -/
theorem exists_equivalence_product {E' : FinTensorCat.{w, v, u} k} (T : Product C D E)
    (T' : Product C D E') :
    ∃ (e : E.carrier ⥤ E'.carrier) (_ : e.Monoidal) (i : T.functor ⋙ e ≅ T'.functor),
      e.IsEquivalence ∧ IsRightExactLinear k e ∧ NatTrans.IsMonoidal i.hom := by
  obtain ⟨e, he, ⟨i⟩⟩ := FurtherTheorems.SymmetricCentre.exists_comp_iso_of_pairs
    T.isDeligneTensorProduct T'.isDeligneTensorProduct.abelian
    T'.isDeligneTensorProduct.isRightExactBilinear
  obtain ⟨m, hi, -⟩ := FurtherTheorems.SymmetricCentre.exists_monoidal T.isDeligneTensorProduct
    E.tensor_bilinear T'.isDeligneTensorProduct.abelian E'.tensor_bilinear he i
  exact ⟨e, m, i, FurtherTheorems.SymmetricCentre.isEquivalence_of_pairs T.isDeligneTensorProduct
    T'.isDeligneTensorProduct he i, he, hi⟩

/-- The product of two finite tensor categories is unique as a tensor category. -/
theorem exists_monoidalEquivalence {E' : FinTensorCat.{w, v, u} k} (T : Product C D E)
    (T' : Product C D E') :
    ∃ (e : E.carrier ⥤ E'.carrier) (_ : e.Monoidal) (i : T.functor ⋙ e ≅ T'.functor),
      e.IsEquivalence ∧ IsRightExactLinear k e ∧ NatTrans.IsMonoidal i.hom :=
  T.exists_equivalence_product T'

variable {CC : Type u} [Category.{v} CC] {DD : Type u} [Category.{v} DD]
  {F : Type u} [Category.{v} F] [Preadditive F] [Linear k F]
  {G : Type u} [Category.{v} G] [Preadditive G] [Linear k G]

/-- **The tensor product of a product of finite tensor categories.** Let `T : C × D ⥤ E` present
`E` as `C ⊠ D`, let `SC`, `SD`, `S` and `R` be the universal functors to `C ⊠ C`, `D ⊠ D`, `E ⊠ E`
and `(C ⊠ C) ⊠ (D ⊠ D)`, and let `TC`, `TD`, `σ` and `TT` be the functors `T_C`, `T_D`, `(23)` and
`T_C ⊠ T_D`. Then the composite of `σ` and `TT` is the tensor product of `E`, through an isomorphism
that is given by the monoidal structure of `T` on the objects `(c ⊠ d, c' ⊠ d')`. -/
theorem exists_tensorIso_of_product (T : Product C D E) {SC : C.carrier × C.carrier ⥤ CC}
    {SD : D.carrier × D.carrier ⥤ DD} {S : E.carrier × E.carrier ⥤ F} {R : CC × DD ⥤ G}
    (hS : IsRightExactBilinear k (Functor.curry.obj S))
    {TC : CC ⥤ C.carrier} (iC : SC ⋙ TC ≅ tensor C.carrier)
    {TD : DD ⥤ D.carrier} (iD : SD ⋙ TD ≅ tensor D.carrier)
    {σ : F ⥤ G} (hσ : IsRightExactLinear k σ)
    (iσ : T.functor.prod T.functor ⋙ S ⋙ σ ≅
      exchange C.carrier D.carrier ⋙ SC.prod SD ⋙ R)
    {TT : G ⥤ E.carrier} (hTT : IsRightExactLinear k TT)
    (iT : R ⋙ TT ≅ TC.prod TD ⋙ T.functor) :
    ∃ φ : S ⋙ σ ⋙ TT ≅ tensor E.carrier, ∀ p q : C.carrier × D.carrier,
      φ.hom.app (T.functor.obj p, T.functor.obj q) =
        TT.map (iσ.hom.app (p, q)) ≫ iT.hom.app (SC.obj (p.1, q.1), SD.obj (p.2, q.2)) ≫
          T.functor.map (Prod.mkHom (iC.hom.app (p.1, q.1)) (iD.hom.app (p.2, q.2))) ≫
            δ T.functor p q := by
  let ψ : T.functor.prod T.functor ⋙ S ⋙ σ ⋙ TT ≅
      T.functor.prod T.functor ⋙ tensor E.carrier :=
    Functor.isoWhiskerRight iσ TT ≪≫
      Functor.isoWhiskerLeft (exchange C.carrier D.carrier ⋙ SC.prod SD) iT ≪≫
        Functor.isoWhiskerRight (Functor.isoWhiskerLeft (exchange C.carrier D.carrier)
          (NatIso.prod iC iD)) T.functor ≪≫ (Functor.Monoidal.μNatIso T.functor).symm
  have hψ : ∀ p q : C.carrier × D.carrier, ψ.hom.app (p, q) =
      TT.map (iσ.hom.app (p, q)) ≫ iT.hom.app (SC.obj (p.1, q.1), SD.obj (p.2, q.2)) ≫
        T.functor.map (Prod.mkHom (iC.hom.app (p.1, q.1)) (iD.hom.app (p.2, q.2))) ≫
          δ T.functor p q := fun p q => rfl
  obtain ⟨φ, hφ⟩ := FurtherTheorems.SymmetricCentre.exists_natIso₂ T.isDeligneTensorProduct
    T.isDeligneTensorProduct.abelian (F₁ := Functor.curry.obj (S ⋙ σ ⋙ TT))
    (F₂ := curriedTensor E.carrier) (hS.postcomp (hσ.comp hTT)) E.tensor_bilinear
    (fun p q => ψ.app (p, q))
    (fun {p p'} f q => by
      have h : (T.functor.prod T.functor).map (Prod.mkHom f (𝟙 q)) =
        Prod.mkHom (T.functor.map f) (𝟙 (T.functor.obj q)) := Prod.ext rfl (T.functor.map_id q)
      exact (congrArg (fun t => (S ⋙ σ ⋙ TT).map t ≫ ψ.hom.app (p', q)) h.symm).trans
        ((ψ.hom.naturality (Prod.mkHom f (𝟙 q))).trans (congrArg (ψ.hom.app (p, q) ≫ ·)
          ((congrArg (tensor E.carrier).map h).trans (tensorHom_id _ _)))))
    (fun p {q q'} g => by
      have h : (T.functor.prod T.functor).map (Prod.mkHom (𝟙 p) g) =
        Prod.mkHom (𝟙 (T.functor.obj p)) (T.functor.map g) := Prod.ext (T.functor.map_id p) rfl
      exact (congrArg (fun t => (S ⋙ σ ⋙ TT).map t ≫ ψ.hom.app (p, q')) h.symm).trans
        ((ψ.hom.naturality (Prod.mkHom (𝟙 p) g)).trans (congrArg (ψ.hom.app (p, q) ≫ ·)
          ((congrArg (tensor E.carrier).map h).trans (id_tensorHom _ _)))))
  refine ⟨(Functor.currying.counitIso.app (S ⋙ σ ⋙ TT)).symm ≪≫ Functor.uncurry.mapIso φ ≪≫
    NatIso.ofComponents (fun x => Iso.refl _) fun {x y} f => ?_, fun p q => ?_⟩
  · simp [tensorHom_def]
  · rw [← hψ p q]
    exact (Category.id_comp _).trans ((Category.comp_id _).trans (hφ p q))

/-- The tensor product of a product of finite tensor categories. -/
theorem exists_tensorIso (T : Product C D E) {SC : C.carrier × C.carrier ⥤ CC}
    {SD : D.carrier × D.carrier ⥤ DD} {S : E.carrier × E.carrier ⥤ F} {R : CC × DD ⥤ G}
    (hS : IsRightExactBilinear k (Functor.curry.obj S))
    {TC : CC ⥤ C.carrier} (iC : SC ⋙ TC ≅ tensor C.carrier)
    {TD : DD ⥤ D.carrier} (iD : SD ⋙ TD ≅ tensor D.carrier)
    {σ : F ⥤ G} (hσ : IsRightExactLinear k σ)
    (iσ : T.functor.prod T.functor ⋙ S ⋙ σ ≅
      exchange C.carrier D.carrier ⋙ SC.prod SD ⋙ R)
    {TT : G ⥤ E.carrier} (hTT : IsRightExactLinear k TT)
    (iT : R ⋙ TT ≅ TC.prod TD ⋙ T.functor) :
    ∃ φ : S ⋙ σ ⋙ TT ≅ tensor E.carrier, ∀ p q : C.carrier × D.carrier,
      φ.hom.app (T.functor.obj p, T.functor.obj q) =
        TT.map (iσ.hom.app (p, q)) ≫ iT.hom.app (SC.obj (p.1, q.1), SD.obj (p.2, q.2)) ≫
          T.functor.map (Prod.mkHom (iC.hom.app (p.1, q.1)) (iD.hom.app (p.2, q.2))) ≫
            δ T.functor p q :=
  T.exists_tensorIso_of_product hS iC iD hσ iσ hTT iT

end FinTensorCat.Product

section Existence

/-- A bilinear functor stays right exact and linear in each variable when right exact linear
functors are put into its two variables. -/
theorem IsRightExactBilinear.prod_comp {M M' N N' L : Type u} [Category.{v} M] [Preadditive M]
    [Linear k M] [Category.{v} M'] [Preadditive M'] [Linear k M'] [Category.{v} N] [Preadditive N]
    [Linear k N] [Category.{v} N'] [Preadditive N'] [Linear k N'] [Category.{v} L] [Preadditive L]
    [Linear k L] {H : M × N ⥤ L} (hH : IsRightExactBilinear k (Functor.curry.obj H)) {A : M' ⥤ M}
    (hA : IsRightExactLinear k A) {B : N' ⥤ N} (hB : IsRightExactLinear k B) :
    IsRightExactBilinear k (Functor.curry.obj (A.prod B ⋙ H)) :=
  ⟨fun X => IsRightExactLinear.of_iso (F := B ⋙ (Functor.curry.obj H).obj (A.obj X))
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by simp) (hB.comp (hH.1 (A.obj X))),
    fun Y => IsRightExactLinear.of_iso (F := A ⋙ (Functor.curry.obj H).flip.obj (B.obj Y))
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by simp) (hA.comp (hH.2 (B.obj Y)))⟩

variable {C D E : FinTensorCat.{w, v, v + 1} k}
  {CC : Type (v + 1)} [Category.{v} CC] [Preadditive CC] [Linear k CC]
  {DD : Type (v + 1)} [Category.{v} DD] [Preadditive DD] [Linear k DD]
  {F : Type (v + 1)} [Category.{v} F] [Preadditive F] [Linear k F]
  {G : Type (v + 1)} [Category.{v} G] [Preadditive G] [Linear k G]

/-- The functors `T_C`, `T_D`, `(23)` and `T_C ⊠ T_D` exist when the four universal functors do. -/
theorem FinTensorCat.Product.exists_functors (T : Product C D E) {SC : C.carrier × C.carrier ⥤ CC}
    {SD : D.carrier × D.carrier ⥤ DD} {S : E.carrier × E.carrier ⥤ F} {R : CC × DD ⥤ G}
    (hSC : IsDeligneTensorProduct k (Functor.curry.obj SC))
    (hSD : IsDeligneTensorProduct k (Functor.curry.obj SD))
    (hS : IsDeligneTensorProduct k (Functor.curry.obj S))
    (hR : IsDeligneTensorProduct k (Functor.curry.obj R)) :
    ∃ (TC : CC ⥤ C.carrier) (TD : DD ⥤ D.carrier) (σ : F ⥤ G) (TT : G ⥤ E.carrier),
      IsRightExactLinear k TC ∧ IsRightExactLinear k TD ∧ IsRightExactLinear k σ ∧
      IsRightExactLinear k TT ∧ Nonempty (SC ⋙ TC ≅ tensor C.carrier) ∧
      Nonempty (SD ⋙ TD ≅ tensor D.carrier) ∧
      Nonempty (T.functor.prod T.functor ⋙ S ⋙ σ ≅
        exchange C.carrier D.carrier ⋙ SC.prod SD ⋙ R) ∧
      Nonempty (R ⋙ TT ≅ TC.prod TD ⋙ T.functor) ∧
      Nonempty (S ⋙ σ ⋙ TT ≅ tensor E.carrier) := by
  have ht : ∀ B : FinTensorCat.{w, v, v + 1} k,
      IsRightExactBilinear k (Functor.curry.obj (tensor B.carrier)) := fun B =>
    IsRightExactBilinear.of_iso (T := curriedTensor B.carrier)
      (NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => Iso.refl _) fun _ => by simp)
        fun _ => by ext; simp) B.tensor_bilinear
  obtain ⟨TC, hTC, ⟨iC⟩⟩ := FurtherTheorems.SymmetricCentre.exists_comp_iso_of_pairs hSC
    (T' := tensor C.carrier) C.isFiniteAbelian.abelian (ht C)
  obtain ⟨TD, hTD, ⟨iD⟩⟩ := FurtherTheorems.SymmetricCentre.exists_comp_iso_of_pairs hSD
    (T' := tensor D.carrier) D.isFiniteAbelian.abelian (ht D)
  obtain ⟨TT, hTT, ⟨iT⟩⟩ := FurtherTheorems.SymmetricCentre.exists_comp_iso_of_pairs hR
    (T' := TC.prod TD ⋙ T.functor) T.isDeligneTensorProduct.abelian
    (T.isDeligneTensorProduct.isRightExactBilinear.prod_comp hTC hTD)
  have : ∃ σ : F ⥤ G, IsRightExactLinear k σ ∧ Nonempty (T.functor.prod T.functor ⋙ S ⋙ σ ≅
      exchange C.carrier D.carrier ⋙ SC.prod SD ⋙ R) := by
    obtain ⟨K, hK, ⟨e⟩⟩ := T.isDeligneTensorProduct.exists_bifunctor_iso T.isDeligneTensorProduct
      hR.abelian (Functor.curry.obj (exchange C.carrier D.carrier ⋙ SC.prod SD ⋙ R))
      (fun x => hR.isRightExactBilinear.prod_comp (hSC.isRightExactBilinear.1 x.1)
        (hSD.isRightExactBilinear.1 x.2))
      (fun y => hR.isRightExactBilinear.prod_comp (hSC.isRightExactBilinear.2 y.1)
        (hSD.isRightExactBilinear.2 y.2))
    obtain ⟨σ, hσ, ⟨i⟩⟩ := FurtherTheorems.SymmetricCentre.exists_comp_iso_of_pairs hS
      (T' := Functor.uncurry.obj K) hR.abelian (hK.of_iso (Functor.currying.unitIso.app K))
    have j : T.functor.prod T.functor ⋙ Functor.uncurry.obj K ≅
        Functor.uncurry.obj (Functor.uncurry.obj (Functor.curry.obj T.functor) ⋙ K ⋙
          (Functor.whiskeringLeft (C.carrier × D.carrier) E.carrier G).obj
            (Functor.uncurry.obj (Functor.curry.obj T.functor))) :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp [← Functor.map_comp]
    exact ⟨σ, hσ, ⟨Functor.isoWhiskerLeft _ i ≪≫ j ≪≫ Functor.uncurry.mapIso e ≪≫
      Functor.currying.counitIso.app _⟩⟩
  obtain ⟨σ, hσ, ⟨iσ⟩⟩ := this
  obtain ⟨φ, -⟩ := T.exists_tensorIso_of_product hS.isRightExactBilinear iC iD hσ iσ hTT iT
  exact ⟨TC, TD, σ, TT, hTC, hTD, hσ, hTT, ⟨iC⟩, ⟨iD⟩, ⟨iσ⟩, ⟨iT⟩, ⟨φ⟩⟩

end Existence

end TensorCat
