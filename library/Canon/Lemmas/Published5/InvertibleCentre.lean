/-
The centres of two tensor categories act by equivalences on an invertible bimodule category.
-/
import Canon.Lemmas.TensorCat.Dual.AssociatorNaturality
import Canon.Lemmas.TensorCat.KongZheng.InvertibleCentreFull
import Canon.TensorCat.BimoduleCentreFactors

/-!
# The centres of two tensor categories and the endofunctors of an invertible bimodule category

Let `C` and `D` be finite tensor categories, `M` a bimodule category from `C` to `D` and `N` one
from `D` to `C`, such that `M ⊠_D N` is `C` and `N ⊠_C M` is `D`.

* `Published5.InvertibleCentre.isEquivalence_leftCentreFunctor`: the functor `z ↦ z ⊙ₗ -` from the
  Drinfeld centre of `C` to the category of bimodule endofunctors of `M` is an equivalence.
* `Published5.InvertibleCentre.isEquivalence_rightCentreFunctor`: so is the functor `w ↦ - ⊙ᵣ w`
  from the Drinfeld centre of `D`.

A bimodule endofunctor `F` of `M` induces one of `M ⊠_D N = C`, which is tensoring with a central
object `z`. On `(M ⊠_D N) ⊠_C M = M` it induces `z ⊙ₗ -` and on `M ⊠_D (N ⊠_C M) = M` it induces
`F`, so the two are isomorphic. The same argument applies to the transformations between them.
-/

noncomputable section

namespace Published5.InvertibleCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]

section Unit

variable {C D : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k C D}

/-- A bimodule functor is induced by itself and the identity of `D` on the products with `D`. -/
theorem isInduced_rightUnit (F : M ⟶ M') :
    (Composite.rightUnit M).IsInduced (Composite.rightUnit M') F (𝟙 (regular D)) F := by
  refine ⟨fun m (d : D.carrier) => (Functor.RightLinear.μᵣIso F.toFunctor m d).symm,
    ?_, ?_, ?_, ?_⟩
  · intro m m' (d : D.carrier) (d' : D.carrier) f (g : d ⟶ d')
    change F.toFunctor.map (f ⊵ᵣ d ≫ m' ⊴ᵣ g) ≫ δᵣ F.toFunctor m' d' =
      δᵣ F.toFunctor m d ≫ F.toFunctor.map f ⊵ᵣ d ≫ F.toFunctor.obj m' ⊴ᵣ g
    rw [Functor.map_comp, Category.assoc, δᵣ_naturality_right, δᵣ_naturality_left_assoc]
  · intro m β (d : D.carrier)
    change F.toFunctor.map (αᵣ m β d).inv ≫ δᵣ F.toFunctor m (β ⊗ d) ≫
        F.toFunctor.obj m ⊴ᵣ 𝟙 (β ⊗ d) =
      δᵣ F.toFunctor (m ⊙ᵣ β) d ≫ δᵣ F.toFunctor m β ⊵ᵣ d ≫ (αᵣ (F.toFunctor.obj m) β d).inv
    rw [δᵣ_associativity_inv, MonoidalRightAction.actionHomRight_id, Category.comp_id]
  · intro c m (d : D.carrier)
    exact F.middle c m d
  · intro m (d : D.carrier) (d' : D.carrier)
    change F.toFunctor.map (αᵣ m d d').hom ≫ δᵣ F.toFunctor (m ⊙ᵣ d) d' ≫
        δᵣ F.toFunctor m d ⊵ᵣ d' =
      δᵣ F.toFunctor m (d ⊗ d') ≫ F.toFunctor.obj m ⊴ᵣ 𝟙 (d ⊗ d') ≫
        (αᵣ (F.toFunctor.obj m) d d').hom
    rw [MonoidalRightAction.actionHomRight_id, Category.id_comp, δᵣ_associativity]

/-- A bimodule functor is induced by the identity of `C` and itself on the products with `C`. -/
theorem isInduced_leftUnit (F : M ⟶ M') :
    (Composite.leftUnit M).IsInduced (Composite.leftUnit M') (𝟙 (regular C)) F F := by
  refine ⟨fun (c : C.carrier) m => (Functor.LeftLinear.μₗIso F.toFunctor c m).symm,
    ?_, ?_, ?_, ?_⟩
  · intro (c : C.carrier) (c' : C.carrier) m m' (f : c ⟶ c') g
    change F.toFunctor.map (f ⊵ₗ m ≫ c' ⊴ₗ g) ≫ δₗ F.toFunctor c' m' =
      δₗ F.toFunctor c m ≫ f ⊵ₗ F.toFunctor.obj m ≫ c' ⊴ₗ F.toFunctor.map g
    rw [Functor.map_comp, Category.assoc, δₗ_naturality_right, δₗ_naturality_left_assoc]
  · intro (c : C.carrier) β m
    change F.toFunctor.map (αₗ c β m).hom ≫ δₗ F.toFunctor c (β ⊙ₗ m) ≫
        c ⊴ₗ δₗ F.toFunctor β m =
      δₗ F.toFunctor (c ⊗ β) m ≫ 𝟙 (c ⊗ β) ⊵ₗ F.toFunctor.obj m ≫
        (αₗ c β (F.toFunctor.obj m)).hom
    rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp, δₗ_associativity]
  · intro (c : C.carrier) (c' : C.carrier) m
    change F.toFunctor.map (αₗ c c' m).hom ≫ δₗ F.toFunctor c (c' ⊙ₗ m) ≫
        c ⊴ₗ δₗ F.toFunctor c' m =
      δₗ F.toFunctor (c ⊗ c') m ≫ 𝟙 (c ⊗ c') ⊵ₗ F.toFunctor.obj m ≫
        (αₗ c c' (F.toFunctor.obj m)).hom
    rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp, δₗ_associativity]
  · intro (c : C.carrier) m d
    change F.toFunctor.map (BimoduleCategory.middleAssocIso c m d).inv ≫
        δᵣ F.toFunctor (c ⊙ₗ m) d ≫ δₗ F.toFunctor c m ⊵ᵣ d =
      δₗ F.toFunctor c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ F.toFunctor m d ≫
        (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) d).inv
    rw [← cancel_mono (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) d).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← F.middle, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]

end Unit

section Epi

variable {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- A morphism is determined by its right translate by an object with an epimorphism to the
unit. -/
theorem eq_of_actionHomLeft {q : D.carrier} (π : q ⟶ 𝟙_ D.carrier) [Epi π] {x y : M.carrier}
    {f g : x ⟶ y} (h : f ⊵ᵣ q = g ⊵ᵣ q) : f = g := by
  obtain ⟨_, _, _⟩ := M.rightAction_bilinear.2 x
  have : Epi (x ⊴ᵣ π) := inferInstanceAs
    (Epi (((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj x).map π))
  have h' := congrArg (fun t => t ≫ y ⊴ᵣ π) h
  simp only [← MonoidalRightAction.action_exchange] at h'
  simpa using (cancel_epi _).1 h'

/-- A morphism is determined by its left translate by an object with an epimorphism to the
unit. -/
theorem eq_of_actionHomRight {q : C.carrier} (π : q ⟶ 𝟙_ C.carrier) [Epi π] {x y : M.carrier}
    {f g : x ⟶ y} (h : q ⊴ₗ f = q ⊴ₗ g) : f = g := by
  obtain ⟨_, _, _⟩ := M.leftAction_bilinear.2 x
  have : Epi (π ⊵ₗ x) := inferInstanceAs
    (Epi (((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj x).map π))
  have h' := congrArg (fun t => t ≫ π ⊵ₗ y) h
  simp only [MonoidalLeftAction.action_exchange] at h'
  simpa using (cancel_epi _).1 h'

end Epi

/-- Every bimodule endofunctor of a finite tensor category is tensoring with a central object. -/
theorem exists_iso_actCenterObj_regular {C : FinTensorCat.{w, v, u} k}
    (G : regular C ⟶ regular C) :
    ∃ z : Center C.carrier, Nonempty (G ≅ (regular C).actCenterObj z) := by
  have : ∀ X : C.carrier, PreservesFiniteColimits (tensorLeft X) := fun X =>
    (C.tensor_bilinear.1 X).2.2
  let G' : TensorCat.BimoduleFunctor k C.carrier C.carrier C.carrier C.carrier := G
  let e := RegularEnd.toCenterIso G'
  exact ⟨RegularEnd.toCenter G', ⟨
    { hom := ⟨e.hom.1, fun c m => e.hom.2.1 c m, fun m d => e.hom.2.2 m d⟩
      inv := ⟨e.inv.1, fun c m => e.inv.2.1 c m, fun m d => e.inv.2.2 m d⟩
      hom_inv_id := TensorCat.BimoduleFunctor.hom_ext (congrArg Subtype.val e.hom_inv_id)
      inv_hom_id := TensorCat.BimoduleFunctor.hom_ext (congrArg Subtype.val e.inv_hom_id) }⟩⟩

section Invertible

variable {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D} {N : FinBimodCat k D C}
  (cP : Composite M N (regular C)) (cQ : Composite N M (regular D))

include cQ in
/-- The functor `- ⊠ n` is faithful for some object `n` of the inverse. -/
theorem exists_faithful_left : ∃ n : N.carrier, (cP.functor.functor.flip.obj n).Faithful := by
  obtain ⟨a, -, ⟨-, -, -, -, e, he, -⟩, -, -⟩ := Composite.exists_isAssociator cP
    (Composite.leftUnit M) cQ (Composite.rightUnit M)
  obtain ⟨n, m₀, π₀, hπ⟩ := cQ.isRelativeDeligneProduct.exists_epi C.rigid
    N.rightAction_bilinear M.leftAction_bilinear (𝟙_ D.carrier)
  let q : D.carrier := (cQ.functor.functor.obj n).obj m₀
  let π : q ⟶ 𝟙_ D.carrier := π₀
  have : Epi π := hπ
  refine ⟨n, ⟨fun {m m'} f g h => eq_of_actionHomLeft M π ?_⟩⟩
  have hf := he f (𝟙 n) (𝟙 m₀)
  have hg := he g (𝟙 n) (𝟙 m₀)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, NatTrans.id_app] at hf hg
  refine (cancel_epi (e m n m₀).hom).1 (hf.symm.trans (Eq.trans ?_ hg))
  exact congrArg
    (fun t => a.toFunctor.map (((Composite.leftUnit M).functor.functor.map t).app m₀) ≫ _) h

include cP cQ in
/-- The functor `n ⊠ -` is faithful for some object `n` of the inverse. -/
theorem exists_faithful_right : ∃ n : N.carrier, (cQ.functor.functor.obj n).Faithful := by
  obtain ⟨a, a', ⟨-, -, -, -, e, he, -⟩, ⟨i⟩, -⟩ := Composite.exists_isAssociator cP
    (Composite.leftUnit M) cQ (Composite.rightUnit M)
  obtain ⟨m₀, n, π₀, hπ⟩ := cP.isRelativeDeligneProduct.exists_epi D.rigid
    M.rightAction_bilinear N.leftAction_bilinear (𝟙_ C.carrier)
  let q : C.carrier := (cP.functor.functor.obj m₀).obj n
  let π : q ⟶ 𝟙_ C.carrier := π₀
  have : Epi π := hπ
  refine ⟨n, ⟨fun {m m'} f g h => eq_of_actionHomRight M π ?_⟩⟩
  have hf := he (𝟙 m₀) (𝟙 n) f
  have hg := he (𝟙 m₀) (𝟙 n) g
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, NatTrans.id_app] at hf hg
  have h' := congrArg
    (fun t => (e m₀ n m).hom ≫ ((Composite.rightUnit M).functor.functor.obj m₀).map t) h
  have ha := (cancel_mono (e m₀ n m').hom).1 (hf.trans (h'.trans hg.symm))
  have hi : ∀ {x y : M.carrier} (t : x ⟶ y),
      a'.toFunctor.map (a.toFunctor.map t) ≫ i.hom.1.app y = i.hom.1.app x ≫ t :=
    fun t => i.hom.1.naturality t
  have : IsIso (i.hom.1.app (q ⊙ₗ m)) :=
    ⟨i.inv.1.app (q ⊙ₗ m), congrArg (fun η => η.1.app (q ⊙ₗ m)) i.hom_inv_id,
      congrArg (fun η => η.1.app (q ⊙ₗ m)) i.inv_hom_id⟩
  exact (@cancel_epi _ _ _ _ _ (i.hom.1.app (q ⊙ₗ m)) inferInstance _ _).1 ((hi _).symm.trans
    ((congrArg (fun t => a'.toFunctor.map t ≫ _) ha).trans (hi _)))

include cP cQ in
/-- Transformations between the left actions of central objects come from the centre. -/
theorem exists_actCenterMap {z z' : Center C.carrier}
    (η : M.actCenterObj z ⟶ M.actCenterObj z') : ∃ f : z ⟶ z', M.actCenterMap f = η := by
  obtain ⟨n, hn⟩ := exists_faithful_left cP cQ
  obtain ⟨γ, hγ⟩ := (cP.isInducedIso_actCenter z).exists_hom (cP.isInducedIso_actCenter z') η
    (𝟙 (𝟙 N))
  obtain ⟨f, hf⟩ := exists_actCenterMap_regular γ
  refine ⟨f, TensorCat.BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => hn.map_injective ?_))⟩
  refine (cancel_epi (cP.actCenterComparison z m n).hom).1 ?_
  refine Eq.trans (μₗ_naturality_left (cP.functor.functor.flip.obj n) f.f m).symm ?_
  refine (congrArg (fun t => t.1.app ((cP.functor.functor.obj m).obj n) ≫
    (cP.actCenterComparison z' m n).hom) hf).trans ((hγ m n).trans ?_)
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.comp_id _))

include cP cQ in
/-- Transformations between the right actions of central objects come from the centre. -/
theorem exists_actCenterRightMap {w w' : Center D.carrier}
    (η : M.actCenterRightObj w ⟶ M.actCenterRightObj w') :
    ∃ f : w ⟶ w', M.actCenterRightMap f = η := by
  obtain ⟨n, hn⟩ := exists_faithful_right cP cQ
  obtain ⟨γ, hγ⟩ := (cQ.isInducedIso_actCenterRight w).exists_hom
    (cQ.isInducedIso_actCenterRight w') (𝟙 (𝟙 N)) η
  obtain ⟨f, hf⟩ := exists_actCenterRightMap_regular γ
  refine ⟨f, TensorCat.BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => hn.map_injective ?_))⟩
  refine (cancel_epi (cQ.actCenterRightComparison w n m).hom).1 ?_
  refine Eq.trans (μᵣ_naturality_right (cQ.functor.functor.obj n) m f.f).symm ?_
  refine (congrArg (fun t => t.1.app ((cQ.functor.functor.obj n).obj m) ≫
    (cQ.actCenterRightComparison w' n m).hom) hf).trans ((hγ n m).trans ?_)
  exact congrArg (_ ≫ ·) (cQ.map_id_app_comp _)

include cP in
/-- A morphism of the centre of `C` is determined by its action on `M`. -/
theorem actCenterMap_injective {z z' : Center C.carrier} {f g : z ⟶ z'}
    (h : M.actCenterMap f = M.actCenterMap g) : f = g := by
  obtain ⟨m, n, π₀, hπ⟩ := cP.isRelativeDeligneProduct.exists_epi D.rigid
    M.rightAction_bilinear N.leftAction_bilinear (𝟙_ C.carrier)
  let q : C.carrier := (cP.functor.functor.obj m).obj n
  let π : q ⟶ 𝟙_ C.carrier := π₀
  have : Epi π := hπ
  refine Center.ext _ _ (eq_of_actionHomLeft (regular C) π ?_)
  have h' : ∀ e : z ⟶ z', e.f ▷ q ≫ μₗ (cP.functor.functor.flip.obj n) z'.1 m =
      μₗ (cP.functor.functor.flip.obj n) z.1 m ≫
        (cP.functor.functor.map ((M.actCenterMap e).1.app m)).app n :=
    fun e => μₗ_naturality_left (cP.functor.functor.flip.obj n) e.f m
  have := (h' f).trans ((congrArg (fun t => _ ≫ (cP.functor.functor.map (t.1.app m)).app n)
    h).trans (h' g).symm)
  exact (cancel_mono (Functor.LeftLinear.μₗIso (cP.functor.functor.flip.obj n) z'.1 m).hom).1 this

include cQ in
/-- A morphism of the centre of `D` is determined by its action on `M`. -/
theorem actCenterRightMap_injective {w w' : Center D.carrier} {f g : w ⟶ w'}
    (h : M.actCenterRightMap f = M.actCenterRightMap g) : f = g := by
  obtain ⟨n, m, π₀, hπ⟩ := cQ.isRelativeDeligneProduct.exists_epi C.rigid
    N.rightAction_bilinear M.leftAction_bilinear (𝟙_ D.carrier)
  let q : D.carrier := (cQ.functor.functor.obj n).obj m
  let π : q ⟶ 𝟙_ D.carrier := π₀
  have : Epi π := hπ
  refine Center.ext _ _ (eq_of_actionHomRight (regular D) π ?_)
  have h' : ∀ e : w ⟶ w', q ◁ e.f ≫ μᵣ (cQ.functor.functor.obj n) m w'.1 =
      μᵣ (cQ.functor.functor.obj n) m w.1 ≫
        (cQ.functor.functor.obj n).map ((M.actCenterRightMap e).1.app m) :=
    fun e => μᵣ_naturality_right (cQ.functor.functor.obj n) m e.f
  have := (h' f).trans ((congrArg (fun t => _ ≫ (cQ.functor.functor.obj n).map (t.1.app m))
    h).trans (h' g).symm)
  exact (cancel_mono (Functor.RightLinear.μᵣIso (cQ.functor.functor.obj n) m w'.1).hom).1 this

include cP cQ in
/-- Every bimodule endofunctor of `M` is `z ⊙ₗ -` for a central object `z` of `C`. -/
theorem exists_actCenterObj_iso (F : M ⟶ M) :
    ∃ z : Center C.carrier, Nonempty (M.actCenterObj z ≅ F) := by
  obtain ⟨a, a', ha, -, ⟨j⟩⟩ := Composite.exists_isAssociator cP (Composite.leftUnit M) cQ
    (Composite.rightUnit M)
  obtain ⟨G, hG⟩ := cP.isRelativeDeligneProduct.exists_isInducedFunctor
    (regular C).isFiniteAbelian.abelian cP.isBimoduleBalanced cP.isBimoduleBalanced
    (regular C).leftAction_bilinear.1 (regular C).rightAction_bilinear.1
    (regular C).leftAction_bilinear.1 (regular C).rightAction_bilinear.1 F (𝟙 N)
  obtain ⟨z, ⟨e⟩⟩ := exists_iso_actCenterObj_regular G
  obtain ⟨t⟩ := ha.nonempty_iso_comp ha (F := F) (G := 𝟙 N) (H := 𝟙 M)
    (IsInducedFunctor.of_iso e hG) ⟨_, (Composite.leftUnit M).isInducedIso_actCenter z⟩
    (isInducedFunctor_id cQ.functor) (isInduced_rightUnit F)
  exact ⟨z, ⟨(Bicategory.leftUnitor _).symm ≪≫ Bicategory.whiskerRightIso j.symm _ ≪≫
    Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso a' ((M.actCenterBraidIso z a).symm ≪≫ t) ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso j _ ≪≫
    Bicategory.leftUnitor _⟩⟩

include cP cQ in
/-- Every bimodule endofunctor of `M` is `- ⊙ᵣ w` for a central object `w` of `D`. -/
theorem exists_actCenterRightObj_iso (F : M ⟶ M) :
    ∃ w : Center D.carrier, Nonempty (M.actCenterRightObj w ≅ F) := by
  obtain ⟨a, a', ha, ⟨i⟩, -⟩ := Composite.exists_isAssociator cP (Composite.leftUnit M) cQ
    (Composite.rightUnit M)
  obtain ⟨G, hG⟩ := cQ.isRelativeDeligneProduct.exists_isInducedFunctor
    (regular D).isFiniteAbelian.abelian cQ.isBimoduleBalanced cQ.isBimoduleBalanced
    (regular D).leftAction_bilinear.1 (regular D).rightAction_bilinear.1
    (regular D).leftAction_bilinear.1 (regular D).rightAction_bilinear.1 (𝟙 N) F
  obtain ⟨w, ⟨e⟩⟩ := exists_iso_actCenterObj_regular G
  obtain ⟨t⟩ := ha.nonempty_iso_comp ha (F := 𝟙 M) (G := 𝟙 N) (H := F)
    (isInducedFunctor_id cP.functor) (isInduced_leftUnit F)
    (IsInducedFunctor.of_iso (e ≪≫ regularActCenterIso D w) hG)
    ⟨_, (Composite.rightUnit M).isInducedIso_actCenterRight w⟩
  exact ⟨w, ⟨(Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso _ i.symm ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (M.actCenterRightBraidIso w a ≪≫ t.symm) a' ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ i ≪≫
    Bicategory.rightUnitor _⟩⟩

include cP cQ in
/-- **The centre of `C` is the category of bimodule endofunctors of an invertible bimodule
category**, by `z ↦ z ⊙ₗ -`. -/
theorem isEquivalence_leftCentreFunctor :
    (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence where
  faithful := ⟨fun h => actCenterMap_injective cP h⟩
  full := ⟨fun η => exists_actCenterMap cP cQ η⟩
  essSurj := ⟨fun F => exists_actCenterObj_iso cP cQ F⟩

include cP cQ in
/-- **The centre of `D` is the category of bimodule endofunctors of an invertible bimodule
category**, by `w ↦ - ⊙ᵣ w`. -/
theorem isEquivalence_rightCentreFunctor :
    (M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat).IsEquivalence where
  faithful := ⟨fun h => actCenterRightMap_injective cQ h⟩
  full := ⟨fun η => exists_actCenterRightMap cP cQ η⟩
  essSurj := ⟨fun F => exists_actCenterRightObj_iso cP cQ F⟩

end Invertible

end Published5.InvertibleCentre
