import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.SheafHomology
import Canon.Lemmas.WeightDuality.SheafScalars

/-!
# Maps between complexes of sheaves and scalars

Let `B` be an algebra over `A`. The maps from the restriction of scalars of a complex `M` to a
complex `L` of sheaves of `A`-modules are the maps from `M` to the coextension of scalars of `L`.

## Main definitions

* `WeightDuality.homScalarIso`: the isomorphism of the complexes of these maps.
-/

open CategoryTheory Opposite CochainComplex.HomComplex WebsterWilliamson
open ModuleCat.RestrictionCoextensionAdj

noncomputable section

namespace WeightDuality

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

section

variable {D : Type*} [Category* D] {M : D ⥤ ModuleCat.{0} B} {N : D ⥤ ModuleCat.{0} A}

/-- The maps from a restriction of scalars to `N` are the maps to the coextension of scalars of
`N`. -/
def scalarEquiv (M : D ⥤ ModuleCat.{0} B) (N : D ⥤ ModuleCat.{0} A) :
    (M ⟶ N ⋙ ModuleCat.coextendScalars (algebraMap A B)) ≃+
      (M ⋙ ModuleCat.restrictScalars (algebraMap A B) ⟶ N) where
  toFun f :=
    { app U := HomEquiv.toRestriction _ (f.app U)
      naturality _ V g := ModuleCat.hom_ext (LinearMap.ext fun m ↦
        congrArg (fun a : (ModuleCat.coextendScalars _).obj (N.obj V) ↦ a (1 : B))
          congr($(f.naturality g) m)) }
  invFun f :=
    { app U := HomEquiv.fromRestriction _ (f.app U)
      naturality U V g := ModuleCat.hom_ext (LinearMap.ext fun m ↦
        ModuleCat.CoextendScalars.ext (LinearMap.ext fun b : B ↦
          (congrArg (f.app V) ((M.map g).hom.map_smul b m).symm).trans
            congr($(f.naturality g) (b • m : M.obj U)))) }
  left_inv f := NatTrans.ext (funext fun U ↦
    ((ModuleCat.restrictCoextendScalarsAdj _).homEquiv _ _).right_inv (f.app U))
  right_inv f := NatTrans.ext (funext fun U ↦
    ((ModuleCat.restrictCoextendScalarsAdj _).homEquiv _ _).left_inv (f.app U))
  map_add' _ _ := rfl

theorem scalarEquiv_smul (a : A) (f : M ⟶ N ⋙ ModuleCat.coextendScalars (algebraMap A B)) :
    scalarEquiv M N (algebraMap A B a • f) = a • scalarEquiv M N f :=
  NatTrans.ext (funext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (congrArg (fun g : (ModuleCat.coextendScalars _).obj (N.obj U) ↦ g (1 : B))
      ((f.app U).hom.map_smul (algebraMap A B a) x).symm).trans
        ((HomEquiv.toRestriction _ (f.app U)).hom.map_smul a x)))

end

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  {M M' : CochainComplex (Sheaf J (ModuleCat.{0} B)) ℤ}
  {L L' : CochainComplex (Sheaf J (ModuleCat.{0} A)) ℤ} {X Y : C} {n m : ℤ}

variable (M L X n) in
/-- The maps between the restrictions of complexes. -/
def scalarCochain : Cochain (restrictedComplex M X)
      (restrictedComplex (((coextendSheafScalars J A B).mapHomologicalComplex _).obj L) X) n ≃+
    Cochain (restrictedComplex (((restrictSheafScalars J A B).mapHomologicalComplex _).obj M) X)
      (restrictedComplex L X) n :=
  AddEquiv.piCongrRight fun T ↦
    scalarEquiv ((Over.forget X).op ⋙ (M.X T.p).obj) ((Over.forget X).op ⋙ (L.X T.q).obj)

theorem scalarCochain_cochainMap (a : M' ⟶ M) (b : L ⟶ L') (z) :
    scalarCochain M' L' X n (cochainMap B (restrictedMap a X)
        (restrictedMap (((coextendSheafScalars J A B).mapHomologicalComplex _).map b) X) n z) =
      cochainMap A (restrictedMap (((restrictSheafScalars J A B).mapHomologicalComplex _).map a) X)
        (restrictedMap b X) n (scalarCochain M L X n z) := by
  ext p q h : 1
  refine Eq.trans ?_ (cochainMap_v A _ _ _ p q h).symm
  exact congrArg (scalarEquiv ((Over.forget X).op ⋙ (M'.X p).obj)
    ((Over.forget X).op ⋙ (L'.X q).obj)) (cochainMap_v B (restrictedMap a X)
      (restrictedMap (((coextendSheafScalars J A B).mapHomologicalComplex _).map b) X) z p q h)

theorem scalarCochain_smul (a : A) (z) :
    scalarCochain M L X n (algebraMap A B a • z) = a • scalarCochain M L X n z := by
  ext p q h : 1
  exact scalarEquiv_smul (M := (Over.forget X).op ⋙ (M.X p).obj)
    (N := (Over.forget X).op ⋙ (L.X q).obj) a (z.v p q h)

theorem scalarCochain_restrict (f : X ⟶ Y) (z) :
    scalarCochain M L X n (restrictCochain f z) = restrictCochain f (scalarCochain M L Y n z) :=
  rfl

theorem scalarCochain_δ (z) :
    scalarCochain M L X m (δ n m z) = δ n m (scalarCochain M L X n z) := by
  by_cases h : n + 1 = m
  · ext p q hpq : 1
    rw [δ_v n m h _ p q hpq _ _ rfl rfl]
    let e := scalarEquiv ((Over.forget X).op ⋙ (M.X p).obj) ((Over.forget X).op ⋙ (L.X q).obj)
    refine (congrArg e (δ_v n m h z p q hpq _ _ rfl rfl)).trans ((e.map_add _ _).trans
      (congrArg₂ (· + ·) rfl ?_))
    rcases Int.units_eq_one_or m.negOnePow with h | h
    · rw [h, one_smul, one_smul]
      rfl
    · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul]
      exact e.map_neg _
  · rw [δ_shape n m h, δ_shape n m h, map_zero]

variable [EssentiallySmall.{0} C]

section

variable {R : Type} [CommRing R] {K K' P P' : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ}

/-- The sections of the complex of maps between two complexes. -/
def homSection (X : Cᵒᵖ) : ((homComplex K P).X n).obj.obj X ≃ₗ[R]
    Cochain (restrictedComplex K X.unop) (restrictedComplex P X.unop) n :=
  Shrink.linearEquiv R _

theorem homSection_map {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : ((homComplex K P).X n).obj.obj X) :
    homSection Y (((homComplex K P).X n).obj.map f x) = restrictCochain f.unop (homSection X x) :=
  (Shrink.linearEquiv R _).apply_symm_apply _

theorem homSection_d (X : Cᵒᵖ) (x : ((homComplex K P).X n).obj.obj X) :
    homSection X (((homComplex K P).d n m).hom.app X x) = δ n m (homSection X x) :=
  (Shrink.linearEquiv R _).apply_symm_apply _

theorem homSection_homComplexMap (a : K' ⟶ K) (b : P ⟶ P') (X : Cᵒᵖ)
    (x : ((homComplex K P).X n).obj.obj X) :
    homSection X (((homComplexMap a b).f n).hom.app X x) =
      cochainMap R (restrictedMap a X.unop) (restrictedMap b X.unop) n (homSection X x) :=
  (Shrink.linearEquiv R _).apply_symm_apply _

end

variable (M L n) in
/-- The sections of the complexes of the maps. -/
def scalarSection (X : Cᵒᵖ) : ((restrictSheafScalars J A B).obj ((homComplex M
      (((coextendSheafScalars J A B).mapHomologicalComplex _).obj L)).X n)).obj.obj X ≃ₗ[A]
    ((homComplex (((restrictSheafScalars J A B).mapHomologicalComplex _).obj M) L).X n).obj.obj X :=
  let e := (homSection (K := M) (P := ((coextendSheafScalars J A B).mapHomologicalComplex _).obj L)
    (n := n) X).toAddEquiv.trans ((scalarCochain M L X.unop n).trans (homSection X).symm.toAddEquiv)
  { e with
    map_smul' a x := (congrArg (fun z ↦ (homSection X).symm (scalarCochain M L X.unop n z))
        ((homSection X).map_smul (algebraMap A B a) x)).trans
      ((congrArg (homSection X).symm (scalarCochain_smul a (homSection X x))).trans
        ((homSection X).symm.map_smul a _)) }

theorem homSection_scalarSection (X : Cᵒᵖ) (x) : homSection X (scalarSection M L n X x) =
    scalarCochain M L X.unop n (homSection X x) :=
  (homSection X).apply_symm_apply _

variable (A B J) in
/-- The maps from the restriction of scalars of `M` to `L` are the maps from `M` to the coextension
of scalars of `L`. -/
def homScalarIso : (𝟭 (CochainComplex (Sheaf J (ModuleCat.{0} B)) ℤ)ᵒᵖ).prod
      ((coextendSheafScalars J A B).mapHomologicalComplex (.up ℤ)) ⋙ homFunctor J B ⋙
        (restrictSheafScalars J A B).mapHomologicalComplex _ ≅
    ((restrictSheafScalars J A B).mapHomologicalComplex _).op.prod (𝟭 _) ⋙ homFunctor J A := by
  refine ((Functor.FullyFaithful.ofFullyFaithful ((sheafToPresheaf J _).mapHomologicalComplex
    _)).whiskeringRight _).preimageIso (presheafComplexIso
      (fun P n X ↦ scalarSection P.1.unop P.2 n X)
        (fun P n X Y f x ↦ (homSection Y).injective ?_)
          (fun P n m X x ↦ (homSection X).injective ?_)
            fun f n X x ↦ (homSection X).injective ?_)
  · refine (homSection_scalarSection Y _).trans (Eq.trans ?_ (homSection_map f _).symm)
    exact (congrArg (scalarCochain _ _ Y.unop n) (homSection_map f x)).trans
      (congrArg (restrictCochain f.unop) (homSection_scalarSection X x).symm)
  · refine (homSection_d X _).trans (Eq.trans ?_ (homSection_scalarSection X _).symm)
    exact (congrArg (δ n m) (homSection_scalarSection X x)).trans ((scalarCochain_δ _).symm.trans
      (congrArg (scalarCochain _ _ X.unop m) (homSection_d X x).symm))
  · refine (homSection_scalarSection X _).trans
      (Eq.trans ?_ (homSection_homComplexMap _ _ X _).symm)
    exact (congrArg (scalarCochain _ _ X.unop n) (homSection_homComplexMap _ _ X x)).trans
      ((scalarCochain_cochainMap _ _ _).trans
        (congrArg (cochainMap A _ _ n) (homSection_scalarSection X x).symm))

end WeightDuality
