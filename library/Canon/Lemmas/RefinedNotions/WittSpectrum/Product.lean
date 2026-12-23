import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.RefinedNotions.WittSpectrum.Basic

/-!
# Extensions of supercohomology with a given lowest group

For every abelian group `A` there is an extension of supercohomology whose lowest homotopy group is
`A`.  Its space is the product of `A` with `Σ⁴SH`, and its classes on a superspace are pairs of a
function from the path components to `A` and a class of supercohomology.

## Main definition

* `RefinedNotions.splitExtension A`: this extension.

## Main results

* `RefinedNotions.exists_lowestGroup_addEquiv`: its lowest group is `A`.
* `RefinedNotions.forgetAction_splitExtension_surjective`: this group comes from the equivariant
  cohomology of the point.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherFusion StatementNotions FiniteSupergroup

namespace RefinedNotions

variable (A : Type)

/-- The product of a set `A` with the superspace `Σ⁴SH`; fermion parity does not act on `A`. -/
noncomputable def splitSpace : Superspace.{0} where
  X := discrete.obj A ⊗ supercohomologySpace.X
  mod :=
    { smul :=
        { app := fun n => ↾fun p => (p.2.1, smulApp BZTwo.{0}.X supercohomologySpace.X p.1 p.2.2)
          naturality := fun n m θ => by
            ext p
            exact Prod.ext rfl (map_smulApp BZTwo.X supercohomologySpace.X θ p.1 p.2.2).symm }
      one_smul := by
        refine NatTrans.ext (funext fun n => ?_)
        ext p
        exact congrArg (Prod.mk p.2.1) (oneApp_smulApp BZTwo.X supercohomologySpace.X p.2.2)
      mul_smul := by
        refine NatTrans.ext (funext fun n => ?_)
        ext p
        exact congrArg (Prod.mk p.2.1)
          (mulApp_smulApp BZTwo.X supercohomologySpace.X p.1.1 p.1.2 p.2.2) }

instance : SSet.KanComplex (splitSpace A).X :=
  kanComplex_tensor (discrete.obj A) supercohomologySpace.X

/-- The projection of the product to `Σ⁴SH`. -/
noncomputable def splitSnd : splitSpace A ⟶ supercohomologySpace :=
  { hom := snd _ _
    isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ => rfl }

variable {A} {X : Superspace.{0}}

/-- Fermion parity preserves path components. -/
theorem discreteHomEquiv_symm_smulApp (g : SSet.π₀ X.X → A) {n : SimplexCategoryᵒᵖ}
    (z : BZTwo.{0}.X.obj n) (x : X.X.obj n) : (discreteHomEquiv.symm g).app n
      (smulApp BZTwo.X X.X z x) = (discreteHomEquiv.symm g).app n x := by
  refine congrArg (fun v => g (SSet.π₀.mk v)) ((map_smulApp BZTwo.X X.X _ z x).trans ?_)
  rw [eq_oneApp (BZTwo.X.map _ z), oneApp_smulApp]

/-- Maps to `Σ⁴SH` together with a function on path components. -/
noncomputable def pairWith (g : SSet.π₀ X.X → A) :
    Superspace.mapSpace X supercohomologySpace ⟶ Superspace.mapSpace X (splitSpace A) where
  app n := ↾fun a => ⟨{
      app := fun c b => ↾fun p => ((discreteHomEquiv.symm g).app c p.2, a.1.app c b p)
      naturality := fun {c d} θ b => by
        ext p
        exact Prod.ext (discrete_app_map _ θ p.2) (congrArg (fun f => f p) (a.1.naturality θ b)) },
    fun c b z p => Prod.ext (discreteHomEquiv_symm_smulApp g z p.2) (a.2 c b z p)⟩

/-- The value in `A` of a map to the product on a vertex. -/
noncomputable def valueAt (x : X.X _⦋0⦌) : Superspace.mapSpace X (splitSpace A) ⟶ discrete.obj A :=
  let _ := tensorModObj BZTwo.{0}.X (homotopyFixedPoints.universalSpace BZTwo.{0}.X) X.X
  (equivariantHom BZTwo.{0}.X (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X)
    (splitSpace A).X).ι ≫ ihomEvalAt _ _ (fun _ => oneApp BZTwo.X _, x) ≫ fst _ _

/-- The value of a pair is that of the function. -/
theorem valueAt_pairWith (g : SSet.π₀ X.X → A) (x : X.X _⦋0⦌)
    (a : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    (valueAt x).app _ ((pairWith g).app _ a) = g (SSet.π₀.mk x) :=
  (discrete_app_map (discreteHomEquiv.symm g) _ x).trans
    (congrFun (discreteHomEquiv.apply_symm_apply g) (SSet.π₀.mk x))

/-- The value in `A` of a map to the product depends on the simplex of `X` alone. -/
theorem fst_app_eq (a : (Superspace.mapSpace X (splitSpace A)) _⦋0⦌) {c : SimplexCategoryᵒᵖ}
    (b : op ⦋0⦌ ⟶ c) {p q : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c}
    (h : p.2 = q.2) : (a.1.app c b p).1 = (a.1.app c b q).1 := by
  let w : c ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ c.unop 0).op
  have hw (r) : (a.1.app c b r).1 = (a.1.app (op ⦋0⦌) (b ≫ w)
      ((homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).map w r)).1 :=
    congrArg Prod.fst (ihom_app_map a.1 b w r).symm
  rw [hw, hw]
  refine congrArg (fun r => (a.1.app (op ⦋0⦌) (b ≫ w) r).1) (Prod.ext (funext fun i => ?_) ?_)
  · exact (eq_oneApp _).trans (eq_oneApp _).symm
  · exact congrArg (X.X.map w) h

/-- Every map to the product is a pair. -/
theorem exists_pairWith_eq (a : (Superspace.mapSpace X (splitSpace A)) _⦋0⦌) :
    ∃ g b, (pairWith g).app _ b = a := by
  let φ : X.X ⟶ discrete.obj A :=
    { app := fun c => ↾fun x => (a.1.app c (c.unop.const ⦋0⦌ 0).op (fun _ => oneApp BZTwo.X c, x)).1
      naturality := fun c d θ => by
        ext x
        have hb : (d.unop.const ⦋0⦌ 0).op = (c.unop.const ⦋0⦌ 0).op ≫ θ :=
          Quiver.Hom.unop_inj (Subsingleton.elim _ _)
        change (a.1.app d _ (fun _ => oneApp BZTwo.X d, X.X.map θ x)).1 =
          (a.1.app c _ (fun _ => oneApp BZTwo.X c, x)).1
        rw [hb]
        exact (fst_app_eq a _ rfl).trans
          (congrArg Prod.fst (ihom_app_map a.1 _ θ (fun _ => oneApp BZTwo.X c, x))) }
  refine ⟨discreteHomEquiv φ, (Superspace.mapSpacePost X (splitSnd A)).app _ a, ?_⟩
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  refine Prod.ext ?_ rfl
  refine (congrArg (fun ψ : X.X ⟶ discrete.obj A => ψ.app c p.2)
    (discreteHomEquiv.symm_apply_apply φ)).trans ?_
  obtain rfl : b = (c.unop.const ⦋0⦌ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact fst_app_eq a _ rfl

variable (A X)

/-- Homotopy classes of maps to the product are pairs of a function on path components and a class
of supercohomology. -/
noncomputable def splitEquiv : (SSet.π₀ X.X → A) × supercohomologyFour.obj (op X) ≃
    SSet.π₀ (Superspace.mapSpace X (splitSpace A)) :=
  .ofBijective (fun p => SSet.mapπ₀ (pairWith p.1) p.2) <| by
    refine ⟨fun p q h => Prod.ext (funext fun x => ?_) ?_, fun a => ?_⟩
    · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
      obtain ⟨p, a⟩ := p
      obtain ⟨q, b⟩ := q
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
      have h' := congrArg (discreteHomEquiv (valueAt x)) h
      exact (valueAt_pairWith p x a).symm.trans (h'.trans (valueAt_pairWith q x b))
    · have e (r : (SSet.π₀ X.X → A) × supercohomologyFour.obj (op X)) :
          SSet.mapπ₀ (Superspace.mapSpacePost X (splitSnd A)) (SSet.mapπ₀ (pairWith r.1) r.2) =
            r.2 :=
        (SSet.mapπ₀_comp_apply _ _ _).symm.trans (SSet.mapπ₀_id_apply r.2)
      exact (e p).symm.trans
        ((congrArg (SSet.mapπ₀ (Superspace.mapSpacePost X (splitSnd A))) h).trans (e q))
    · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨g, b, rfl⟩ := exists_pairWith_eq a
      exact ⟨(g, SSet.π₀.mk b), rfl⟩

variable [AddCommGroup A]

/-- The groups of functions from path components to `A` with classes of supercohomology. -/
noncomputable def splitCohomology : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj X := .of ((SSet.π₀ X.unop.X → A) × supercohomologyFour.obj X)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.prodMap
    { toFun := fun g x => g (SSet.mapπ₀ f.unop.hom x)
      map_zero' := rfl
      map_add' := fun _ _ => rfl } (supercohomologyFour.map f).hom)
  map_id X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun ⟨g, a⟩ => ?_)
    exact Prod.ext (funext fun x => congrArg g (SSet.mapπ₀_id_apply x))
      (ConcreteCategory.congr_hom (supercohomologyFour.map_id X) a)
  map_comp f f' := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun ⟨g, a⟩ => ?_)
    exact Prod.ext (funext fun x => congrArg g (SSet.mapπ₀_comp_apply f'.unop.hom f.unop.hom x))
      (ConcreteCategory.congr_hom (supercohomologyFour.map_comp f f') a)

/-- The inclusion of `Σ⁴SH` over the zero of `A`. -/
noncomputable def splitIncl : supercohomologySpace ⟶ splitSpace A :=
  { hom := lift (discreteHomEquiv.symm fun _ => 0) (𝟙 _)
    isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ => rfl }

/-- The extension of supercohomology by the group `A` whose space is a product. -/
noncomputable def splitExtension : SupercohomologyExtension where
  space := splitSpace A
  kanComplex := inferInstance
  cohomology := splitCohomology A
  classes := NatIso.ofComponents (fun X => (splitEquiv A X.unop).toIso) fun {X Y} f => by
    ext ⟨g, a⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    refine congrArg SSet.π₀.mk
      (Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_)))
    ext p
    refine Prod.ext ?_ rfl
    exact congrArg (fun v => g (SSet.π₀.mk v)) (NatTrans.naturality_apply f.unop.hom _ p.2)
  incl := splitIncl A
  inclClass := { app := fun X => AddCommGrpCat.ofHom (AddMonoidHom.inr _ _) }
  classes_inclClass X a := by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    rfl
  isWeakEquivalence_incl := by
    let i := liftFull (splitIncl A).hom (app_mem_reached (splitIncl A).hom)
    have hi (n : SimplexCategoryᵒᵖ) : IsIso (i.app n) := by
      refine (isIso_iff_bijective _).2 ⟨fun x y h => congrArg (fun z => z.1.2) h,
        fun ⟨⟨a, y⟩, h⟩ => ?_⟩
      obtain ⟨y', h'⟩ := h (SimplexCategory.const ⦋0⦌ n.unop 0)
      obtain rfl : (0 : A) = a := congrArg (discreteHomEquiv (fst _ _)) h'
      exact ⟨y, rfl⟩
    have := NatIso.isIso_of_isIso_app i
    exact isWeakEquivalence_of_isIso i

/-- Supercohomology of the free orbit is trivial. -/
theorem subsingleton_supercohomologyFour_fermionParity :
    Subsingleton (supercohomologyFour.obj (op (classifyingSuperspace fermionParity))) := by
  let o := freeOrbitUnits (parityInvolution fermionParity) rfl
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := o.mapπ₀_orbitMap_surjective a
  obtain ⟨b, rfl⟩ := o.mapπ₀_orbitMap_surjective b
  induction a with | mk x
  induction b with | mk y
  obtain ⟨d, h1, h0⟩ := exists_edge_supercohomologySpace x y
  exact congrArg _ (SSet.π₀.sound (SSet.Edge.mk d h1 h0))

/-- **Every abelian group is the lowest homotopy group of an extension of supercohomology**: for the
product the group is `A`, by the value of a class on the vertex of the free orbit. -/
theorem exists_lowestGroup_addEquiv :
    ∃ e : (splitExtension A).LowestGroup ≃+ A, ∀ (g : _ → A) a x, e (g, a) = g (SSet.π₀.mk x) := by
  have := subsingleton_supercohomologyFour_fermionParity
  let v : (classifyingSuperspace fermionParity).X _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star ℤˣ)
  have hv (x : (classifyingSuperspace fermionParity).X _⦋0⦌) : v = x :=
    ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _)
  refine ⟨AddEquiv.mk' (.ofBijective (fun p => p.1 (SSet.π₀.mk v)) ⟨fun p q h => ?_, fun a => ?_⟩)
    fun _ _ => rfl, fun g a x => congrArg (fun x => g (SSet.π₀.mk x)) (hv x)⟩
  · refine Prod.ext (funext fun x => ?_) (Subsingleton.elim _ _)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain rfl := hv x
    exact h
  · exact ⟨(fun _ => a, 0), rfl⟩

/-- The lowest group of the product comes from the equivariant cohomology of the point. -/
theorem forgetAction_splitExtension_surjective :
    Function.Surjective (splitExtension A).forgetAction := by
  obtain ⟨e, he⟩ := exists_lowestGroup_addEquiv A
  exact fun x => ⟨(fun _ => e x, 0), e.injective
    (he _ _ (ComposableArrows.mk₀ (SingleObj.star ℤˣ)))⟩

end RefinedNotions
