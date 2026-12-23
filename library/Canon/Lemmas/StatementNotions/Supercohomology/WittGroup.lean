import Canon.Lemmas.StatementNotions.Supercohomology.ComponentCopies
import Canon.Lemmas.StatementNotions.Supercohomology.WittComparison
import Canon.Lemmas.StatementNotions.Supercohomology.WittComponents
import Mathlib.SetTheory.Cardinal.Free

/-!
# A group structure on the classes of maps to the Witt space

If all components of a superspace are copies of `Σ⁴SH`, then the classes of maps to it are the
values of a functor to abelian groups.

## Main definitions

* `StatementNotions.copyClasses`: the functor, for a group structure on the set of components.

## Main results

* `StatementNotions.nonempty_copyClasses_iso`: its elements are the classes of maps.
* `StatementNotions.exists_copyClasses_iso`: the functor for the Witt space.
* `StatementNotions.exists_addCommGroup_witt`: the classes of maps to the Witt space form groups.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

open HigherFusion WittContext

namespace StatementNotions

/-- The functor to abelian groups whose elements on a superspace `X` are a map from the components
of `X` to a group `A` and a supercohomology class of `X`. -/
noncomputable def copyClasses (A : Type 1) [AddCommGroup A] :
    Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1} where
  obj X := .of ((SSet.π₀ (Superspace.lift.obj X.unop).X → A) × supercohomologyFour.obj X)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.prodMap
    (.mk' (· ∘ SSet.mapπ₀ (Superspace.lift.map f.unop).hom) fun _ _ => rfl)
    (supercohomologyFour.map f).hom)
  map_id X := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Prod.ext
    (funext fun c => congrArg x.1 (SSet.mapπ₀_id_apply c))
    (congrArg (fun m => m.hom x.2) (supercohomologyFour.map_id X)))
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Prod.ext
    (funext fun c => congrArg x.1 (SSet.mapπ₀_comp_apply (Superspace.lift.map g.unop).hom
      (Superspace.lift.map f.unop).hom c))
    (congrArg (fun m => m.hom x.2) (supercohomologyFour.map_comp f g)))

/-- The classes of maps to a superspace whose components are copies of `Σ⁴SH` are the values of this
functor. -/
theorem nonempty_copyClasses_iso {K : Superspace.{1}} [SSet.KanComplex K.X]
    [AddCommGroup (SSet.π₀ K.X)] (hK : ∀ c : SSet.π₀ K.X,
      (Superspace.lift.obj supercohomologySpace).AreEquivalent (K.component c)) :
    Nonempty (copyClasses (SSet.π₀ K.X) ⋙ forget _ ≅
      Superspace.lift.op ⋙ FurtherProofs.mapClasses K) := by
  have : SSet.KanComplex (Superspace.lift.obj supercohomologySpace).X :=
    CobordismGeneral.Localisation.kanComplex_ulift supercohomologySpace.X
  obtain ⟨e, he⟩ := Superspace.exists_equiv_lift supercohomologySpace
  choose e' he' using fun c => FurtherProofs.exists_equiv_mapSpace_of_eqvGen (hK c)
  refine ⟨NatIso.ofComponents (fun X => (((Equiv.refl _).prodCongr (e X.unop)).trans
    (.ofBijective _ (Superspace.bijective_ofCopies e' _))).toIso) fun {X Y} f => ?_⟩
  ext x
  refine Eq.trans ?_ (Superspace.ofCopies_pre (fun c {P Q} f a => he' c f a)
    (Superspace.lift.map f.unop) (x.1, e X.unop x.2))
  exact congrArg (fun b => Superspace.ofCopies e' _ (x.1 ∘ _, b)) (he f.unop x.2)

/-- The classes of maps to the Witt space are the values of such a functor. -/
theorem exists_copyClasses_iso {K : Superspace.{1}} [SSet.KanComplex K.X]
    (hK : (witt ℂ).AreEquivalent K) : ∃ _ : AddCommGroup (SSet.π₀ K.X),
      Nonempty (copyClasses (SSet.π₀ K.X) ⋙ forget _ ≅
        Superspace.lift.op ⋙ FurtherProofs.mapClasses K) := by
  obtain ⟨h₁, h₂⟩ := hK.exists_component
  have : Nonempty (SSet.π₀ K.X) :=
    ⟨(h₁ (component (Delooping.context (ComplementaryLemmas.SuperFusion.smallSuper ℂ)))).choose⟩
  obtain ⟨_⟩ := nonempty_commRing (SSet.π₀ K.X)
  refine ⟨inferInstance, nonempty_copyClasses_iso fun d => ?_⟩
  obtain ⟨c, hc⟩ := h₂ d
  exact (areEquivalent_supercohomologySpace_wittCover.trans _ _ _
    (areEquivalent_wittCover_component c)).trans _ _ _ hc

/-- **The classes of maps to the Witt space** are the values of a functor to abelian groups. -/
theorem exists_addCommGroup_witt {K : Superspace.{1}} [SSet.KanComplex K.X]
    (hK : (witt ℂ).AreEquivalent K) : ∃ h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1},
      Nonempty (h ⋙ forget _ ≅ Superspace.lift.op ⋙ FurtherProofs.mapClasses K) :=
  let ⟨_, hi⟩ := exists_copyClasses_iso hK
  ⟨_, hi⟩

end StatementNotions
