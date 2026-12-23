import Canon.Bridge.Proofs.InfinityCat.NerveCone.FibreColimit
import Canon.Lemmas.InfinityCat.CommutativeModules.MembersUnique
import Canon.Lemmas.InfinityCat.Proofs.ColimitFibreTransport
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.RefinedNotions.CommutativeModules.Proofs.Realisations

/-!
# Relative tensor products of modules preserve geometric realisations

Let `q` be a symmetric monoidal infinity-category compatible with colimits of simplicial objects
and `A` a commutative algebra object of it.  The functors between tuples of modules over `A` that
belong to the maps of pointed finite sets, such as the tensor product over `A`, preserve colimits of
simplicial objects (compare Lurie, *Higher algebra*, Corollary 4.4.2.15): simplicial diagrams of
tuples have colimit cones over pointed finite sets, and transport keeps these (Lurie, *Higher topos
theory*, Proposition 4.3.1.10).

## Main results

* `RefinedNotions.preservesColimitsOfShape_of_colimitCones`
* `RefinedNotions.preservesColimitsOfShape_transport_modules`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.NerveCone

namespace RefinedNotions

/-- A functor associated to an edge of the base of a coCartesian fibration preserves colimits of a
shape, if every diagram of this shape in the fibre over its source has a colimit cone over the
fibration that lies in the fibre. -/
theorem preservesColimitsOfShape_of_colimitCones {K D : Type u} [Category.{0} K] [Category.{0} D]
    {X : SSet.{u}} {p : X ⟶ nerve D} (hp : InnerFibration p) {s t : (nerve D) _⦋0⦌} (f : Edge s t)
    {F : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F)
    (hcone : ∀ d : nerve K ⟶ (fibre p s : SSet.{u}),
      ∃ c : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ c = d ≫ (fibre p s).ι ∧
        c ≫ p = SSet.const s ∧ IsColimitOver p c) :
    PreservesColimitsOfShape (nerve K) F := by
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective f
  have : Quasicategory (fibre p (nerveEquiv.symm s) : SSet.{u}) := quasicategory_fibre p _
  have : Quasicategory (fibre p (nerveEquiv.symm t) : SSet.{u}) := quasicategory_fibre p _
  refine preservesColimitsOfShape_of_exists F fun d ↦ ?_
  obtain ⟨c, hcd, hcp, hc⟩ := hcone d
  obtain ⟨c, rfl⟩ : ∃ c', c' ≫ (fibre p _).ι = c :=
    ⟨Subcomplex.lift c (range_le_fibre p _ _ hcp), Subcomplex.lift_ι _ _⟩
  refine ⟨cylinder K ≫ c, c.app _ (rightVertex K 0 0), ?_, ?_, ?_⟩
  · rw [← Category.assoc, ι₀_cylinder]
    exact (cancel_mono (fibre p _).ι).1 ((Category.assoc _ _ _).trans hcd)
  · exact isColimitCocone_of_isColimitOver Limits.terminalIsTerminal _
      (isColimitOver_of_comp_ι hc Limits.terminalIsTerminal (Limits.terminal.from _))
  · simpa using isColimitCocone_comp_of_isColimitOver hc hF

/-- **The functors between tuples of modules preserve geometric realisations**: for a symmetric
monoidal infinity-category compatible with colimits of simplicial objects, transport of modules over
a commutative algebra along a map of pointed finite sets preserves these colimits. -/
theorem preservesColimitsOfShape_transport_modules {C : SSet.{u}} {q : C ⟶ NFin.{u}}
    [IsSymmetricMonoidal q]
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)
    (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) {s t : NFin.{u} _⦋0⦌}
    (f : Edge s t) {F : (fibre (commutativeModulesOver.proj q A) s : SSet.{u}) ⟶
      fibre (commutativeModulesOver.proj q A) t}
    (hF : IsAssociatedFunctor (commutativeModulesOver.proj q A) f F) :
    PreservesColimitsOfShape (NDelta.{u} 1) F := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  refine preservesColimitsOfShape_of_colimitCones (commutativeModulesOver.innerFibration_proj q A)
    f hF fun d ↦ ?_
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨c, hcd, hcp, hc, -⟩ := commutativeModulesOver.exists_colimitCone hq s
    (d ≫ (fibre (commutativeModulesOver.proj q A) _).ι)
    ((Category.assoc _ _ _).trans ((congrArg (d ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)))
  exact ⟨c, hcd, hcp, hc⟩

end RefinedNotions
