import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CoherentPoints
import Canon.Bridge.Proofs.InfinityCat.Presheaves.InitialUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.TwistedArrowInitial
import Canon.Bridge.Proofs.InfinityCat.Representability.SpacesOpposite
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.InfinityCat.CoherentCoproduct
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.InfinityCat.CoherentNerveOp
import Canon.Lemmas.InfinityCat.CoherentOpposite
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.ConstantFamilyCoproducts
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.InfinityCat.PreservesLimitsOp
import Canon.Lemmas.InfinityCat.Representability.SquareExtension
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.InfinityCat.UniversalArrowProducts
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.PresentableTensor.MappingObjects
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.Sifted.ClosedUnderSiftedColimits

/-!
# Spaces have finite products

The product of a finite family of Kan complexes is their product for the enrichment in simplicial
sets, so their coproduct in the opposite simplicial category, whose coherent nerve is the opposite
of the infinity-category of spaces.

See more: Lurie, *Higher topos theory*, Theorem 4.2.4.1.

## Main results

* `InfinityCat.hasFiniteCoproducts_kanComplexNerve_op`.
-/

universe w

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Limits Opposite SSet
open InfinityCat.DiscreteDiagram (sset)
open InfinityCat.SpacesProduct (Kan)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

/-- A discrete simplicial set is the coproduct of points. -/
theorem nonempty_sigma_point_iso_sset (S : Type w) :
    Nonempty ((∐ fun _ : S => (Δ[0] : SSet.{w})) ≅ sset S) := by
  let P : S → SSet.{w} := fun _ => Δ[0]
  let f : ∐ P ⟶ sset S := Limits.Sigma.desc fun s => SSet.const (show (sset S) _⦋0⦌ from s)
  let g : sset S ⟶ ∐ P := DiscreteDiagram.hom fun s =>
    (Sigma.ι P s).app _ (stdSimplex.obj₀Equiv.symm 0)
  refine ⟨⟨f, g, Sigma.hom_ext _ _ fun s => SSet.yonedaEquiv.injective ?_,
    DiscreteDiagram.hom_ext fun s => ?_⟩⟩
  · rw [← Category.assoc, Sigma.ι_desc, const_comp, yonedaEquiv_const, Category.comp_id,
      DiscreteDiagram.hom_app_zero]
    exact congrArg ((Sigma.ι P s).app (op ⦋0⦌))
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  · refine (congrArg (f.app (op ⦋0⦌)) (DiscreteDiagram.hom_app_zero _ s)).trans ?_
    have hs : Sigma.ι P s ≫ f = SSet.const (show (sset S) _⦋0⦌ from s) := Sigma.ι_desc _ _
    exact (congrArg (fun φ : (Δ[0] : SSet.{w}) ⟶ sset S =>
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hs).trans (SSet.const_app_vertex _ _)

/-- Spaces have finite products: the opposite of the infinity-category of spaces has finite
coproducts. -/
theorem hasFiniteCoproducts_kanComplexNerve_op :
    InfinityCat.HasFiniteCoproducts kanComplexNerve.{w}.op := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory kanComplexNerve.{w}.op := JoyalHorn.quasicategory_op
  let i : SimplicialNerve Kan.{w}ᵒᵖ ≅ kanComplexNerve.{w}.op := CoherentNerve.opNerveIso Kan.{w}
  have : Quasicategory (SimplicialNerve Kan.{w}ᵒᵖ) := quasicategory_of_iso i.symm
  intro J _ _ p
  obtain ⟨n, ⟨e⟩⟩ := DiscreteDiagram.exists_iso_sset_fin J
  suffices hB : InfinityCat.HasColimitsOfShape (∐ fun _ : ULift.{w + 1} (Fin n) =>
    (Δ[0] : SSet.{w + 1}))
      kanComplexNerve.{w}.op by
    obtain ⟨i'⟩ := nonempty_sigma_point_iso_sset.{w + 1} (ULift.{w + 1} (Fin n))
    obtain ⟨h, x, hp, hh⟩ := hasColimitsOfShape_of_iso_shape (e.symm ≪≫ i'.symm) hB p
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq h x hp hh.1
    exact ⟨c, IsColimitCocone.sset (by rwa [hc, ha])⟩
  refine HasColimitsOfShape.of_iso i fun q => ?_
  let m : ULift.{w + 1} (Fin n) → Kan.{w}ᵒᵖ := fun s =>
    (SSet.yonedaEquiv (Sigma.ι (fun _ => (Δ[0] : SSet.{w + 1})) s ≫ q)).obj ⟨⟨0⟩⟩
  have hm : ∀ s, Sigma.ι (fun _ => (Δ[0] : SSet.{w + 1})) s ≫ q =
      SSet.const (CoherentNerve.vertexOf (m s)) := fun s => by
    rw [← Equiv.apply_eq_iff_eq SSet.yonedaEquiv, yonedaEquiv_const]
    exact CoherentNerve.eq_vertexOf_obj _
  let X : Fin n → SSet.{w} := fun s => (m ⟨s⟩).unop.obj
  have : ∀ s, KanComplex (X s) := fun s => (m ⟨s⟩).unop.property
  let P : Kan.{w} := ⟨piSSet X, kanComplex_piSSet X⟩
  let inc : ∀ s, m s ⟶ op P := fun s =>
    (ObjectProperty.homMk (piSSetProj (X := X) s.down) : P ⟶ (m s).unop).op
  have hinc : ∀ (y : Kan.{w}ᵒᵖ) (d : SimplexCategoryᵒᵖ), Function.Bijective
      fun (x : (sHom (op P) y).obj d) s =>
        CoherentNerve.sComp (CoherentNerve.constSimplex (inc s) d) x := by
    intro y d
    let evalProj (x : (sHom y.unop P).obj d) (s : Fin n) : (sHom y.unop (m ⟨s⟩).unop).obj d :=
      CoherentNerve.sComp x (CoherentNerve.constSimplex
        (ObjectProperty.homMk (piSSetProj (X := X) s) : P ⟶ (m ⟨s⟩).unop) d)
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · refine Functor.functorHom_ext fun c f => ?_
      ext a
      funext s
      exact congrArg (fun ψ : (sHom y.unop (m ⟨s⟩).unop).obj d => ψ.app c f a)
        (congrFun h ⟨s⟩)
    · refine ⟨(show (sHom y.unop P).obj d from
        { app := fun c f => ↾fun a s => (show (sHom y.unop (m ⟨s⟩).unop).obj d from z ⟨s⟩).app c f a
          naturality := fun {c c'} g f => by
            ext a
            funext s
            exact ConcreteCategory.congr_hom
              ((show (sHom y.unop (m ⟨s⟩).unop).obj d from z ⟨s⟩).naturality g f) a }), ?_⟩
      funext s
      refine Functor.functorHom_ext fun c f => ?_
      ext a
      rfl
  obtain ⟨c, hc⟩ := CoherentNerve.exists_isStronglyInitial_coproduct inc hinc q hm
  obtain ⟨h, x, hp, hx, rfl⟩ := altSlice.exists_eq_coconeVertexOf c
  exact ⟨h, x, hp, (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hp hx).2 hc⟩

end SatakeTheory.RankOne.InfinityCat

end
