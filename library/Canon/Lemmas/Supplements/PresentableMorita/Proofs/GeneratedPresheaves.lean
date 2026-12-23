import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FreeCocompletion

/-!
# Free cocompletions are generated under colimits

## Main result

* `Supplements.IsFreeCocompletion.mem_smallColimitClosure`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open CobordismGeneral.Localisation

namespace Supplements

/-- **Every object of a free cocompletion is a colimit of colimits of objects of the category.** -/
theorem IsFreeCocompletion.mem_smallColimitClosure {C X : SSet.{u}} [Quasicategory X] {j : C ⟶ X}
    (hj : IsFreeCocompletion.{w} j) (hX : HasSmallColimits.{w} X) (x : X _⦋0⦌) :
    x ∈ Generation.smallColimitClosure.{w} X (Set.range (j.app (op ⦋0⦌))) := by
  let P := Generation.smallColimitClosure.{w} X (Set.range (j.app (op ⦋0⦌)))
  have hP : IsClosedUnderSmallColimits.{w} X P :=
    Generation.isClosedUnderSmallColimits_smallColimitClosure
  have := InfinityCat.quasicategory_fullSubcomplex P
  let i := (InfinityCat.fullSubcomplex X P).ι
  have hE : HasSmallColimits.{w} (InfinityCat.fullSubcomplex X P : SSet.{u}) := fun K hK p =>
    (hP.exists_isColimitCocone hX K hK p).imp fun _ h => h.1
  have hi : SSet.PreservesSmallColimits.{w} i := hP.preservesSmallColimits_ι hX
  obtain ⟨j', hj'⟩ := (isFullInclusion_infinityCat_fullSubcomplex P).exists_lift j fun v =>
    ⟨⟨j.app _ v, (vertex_mem_fullSubcomplex_iff _).2
      (Generation.subset_smallColimitClosure ⟨v, rfl⟩)⟩, rfl⟩
  obtain ⟨F, hF, eF⟩ := hj.exists_extension hE j'
  have e : NatEquiv (F ≫ i) (𝟙 X) := hj.natEquiv_of_comp hX
    (PresentableObj.preservesSmallColimits_comp hF hi)
    (PresentableObj.preservesSmallColimits_id X) (by
      have h := natEquiv_comp_right eF i
      rwa [hj', Category.assoc, ← Category.comp_id j, Category.assoc, Category.id_comp] at h)
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_of_natEquiv e
  exact Generation.isReplete_smallColimitClosure (MapEdge.component H h₀ h₁ x)
    (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))) rfl (hH x))
    ((vertex_mem_fullSubcomplex_iff _).1 (F.app _ x).2)

end Supplements
