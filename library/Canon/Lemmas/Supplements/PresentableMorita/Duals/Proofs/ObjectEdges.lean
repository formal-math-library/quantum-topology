import Canon.Bridge.Proofs.InfinityCat.GeneratorTransport
import Canon.Lemmas.InfinityCat.AssociatedValue
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.InsertionGeneration
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallPoints

/-!
# Objects of small infinity-categories as operations without inputs

Every object of a small infinity-category comes from an operation without inputs, an edge out of the
empty family.  So the operations that insert small objects have their presheaves as values.

## Main results

* `Supplements.exists_edge_of_smallObject`
* `Supplements.PrLModel.exists_isInvertibleEdge_insertion`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat HigherCat
open SSet (Edge ι₀ ι₁)

noncomputable section

namespace Supplements

/-- **Objects are operations without inputs.** -/
theorem exists_edge_of_smallObject {P : SSet.uliftFunctor.{2}.obj CatInftyTimes.{0} ⟶ CatInfty.{1}}
    (hP : P = CatInftyTimes.raise ≫ CatInftyTimes.product) {m : CatInftyTimes.{0} _⦋0⦌}
    (b : (CatInfty.obj (P.app _ ⟨m⟩)).obj _⦋0⦌) :
    ∃ (w : Edge (CoherentNerve.vertexOf CatFamily.empty : CatInftyTimes.{0} _⦋0⦌) m)
      (a : (CatInfty.obj (P.app _ ⟨CoherentNerve.vertexOf CatFamily.empty⟩)).obj _⦋0⦌)
      (ε : Edge ((CatInfty.functor (w.ulift.map P)).hom.app _ a) b), IsInvertibleEdge ε := by
  subst hP
  have : SSet.Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (SSet.Quasicategory (SimplicialNerve CatFamily.{0}))
  have hq (y : CatInfty.{1} _⦋0⦌) : SSet.Quasicategory (CatInfty.obj y).obj :=
    (CatInfty.obj y).property
  have hw : IsCoCartesianFibration smallPointsProj := isCoCartesianFibration_catElementsProj _
  obtain ⟨β, hβ, hF⟩ := catElements.exists_isEquivalence_fibre
    (p := CatInftyTimes.raise.{0} ≫ CatInftyTimes.product)
  obtain ⟨-, hm, B, -, h₂⟩ := hβ m
  obtain ⟨u, hu⟩ := h₂.exists_edge b
  obtain ⟨i, hi, hi'⟩ := exists_isStronglyInitial_pointedFamilies
  have hv : smallPointsProj.app _ (B.app _ b).1 = m := (vertex_mem_fibre_iff _ _ _).1 (B.app _ b).2
  let v : pointedFamilies _⦋0⦌ := ⟨(B.app _ b).1, fun e => by
    obtain rfl : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
    exact isCoCartesianEdge_σ hw.1 _⟩
  obtain ⟨ε⟩ := hi'.nonempty_edge v
  let ε' : Edge i.1 v.1 := ε.map (Straightening.leftPart smallPointsProj).ι
  have hε : IsCoCartesianEdge smallPointsProj ε'.edge :=
    Straightening.isCoCartesianEdge_of_mem ε.edge.2
  let w : Edge (CoherentNerve.vertexOf CatFamily.empty : CatInftyTimes.{0} _⦋0⦌) m :=
    Edge.mk (ε'.map smallPointsProj).edge ((ε'.map smallPointsProj).src_eq.trans hi)
      ((ε'.map smallPointsProj).tgt_eq.trans hv)
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hw w
  let a : (fibre smallPointsProj (CoherentNerve.vertexOf CatFamily.empty) : SSet.{1}) _⦋0⦌ :=
    ⟨i.1, (vertex_mem_fibre_iff _ _ _).2 hi⟩
  have := (hβ m).1
  obtain ⟨j⟩ := hT.nonempty_hoObj_iso hw a hε rfl ε'.src_eq (y := B.app _ b) ε'.tgt_eq
  obtain ⟨c, hc⟩ := exists_isInvertibleEdge_of_hoObj_iso j
  obtain ⟨k, hk⟩ := (hF w T hT).symm.exists_edge a
  obtain ⟨l, hl⟩ := exists_isInvertibleEdge_composite hk (hc.map (β m))
  exact ⟨w, (β _).app _ a, exists_isInvertibleEdge_composite hl hu⟩

namespace PrLModel

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL)

/-- **The insertion of a small object** has its presheaf as value. -/
theorem exists_isInvertibleEdge_insertion {m : CatInftyTimes.{0} _⦋0⦌}
    {w : Edge (CoherentNerve.vertexOf CatFamily.empty : CatInftyTimes.{0} _⦋0⦌) m} {a b}
    (ε : Edge ((CatInfty.functor (w.ulift.map
      (ι₀ ≫ F.yoneda ≫ CatInftyTimes.product))).hom.app _ a) b) (hε : IsInvertibleEdge ε)
    {x L : S.V _⦋0⦌} {r₀ : Edge x (F.functor.app _ m)} {e : Edge L x}
    {u : Edge L (F.functor.app _ _)}
    {v : Edge L (F.functor.app _ m)} (s : Edge.CompStruct e r₀ v)
    (s' : Edge.CompStruct u (w.map F.functor) v) (l) :
    ∃ ε : Edge ((presheafMap F m).hom.app _ b)
      ((S.functorOf r₀).hom.app _ ((S.functorOf e).hom.app _ l)), IsInvertibleEdge ε := by
  have hq (y : CatInfty.{1} _⦋0⦌) : SSet.Quasicategory (CatInfty.obj y).obj :=
    (CatInfty.obj y).property
  have h₀ : S.proj.app _ (F.functor.app _ (CoherentNerve.vertexOf CatFamily.empty)) = NFin.pt 0 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app F.functor_proj _) _).trans
      (ComposableArrows.ext₀ rfl)
  have hu : (presheafMap F _).hom.app _ a = (S.functorOf u).hom.app _ l :=
    (nonempty_unique_categories h₀ _).some.eq_default _ |>.trans
      ((nonempty_unique_categories h₀ _).some.eq_default _).symm
  obtain ⟨I⟩ := hε.nonempty_invStruct
  have hI : IsInvertibleEdge I.inv := ⟨ε, ε, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  obtain ⟨k₁, hk₁⟩ := (areNaturallyEquivalent_presheafMap F w).exists_edge a
  obtain ⟨k₂, hk₂⟩ := (CatTransfer.areNaturallyEquivalent_functor_compStruct
    (s'.ulift.map S.categories)).symm.exists_edge l
  obtain ⟨k₃, hk₃⟩ := (CatTransfer.areNaturallyEquivalent_functor_compStruct
    (s.ulift.map S.categories)).exists_edge l
  obtain ⟨c₁, hc₁⟩ := exists_isInvertibleEdge_composite (hI.map (presheafMap F m).hom) hk₁
  have hk₂' : ∃ k : Edge ((S.functorOf (w.map F.functor)).hom.app _ ((presheafMap F _).hom.app _ a))
      ((S.functorOf v).hom.app _ l), IsInvertibleEdge k := by
    rw [hu]
    exact ⟨k₂, hk₂⟩
  obtain ⟨k₂', hk₂'⟩ := hk₂'
  obtain ⟨c₂, hc₂⟩ := exists_isInvertibleEdge_composite hc₁ hk₂'
  exact exists_isInvertibleEdge_composite hc₂ hk₃

end PrLModel

end Supplements

end
