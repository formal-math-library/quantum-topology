import Canon.Lemmas.InfinityCat.PrLExchange.CartesianDetection
import Canon.Lemmas.InfinityCat.PrLExchange.CartesianGeneration
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CartesianObjects
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.InsertionGeneration

/-!
# Tensoring with small objects detects Cartesian edges

Let `D` be the tensor product of the presheaves on a small infinity-category and a presentable
infinity-category `L`.  An edge of objects that starts over `D` is Cartesian if it keeps Cartesian
edges over the functors `L ⟶ D` that tensor with small objects.

## Main results

* `Supplements.PrLModel.isCartesianEdge_of_insertions`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.Generation HigherCat
open SSet (Edge)

noncomputable section

namespace Supplements.PrLModel

attribute [local instance] TwoCells.homCategoryQCat

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL) {m : CatInftyTimes.{0} _⦋0⦌}
  (hm : CatInftyTimes.proj.app _ m = NFin.pt 1) {x : S.V _⦋0⦌}
  {L D : (underlying S.proj : SSet.{1}) _⦋0⦌} {r₀ : Edge x (F.functor.app _ m)} {r₁ : Edge x L.1}
  {G : Edge x D.1}
  (hr₀ : S.proj.app _ r₀.edge = (NFin.rho 2 0).edge ∧ IsCoCartesianEdge S.proj r₀.edge)
  (hr₁ : S.proj.app _ r₁.edge = (NFin.rho 2 1).edge ∧ IsCoCartesianEdge S.proj r₁.edge)
  (hG : S.proj.app _ G.edge = (NFin.fold 2).edge ∧ IsCoCartesianEdge S.proj G.edge)
  {I : Type*} {e : I → Edge L.1 x}
  (he₀ : ∀ b, ∃ i, ∀ l, ∃ ε : Edge ((presheafMap F m).hom.app _ b)
    ((S.functorOf r₀).hom.app _ ((S.functorOf (e i)).hom.app _ l)), IsInvertibleEdge ε)
  (he₁ : ∀ i l, ∃ ε : Edge ((S.functorOf r₁).hom.app _ ((S.functorOf (e i)).hom.app _ l)) l,
    IsInvertibleEdge ε) {i : I → Edge L D}
  (hi : ∀ w, Nonempty (Edge.CompStruct (e w) G ((i w).map (underlying S.proj).ι)))

include hm hr₀ hr₁ hG he₀ he₁ hi

/-- The values of the transports along the insertions generate the objects over `D`. -/
theorem mem_smallColimitClosure_transports
    {T : I → ((fibre S.objectsProj L : SSet.{1}) ⟶ fibre S.objectsProj D)}
    (hT : ∀ w, IsAssociatedFunctor S.objectsProj (i w) (T w)) (y) :
    y ∈ smallColimitClosure.{0} (fibre S.objectsProj D : SSet.{1})
      {y | ∃ w l, (T w).app _ l = y} := by
  obtain ⟨β, hβ, hF⟩ := catElements.exists_isEquivalence_fibre
    (p := SSet.uliftFunctor.{2, 1}.map (underlying S.proj).ι ≫ S.categories)
  have hq (y : CatInfty.{1} _⦋0⦌) : SSet.Quasicategory (CatInfty.obj y).obj :=
    (CatInfty.obj y).property
  have := (hβ D).1
  -- the objects with the value of a transport
  let R : Set ((CatInfty.obj (S.categories.app _ ⟨D.1⟩)).obj _⦋0⦌) :=
    {t | ∃ w l, ∃ ε : Edge ((β D).app _ ((T w).app _ l)) t, IsInvertibleEdge ε}
  have hRr : IsReplete _ R := fun e he ⟨w, l, ε, hε⟩ =>
    ⟨w, l, exists_isInvertibleEdge_composite hε he⟩
  have hR (t) : t ∈ smallColimitClosure.{0} _ R := by
    refine forall_smallColimitClosure (fun t ht => subset_smallColimitClosure ?_)
      isReplete_smallColimitClosure isClosedUnderSmallColimits_smallColimitClosure
      (mem_smallColimitClosure_of_insertions F hm hr₀ hr₁ hG he₀ he₁ t)
    obtain ⟨w, l', rfl⟩ := ht
    obtain ⟨hL, hL', B, h₁, h₂⟩ := hβ L
    obtain ⟨u, hu⟩ := h₂.exists_edge l'
    obtain ⟨v, hv⟩ := (hF (i w) (T w) (hT w)).exists_edge (B.app _ l')
    obtain ⟨c⟩ := hi w
    obtain ⟨k, hk⟩ := (CatTransfer.areNaturallyEquivalent_functor_compStruct
      (c.ulift.map S.categories)).exists_edge l'
    obtain ⟨a, ha⟩ := exists_isInvertibleEdge_composite hv
      (hu.map (S.functorOf ((i w).map (underlying S.proj).ι)).hom)
    exact ⟨w, B.app _ l', exists_isInvertibleEdge_composite ha hk⟩
  refine forall_smallColimitClosure (fun y hy => ?_) isReplete_smallColimitClosure
    isClosedUnderSmallColimits_smallColimitClosure ((hβ D).mem_smallColimitClosure hRr hR y)
  obtain ⟨w, l, ε, hε⟩ := hy
  exact (hβ D).mem_of_app (isReplete_smallColimitClosure) ε hε
    (subset_smallColimitClosure ⟨w, l, rfl⟩)

/-- **Tensoring with small objects detects Cartesian edges.** -/
theorem isCartesianEdge_of_insertions {g : S.objects _⦋1⦌}
    (hg : S.objectsProj.app _ (S.objects.δ 1 g) = D)
    (h : ∀ w, ∃ t : S.objects _⦋2⦌, S.objects.δ 0 t = g ∧
      S.objectsProj.app _ (S.objects.δ 2 t) = (i w).edge ∧
      SSet.IsCartesianEdge S.objectsProj (S.objects.δ 2 t) ∧
        SSet.IsCartesianEdge S.objectsProj (S.objects.δ 1 t)) :
    SSet.IsCartesianEdge S.objectsProj g := by
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory (underlying S.proj : SSet.{1}) := quasicategory_fibre S.proj _
  obtain ⟨E, e', -, he⟩ := S.exists_isClassifyingEquivalence
  obtain ⟨h₁, h₂⟩ := he.range_le_iff.1 (range_comp_inclusion_le (χ := E))
  have hadj : HasRightAdjointTransport S.objectsProj :=
    hasRightAdjointTransport_of_presentable he.1 h₁ h₂
  refine isCartesianEdge_of_detecting he.1.1 (fun y f hf =>
    exists_isCartesianEdge_of_adjunction he.1 hadj (Edge.mk' f) y hf.symm) (fun w => (i w).edge)
    (fun c hc hc' hw => ?_) h
  rw [hg] at hc'
  choose hC hD T R hT adj using fun w => hadj (i w)
  have := he.1.1
  have hD' := quasicategory_fibre S.objectsProj D
  let c₀ : (fibre S.objectsProj D : SSet.{1}) _⦋1⦌ := ⟨c, by
    change S.objectsProj.app _ c ∈ (SSet.Subcomplex.ofSimplex D).obj _
    rw [hc']
    exact (SSet.Subcomplex.ofSimplex D).map (SimplexCategory.σ 0).op
      (SSet.Subcomplex.mem_ofSimplex_obj D)⟩
  have key := isInvertibleEdge_of_isCartesianEdge_of_generated.{0} he.1 i hC hD'
    (T := fun w => ObjectProperty.homMk (T w)) (fun w => (adj w).some) hT
    (mem_smallColimitClosure_transports F hm hr₀ hr₁ hG he₀ he₁ hi hT) (Edge.mk' c₀) hw
  exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' c₀).map (fibre S.objectsProj D).ι) rfl
    (key.map _)

end Supplements.PrLModel

end
