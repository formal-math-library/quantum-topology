import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.Carriers

/-!
# Lifts over colimits

Let the value of a section at `d₀` be the colimit of its values at other objects, with legs the
arrows of the section.  When the fibration `w` has generated lifts, every lift over the colimit
comes from one of the members.

## Main results

* `Supplements.exists_isValue_of_isColimitCocone`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat
open Canon (NerveSection relativeNerve SegalGamma)
open Canon.RelativeNerve (fibreIncl)
open Published3.Links.UnderlyingTensors (gammaBase)
open Published3.Links.DiscsDiagram (underlyingIso)
open SSet hiding core coreMap

noncomputable section

namespace Supplements

/-- Values are sent to values of composites. -/
theorem IsValue.map {X Y Z : SSet.{u}} {A : X ⟶ Y} {y : Y _⦋0⦌} (hy : IsValue A y) (B : Y ⟶ Z) :
    IsValue (A ≫ B) (B.app _ y) := by
  obtain ⟨x, e, he⟩ := hy
  exact ⟨x, e.map B, he.map B⟩

/-- Values of composites are values. -/
theorem IsValue.of_comp {X Y Z : SSet.{u}} {A : X ⟶ Y} {B : Y ⟶ Z} {z : Z _⦋0⦌}
    (hz : IsValue (A ≫ B) z) : IsValue B z := by
  obtain ⟨x, e, he⟩ := hz
  exact ⟨A.app _ x, e, he⟩

/-- Values are values of composites with functors that are onto. -/
theorem IsValue.comp {X Y Z : SSet.{u}} {A : X ⟶ Y} {B : Y ⟶ Z} {z : Z _⦋0⦌} [Quasicategory Y]
    [Quasicategory Z] (hB : IsValue B z) (hA : IsOnto A) : IsValue (A ≫ B) z := by
  obtain ⟨Y₀, ⟨e⟩⟩ := isValue_iff.1 hB
  obtain ⟨y, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective Y₀
  obtain ⟨X₀, ⟨e'⟩⟩ := isValue_iff.1 (hA y)
  refine isValue_iff.2 ?_
  rw [hoFunctor.map_comp]
  exact ⟨X₀, ⟨(hoFunctor.map B).toFunctor.mapIso e' ≪≫ e⟩⟩

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}} {D : Type} [SmallCategory D]
  {G : D ⥤ SegalGamma} {V W : SSet.{u}} {h : relativeNerve S.diagram ⟶ V} {w : W ⟶ V}

/-- The edge of the relative nerve that belongs to a value of a section. -/
theorem sectionEdge_allMoves (s : NerveSection (nerveMap G) S.diagram) {d d₀ : D} (f : d ⟶ d₀) :
    (sectionEdge (allMoves s) ({ left := f, right := 𝟙 _ } :
      ({ left := d, right := G.obj d₀, hom := G.map f } : Comma G (𝟭 SegalGamma)) ⟶
        { left := d₀, right := G.obj d₀, hom := 𝟙 _ })).edge =
      (fibreIncl S.diagram (G.obj d₀)).app _ (s.arrowValue f) := by
  let f₂ : ({ left := d, right := G.obj d₀, hom := G.map f } : Comma G (𝟭 SegalGamma)) ⟶
        { left := d₀, right := G.obj d₀, hom := 𝟙 _ } := { left := f, right := 𝟙 _ }
  have key : ∀ y : ComposableArrows (Comma G (𝟭 SegalGamma)) 1, ComposableArrows.mk₁ f₂ = y →
      (Canon.RelativeNerve.sectionEquiv (allMoves s)).1.app (op ⦋1⦌) ⟨y⟩ =
        (fibreIncl S.diagram (G.obj d₀)).app _ (s.arrowValue f) := by
    rintro _ rfl
    let t := (Canon.RelativeNerve.sectionEquiv (allMoves s)).1.app (op ⦋1⦌)
      ⟨ComposableArrows.mk₁ f₂⟩
    have ht : t.base = (Functor.const _).obj (G.obj d₀) := by
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (Canon.RelativeNerve.fibreIncl_toFibre (G.obj d₀) t ht).symm.trans
      (congrArg ((fibreIncl S.diagram (G.obj d₀)).app _) ?_)
    have e₁ : ∀ z : (S.diagram.obj (G.obj d₀)) _⦋1⦌,
        (S.diagram.map (𝟙 (G.obj d₀))).app (op ⦋1⦌) z = z := fun z =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_id _) (op ⦋1⦌)) z
    have e₂ : s.app (m := op ⦋1⦌) (ComposableArrows.mk₁ f₂ ⋙ Comma.fst G (𝟭 SegalGamma) :
        ComposableArrows D 1) = s.arrowValue f :=
      eq_of_heq (NerveSection.app_heq s (m := op ⦋1⦌) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
    exact (e₁ _).trans ((Published3.Links.DiscsDiagram.fibre_last (allMoves s) (m := op ⦋1⦌)
      (ComposableArrows.mk₁ f₂)).trans ((e₁ _).trans e₂))
  exact key _ (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable (H : HasGeneratedLifts (gammaBase S.diagram) h w)

include H

/-- Every object of `W` over a colimit comes from one over a member of the diagram. -/
theorem exists_of_isColimitCocone_diagram {c : SegalGamma} (hc : c = SegalGamma.mk 1)
    {K : SSet.{u}} (k₀ : K _⦋0⦌) {g : K ⊗ Δ[1] ⟶ S.diagram.obj c} {x : (S.diagram.obj c) _⦋0⦌}
    (hx : InfinityCat.IsColimitCocone g x) {y : W _⦋0⦌}
    (hy : w.app _ y = h.app _ ((fibreIncl S.diagram c).app _ x)) :
    ∃ (k : K _⦋0⦌) (ε : W _⦋1⦌), IsCoCartesianEdge w ε ∧
      w.app _ ε = h.app _ ((fibreIncl S.diagram c).app _
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g))) ∧ W.δ 0 ε = y := by
  subst hc
  exact H.exists_of_isColimitCocone k₀ (h := g ≫ (underlyingIso S).hom)
    (x := (underlyingIso S).hom.app _ x) (hx.comp_iso (underlyingIso S)) hy

/-- Every lift over a colimit comes from a member of the diagram. -/
theorem exists_isValue_of_isColimitCocone (s : NerveSection (nerveMap G) S.diagram) {d₀ : D}
    (hc : G.obj d₀ = SegalGamma.mk 1) {K : SSet.{u}} (k₀ : K _⦋0⦌)
    {g : K ⊗ Δ[1] ⟶ S.diagram.obj (G.obj d₀)} {x : (S.diagram.obj (G.obj d₀)) _⦋0⦌}
    (hx : InfinityCat.IsColimitCocone g x) (d : K _⦋0⦌ → D) (f : ∀ k, d k ⟶ d₀)
    (hf : ∀ k, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g) = s.arrowValue (f k))
    (y : ((carrier h w (allMoves s)).obj ((toMoves (𝟭 D) (𝟙 (𝟭 D ⋙ G))).obj d₀)) _⦋0⦌) :
    ∃ k, IsValue
      ((carrier h w (allMoves s)).map ((toMoves (𝟭 D) (𝟙 (𝟭 D ⋙ G))).map (f k))) y := by
  have hw := H.isCoCartesianFibration
  let m (k : K _⦋0⦌) : Comma G (𝟭 SegalGamma) :=
    { left := d k, right := G.obj d₀, hom := G.map (f k) }
  let f₁ (k : K _⦋0⦌) : (toMoves (𝟭 D) (𝟙 (𝟭 D ⋙ G))).obj (d k) ⟶ m k :=
    { left := 𝟙 _, right := G.map (f k), w := by simp [toMoves, m] }
  let f₂ (k : K _⦋0⦌) : m k ⟶ (toMoves (𝟭 D) (𝟙 (𝟭 D ⋙ G))).obj d₀ :=
    { left := f k, right := 𝟙 _, w := rfl }
  have hf₁₂ (k : K _⦋0⦌) : (toMoves (𝟭 D) (𝟙 (𝟭 D ⋙ G))).map (f k) = f₁ k ≫ f₂ k :=
    CommaMorphism.ext (Category.id_comp _).symm (Category.comp_id _).symm
  have he (k : K _⦋0⦌) : (sectionEdge (allMoves s) (f₂ k)).edge =
      (fibreIncl S.diagram (G.obj d₀)).app _
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)) :=
    (sectionEdge_allMoves s (f k)).trans (congrArg _ (hf k).symm)
  have hx₀ : (S.diagram.obj (G.obj d₀)).δ 0
      (SSet.yonedaEquiv (lift (SSet.const k₀) (𝟙 Δ[1]) ≫ g)) = x := by
    rw [δ_zero_component, hx.1]
    exact InfinityCat.const_app_vertex _ _
  have hy : w.app _ (carrierPoint (allMoves s) y) =
      h.app _ ((fibreIncl S.diagram (G.obj d₀)).app _ x) := by
    refine (app_carrierPoint (allMoves s) (f₂ k₀) y).trans (congrArg (h.app _) ?_)
    rw [he k₀, ← hx₀]
    exact (δ_naturality_apply _ _ _).symm
  obtain ⟨k, ε, hε, hwε, hε₀⟩ := exists_of_isColimitCocone_diagram H hc k₀ hx hy
  refine ⟨k, ?_⟩
  rw [hf₁₂, CategoryTheory.Functor.map_comp]
  have := quasicategory_carrier hw (h := h) (allMoves s) (m k)
  have := quasicategory_carrier hw (h := h) (allMoves s) ((toMoves (𝟭 D) (𝟙 (𝟭 D ⋙ G))).obj d₀)
  refine IsValue.comp (isValue_carrier_map hw _ hε (hwε.trans (congrArg _ (he k).symm)) hε₀)
    (isOnto_carrier_map H _ ?_)
  exact isEquivalenceEdge_allMoves s (g := 𝟙 _) (G.map (f k)) (Category.id_comp _)

end Supplements

end
