import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.LanglandsTheory.Family.FullPositionFibres
import Canon.Lemmas.LanglandsTheory.Family.PartsEdgeFills
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Positions.KeptPositions

/-!
# The fibre over a tuple as a product over complementary positions

Let two operators out of a tuple keep complementary families of its positions.  If the spaces over
the operations lift backwards along their parts, the fibre of a family on correspondences over the
tuple is, by the two transports, the product of the fibres over the ends.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10.

## Main results

* `SatakeTheory.isEquivalence_lift_transport`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair LanglandsTheory
open LanglandsSpectral
  (constantChain vertexBase vertexSections toFibre tupleFibre HasPartitionExtensions)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} [Quasicategory B]

/-- The retraction of the points over the parts of an operator onto those over its start, with the
positions that are kept. -/
theorem exists_keptRetraction {X Y : O} {f : X ⟶ Y} (hf : ∀ s, ∃! a, positionMap π f a = some s)
    (hp : InnerFibration p) (hW : leftFibrations (lift ω β))
    (hlow : LiftsAlongParts ω β (ComposableArrows.mk₁ f)) :
    ∃ (ret : partPoints ω (ComposableArrows.mk₁ f) ⟶
        partPoints ω (constantChain (levelTuple (ComposableArrows.mk₁ f) 0) 0))
      (e : Fin (π.obj Y).card → Fin (π.obj X).card)
      (g : partPoints ω (constantChain (levelTuple (ComposableArrows.mk₁ f) 1) 0) ⟶
        (positionRegion ω (levelTuple (ComposableArrows.mk₁ f) 0) e : SSet.{w})),
      (∀ s, positionMap π f (e s) = some s) ∧
      ret ≫ vertexBase ω β (levelTuple (ComposableArrows.mk₁ f) 0) =
          partPoints.base ω β (ComposableArrows.mk₁ f) ∧
        levelPoints ω (ComposableArrows.mk₁ f) 0 ≫ ret = 𝟙 _ ∧
        g ≫ (positionRegion ω (levelTuple (ComposableArrows.mk₁ f) 0) e).ι =
          levelPoints ω (ComposableArrows.mk₁ f) 1 ≫ ret ∧
        Descends p ((positionRegion ω (levelTuple (ComposableArrows.mk₁ f) 0) e).ι ≫
          vertexBase ω β (levelTuple (ComposableArrows.mk₁ f) 0)) g := by
  have := quasicategory_tensor_NFin B
  have hleaf := card_leaves_of_existsUnique hf
  obtain ⟨ret, hret, hsect, hfst⟩ := exists_partRetraction hleaf hW (hlow.lowering const_zero_le)
  obtain ⟨g, hg, hd⟩ := exists_descends_keptPositions hp hW hlow hret hsect hfst
  exact ⟨ret, _, g, fun s => positionMap_startRoot hleaf (levelPart 1 s), hret, hsect, hg, hd⟩

/-- **The fibre over a tuple is the product of those over complementary families of its
positions.** -/
theorem isEquivalence_lift_transport {X Y₁ Y₂ : O} {f₁ : X ⟶ Y₁} {f₂ : X ⟶ Y₂}
    (h₁ : ∀ s, ∃! a, positionMap π f₁ a = some s) (h₂ : ∀ s, ∃! a, positionMap π f₂ a = some s)
    (h : ∀ a, positionMap π f₁ a = none ↔ (positionMap π f₂ a).isSome)
    (hW : leftFibrations (lift ω β)) (hlow₁ : LiftsAlongParts ω β (ComposableArrows.mk₁ f₁))
    (hlow₂ : LiftsAlongParts ω β (ComposableArrows.mk₁ f₂)) (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p)
    (hq : IsCoCartesianFibration (correspondenceFamily.proj ω β p))
    {T₁ : tupleFibre ω β p (nerveEquiv.symm X) ⟶ tupleFibre ω β p (nerveEquiv.symm Y₁)}
    (hT₁ : IsAssociatedFunctor (correspondenceFamily.proj ω β p) (nerve.edgeMk f₁) T₁)
    {T₂ : tupleFibre ω β p (nerveEquiv.symm X) ⟶ tupleFibre ω β p (nerveEquiv.symm Y₂)}
    (hT₂ : IsAssociatedFunctor (correspondenceFamily.proj ω β p) (nerve.edgeMk f₂) T₂) :
    IsEquivalence (lift T₁ T₂) := by
  have := hp.1
  have := hq.1
  have := quasicategory_tensor_NFin B
  have : ∀ σ₀ : ComposableArrows O 0, Quasicategory (tupleFibre ω β p σ₀) :=
    InfinityCat.quasicategory_fibre (correspondenceFamily.proj ω β p)
  obtain ⟨ret₁, e₁, g₁, he₁, hret₁, hsect₁, hg₁, hd₁⟩ :=
    exists_keptRetraction (p := p) h₁ hp.1 hW hlow₁
  obtain ⟨ret₂, e₂, g₂, he₂, hret₂, hsect₂, hg₂, hd₂⟩ :=
    exists_keptRetraction (p := p) h₂ hp.1 hW hlow₂
  let x : ComposableArrows O 0 := nerveEquiv.symm X
  have hne : ∀ i j, e₁ i ≠ e₂ j := fun i j hij => by
    have h' := (h (e₁ i)).2 (by rw [hij, he₂]; rfl)
    exact nomatch h'.symm.trans (he₁ i)
  have htop : positionRegion ω x (Sum.elim e₁ e₂) = ⊤ := positionRegion_eq_top ω x fun a => by
    rcases ha : positionMap π f₁ a with _ | s
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ((h a).1 ha)
      exact ⟨.inr s, (h₂ s).unique (he₂ s) hs⟩
    · exact ⟨.inl s, (h₁ s).unique (he₁ s) ha⟩
  have hbij : ∀ d, Function.Bijective (Sum.elim (fun z => (positionRegion ω x e₁).ι.app d z)
      fun z => (positionRegion ω x e₂).ι.app d z) := fun d => by
    have hι : Function.Bijective fun z => (positionRegion ω x (Sum.elim e₁ e₂)).ι.app d z :=
      ⟨fun _ _ h => Subtype.ext h, fun z => ⟨⟨z, htop ▸ Set.mem_univ _⟩, rfl⟩⟩
    have := hι.comp (sumElim_bijective_region (ω := ω) hne d)
    rwa [Sum.comp_elim] at this
  have hG : ∀ {k₁ k₂} (_ : g₁ ≫ (positionRegion ω x e₁).ι = k₁)
      (_ : g₂ ≫ (positionRegion ω x e₂).ι = k₂) {u₁ u₂} (hu₁ : k₁ ≫ vertexBase ω β x = u₁)
      (hu₂ : k₂ ≫ vertexBase ω β x = u₂),
      IsEquivalence (lift (restriction p k₁ hu₁) (restriction p k₂ hu₂)) := by
    rintro _ _ rfl rfl _ _ hu₁ hu₂
    exact isEquivalence_lift_restriction hp.1 hbij hd₁ hd₂ hu₁ hu₂
  have hu : ∀ {Y : O} {f : X ⟶ Y} (ret : partPoints ω (ComposableArrows.mk₁ f) ⟶
      partPoints ω (constantChain (levelTuple (ComposableArrows.mk₁ f) 0) 0)),
      ret ≫ vertexBase ω β (levelTuple (ComposableArrows.mk₁ f) 0) =
        partPoints.base ω β (ComposableArrows.mk₁ f) →
      (levelPoints ω (ComposableArrows.mk₁ f) 1 ≫ ret) ≫
        vertexBase ω β (levelTuple (ComposableArrows.mk₁ f) 0) =
          vertexBase ω β (levelTuple (ComposableArrows.mk₁ f) 1) := fun ret hret => by
    rw [Category.assoc, hret]
    exact partPoints.restrict_base ω β _ _
  have hn₁ := areNaturallyEquivalent_toFibre_transport ω β p ret₁ hret₁ hq hsect₁
    (fun e h he => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).2
      (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
        (fillsHornsOverEdge_of_liftsAlongParts hW hp hpart (h ▸ hlow₁) he)))
    (restriction_family (q := p) _ (hu ret₁ hret₁)) (f := nerve.edgeMk f₁) rfl hT₁
  have hn₂ := areNaturallyEquivalent_toFibre_transport ω β p ret₂ hret₂ hq hsect₂
    (fun e h he => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).2
      (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
        (fillsHornsOverEdge_of_liftsAlongParts hW hp hpart (h ▸ hlow₂) he)))
    (restriction_family (q := p) _ (hu ret₂ hret₂)) (f := nerve.edgeMk f₂) rfl hT₂
  have hcomp := (hG hg₁ hg₂ (hu ret₁ hret₁) (hu ret₂ hret₂)).comp (isEquivalence_tensorHom
    (LevelFibre.isEquivalence_toFibre ω β p (levelTuple (ComposableArrows.mk₁ f₁) 1) hp)
    (LevelFibre.isEquivalence_toFibre ω β p (levelTuple (ComposableArrows.mk₁ f₂) 1) hp))
  rw [lift_map] at hcomp
  obtain ⟨_, _, -⟩ := id hcomp
  have hlast := hcomp.of_areNaturallyEquivalent ((hn₁.symm.lift_left _).trans (hn₂.symm.lift _))
  exact (LevelFibre.isEquivalence_toFibre ω β p x hp).of_comp_left
    ((congrArg IsEquivalence (comp_lift (toFibre ω β p x) T₁ T₂)).mpr hlast)

end SatakeTheory

end
