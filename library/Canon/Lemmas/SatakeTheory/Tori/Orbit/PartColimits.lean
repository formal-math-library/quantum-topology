import Canon.Lemmas.InfinityCat.AdjunctionOverFibre
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# Colimits in families embedded by values of colours, tested on parts

Parts of colours are their images under functors that are jointly conservative.  Maps between
families embedded in the sections of colours preserve small colimits when the parts of the universal
colours of both families do.  If the parts are the images under right adjoints of functors `L`, this
holds as soon as the values of the colours `L K` are, up to an equivalence, a functor of `K` whose
right adjoint preserves small colimits.

## Main definition

* `SatakeTheory.ColourEmbedding.HasParts`: the colours over an operator have such parts.

## Main results

* `SatakeTheory.ColourEmbedding.preservesSmallColimits_adjoint_comp`: the parts of universal colours.
* `SatakeTheory.ColourEmbedding.hasParts_of_adjoint` and
  `SatakeTheory.ColourEmbedding.hasParts_of_equivalence`: criteria.
* `SatakeTheory.ColourEmbedding.preservesSmallColimits_fibreMap_of_parts`: maps of families.
-/

universe u v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.ColourEmbedding

variable {R : SSet.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}

/-- **Parts of the universal colours preserve small colimits** if the values of the colours with
these parts are, up to an equivalence, a functor whose right adjoint does. -/
theorem preservesSmallColimits_adjoint_comp {E : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
    {col : E ⟶ R} (Y : ColourEmbedding q r col) [InnerFibration q] [InnerFibration r]
    {t : (nerve LabelledOperator.{w}) _⦋0⦌}
    [hC : Quasicategory (fibre (pullback.snd r (nerveMap LabelledOperator.colours)) t : SSet.{w})]
    {Z D : SSet.QCat.{w}} {L : Z ⟶ ⟨_, hC⟩} {P : ⟨_, hC⟩ ⟶ Z} (adj : InfinityCat.Adjunction L P)
    {k : Z ⟶ D} {κ : D ⟶ Z} (adj' : InfinityCat.Adjunction k κ)
    (hκ : SSet.PreservesSmallColimits.{v} κ.hom)
    {M : D.obj ⟶ (fibre (pullback.snd q (nerveMap LabelledOperator.relabel)) t : SSet.{w})}
    (hM : IsEquivalence M)
    (h : AreNaturallyEquivalent (k.hom ≫ M) (L.hom ≫ fibreMap Y.orbit Y.orbit_comp t)) :
    SSet.PreservesSmallColimits.{v} (fibreMap Y.adjoint Y.isOver.2.1 t ≫ P.hom) := by
  have : InnerFibration (pullback.snd r (nerveMap LabelledOperator.colours)) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have : InnerFibration (pullback.snd q (nerveMap LabelledOperator.relabel)) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  obtain ⟨a⟩ := Y.isOver.exists_fibreAdjunction t
  obtain ⟨hD, hE, N, hMN, hNM⟩ := hM
  refine preservesSmallColimits_comp_right adj a adj' (M := ObjectProperty.homMk N)
    ⟨hE, hD, M, hNM.symm, hMN.symm⟩ ?_ hκ
  exact (h.symm.comp_right N).trans (hMN.symm.comp_left k.hom)

variable {E₁ E₂ : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
  {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {col₁ : E₁ ⟶ R} {col₂ : E₂ ⟶ R}
  (Y₁ : ColourEmbedding q₁ r col₁) (Y₂ : ColourEmbedding q₂ r col₂)

/-- The colours over `t` have *parts*: jointly conservative functors to which the universal colours of
both families are sent compatibly with small colimits. -/
def HasParts (t : (nerve LabelledOperator.{w}) _⦋0⦌) : Prop :=
  ∃ (ι : Type u) (Z : ι → SSet.QCat.{w})
    (P : ∀ i, (fibre (pullback.snd r (nerveMap LabelledOperator.colours)) t : SSet.{w}) ⟶ (Z i).obj),
    (∀ i, SSet.PreservesSmallColimits.{v} (fibreMap Y₁.adjoint Y₁.isOver.2.1 t ≫ P i) ∧
      SSet.PreservesSmallColimits.{v} (fibreMap Y₂.adjoint Y₂.isOver.2.1 t ≫ P i)) ∧
    ∀ {x y} (f : Edge x y), (∀ i, IsInvertibleEdge (f.map (P i))) → IsInvertibleEdge f

variable {Y₁ Y₂} in
/-- The colours are their only part if universal colours preserve small colimits. -/
theorem hasParts_of_adjoint [InnerFibration r] {t : (nerve LabelledOperator.{w}) _⦋0⦌}
    (h₁ : SSet.PreservesSmallColimits.{v} (fibreMap Y₁.adjoint Y₁.isOver.2.1 t))
    (h₂ : SSet.PreservesSmallColimits.{v} (fibreMap Y₂.adjoint Y₂.isOver.2.1 t)) :
    HasParts.{u, v} Y₁ Y₂ t := by
  have : InnerFibration (pullback.snd r (nerveMap LabelledOperator.colours.{w})) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  refine ⟨PUnit, fun _ => ⟨_, quasicategory_fibre _ t⟩, fun _ => 𝟙 _, fun _ => ?_,
    fun f hf => hf ⟨⟩⟩
  rw [Category.comp_id, Category.comp_id]
  exact ⟨h₁, h₂⟩

variable {Y₁ Y₂} in
/-- Colours have parts if an equivalent infinity-category `C` has them as right adjoints of functors
`L i`, the values of the colours `L i K` in the second family are functors of `K` whose right
adjoints preserve small colimits, and those in both families correspond. -/
theorem hasParts_of_equivalence [InnerFibration q₁] [InnerFibration q₂] [InnerFibration r]
    {t : (nerve LabelledOperator.{w}) _⦋0⦌}
    [hC : Quasicategory (fibre (pullback.snd r (nerveMap LabelledOperator.colours)) t : SSet.{w})]
    {C : SSet.QCat.{w}} {E : C ⟶ ⟨_, hC⟩} (hE : IsEquivalence E.hom) {ι : Type u}
    {Z D : ι → SSet.QCat.{w}} {L : ∀ i, Z i ⟶ C} {P : ∀ i, C ⟶ Z i}
    (hP : ∀ i, Nonempty (InfinityCat.Adjunction (L i) (P i)))
    (hP' : ∀ {x y} (f : Edge x y), (∀ i, IsInvertibleEdge (f.map (P i).hom)) → IsInvertibleEdge f)
    {k : ∀ i, Z i ⟶ D i} {κ : ∀ i, D i ⟶ Z i}
    (hk : ∀ i, Nonempty (InfinityCat.Adjunction (k i) (κ i)))
    (hκ : ∀ i, SSet.PreservesSmallColimits.{v} (κ i).hom)
    (h₂ : ∀ i, ∃ M, IsEquivalence M ∧ AreNaturallyEquivalent ((k i).hom ≫ M)
      ((L i).hom ≫ E.hom ≫ fibreMap Y₂.orbit Y₂.orbit_comp t))
    (h₁ : ∀ i, ∃ N, IsEquivalence N ∧ AreNaturallyEquivalent
      ((L i).hom ≫ E.hom ≫ fibreMap Y₁.orbit Y₁.orbit_comp t)
      (((L i).hom ≫ E.hom ≫ fibreMap Y₂.orbit Y₂.orbit_comp t) ≫ N)) : HasParts.{u, v} Y₁ Y₂ t := by
  obtain ⟨hC₀, hD₀, G, hG, hG'⟩ := hE
  have : ∀ i, Quasicategory (Z i).obj := fun i => (Z i).property
  have hE' : IsEquivalence G := ⟨hD₀, hC₀, E.hom, hG'.symm, hG.symm⟩
  have hL : ∀ i, ∃ P' : ⟨_, hC⟩ ⟶ Z i, Nonempty (InfinityCat.Adjunction (L i ≫ E) P') ∧
      AreNaturallyEquivalent P'.hom (G ≫ (P i).hom) := fun i => by
    obtain ⟨a⟩ := hP i
    exact exists_rightAdjoint_square (L i ≫ E) a (ΦC := 𝟙 _) (ΦD := ObjectProperty.homMk G)
      (isEquivalence_of_isIso (𝟙 (Z i).obj)) hE' (hG.symm.comp_left (L i).hom)
  choose P' hP₁ hP₂ using hL
  refine ⟨ι, Z, fun i => (P' i).hom, fun i => ?_, fun f hf =>
    hE'.isInvertibleEdge_of_map f (hP' _ fun i => ?_)⟩
  · obtain ⟨M, hM, h⟩ := h₂ i
    obtain ⟨N, hN, h'⟩ := h₁ i
    obtain ⟨a⟩ := hP₁ i
    obtain ⟨b⟩ := hk i
    have := hN.2.1
    exact ⟨Y₁.preservesSmallColimits_adjoint_comp a b (hκ i) (hM.comp hN)
      ((h.comp_right N).trans h'.symm), Y₂.preservesSmallColimits_adjoint_comp a b (hκ i) hM h⟩
  · exact (isInvertibleEdge_map_iff_of_areNaturallyEquivalent (hP₂ i) f).1 (hf i)

/-- **Maps between families embedded by values of colours preserve small colimits** on a fibre, if
the colours above it have parts. -/
theorem preservesSmallColimits_fibreMap_of_parts [InnerFibration q₁] [InnerFibration q₂]
    (hr : IsCoCartesianFibration r) {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)
    (e : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ Y₂.map) Y₁.map)
    {s : (nerve PlainOperator.{w}) _⦋0⦌} (hs : SSet.IsCocomplete.{v} (fibre q₂ s : SSet.{w}))
    (hY : ∀ {x y : (fibre q₂ s : SSet.{w}) _⦋0⦌} (f : Edge x y),
      IsInvertibleEdge (f.map (fibreMap Y₂.map Y₂.map_proj s)) → IsInvertibleEdge f)
    (h₁ : LabelColimits.{v} q₁ s) (h₂ : LabelColimits.{v} q₂ s)
    (h : ∀ d, HasParts.{u, v} Y₁ Y₂ ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)) :
    SSet.PreservesSmallColimits.{v} (fibreMap Φ hΦ s) := by
  choose ι Z P h hP using h
  have : ∀ d i, Quasicategory (Z d i).obj := fun d i => (Z d i).property
  exact Y₁.preservesSmallColimits_fibreMap Y₂ hr hΦ e hs hY h₁ h₂ P hP (fun d i => (h d i).1)
    fun d i => (h d i).2

end SatakeTheory.ColourEmbedding

end
