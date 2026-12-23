import Canon.Lemmas.InfinityCat.AdjunctionOverFibre
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# Values of two embeddings by orbits

Two families over the operators are mapped to the sections of colours by the orbits of objects.
Let modules of the two families correspond, with and without further labels, compatibly with the
pullback to these.  If the values of some colours on the two objects correspond, the parts of the
values of the two maps that are universal for these colours agree, for corresponding modules.  So
these parts do not see the difference between two ways to compare the modules.

## Main results

* `InfinityCat.areNaturallyEquivalent_right_comp_of_equivalence`
* `SatakeTheory.ColourEmbedding.exists_rightAdjoint_fibreValue`
* `SatakeTheory.ColourEmbedding.areNaturallyEquivalent_fibreValue`
* `SatakeTheory.ColourEmbedding.areNaturallyEquivalent_comp_fibreValue`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement

noncomputable section

namespace InfinityCat

/-- Right adjoints correspond under an equivalence if they do after right adjoints of functors on
which the left adjoints correspond. -/
theorem areNaturallyEquivalent_right_comp_of_equivalence {Z C E E' : SSet.QCat.{w}} {L : Z ⟶ C}
    {P : C ⟶ Z} (adj : InfinityCat.Adjunction L P) {F : C ⟶ E} {G : E ⟶ C}
    (adjF : InfinityCat.Adjunction F G) {F' : C ⟶ E'} {G' : E' ⟶ C}
    (adjF' : InfinityCat.Adjunction F' G') {D : E' ⟶ E} (hD : IsEquivalence D.hom)
    (h : AreNaturallyEquivalent (L.hom ≫ F.hom) ((L.hom ≫ F'.hom) ≫ D.hom)) :
    AreNaturallyEquivalent (D.hom ≫ G.hom ≫ P.hom) (G'.hom ≫ P.hom) := by
  have : Quasicategory Z.obj := Z.property
  have : Quasicategory E.obj := E.property
  obtain ⟨a⟩ := adj.nonempty_comp adjF
  obtain ⟨a'⟩ := adj.nonempty_comp adjF'
  obtain ⟨G'', ⟨a''⟩, hG⟩ := exists_rightAdjoint_square (L ≫ F') a (ΦC := 𝟙 Z) (ΦD := D)
    (isEquivalence_of_isIso (𝟙 Z.obj)) hD h.symm
  have h₁ := a''.areNaturallyEquivalent_right a' (areNaturallyEquivalent_refl _)
  exact hG.symm.trans h₁

end InfinityCat

namespace SatakeTheory.ColourEmbedding

variable {A B R : SSet.{w}} {qA : A ⟶ nerve PlainOperator.{w}} {qB : B ⟶ nerve PlainOperator.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {colA : A ⟶ R} {colB : B ⟶ R}
  (YA : ColourEmbedding qA r colA) (YB : ColourEmbedding qB r colB)
  {s : (nerve PlainOperator.{w}) _⦋0⦌}
  (d : (fibre (nerveMap LabelledOperator.proj) s : SSet.{w}) _⦋0⦌)

/-- **The part of the values that is universal for some colours** is a right adjoint of the values
`κ` of these colours. -/
theorem exists_rightAdjoint_fibreValue [InnerFibration qA] [InnerFibration r] {Z D : SSet.QCat.{w}}
    [hC : Quasicategory (fibre (pullback.snd r (nerveMap LabelledOperator.colours))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{w})]
    {L : Z ⟶ ⟨_, hC⟩} {P : ⟨_, hC⟩ ⟶ Z} (adj : InfinityCat.Adjunction L P) {κ : Z ⟶ D}
    {M : D.obj ⟶ fibre (pullback.snd qA (nerveMap LabelledOperator.relabel))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)} (hM : IsEquivalence M) {N : SSet.{w}}
    {i : N ⟶ fibre qA s} {a : N ⟶ D.obj}
    (h₀ : AreNaturallyEquivalent (i ≫ SectionFamily.pairValue d YA.restrict YA.restrict_comp)
      (a ≫ M))
    (h₁ : AreNaturallyEquivalent (L.hom ≫ fibreMap YA.orbit YA.orbit_comp _) (κ.hom ≫ M)) :
    ∃ G : D ⟶ Z, Nonempty (InfinityCat.Adjunction κ G) ∧ AreNaturallyEquivalent
      (i ≫ fibreMap YA.map YA.map_proj s ≫ SectionFamily.fibreValue d ≫ P.hom) (a ≫ G.hom) := by
  have := Z.property
  have : InnerFibration (pullback.snd r (nerveMap LabelledOperator.colours)) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have : InnerFibration (pullback.snd qA (nerveMap LabelledOperator.relabel)) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  obtain ⟨e⟩ := YA.isOver.exists_fibreAdjunction
    ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)
  obtain ⟨b⟩ := adj.nonempty_comp e
  obtain ⟨G, hG, h⟩ := exists_rightAdjoint_square κ b (ΦC := 𝟙 _) (ΦD := ObjectProperty.homMk M)
    (isEquivalence_of_isIso (𝟙 Z.obj)) hM h₁.symm
  refine ⟨G, hG, ?_⟩
  rw [← Category.assoc (fibreMap YA.map _ s), fibreMap_map_fibreValue, Category.assoc,
    ← Category.assoc i]
  have h' : AreNaturallyEquivalent (M ≫ fibreMap YA.adjoint YA.isOver.2.1 _ ≫ P.hom) G.hom := h.symm
  exact (h₀.comp_right _).trans (h'.comp_left a)

/-- **The parts of the values of two embeddings agree** for corresponding modules, if the values of
colours on the two objects correspond. -/
theorem areNaturallyEquivalent_fibreValue [InnerFibration qA] [InnerFibration qB]
    [InnerFibration r] {Z : SSet.QCat.{w}}
    [hC : Quasicategory (fibre (pullback.snd r (nerveMap LabelledOperator.colours))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{w})]
    {L : Z ⟶ ⟨_, hC⟩} {P : ⟨_, hC⟩ ⟶ Z} (adj : InfinityCat.Adjunction L P) {N : SSet.{w}}
    {MA : N ⟶ fibre qA s} {MB : N ⟶ fibre qB s}
    {D : (fibre (pullback.snd qB (nerveMap LabelledOperator.relabel))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{w}) ⟶
        fibre (pullback.snd qA (nerveMap LabelledOperator.relabel)) _} (hD : IsEquivalence D)
    (h₀ : AreNaturallyEquivalent (MA ≫ SectionFamily.pairValue d YA.restrict YA.restrict_comp)
      ((MB ≫ SectionFamily.pairValue d YB.restrict YB.restrict_comp) ≫ D))
    (h₁ : AreNaturallyEquivalent (L.hom ≫ fibreMap YA.orbit YA.orbit_comp _)
      ((L.hom ≫ fibreMap YB.orbit YB.orbit_comp _) ≫ D)) :
    AreNaturallyEquivalent
      (MA ≫ fibreMap YA.map YA.map_proj s ≫ SectionFamily.fibreValue d ≫ P.hom)
      (MB ≫ fibreMap YB.map YB.map_proj s ≫ SectionFamily.fibreValue d ≫ P.hom) := by
  have : Quasicategory Z.obj := Z.property
  have : InnerFibration (pullback.snd r (nerveMap LabelledOperator.colours)) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have : InnerFibration (pullback.snd qA (nerveMap LabelledOperator.relabel)) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have : InnerFibration (pullback.snd qB (nerveMap LabelledOperator.relabel)) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  obtain ⟨a⟩ := YA.isOver.exists_fibreAdjunction
    ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)
  obtain ⟨b⟩ := YB.isOver.exists_fibreAdjunction
    ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d)
  have key := areNaturallyEquivalent_right_comp_of_equivalence adj a b (D := ObjectProperty.homMk D)
    hD h₁
  rw [← Category.assoc (fibreMap YA.map _ s), ← Category.assoc (fibreMap YB.map _ s),
    fibreMap_map_fibreValue, fibreMap_map_fibreValue, Category.assoc, Category.assoc,
    ← Category.assoc MA, ← Category.assoc MB]
  exact (h₀.comp_right (fibreMap YA.adjoint YA.isOver.2.1 _ ≫ P.hom)).trans
    (key.comp_left (MB ≫ SectionFamily.pairValue d YB.restrict YB.restrict_comp))

/-- **The parts of the values are invariant** under an equivalence `e` of modules followed by a map
of families, if both are compatible with the values of colours. -/
theorem areNaturallyEquivalent_comp_fibreValue [InnerFibration qA] [InnerFibration qB]
    [InnerFibration r] {Z : SSet.QCat.{w}}
    [hC : Quasicategory (fibre (pullback.snd r (nerveMap LabelledOperator.colours))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{w})]
    {L : Z ⟶ ⟨_, hC⟩} {P : ⟨_, hC⟩ ⟶ Z} (adj : InfinityCat.Adjunction L P) {M N : SSet.{w}}
    {e : M ⟶ N} {i : N ⟶ fibre qA s} {j : M ⟶ fibre qB s}
    {D : (fibre (pullback.snd qB (nerveMap LabelledOperator.relabel))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ d) : SSet.{w}) ⟶
        fibre (pullback.snd qA (nerveMap LabelledOperator.relabel)) _} (hD : IsEquivalence D)
    (h₀ : AreNaturallyEquivalent
      ((e ≫ i) ≫ SectionFamily.pairValue d YA.restrict YA.restrict_comp)
      ((j ≫ SectionFamily.pairValue d YB.restrict YB.restrict_comp) ≫ D))
    (h₁ : AreNaturallyEquivalent (L.hom ≫ fibreMap YA.orbit YA.orbit_comp _)
      ((L.hom ≫ fibreMap YB.orbit YB.orbit_comp _) ≫ D)) {Φ : A ⟶ B} (hΦ : Φ ≫ qB = qA)
    (hY : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map) {c : N ⟶ M}
    (hc : AreNaturallyEquivalent (i ≫ fibreMap Φ hΦ s) (c ≫ j)) :
    AreNaturallyEquivalent
      ((e ≫ c) ≫ j ≫ fibreMap YB.map YB.map_proj s ≫ SectionFamily.fibreValue d ≫ P.hom)
      (j ≫ fibreMap YB.map YB.map_proj s ≫ SectionFamily.fibreValue d ≫ P.hom) := by
  have : Quasicategory Z.obj := Z.property
  have h := AreNaturallyEquivalentOver.fibreMap (hF := by rw [Category.assoc, YB.map_proj, hΦ])
    (hG := YA.map_proj) hY s
  rw [show InfinityCat.fibreMap (Φ ≫ YB.map) _ s = fibreMap Φ hΦ s ≫ fibreMap YB.map YB.map_proj s
    from (cancel_mono (fibre _ _).ι).1 rfl] at h
  exact ((hc.symm.comp_right (fibreMap YB.map YB.map_proj s ≫ SectionFamily.fibreValue d ≫
    P.hom)).comp_left e).trans (((h.comp_right (SectionFamily.fibreValue d ≫ P.hom)).comp_left
      (e ≫ i)).trans (YA.areNaturallyEquivalent_fibreValue YB d adj hD h₀ h₁))

end SatakeTheory.ColourEmbedding

end
