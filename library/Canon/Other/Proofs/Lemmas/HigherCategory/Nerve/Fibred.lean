import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalFactorisation

/-!
# Quillen's theorem A and contractions by zigzags

Functors joined by a zigzag of natural transformations induce the same map on components of
mapping spaces out of nerves. So mutually inverse functors up to such zigzags give weak
equivalences of nerves, and a category whose identity is joined to a constant has a weakly
contractible nerve. A functor with weakly contractible categories of structured arrows gives a
weak equivalence of nerves, by Quillen's theorem A.

## Main results

* `Canon.isWeakEquivalence_nerveMap_of_eqvGen`
* `Canon.isWeakEquivalence_terminalFrom_nerve_of_eqvGen`
* `Canon.isWeakEquivalence_nerveMap_of_final`
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite

namespace Canon

variable {C D : Type} [Category.{0} C] [Category.{0} D]

/-- Two functors with a natural transformation between them. -/
def HasNatTrans (F G : C ⥤ D) : Prop :=
  Nonempty (F ⟶ G)

/-- Functors joined by natural transformations act alike on components of mapping spaces. -/
theorem π₀_ihomVertex_nerveMap_eq {F G : C ⥤ D} (h : Relation.EqvGen HasNatTrans F G)
    {Z : SSet.{0}} (u : nerve D ⟶ Z) :
    SSet.π₀.mk (ihomVertex (nerveMap F ≫ u)) = SSet.π₀.mk (ihomVertex (nerveMap G ≫ u)) := by
  induction h with
  | rel F G h =>
    obtain ⟨η⟩ := h
    let H := SSet.NerveFunctor.nerveHomotopy η
    exact π₀_ihomVertex_eq (H.h ≫ u) (by rw [← Category.assoc, H.h₀])
      (by rw [← Category.assoc, H.h₁])
  | refl F => rfl
  | symm F G _ ih => exact ih.symm
  | trans F G K _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Mutually inverse functors up to zigzags of natural transformations give weak equivalences of
nerves. -/
theorem isWeakEquivalence_nerveMap_of_eqvGen (F : C ⥤ D) (G : D ⥤ C)
    (hFG : Relation.EqvGen HasNatTrans (F ⋙ G) (𝟭 C))
    (hGF : Relation.EqvGen HasNatTrans (G ⋙ F) (𝟭 D)) :
    IsWeakEquivalence (nerveMap F) := by
  intro Z _
  refine Function.bijective_iff_has_inverse.2
    ⟨SSet.mapπ₀ ((MonoidalClosed.pre (nerveMap G)).app Z), ?_, ?_⟩
  · refine π₀_ihom_induction fun u ↦ ?_
    rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex]
    exact π₀_ihomVertex_nerveMap_eq hGF u
  · refine π₀_ihom_induction fun u ↦ ?_
    rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex]
    exact π₀_ihomVertex_nerveMap_eq hFG u

/-- A category whose identity is joined to a constant functor by natural transformations has a
weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_eqvGen (d : D)
    (h : Relation.EqvGen HasNatTrans (𝟭 D) ((Functor.const D).obj d)) :
    IsWeakEquivalence (terminal.from (nerve D)) := by
  let G : Discrete PUnit.{1} ⥤ D := Functor.fromPUnit d
  have key := isWeakEquivalence_nerveMap_of_eqvGen (Functor.star D) G h.symm
    (Relation.EqvGen.rel _ _ ⟨{ app := fun _ ↦ 𝟙 _ }⟩)
  have := key.comp (isWeakEquivalence_terminalFrom_nerve_of_natTrans
    (𝟭 (Discrete PUnit.{1})) ⟨⟨⟩⟩ (𝟙 _) { app := fun _ ↦ 𝟙 _ })
  rwa [terminal.comp_from] at this

/-- Quillen's theorem A: a functor with weakly contractible categories of structured arrows gives
a weak equivalence of nerves. -/
theorem isWeakEquivalence_nerveMap_of_final {K L : Type} [SmallCategory K] [SmallCategory L]
    (Φ : K ⥤ L)
    (hΦ : ∀ l : L, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ)))) :
    IsWeakEquivalence (nerveMap Φ) := by
  obtain ⟨Z, i, p, s, hi, hs, hip, hsp⟩ := SSet.exists_finalFactorisation Φ hΦ
  have weq : ∀ {A B : SSet.{0}} {j : A ⟶ B}, SSet.rightAnodyne j → IsWeakEquivalence j :=
    fun hj ↦ .of_anodyne (SSet.anodyneExtensions_of_rightAnodyne hj)
  have hp : IsWeakEquivalence p :=
    (weq hs).comp_iff_right.1 (by rw [hsp]; exact .id _)
  rw [← hip]
  exact (weq hi).comp hp

/-- A category with a functor to a category with weakly contractible nerve whose categories of
structured arrows have weakly contractible nerves has a weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_final {K L : Type} [SmallCategory K]
    [SmallCategory L] (Φ : K ⥤ L)
    (hΦ : ∀ l : L, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ))))
    (hL : IsWeakEquivalence (terminal.from (nerve L))) :
    IsWeakEquivalence (terminal.from (nerve K)) := by
  have := (isWeakEquivalence_nerveMap_of_final Φ hΦ).comp hL
  rwa [terminal.comp_from] at this

end Canon
