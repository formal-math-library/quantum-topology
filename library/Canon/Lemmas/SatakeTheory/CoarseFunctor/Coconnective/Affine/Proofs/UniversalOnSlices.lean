import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.PairsOnSlices
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SliceComparison

/-!
# Universal arrows to restriction of sections, checked on slices of a base

Let `F` restrict coCartesian sections along `z : Z ⟶ K`, let `e : x ⟶ F d` be a morphism and let
`h : K ⟶ L` be a map to a quasicategory.  If every vertex of `L` lies under an initial vertex of
a left fibration over `L` such that the restriction of `e` to the base change of that left
fibration is a universal arrow, then `e` is a universal arrow.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrow_of_slices`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat InfinityCat.sectionsAt

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {K L Z B E T : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {G' : Z ⊗ T ⟶ B} {t : T _⦋0⦌}
  {z : Z ⟶ K} {F : (sectionsAt q G t : SSet.{u}) ⟶ (sectionsAt q G' t : SSet.{u})}
  {x : (sectionsAt q G' t : SSet.{u}) _⦋0⦌} {d : (sectionsAt q G t : SSet.{u}) _⦋0⦌}

/-- The restriction of the morphism `e : x ⟶ F d` along `j : K₁ ⟶ K` is a universal arrow: there
are a base change `Z₁` of `Z`, a restriction `F₁` of sections along it, a universal arrow `e₁` to
`F₁` which is the restriction of `e`, and restrictions of all sections over `K`. -/
def IsUniversalOver (z : Z ⟶ K) (e : Edge x (F.app _ d)) {K₁ : SSet.{u}} (j : K₁ ⟶ K) : Prop :=
  ∃ (Z₁ : SSet.{u}) (z₁ : Z₁ ⟶ K₁) (i : Z₁ ⟶ Z) (G₁ : K₁ ⊗ T ⟶ B) (G₁' : Z₁ ⊗ T ⟶ B)
    (F₁ : (sectionsAt q G₁ t : SSet.{u}) ⟶ (sectionsAt q G₁' t : SSet.{u}))
    (x₁ : (sectionsAt q G₁' t : SSet.{u}) _⦋0⦌) (d₁ : (sectionsAt q G₁ t : SSet.{u}) _⦋0⦌)
    (e₁ : Edge x₁ (F₁.app _ d₁)), IsPullback z₁ i j z ∧
      Quasicategory (sectionsAt q G₁ t : SSet.{u}) ∧ Quasicategory (sectionsAt q G₁' t : SSet.{u}) ∧
      Z₁ ◁ F₁ ≫ family q G₁' t = z₁ ▷ _ ≫ family q G₁ t ∧
      value q G₁ t d₁ = j ≫ value q G t d ∧
      sectionsAt.cylinder e₁ = i ▷ Δ[1] ≫ sectionsAt.cylinder e ∧
      (∀ b, ∃ b₁, value q G₁ t b₁ = j ≫ value q G t b) ∧ IsUniversalArrow F₁ e₁

/-- Composition with pairs over a map along which `e` restricts to a universal arrow. -/
theorem IsUniversalOver.isWeakEquivalence_pairsPush
    (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t) {e : Edge x (F.app _ d)}
    {K₁ : SSet.{u}} {j : K₁ ⟶ K} (he : IsUniversalOver z e j)
    {b : (sectionsAt q G t : SSet.{u}) _⦋0⦌}
    {c : arrowPoints d b z ⟶ sectionArrows q (value q G' t x) (value q G' t (F.app _ b))}
    {P : arrowPoints d b z ⊗ Δ[2] ⟶ E} (hc : IsPrecomposite (b := b) z e c P) :
    HigherCat.IsWeakEquivalence (pairsPush c hc.1 (Over.mk j)) := by
  obtain ⟨Z₁, z₁, i, G₁, G₁', F₁, x₁, d₁, e₁, sq, _, _, hF₁, hd, he₁, hb, hu⟩ := he
  obtain ⟨b₁, hb₁⟩ := hb b
  obtain ⟨φ, hφ, hφw⟩ := exists_isComparisonMap_pairsPush hF hF₁ sq e hc e₁ hd hb₁ he₁
  exact hφw.1 (IsHomotopyEquivalence.isWeakEquivalence (hu.isHomotopyEquivalence hφ))

/-- **Universal arrows, checked on slices.** -/
theorem isUniversalArrow_of_slices [Quasicategory L] (hq : IsCoCartesianFibration q)
    [Quasicategory (sectionsAt q G t : SSet.{u})] [Quasicategory (sectionsAt q G' t : SSet.{u})]
    (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t) (e : Edge x (F.app _ d)) (h : K ⟶ L)
    (H : ∀ l : L _⦋0⦌, ∃ (S K₁ : SSet.{u}) (r : S ⟶ L) (s : Δ[0] ⟶ S) (k : K₁ ⟶ S) (j : K₁ ⟶ K),
      SSet.leftFibrations r ∧ SSet.leftAnodyne s ∧ s ≫ r = SSet.const l ∧ IsPullback k j r h ∧
      IsUniversalOver z e j) : IsUniversalArrow F e := by
  intro b
  have := hq.1
  obtain ⟨c, P, hc⟩ := exists_precomposite hF e b
  have hw := isWeakEquivalence_pairsPush_of_slices
    (sectionArrows.leftFibrations_proj hq (by rw [value_comp, value_comp])
      (isCoCartesianEdge_value d) (isCoCartesianEdge_value b))
    (sectionArrows.leftFibrations_proj hq (by rw [value_comp, value_comp])
      (isCoCartesianEdge_value x) (isCoCartesianEdge_value (F.app _ b))) h c hc.1 fun l ↦ by
      obtain ⟨S, K₁, r, s, k, j, hr, hs, hsl, sq, hu⟩ := H l
      exact ⟨S, K₁, r, s, k, j, hr, hs, hsl, sq, hu.isWeakEquivalence_pairsPush hF hc⟩
  obtain ⟨φ, hφ, hφw⟩ := exists_isComparisonMap_pairsPush hF hF (.of_id_snd) e hc e
    (Category.id_comp _).symm (Category.id_comp _).symm (by rw [id_whiskerRight, Category.id_comp])
  exact ⟨φ, hφ, MapSpace.isHomotopyEquivalence_of_isWeakEquivalence (hφw.2 hw)⟩

end SatakeTheory.CoarseFunctor
