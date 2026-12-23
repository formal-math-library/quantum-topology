/-
The hat tops of families of circles related by isotopies and handleslides.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.RelatedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.PerfectSteps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SlidePerfect
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.TripleProperties
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.TopProduct

/-!
# Hat tops of related families

Any two of the families on one side of a multi-diagram have a hat top for the absolute signs, and
the products of their hat tops are hat tops: perfect triples are a property of triples that holds
for circles with a short step and for circles with a handleslide of them, so all triples of joined
families are perfect.

## Main results

* `RefinedNotions.SignedNaturality.isTripleProperty_isPerfectTriple`: the property.
* `RefinedNotions.SignedNaturality.hasTops_of_isSide`: hat tops and their products.
-/

open Set Function HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality (exists_hasProductDegree)
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Perfect triples** are a property of triples. -/
theorem isTripleProperty_isPerfectTriple {E : PointedDiagram} (hk : E.k = 1) :
    IsTripleProperty E (IsPerfectTriple E) := by
  obtain ⟨δ, hδ, hp⟩ := exists_hasProductDegree
  exact ⟨IsPerfectTriple.of_range_eq, isPerfectTriple_and_iff hδ hp,
    fun h hj => h.isPerfectTriple hk hj.joined, exists_isPerfectTriple_slide hk⟩

/-- **Hat tops of related families** and their products. -/
theorem hasTops_of_isSide {N : ℕ} (D : MultiDiagram N) (Δ : MultiAnalyticData D) (m : Fin D.k)
    (T : Set (Fin N)) (hk : D.k = 1) (h : IsSide D m T) : HasTops (absoluteRule _ _) Δ m T where
  hasHatTop ha hb hab _ hP := hasHatTop_of_systemsJoined hk (h.isAdmissible_pair hab ha hb)
    (h.systemsJoined hk hab ha hb) hP
  hasTopProducts {i j l} hi hj hl hij hjl hil J K _ _ _ h₁ h₂ h₃ hK s t hs ht := by
    have h0 : t ≠ 0 := fun h0 => by
      obtain ⟨-, _, _, -, ht⟩ := ht
      refine one_ne_zero (α := ℤ) (ht.isFreeTop.eq_zero_of_smul_mem_range 1 ?_)
      rw [h0, smul_zero]
      exact zero_mem _
    obtain ⟨y, -⟩ := Finsupp.ne_iff.1 h0
    have he := injective_vec₃ hij hjl hil
    have hn : 2 ≤ 3 := by norm_num
    have hB := h.isBlock_face hk hij hjl hil hi hj hl y.1
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hF := areFamilies_curve (D.face _ he hn) h01
    have hU := (isTripleProperty_isPerfectTriple (E := (D.face _ he hn).pair 0 1 h01) hk).of_isBlock
      hF hB (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
    obtain ⟨δ, hδ, hp⟩ := exists_hasProductDegree
    have H : (absoluteRule _ _).HasTopProducts (D := hF.multi) (Δ.face _ he hn) m 0 1 2 :=
      (isPerfectTriple_iff_hasTopProducts hδ hp hF hB (by decide) (by decide) (by decide) _).1 hU
    have := H (J := fun a b => J (![i, j, l] a) (![i, j, l] b)) (hij := by decide)
      (hjl := by decide) (hil := by decide) ((isRegularPath_face he hn _).2 h₁)
      ((isRegularPath_face he hn _).2 h₂) ((isRegularPath_face he hn _).2 h₃) hK ⟨hs.1, hs.2⟩
      ⟨ht.1, ht.2⟩
    exact ⟨this.1, this.2⟩

end RefinedNotions.SignedNaturality
