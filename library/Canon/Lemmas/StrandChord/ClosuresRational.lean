/-
Closing the strands of a rational element: degrees and rational combinations of diagrams.
-/
import Canon.Lemmas.ChordDiagram.Rational
import Canon.Lemmas.StrandChord.CircleClosure
import Canon.Lemmas.StrandChord.Closures
import Canon.Lemmas.StrandChord.Rational

/-!
# Closures of chord diagrams on strands keep degrees and rational coefficients

The closure of a chord diagram with `d` chords on strands to `k` circles
(`StrandChord.ChordAlgebra.closures`) is the class of a chord diagram with `d` chords on the
circles, or zero, and so is the closure of a diagram some of whose strands have been glued end to
end or turned upside down, up to a sign.  Hence a closing map of the form
`toReduced ∘ closures ∘ glue`

* carries the part of degree `d` of the algebra of chord diagrams on the strands into the part of
  degree `d` of the space of unframed chord diagrams on the circles
  (`StrandChord.ChordAlgebra.toReduced_closures_glue_mem_degree`), so that it extends degree by
  degree to the completions;
* carries the term of degree `d` of a rational element of the completed algebra to a rational
  combination of chord diagrams with `d` chords
  (`StrandChord.IsRational.toReduced_closures_glue_component_mem_ratDegree`).

The second statement is an instance of a general principle
(`StrandChord.IsRational.map_component_mem_ratSpan`): a linear map that sends the class of every
diagram into a rational span depending on the number of its chords sends every term of a rational
element into the rational span of its degree.
-/

namespace ChordDiagram

open Finset

variable {K : Type*} [LinearOrder K] {k : ℕ}

/-- The words of a set of chords on a line shared among circles have together as many letters as
the set has end points. -/
theorem sum_length_linesWord (circ : K → Fin k) (U : Finset (Sym2 K)) :
    ∑ i, (linesWord circ U i).length = (chordPoints U).card := by
  unfold linesWord linesLetters
  simp only [List.length_map, length_sort]
  exact (card_eq_sum_card_fiberwise (f := circ) (t := univ) fun x _ => mem_univ _).symm

/-- The diagram of a chord set on a line shared among circles, when its words form a Gauss code,
has as many chords as the set. -/
theorem IsChordSet.order_mk_linesWord {U : Finset (Sym2 K)} (hU : IsChordSet U)
    (circ : K → Fin k) (hw : IsCode (linesWord circ U)) :
    (OnCircles.mk (linesWord circ U) hw).order = U.card := by
  rw [OnCircles.order_mk, sum_length_linesWord, hU.card_chordPoints,
    Nat.mul_div_cancel_left _ two_pos]

/-- The class of a chord set on a line shared among circles lies in the part of the space of chord
diagrams whose degree is the number of its chords. -/
theorem Space.ofLines_mem_degree (R : Type*) [CommRing R] (circ : K → Fin k)
    {U : Finset (Sym2 K)} (hU : IsChordSet U) :
    Space.ofLines R circ U ∈ Space.degree R k U.card := by
  unfold Space.ofLines
  by_cases hw : IsCode (linesWord circ U)
  · rw [Space.ofWords_of_isCode R hw, ← hU.order_mk_linesWord circ hw]
    exact Space.of_mem_degree R _
  · unfold Space.ofWords
    rw [dif_neg hw]
    exact zero_mem _

/-- The class of a chord set on a line shared among circles is a rational combination of chord
diagrams with as many chords as the set: it is the class of one such diagram, or zero. -/
theorem Space.ofLines_mem_ratDegree (R : Type*) [CommRing R] [Algebra ℚ R] (circ : K → Fin k)
    {U : Finset (Sym2 K)} (hU : IsChordSet U) :
    Space.ofLines R circ U ∈ Space.ratDegree R k U.card :=
  Space.ofWords_mem_ratDegree fun hw => hU.order_mk_linesWord circ hw

/-- The projection onto unframed chord diagrams keeps the degree. -/
theorem Space.toReduced_mem_degree {R : Type*} [CommRing R] {d : ℕ} {x : Space R k}
    (hx : x ∈ Space.degree R k d) : Space.toReduced R k x ∈ ReducedSpace.degree R k d := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    exact Submodule.subset_span ⟨D, hD, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

end ChordDiagram

namespace StrandChord

open ChordDiagram CompletedChordAlgebra AddSubgroup

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {k : ℕ}

attribute [local instance] decidableEqPlace

/-! ### Degrees -/

section Degree

variable (R : Type*) [CommRing R]

/-- The chords of a diagram on strands, placed on the closed curves of a closure in which every
strand is in the list of its circle, form a chord set with as many chords. -/
theorem Diagram.isChordSet_image_walksKey_chords {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s, s ∈ o (comp s)) (D : Diagram ι) :
    IsChordSet (D.chords.image (Sym2.map (walksKey comp o))) ∧
      (D.chords.image (Sym2.map (walksKey comp o))).card = D.degree :=
  ⟨isChordSet_image_walksKey ho D.isValid_chords,
    Finset.card_image_of_injective _ (Sym2.map.injective (walksKey_injective ho))⟩

/-- The closure of the class of a diagram with `d` chords lies in the part of degree `d` of the
space of chord diagrams on the circles. -/
theorem ChordAlgebra.closures_of_mem_degree (comp : ι → Fin k) (o : Fin k → List ι)
    (D : Diagram ι) :
    ChordAlgebra.closures R comp o (ChordAlgebra.of R ι D) ∈ Space.degree R k D.degree := by
  by_cases ho : ∀ s, s ∈ o (comp s)
  · obtain ⟨hU, hc⟩ := D.isChordSet_image_walksKey_chords ho
    rw [ChordAlgebra.closures_of R ho, ← hc]
    exact Space.ofLines_mem_degree R walksCirc hU
  · unfold ChordAlgebra.closures
    rw [dif_neg ho, LinearMap.zero_apply]
    exact zero_mem _

/-- A closing map `toReduced ∘ closures ∘ glue` carries the part of degree `d` of the algebra of
chord diagrams on strands into the part of degree `d` of the space of unframed chord diagrams on
the circles. -/
theorem ChordAlgebra.toReduced_closures_glue_mem_degree (comp : κ → Fin k) (o : Fin k → List κ)
    (p : ι → κ × ℕ) (r : ι → Bool) {d : ℕ} {x : ChordAlgebra R ι}
    (hx : x ∈ ChordAlgebra.degreePart R ι d) :
    Space.toReduced R k (ChordAlgebra.closures R comp o (ChordAlgebra.glue R p r x)) ∈
      ReducedSpace.degree R k d := by
  have hg := ChordAlgebra.glue_mem_degreePart R p r d x hx
  refine Space.toReduced_mem_degree ?_
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨D, hD, rfl⟩
    exact hD ▸ ChordAlgebra.closures_of_mem_degree R comp o D
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

end Degree

/-! ### Rational combinations -/

section Rational

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A linear map on the algebra of chord diagrams on strands that sends the class of every
diagram into a rational span depending on the number of its chords sends the term of degree `d`
of a rational element of the completed algebra into the rational span of the degree `d`. -/
theorem IsRational.map_component_mem_ratSpan {V : Type*} [AddCommGroup V] [Module R V]
    (φ : ChordAlgebra R ι →ₗ[R] V) (T : ℕ → Set V)
    (hφ : ∀ D : Diagram ι, φ (ChordAlgebra.of R ι D) ∈ ratSpan R (T D.degree))
    {x : CompletedChordAlgebra R ι} (hx : IsRational R x) (d : ℕ) :
    φ (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x) ∈ ratSpan R (T d) := by
  obtain ⟨s, c, hs, hc⟩ := hx d
  rw [hc, map_sum]
  refine AddSubgroup.sum_mem _ fun D hD => ?_
  rw [map_smul]
  exact smul_mem_ratSpan (c D) (hs D hD ▸ hφ D)

/-- The closure of the class of a diagram with `d` chords is a rational combination of chord
diagrams with `d` chords on the circles: it is the class of one such diagram, or zero. -/
theorem ChordAlgebra.closures_of_mem_ratDegree (comp : ι → Fin k) (o : Fin k → List ι)
    (D : Diagram ι) :
    ChordAlgebra.closures R comp o (ChordAlgebra.of R ι D) ∈ Space.ratDegree R k D.degree := by
  by_cases ho : ∀ s, s ∈ o (comp s)
  · obtain ⟨hU, hc⟩ := D.isChordSet_image_walksKey_chords ho
    rw [ChordAlgebra.closures_of R ho, ← hc]
    exact Space.ofLines_mem_ratDegree R walksCirc hU
  · unfold ChordAlgebra.closures
    rw [dif_neg ho, LinearMap.zero_apply]
    exact zero_mem _

/-- A closing map `toReduced ∘ closures ∘ glue` sends the class of a diagram with `d` chords to a
rational combination of unframed chord diagrams with `d` chords on the circles: up to sign it is
the class of one such diagram, or zero. -/
theorem ChordAlgebra.toReduced_closures_glue_of_mem_ratDegree (comp : κ → Fin k)
    (o : Fin k → List κ) (p : ι → κ × ℕ) (r : ι → Bool) (D : Diagram ι) :
    Space.toReduced R k
        (ChordAlgebra.closures R comp o (ChordAlgebra.glue R p r (ChordAlgebra.of R ι D))) ∈
      ReducedSpace.ratDegree R k D.degree := by
  by_cases hp : Function.Injective p
  · rw [ChordAlgebra.glue_of R hp, map_zsmul, map_zsmul]
    refine zsmul_mem (Space.toReduced_mem_ratDegree ?_) _
    exact Diagram.degree_glue hp r D ▸ ChordAlgebra.closures_of_mem_ratDegree comp o (D.glue p r)
  · unfold ChordAlgebra.glue
    rw [dif_neg hp, LinearMap.zero_apply, map_zero, map_zero]
    exact zero_mem _

/-- A closing map `toReduced ∘ closures ∘ glue` sends the term of degree `d` of a rational element
of the completed algebra of chord diagrams on strands to a rational combination of unframed chord
diagrams with `d` chords on the circles. -/
theorem IsRational.toReduced_closures_glue_component_mem_ratDegree (comp : κ → Fin k)
    (o : Fin k → List κ) (p : ι → κ × ℕ) (r : ι → Bool) {x : CompletedChordAlgebra R ι}
    (hx : IsRational R x) (d : ℕ) :
    Space.toReduced R k (ChordAlgebra.closures R comp o (ChordAlgebra.glue R p r
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x))) ∈
      ReducedSpace.ratDegree R k d :=
  IsRational.map_component_mem_ratSpan
    (Space.toReduced R k ∘ₗ ChordAlgebra.closures R comp o ∘ₗ ChordAlgebra.glue R p r)
    (fun d => ReducedSpace.of R '' {D : OnCircles k | D.order = d})
    (ChordAlgebra.toReduced_closures_glue_of_mem_ratDegree comp o p r) hx d

end Rational

end StrandChord
