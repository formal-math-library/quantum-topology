/-
Low degrees of the elements `u` and `v`, and the gluing of a commutator of two diagrams.
-/
import Canon.StrandChord.ElementaryValues
import Canon.Lemmas.StrandChord.KZLowDegree
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.GlueAlgebra

/-!
# The elements `u_{k,n}` and `v_{k,n}` in low degrees

The elements `v_{k,n} = φ(S_k / c, Ω_{k,k+1} / c)` and `u_{k,n} = v_{k,n}⁻¹` of the completed
algebra of chord diagrams on `n` strands begin with `1` and have no term of degree one; for the
first pair of strands they are `1`; on three strands the terms of degree two of `v` and `u` for
the last two strands are `[Ω₁₂, Ω₂₃] / 24` and its negative.  A gluing of strands sends the
commutator of the classes of two diagrams to the difference of the classes of two glued
diagrams, with their signs.

## Main results

* `StrandChord.uElement_eq_kzPhi`, `StrandChord.vElement_eq_kzPhi`: `u` and `v` as ratios of
  solutions of the Knizhnik–Zamolodchikov equation.
* `StrandChord.component_zero_uElement`, `StrandChord.component_one_uElement`,
  `StrandChord.component_two_uElement_one`, and the same for `v`.
* `StrandChord.uElement_zero`, `StrandChord.vElement_zero`: the first pair of strands.
* `StrandChord.component_zero_xPlus`, `StrandChord.component_one_xPlus`: the elements `x⁺` and
  `x⁻` begin with `1 + Ω_{k,k+1} / 2` and `1 - Ω_{k,k+1} / 2`.
* `StrandChord.Diagram.arcFirst`, `StrandChord.Diagram.arcAcross`, `StrandChord.Diagram.arcLast`:
  three diagrams of two chords on a strand and an arc, and
  `StrandChord.ChordAlgebra.arc_combination_eq_zero`, a condition for a combination of their
  classes to vanish.
* `StrandChord.ChordAlgebra.glue_of_mul_sub`: gluing a commutator of two diagrams.
-/

namespace StrandChord

open Diagram CompletedChordAlgebra KZAssociator

variable {m : ℕ}

/-- The value of the Knizhnik–Zamolodchikov series at two elements of degree one is the ratio of
the two normalised solutions of the Knizhnik–Zamolodchikov equation for these elements. -/
theorem evalPair_phi_eq_kzPhi {ι : Type*} [DecidableEq ι] (a b : ChordAlgebra.degreePart ℂ ι 1) :
    evalPair a b KZ.phi = kzPhi a b :=
  map_lift_phi a b _

/-- The element `v` is the ratio of the two normalised solutions of the Knizhnik–Zamolodchikov
equation at its two arguments. -/
theorem vElement_eq_kzPhi (k : Fin m) :
    vElement k = kzPhi (leftChords k.castSucc k.castSucc) (scaledChord k.castSucc k.succ) :=
  map_lift_phi _ _ _

/-- The element `u` is the ratio of solutions with the two arguments of `v` exchanged. -/
theorem uElement_eq_kzPhi (k : Fin m) :
    uElement k = kzPhi (scaledChord k.castSucc k.succ) (leftChords k.castSucc k.castSucc) := by
  rw [uElement, vElement_eq_kzPhi, inverse_kzPhi]

/-- The element `v` begins with `1`. -/
theorem component_zero_vElement (k : Fin m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0 (vElement k) = 1 := by
  rw [vElement_eq_kzPhi, component_zero_kzPhi]

/-- The element `v` has no term of degree one. -/
theorem component_one_vElement (k : Fin m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1 (vElement k) = 0 := by
  rw [vElement_eq_kzPhi, component_one_kzPhi]

/-- The element `u` begins with `1`. -/
theorem component_zero_uElement (k : Fin m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0 (uElement k) = 1 := by
  rw [uElement_eq_kzPhi, component_zero_kzPhi]

/-- The element `u` has no term of degree one. -/
theorem component_one_uElement (k : Fin m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1 (uElement k) = 0 := by
  rw [uElement_eq_kzPhi, component_one_kzPhi]

/-- No strand is on the left of the first strand: the sum of the chords from there is zero. -/
theorem leftChords_zero_left (j : Fin (m + 2)) : leftChords (0 : Fin (m + 2)) j = 0 :=
  Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.mp hi).2 (Fin.not_lt_zero i)

/-- For the first pair of strands `v` is `1`. -/
theorem vElement_zero : vElement (0 : Fin (m + 1)) = 1 := by
  rw [vElement_eq_kzPhi]
  apply kzPhi_of_commute
  rw [show (0 : Fin (m + 1)).castSucc = 0 from rfl, leftChords_zero_left]
  simp

/-- For the first pair of strands `u` is `1`. -/
theorem uElement_zero : uElement (0 : Fin (m + 1)) = 1 := by
  rw [uElement, vElement_zero, Ring.inverse_one]

/-- On three strands the sum of the chords from the strands on the left of the second strand to
it is the chord joining the first two strands. -/
theorem leftChords_one_one :
    leftChords ((1 : Fin 2).castSucc) ((1 : Fin 2).castSucc) = scaledChord (0 : Fin 3) 1 := by
  show ∑ i ∈ Finset.univ.filter (· < (1 : Fin 3)), scaledChord i (1 : Fin 3) = _
  rw [show (Finset.univ.filter (· < (1 : Fin 3))) = {0} by decide, Finset.sum_singleton]

/-- On three strands the term of degree two of `v` for the last two strands is
`[Ω₁₂, Ω₂₃] / 24`. -/
theorem component_two_vElement_one :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 (vElement (1 : Fin 2)) =
      (24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 3) (chord 0 1) * ChordAlgebra.of ℂ (Fin 3) (chord 1 2) -
        ChordAlgebra.of ℂ (Fin 3) (chord 1 2) * ChordAlgebra.of ℂ (Fin 3) (chord 0 1)) := by
  rw [vElement_eq_kzPhi, leftChords_one_one]
  exact (component_two_kzPhi_smul _ _ _ _ _).trans
    (congrArg (· • _) neg_pi_sq_div_six_mul_inv_sq)

/-- On three strands the term of degree two of `u` for the last two strands is
`-[Ω₁₂, Ω₂₃] / 24`. -/
theorem component_two_uElement_one :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 (uElement (1 : Fin 2)) =
      (24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin 3) (chord 1 2) * ChordAlgebra.of ℂ (Fin 3) (chord 0 1) -
        ChordAlgebra.of ℂ (Fin 3) (chord 0 1) * ChordAlgebra.of ℂ (Fin 3) (chord 1 2)) := by
  rw [uElement_eq_kzPhi, leftChords_one_one]
  exact (component_two_kzPhi_smul _ _ _ _ _).trans
    (congrArg (· • _) neg_pi_sq_div_six_mul_inv_sq)

/-- The term of degree one of a product `S * T * W` of three series that begin with `1`, when
`S` and `W` have no term of degree one, is the term of degree one of `T`. -/
theorem component_one_mul_mul {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A}
    [SetLike.GradedMonoid 𝒜] {S T W : GradedCompletion 𝒜}
    (hS0 : GradedCompletion.component 𝒜 0 S = 1) (hS1 : GradedCompletion.component 𝒜 1 S = 0)
    (hT0 : GradedCompletion.component 𝒜 0 T = 1) (hW0 : GradedCompletion.component 𝒜 0 W = 1)
    (hW1 : GradedCompletion.component 𝒜 1 W = 0) :
    GradedCompletion.component 𝒜 1 (S * T * W) = GradedCompletion.component 𝒜 1 T := by
  have hST0 : GradedCompletion.component 𝒜 0 (S * T) = 1 := by
    rw [GradedCompletion.component_zero_mul, hS0, hT0, mul_one]
  rw [component_one_mul_of_one hST0 hW0, hW1, add_zero, component_one_mul_of_one hS0 hT0, hS1,
    zero_add]

/-- The elements `x⁺` and `x⁻` begin with `1`. -/
theorem component_zero_xPlus (k : Fin m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0 (xPlus k) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0 (xMinus k) = 1 := by
  have hw : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0
      (evalPair (leftChords k.castSucc k.succ) (scaledChord k.castSucc k.succ) KZ.phi) = 1 := by
    rw [evalPair_phi_eq_kzPhi, component_zero_kzPhi]
  constructor
  · rw [xPlus, GradedCompletion.component_zero_mul, GradedCompletion.component_zero_mul,
      component_zero_uElement, component_zero_rMatrix, hw, mul_one, mul_one]
  · rw [xMinus, GradedCompletion.component_zero_mul, GradedCompletion.component_zero_mul,
      component_zero_uElement, hw, mul_one, one_mul]
    exact GradedCompletion.component_zero_exp _

/-- The terms of degree one of `x⁺` and `x⁻` are `Ω_{k,k+1} / 2` and `-Ω_{k,k+1} / 2`, for the
chord between the two strands. -/
theorem component_one_xPlus (k : Fin m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1 (xPlus k) =
        (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Fin (m + 1)) (chord k.castSucc k.succ) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1 (xMinus k) =
        -((2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Fin (m + 1)) (chord k.castSucc k.succ)) := by
  have hw0 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0
      (evalPair (leftChords k.castSucc k.succ) (scaledChord k.castSucc k.succ) KZ.phi) = 1 := by
    rw [evalPair_phi_eq_kzPhi, component_zero_kzPhi]
  have hw1 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1
      (evalPair (leftChords k.castSucc k.succ) (scaledChord k.castSucc k.succ) KZ.phi) = 0 := by
    rw [evalPair_phi_eq_kzPhi, component_one_kzPhi]
  have h2 : algebraMap ℚ ℂ 2⁻¹ = (2⁻¹ : ℂ) := by simp
  constructor
  · rw [xPlus, component_one_mul_mul (component_zero_uElement k) (component_one_uElement k)
      (component_zero_rMatrix ℂ _ _) hw0 hw1, component_one_rMatrix, h2]
  · rw [xMinus, component_one_mul_mul (component_zero_uElement k) (component_one_uElement k)
      (show GradedCompletion.component _ 0 (rMatrix ℂ k.castSucc k.succ)⁻¹.val = 1 from
        GradedCompletion.component_zero_exp _) hw0 hw1]
    show GradedCompletion.component _ 1
      (GradedCompletion.exp (-halfChord ℂ k.castSucc k.succ)) = _
    rw [GradedCompletion.component_one_exp, map_neg, component_halfChord, if_pos rfl, h2]

namespace Diagram

/-- The diagram `E₁` on a strand `0` and an arc `1`: a chord with both end points at the start
of the arc, and above it a chord from the strand to the arc. -/
def arcFirst : Diagram (Fin 2) :=
  ofRaw {s((0, 0), (1, 2)), s((1, 0), (1, 1))}

/-- The diagram `E₂` on a strand `0` and an arc `1`: a chord from the strand to the arc whose end
point on the arc lies between the two end points of a chord of the arc. -/
def arcAcross : Diagram (Fin 2) :=
  ofRaw {s((0, 0), (1, 1)), s((1, 0), (1, 2))}

/-- The diagram `E₁'` on a strand `0` and an arc `1`, the diagram `E₁` with the arc reversed: a
chord from the strand to the start of the arc, and above it a chord with both end points on the
arc. -/
def arcLast : Diagram (Fin 2) :=
  ofRaw {s((0, 0), (1, 0)), s((1, 1), (1, 2))}

/-- The numbers of the colourings with two colours of the arcs of the diagrams `E₁`, `E₂` and
`E₁'`, with the colour `false` at all four ends: `2`, `1` and `2`. -/
theorem colourWeight_arcFirst :
    colourWeight (fun _ : Fin 2 => false) (fun _ => false) arcFirst = 2 ∧
      colourWeight (fun _ : Fin 2 => false) (fun _ => false) arcAcross = 1 ∧
      colourWeight (fun _ : Fin 2 => false) (fun _ => false) arcLast = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [arcFirst, colourWeight_ofRaw _ _ (by decide) [s((0, 0), (1, 2)), s((1, 0), (1, 1))]
      (by decide) (by decide) (H := 3) (by decide)]
    decide
  · rw [arcAcross, colourWeight_ofRaw _ _ (by decide) [s((0, 0), (1, 1)), s((1, 0), (1, 2))]
      (by decide) (by decide) (H := 3) (by decide)]
    decide
  · rw [arcLast, colourWeight_ofRaw _ _ (by decide) [s((0, 0), (1, 0)), s((1, 1), (1, 2))]
      (by decide) (by decide) (H := 3) (by decide)]
    decide

end Diagram

namespace ChordAlgebra

/-- A combination `a E₁ + b E₂ + c E₁'` of the classes of the three diagrams on a strand and an
arc is zero only if `2 a + b + 2 c = 0`. -/
theorem arc_combination_eq_zero {a b c : ℂ}
    (h : a • of ℂ (Fin 2) arcFirst + b • of ℂ (Fin 2) arcAcross + c • of ℂ (Fin 2) arcLast = 0) :
    2 * a + b + 2 * c = 0 := by
  have h1 := congrArg (colourFunctional ℂ (fun _ : Fin 2 => false) fun _ => false) h
  obtain ⟨w1, w2, w3⟩ := colourWeight_arcFirst
  simp only [map_add, map_smul, map_zero, colourFunctional_of, w1, w2, w3, smul_eq_mul] at h1
  push_cast at h1
  linear_combination h1

/-- The classes of the diagrams `E₁` and `E₂` differ. -/
theorem of_arcFirst_ne_of_arcAcross : of ℂ (Fin 2) arcFirst ≠ of ℂ (Fin 2) arcAcross := by
  intro h
  have h1 := arc_combination_eq_zero (a := 1) (b := -1) (c := 0) (by rw [h]; simp)
  norm_num at h1

end ChordAlgebra

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A gluing of strands sends the commutator of the classes of two diagrams to the difference of
the classes of the two glued products, each with its sign. -/
theorem glue_of_mul_sub {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    (D E : Diagram ι) :
    glue R p r (of R ι D * of R ι E - of R ι E * of R ι D) =
      (D * E).glueSign r • of R κ ((D * E).glue p r) -
        (E * D).glueSign r • of R κ ((E * D).glue p r) := by
  rw [map_sub, ← map_mul, ← map_mul, glue_of R hp, glue_of R hp]

end ChordAlgebra

end StrandChord
