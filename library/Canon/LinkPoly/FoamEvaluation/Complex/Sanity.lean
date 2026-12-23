/-
Tests for the complex of a drawn diagram.
-/
import Canon.LinkPoly.FoamEvaluation.Complex
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainPartInternal
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.CurlZip
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyWebPart
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Tactic.NormNum

/-!
# Tests for the complex of a drawn diagram

* A step raises the homological degree by one and lowers the power of `q` by one, so that a
  differential by foams of degree one keeps the degree.
* For colour one and `N = 3` the homological degree and the shift are `|J| - p₋` and
  `3 p₋ - 2 p₊ - |J|` of sl(3) homology, with the names of the crossings exchanged.
* The chains with their grading are the direct sum of the shifted state spaces; for colour one
  and `N = 3` the shifts are those of sl(3) homology.
* At a positive curl the one step runs from the thick resolution to the smoothing, at a negative
  curl the other way; the step foam has four triangles over each segment and four in the square.
* The differential is zero between degrees that are not neighbours, and a diagram without
  crossings gives a complex; so does the empty one.
* The chains of the empty diagram live in degree `0`, those of a curl in two neighbouring degrees,
  where neither is zero, and there the differential composes a foam with the membrane.
* The chains of every diagram vanish outside the range that the colours of the positive and the
  negative crossings allow; a curl of colour two has chains in the middle degree too.
* A class of degree `d` at a resolution has degree `d` plus the power of `q` of the resolution, and
  no other degree if it is not zero; on the empty diagram a polynomial of degree `d` has degree
  `2 d` only.
* Pieces that do not add up directly make no complex of graded modules, nor does a map that skips
  a height.  The cohomology of a complex of graded modules splits by degrees, and families of
  complexes of modules, in particular of abelian groups, give such complexes.
* For every diagram, with any number of crossings and any colours, two successive differentials
  compose to zero; also for two circles crossing twice, where a square of steps has to cancel.
* The empty diagram and the curls have complexes; for `gl_2` over `ℚ` the differential of the positive one is not zero.
* The two ways round a square of steps at two crossings carry opposite signs, and of two
  overlapping circles the step at the second crossing after a thick first one enters the
  differential with the sign `-1`.
-/

namespace GlFoam.ComplexTest

set_option maxSynthPendingDepth 3

open Witness DrawnDiagram

/-- A step raises the homological degree by one and lowers the power of `q` by one. -/
theorem step_degree (D : DrawnDiagram) (N : ℕ) {c : Fin D.numCrossings} {r r' : D.State}
    (h : D.IsStepAt c r r') :
    D.stateDegree r' = D.stateDegree r + 1 ∧ D.stateShift N r' = D.stateShift N r - 1 := by
  classical
  have key : ∀ f : Fin D.numCrossings → ℕ → ℤ,
      (∑ d, f d (r' d : ℕ)) - ∑ d, f d (r d : ℕ) = f c (r' c : ℕ) - f c (r c : ℕ) := by
    intro f
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single c (fun d _ hd => by rw [h.1 d hd, sub_self])
      (fun hc => absurd (Finset.mem_univ c) hc)
  obtain ⟨-, hc⟩ := h
  have h1 := key fun d x => -(D.crossingSign d * (x : ℤ))
  have h2 := key fun d x => D.crossingSign d * (D.baseShift N d + (x : ℤ))
  simp only [stateDegree, stateShift, Finset.sum_neg_distrib] at h1 h2 ⊢
  by_cases hp : D.IsPositive c
  · rw [if_pos hp] at hc
    have hs : D.crossingSign c = 1 := if_pos hp
    rw [hs, hc] at h1 h2
    push_cast at h1 h2
    constructor <;> linarith
  · rw [if_neg hp] at hc
    have hs : D.crossingSign c = -1 := if_neg hp
    rw [hs, hc] at h1 h2
    push_cast at h1 h2
    constructor <;> linarith

open Classical in
/-- For colour one the degrees are the formulas of the complex of sl(3) homology, where `P`
crossings are positive here, `M` negative, and `J` counts the crossings with the smoothing that is
the later one: a state lies in the homological degree `J - P` with the shift `3 P - 2 M - J`. -/
theorem colour_one_degrees (D : DrawnDiagram) (hD : ∀ e, D.colour e = 1) (r : D.State) :
    let P : ℤ := ∑ c, if D.IsPositive c then 1 else 0
    let M : ℤ := ∑ c, if D.IsPositive c then 0 else 1
    let J : ℤ := ∑ c, if D.IsPositive c then 1 - ((r c : ℕ) : ℤ) else (r c : ℕ)
    D.stateDegree r = J - P ∧ D.stateShift 3 r = 3 * P - 2 * M - J := by
  classical
  have hb : ∀ c, D.baseShift 3 c = 2 := fun c => by
    simp [baseShift, leftColour, rightColour, hD]
  dsimp only
  constructor
  · rw [stateDegree, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hp : D.IsPositive c <;> simp [crossingSign, hp]
  · rw [stateShift, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hp : D.IsPositive c <;> simp [crossingSign, hp, hb]
    all_goals ring

/-- The chains with their grading are the direct sum of the shifted state spaces: a chain has
degree `j` exactly when at every resolution its class has the degree `j` less the power of `q` of
the resolution, and every chain is in one way only a sum of chains of single degrees. -/
theorem chain_shifted (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k] (i : ℤ) :
    DirectSum.IsInternal (D.chainPart N k i) ∧
      ∀ (j : ℤ) (x : D.Chain N k i), x ∈ D.chainPart N k i j ↔
        ∀ r, x r ∈ StateSpace.part N k (D.resolution r.1) (j - D.stateShift N r.1) :=
  ⟨D.isInternal_chainPart N k i, fun j x => by simp [chainPart, Submodule.mem_pi]⟩

open Classical in
/-- For colour one and `N = 3` they are the shifted groups of sl(3) homology: with `P` crossings
positive here and `M` negative, the state spaces in homological degree `i` are all moved up by
`3 P - 2 M - (i + P)`, so that the degree of a chain drops by one from one height to the next. -/
theorem chain_colour_one_shift (D : DrawnDiagram) (hD : ∀ e, D.colour e = 1) (k : Type)
    [CommRing k] (i j : ℤ) (x : D.Chain 3 k i) :
    let P : ℤ := ∑ c, if D.IsPositive c then 1 else 0
    let M : ℤ := ∑ c, if D.IsPositive c then 0 else 1
    x ∈ D.chainPart 3 k i j ↔
      ∀ r, x r ∈ StateSpace.part 3 k (D.resolution r.1) (j - (3 * P - 2 * M - (i + P))) := by
  intro P M
  rw [(chain_shifted D 3 k i).2 j x]
  refine forall_congr' fun r => ?_
  obtain ⟨h, h'⟩ := colour_one_degrees D hD r.1
  rw [r.2] at h
  rw [show D.stateShift 3 r.1 = 3 * P - 2 * M - (i + P) by
    simp only [P, M] at *
    omega]

/-- The smoothing of a curl. -/
def smoothing (b : Bool) : (curl b 1 one_pos).State := fun _ => ⟨0, by simp⟩

/-- The resolution of a curl with a thick edge. -/
noncomputable def thick (b : Bool) : (curl b 1 one_pos).State := fun _ =>
  ⟨1, by simp [leftColour, rightColour]⟩

theorem curl_isPositive (b : Bool) (c : Fin 1) :
    (curl b 1 one_pos).IsPositive c ↔ b = true := by
  cases b <;> simp [DrawnDiagram.IsPositive, det2]

/-- At a positive curl the step runs from the thick resolution to the smoothing. -/
theorem positive_step (c : Fin 1) :
    (curl true 1 one_pos).IsStepAt c (thick true) (smoothing true) ∧
      ¬ (curl true 1 one_pos).IsStepAt c (smoothing true) (thick true) := by
  have hp := (curl_isPositive true c).2 rfl
  refine ⟨⟨fun d hd => absurd (Subsingleton.elim (α := Fin 1) d c) hd, ?_⟩, fun h => ?_⟩
  · rw [if_pos hp]
    rfl
  · have h' := h.2
    rw [if_pos hp] at h'
    exact absurd h' (by simp [thick, smoothing])

/-- At a negative curl the step runs from the smoothing to the thick resolution. -/
theorem negative_step (c : Fin 1) :
    (curl false 1 one_pos).IsStepAt c (smoothing false) (thick false) ∧
      ¬ (curl false 1 one_pos).IsStepAt c (thick false) (smoothing false) := by
  have hp : ¬ (curl false 1 one_pos).IsPositive c := fun h =>
    Bool.false_ne_true ((curl_isPositive false c).1 h)
  refine ⟨⟨fun d hd => absurd (Subsingleton.elim (α := Fin 1) d c) hd, ?_⟩, fun h => ?_⟩
  · rw [if_neg hp]
    rfl
  · have h' := h.2
    rw [if_neg hp] at h'
    exact absurd h' (by simp [thick, smoothing])

/-- For colour two a curl has three resolutions and the steps go through all of them: at a
positive curl from the thickest one just to the middle one, at a negative one from the middle one
just to the thickest. -/
theorem colour_two_step (c : Fin 1) :
    (∀ r r' : (curl true 2 two_pos).State, (r c : ℕ) = 2 →
        ((curl true 2 two_pos).IsStepAt c r r' ↔ (r' c : ℕ) = 1)) ∧
      ∀ r r' : (curl false 2 two_pos).State, (r c : ℕ) = 1 →
        ((curl false 2 two_pos).IsStepAt c r r' ↔ (r' c : ℕ) = 2) := by
  have hp : (curl true 2 two_pos).IsPositive c := by simp [DrawnDiagram.IsPositive, det2]
  have hn : ¬ (curl false 2 two_pos).IsPositive c := by simp [DrawnDiagram.IsPositive, det2]
  refine ⟨fun r r' hr => ⟨fun h => ?_, fun h => ⟨fun d hd =>
      absurd (Subsingleton.elim (α := Fin 1) d c) hd, ?_⟩⟩,
    fun r r' hr => ⟨fun h => ?_, fun h => ⟨fun d hd =>
      absurd (Subsingleton.elim (α := Fin 1) d c) hd, ?_⟩⟩⟩
  · have h' := h.2
    rw [if_pos hp] at h'
    omega
  · rw [if_pos hp]
    omega
  · have h' := h.2
    rw [if_neg hn] at h'
    omega
  · rw [if_neg hn]
    omega

/-- A step foam has four triangles over every segment of either web and four in the square. -/
theorem stepFoam_numTriangles (D : DrawnDiagram) {c : Fin D.numCrossings} {r r' : D.State}
    (h : D.IsStepAt c r r') :
    (D.stepFoam h).numTriangles =
      (D.resolution r).numEdges * 4 + ((D.resolution r').numEdges * 4 + 4) := by
  unfold stepFoam
  split_ifs <;> rfl

/-- The sign at the only crossing of a curl is `1`. -/
theorem curl_sign (b : Bool) (c : Fin 1) (r : (curl b 1 one_pos).State) :
    (curl b 1 one_pos).stepSign c r = 1 := by
  rw [stepSign, Finset.sum_eq_zero fun d hd => absurd (Finset.mem_filter.1 hd).2
    (by rw [Subsingleton.elim (α := Fin 1) d c]; exact lt_irrefl _)]
  simp

/-- The sign of a step at the second crossing is the parity of the choice at the first. -/
theorem second_sign (D : DrawnDiagram) (c c' : Fin D.numCrossings) (hc : (c : ℕ) = 0)
    (hc' : (c' : ℕ) = 1) (r : D.State) (hr : (r c : ℕ) = 1) : D.stepSign c' r = -1 := by
  have e : Finset.univ.filter (· < c') = ({c} : Finset (Fin D.numCrossings)) := by
    ext d
    simp [Fin.lt_def, Fin.ext_iff, hc, hc']
  rw [stepSign, e, Finset.sum_singleton, hr]
  rfl

/-- The differential is zero unless the degree grows by one. -/
theorem differential_eq_zero (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k] {i i' : ℤ}
    (h : i' ≠ i + 1) : D.differential N k i i' = 0 := by
  exact D.differential_eq_zero N k h

/-- A diagram without crossings gives a complex. -/
theorem circle_isComplex (N k₀ : ℕ) (hk : 0 < k₀) (k : Type) [CommRing k] :
    IsGradedComplex ((circleDiagram k₀ hk).differential N k)
      ((circleDiagram k₀ hk).chainPart N k) := by
  classical
  have e : ∀ i i', (circleDiagram k₀ hk).differential N k i i' = 0 := by
    intro i i'
    refine LinearMap.ext fun x => funext fun r' => ?_
    simp only [differential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [transition, Finset.sum_eq_zero, LinearMap.zero_apply]
    exact fun c _ => c.elim0
  refine ⟨fun i => by rw [e, e, LinearMap.comp_zero], fun i j => ?_,
    DrawnDiagram.isInternal_chainPart _ N k, fun i i' _ => e i i'⟩
  rw [e]
  rintro _ ⟨x, -, rfl⟩
  exact Submodule.zero_mem _

/-- The signs on the two ways round a square of steps at two crossings are opposite. -/
theorem step_signs (D : DrawnDiagram) {c c' : Fin D.numCrossings} (hc : c < c') {r r₁ r₂ : D.State}
    (h₁ : D.IsStepAt c r r₁) (h₂ : D.IsStepAt c' r r₂) :
    D.stepSign c r * D.stepSign c' r₁ = -(D.stepSign c' r * D.stepSign c r₂) := by
  classical
  have e : D.stepSign c r₂ = D.stepSign c r := by
    unfold stepSign
    rw [Finset.sum_congr rfl fun d hd => by
      rw [h₂.1 d (ne_of_lt (lt_trans (Finset.mem_filter.1 hd).2 hc))]]
  have e₁ : (∑ d ∈ Finset.univ.filter (· < c'), ((r₁ d : ℕ) : ℤ)) =
      (∑ d ∈ Finset.univ.filter (· < c'), ((r d : ℕ) : ℤ)) + (((r₁ c : ℕ) : ℤ) - (r c : ℕ)) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single c (fun d _ hd => by rw [h₁.1 d hd, sub_self])
      fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩) h
  have hu : (((r₁ c : ℕ) : ℤ) - (r c : ℕ)).negOnePow = -1 := by
    have hstep := h₁.2
    split_ifs at hstep with hp <;> rw [hstep] <;> push_cast <;> simp
  have e' : D.stepSign c' r₁ = -D.stepSign c' r := by
    unfold stepSign
    rw [e₁, Int.negOnePow_add, hu]
    simp
  rw [e, e', mul_neg, mul_comm]

/-- The chains of the empty diagram are those of degree `0`, and they are not zero. -/
theorem empty_chain (N : ℕ) (k : Type) [CommRing k] [Nontrivial k] :
    Nontrivial (emptyDiagram.Chain N k 0) ∧
      ∀ i, i ≠ 0 → Subsingleton (emptyDiagram.Chain N k i) := by
  refine ⟨nontrivial_of_ne (fun r => StateSpace.ofPolynomial N k (by simp [resolution, present]) 1)
    0 fun h => ?_, fun i hi => ?_⟩
  · let r : {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} :=
      ⟨fun c => c.elim0, by simp [stateDegree]⟩
    exact StateSpace.ofPolynomial_one_ne_zero N k _ (congrFun h r)
  · have : IsEmpty {r : emptyDiagram.State // emptyDiagram.stateDegree r = i} :=
      ⟨fun r => hi (r.2.symm.trans (by simp [stateDegree]))⟩
    infer_instance

/-- The chains of a positive curl live in degrees `-1` and `0`, those of a negative one in
degrees `0` and `1`. -/
theorem curl_chain (N : ℕ) (k : Type) [CommRing k] (i : ℤ) :
    (i ≠ -1 → i ≠ 0 → Subsingleton ((curl true 1 one_pos).Chain N k i)) ∧
      (i ≠ 0 → i ≠ 1 → Subsingleton ((curl false 1 one_pos).Chain N k i)) := by
  have key : ∀ (b : Bool) (r : (curl b 1 one_pos).State),
      (curl b 1 one_pos).stateDegree r = -(if b then 1 else -1) * ((r 0 : ℕ) : ℤ) ∧
        ((r 0 : ℕ) = 0 ∨ (r 0 : ℕ) = 1) := by
    intro b r
    have hs : (curl b 1 one_pos).crossingSign (0 : Fin 1) = if b then 1 else -1 := by
      simp only [crossingSign, curl_isPositive]
    refine ⟨?_, ?_⟩
    · rw [stateDegree, Fin.sum_univ_one, hs]
      ring
    · have := (r (0 : Fin 1)).isLt
      simp [leftColour, rightColour] at this
      omega
  constructor <;> intro h h' <;>
    refine @Pi.instSubsingleton _ _ fun r => absurd r.2 ?_
  · obtain ⟨e, hr⟩ := key true r.1
    rw [e]
    simp only [if_true]
    omega
  · obtain ⟨e, hr⟩ := key false r.1
    rw [e]
    simp only [Bool.false_eq_true, if_false]
    omega

/-- The differential of a curl squares to zero. -/
theorem curl_differential_sq (b : Bool) (N : ℕ) (k : Type) [CommRing k] (i : ℤ) :
    ((curl b 1 one_pos).differential N k (i + 1) (i + 1 + 1)).comp
      ((curl b 1 one_pos).differential N k i (i + 1)) = 0 := by
  refine LinearMap.ext fun x => ?_
  cases b
  · rcases (em (i = 0)) with rfl | h
    · have := (curl_chain N k (0 + 1 + 1)).2 (by decide) (by decide)
      exact Subsingleton.elim _ _
    rcases (em (i = 1)) with rfl | h'
    · have := (curl_chain N k (1 + 1)).2 (by decide) (by decide)
      rw [LinearMap.comp_apply, Subsingleton.elim ((curl false 1 one_pos).differential N k 1 _ x) 0,
        map_zero, LinearMap.zero_apply]
    have := (curl_chain N k i).2 h h'
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · rcases (em (i = -1)) with rfl | h
    · have := (curl_chain N k (-1 + 1 + 1)).1 (by decide) (by decide)
      exact Subsingleton.elim _ _
    rcases (em (i = 0)) with rfl | h'
    · have := (curl_chain N k (0 + 1)).1 (by decide) (by decide)
      rw [LinearMap.comp_apply, Subsingleton.elim ((curl true 1 one_pos).differential N k 0 _ x) 0,
        map_zero, LinearMap.zero_apply]
    have := (curl_chain N k i).1 h h'
    rw [Subsingleton.elim x 0, map_zero, map_zero]

open Classical in
/-- The choices of a state at the positive crossings lower the homological degree and those at the
negative crossings raise it, each by at most `min (a, b)`, so the chains vanish below minus the sum
of these minima over the positive crossings and above their sum over the negative ones. -/
theorem chain_support (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k] (i : ℤ)
    (h : i < -∑ c, (if D.IsPositive c then (min (D.leftColour c) (D.rightColour c) : ℤ) else 0) ∨
      ∑ c, (if D.IsPositive c then 0 else (min (D.leftColour c) (D.rightColour c) : ℤ)) < i) :
    Subsingleton (D.Chain N k i) := by
  refine @Pi.instSubsingleton _ _ fun r => absurd r.2 ?_
  have hr : ∀ c, ((r.1 c : ℕ) : ℤ) ≤ min (D.leftColour c : ℤ) (D.rightColour c) := fun c => by
    have := (r.1 c).isLt
    omega
  have h1 : -∑ c, (if D.IsPositive c then (min (D.leftColour c) (D.rightColour c) : ℤ) else 0) ≤
      D.stateDegree r.1 := by
    rw [stateDegree, neg_le_neg_iff]
    refine Finset.sum_le_sum fun c _ => ?_
    have := hr c
    by_cases hp : D.IsPositive c <;> simp [crossingSign, hp] <;> omega
  have h2 : D.stateDegree r.1 ≤
      ∑ c, (if D.IsPositive c then 0 else (min (D.leftColour c) (D.rightColour c) : ℤ)) := by
    rw [stateDegree, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have := hr c
    by_cases hp : D.IsPositive c <;> simp [crossingSign, hp] <;> omega
  omega

open Classical in
/-- For colour one the chains lie between the degrees `-P` and `M`, with `P` crossings positive and
`M` negative. -/
theorem chain_support_colour_one (D : DrawnDiagram) (hD : ∀ e, D.colour e = 1) (N : ℕ) (k : Type)
    [CommRing k] (i : ℤ)
    (h : i < -((Finset.univ.filter fun c => D.IsPositive c).card : ℤ) ∨
      ((Finset.univ.filter fun c => ¬ D.IsPositive c).card : ℤ) < i) :
    Subsingleton (D.Chain N k i) := by
  refine chain_support D N k i ?_
  simp only [leftColour, rightColour, hD, Nat.cast_one, min_self, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] at h ⊢
  simpa only [ite_not] using h

/-- A resolution with dual families and a value that is not zero has classes that are not zero. -/
theorem nontrivial_stateSpace {N : ℕ} {Γ : PlaneWeb} (h : HasDualFamilies N Γ)
    (h0 : Γ.moyEvaluation N ≠ 0) : Nontrivial (StateSpace N ℚ Γ) := by
  obtain ⟨n, d, u, v, -, -, hdet, hmoy⟩ := h
  have hn : 0 < n := by
    by_contra hn
    obtain rfl : n = 0 := by omega
    exact h0 (by rw [hmoy, Finset.univ_eq_empty, Finset.sum_empty])
  refine nontrivial_of_ne (Submodule.Quotient.mk (u ⟨0, hn⟩)) 0 fun e => hdet ?_
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩ fun b => ?_
  simp [LinearMap.mem_ker.1 ((Submodule.Quotient.mk_eq_zero _).1 e)]

open Classical in
/-- The chains of a state whose resolution has a class that is not zero are not zero in the degree
of that state. -/
theorem nontrivial_chain (D : DrawnDiagram) (N : ℕ) (r : D.State) {i : ℤ}
    (hi : D.stateDegree r = i) (h0 : (D.resolution r).moyEvaluation N ≠ 0) :
    Nontrivial (D.Chain N ℚ i) := by
  obtain ⟨x, y, hxy⟩ := nontrivial_stateSpace (D.hasDualFamilies_resolution_of_moves N
    (isTraceInvariant_hasDualFamilies N) (Brick.brickMoves_hasDualFamilies N) r) h0
  exact nontrivial_of_ne (Pi.single ⟨r, hi⟩ x) (Pi.single ⟨r, hi⟩ y) fun e => hxy (by
    simpa using congrFun e ⟨r, hi⟩)

/-- A sum of powers of `q` is not zero. -/
theorem sum_T_ne_zero (l : List ℤ) (hl : l ≠ []) :
    ((l.map LaurentPolynomial.T).sum : LaurentPolynomial ℤ) ≠ 0 := by
  intro e
  have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) e
  simp [map_list_sum, Function.comp_def, LaurentPolynomial.eval₂_T] at h
  exact hl h

/-- Both ends occur: for `gl_2` the chains of a positive curl are not zero in the degrees `-1`
and `0`, those of a negative curl in `0` and `1`. -/
theorem curl_chain_nontrivial :
    (Nontrivial ((curl true 1 one_pos).Chain 2 ℚ (-1)) ∧
        Nontrivial ((curl true 1 one_pos).Chain 2 ℚ 0)) ∧
      Nontrivial ((curl false 1 one_pos).Chain 2 ℚ 0) ∧
        Nontrivial ((curl false 1 one_pos).Chain 2 ℚ 1) := by
  have ht : ∀ b, ((curl b 1 one_pos).resolution (thick b)).moyEvaluation 2 ≠ 0 := fun b => by
    rw [ResolutionValues.curl_thick _ rfl]
    exact sum_T_ne_zero _ (List.cons_ne_nil _ _)
  have hs : ∀ b, ((curl b 1 one_pos).resolution (smoothing b)).moyEvaluation 2 ≠ 0 := fun b => by
    rw [ResolutionValues.curl_smoothing _ rfl]
    exact sum_T_ne_zero _ (List.cons_ne_nil _ _)
  refine ⟨⟨nontrivial_chain _ 2 _ ?_ (ht true), nontrivial_chain _ 2 _ ?_ (hs true)⟩,
    nontrivial_chain _ 2 _ ?_ (hs false), nontrivial_chain _ 2 _ ?_ (ht false)⟩ <;>
    simp [stateDegree, crossingSign, curl_isPositive, thick, smoothing]

/-- A crossing of two strands of colour `2` has a resolution between the extremes: for `gl_3` the
chains of such a positive curl are not zero in the degree `-1`, besides `0`, and they vanish
outside `-2, -1, 0`. -/
theorem curl_two_chain :
    Nontrivial ((curl true 2 two_pos).Chain 3 ℚ (-1)) ∧
      Nontrivial ((curl true 2 two_pos).Chain 3 ℚ 0) ∧
      ∀ i : ℤ, i < -2 ∨ 0 < i → Subsingleton ((curl true 2 two_pos).Chain 3 ℚ i) := by
  have hp : ∀ c : Fin 1, (curl true 2 two_pos).IsPositive c := fun c => by
    simp [DrawnDiagram.IsPositive, det2]
  refine ⟨nontrivial_chain _ 3 (fun _ => ⟨1, by simp [leftColour, rightColour]⟩) ?_ ?_,
    nontrivial_chain _ 3 (fun _ => ⟨0, by simp⟩) ?_ ?_, fun i hi => chain_support _ 3 ℚ i ?_⟩
  · simp [stateDegree, crossingSign, hp]
  · rw [ResolutionValues.curl_two_middle _ rfl]
    exact sum_T_ne_zero _ (List.cons_ne_nil _ _)
  · simp [stateDegree]
  · rw [ResolutionValues.curl_two_smoothing _ rfl]
    exact sum_T_ne_zero _ (List.cons_ne_nil _ _)
  · simpa [hp, leftColour, rightColour] using hi

open Classical in
/-- At a positive curl the differential sends the class of a foam into the thick resolution to
the class of that foam followed by the membrane. -/
theorem curl_differential (N : ℕ) (k : Type) [CommRing k] (c : Fin 1)
    (h₀ : (curl true 1 one_pos).stateDegree (thick true) = -1)
    (h₁ : (curl true 1 one_pos).stateDegree (smoothing true) = 0)
    (F : FoamBetween PlaneWeb.empty ((curl true 1 one_pos).resolution (thick true))) :
    (curl true 1 one_pos).differential N k (-1) 0
        (Pi.single ⟨thick true, h₀⟩ (StateSpace.foamClass N k F)) ⟨smoothing true, h₁⟩ =
      StateSpace.foamClass N k
        (F.stack ((curl true 1 one_pos).stepFoam (positive_step c).1)) := by
  simp only [differential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single (⟨thick true, h₀⟩ : {r : (curl true 1 one_pos).State //
    (curl true 1 one_pos).stateDegree r = -1})]
  · rw [Pi.single_eq_same, transition, Finset.sum_eq_single c, dif_pos (positive_step c).1,
      LinearMap.smul_apply, curl_sign, one_smul, StateSpace.foamMap_foamClass]
    · exact fun c' _ hc' => absurd (Subsingleton.elim (α := Fin 1) c' c) hc'
    · exact fun hc => absurd (Finset.mem_univ c) hc
  · exact fun r _ hr => by rw [Pi.single_eq_of_ne hr, map_zero]
  · exact fun hr => absurd (Finset.mem_univ _) hr

open Classical in
/-- The class of a foam of degree `d` at a resolution with the power `q ^ s` has degree
`d + s`. -/
theorem single_mem_chainPart (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k] {i : ℤ}
    (r : {r : D.State // D.stateDegree r = i}) (F : FoamBetween PlaneWeb.empty (D.resolution r.1))
    (hF : F.toDecoratedFoam.IsHomogeneous) :
    Pi.single r (StateSpace.foamClass N k F) ∈
      D.chainPart N k i (F.toDecoratedFoam.degree N + D.stateShift N r.1) := by
  intro r' _
  by_cases h : r' = r
  · subst h
    rw [Pi.single_eq_same]
    refine Submodule.subset_span ⟨1, 0, F, MvPolynomial.isHomogeneous_one _ _, hF, ?_, one_smul _ _⟩
    ring
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _

open Classical in
/-- A class that is not zero has no other degree. -/
theorem single_mem_chainPart_iff (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k] {i : ℤ}
    (r : {r : D.State // D.stateDegree r = i}) (F : FoamBetween PlaneWeb.empty (D.resolution r.1))
    (hF : F.toDecoratedFoam.IsHomogeneous) (h0 : StateSpace.foamClass N k F ≠ 0) {j : ℤ} :
    Pi.single r (StateSpace.foamClass N k F) ∈ D.chainPart N k i j ↔
      j = F.toDecoratedFoam.degree N + D.stateShift N r.1 := by
  have hmem := single_mem_chainPart D N k r F hF
  refine ⟨fun h => by_contra fun hj => h0 ?_, fun h => h ▸ hmem⟩
  have h1 := h r trivial
  have h2 := hmem r trivial
  rw [Pi.single_eq_same] at h1 h2
  exact Submodule.disjoint_def.1 ((StateSpace.iSupIndep_part N k _).pairwiseDisjoint
    fun e => hj (by linarith)) _ h1 h2

open Classical in
/-- At the curls the powers of `q` in numbers: for colour one a class of degree `d` is in degree
`d + N` at the thick resolution of a positive curl and `d + N - 1` at its smoothing, in `d - N` at
the thick resolution of a negative one and `d - N + 1` at its smoothing. -/
theorem curl_chainPart (N : ℕ) (k : Type) [CommRing k] {i : ℤ} :
    (∀ (r : {r : (curl true 1 one_pos).State // (curl true 1 one_pos).stateDegree r = i}),
      r.1 = thick true → ∀ F : FoamBetween PlaneWeb.empty ((curl true 1 one_pos).resolution r.1),
      F.toDecoratedFoam.IsHomogeneous →
      Pi.single r (StateSpace.foamClass N k F) ∈
        (curl true 1 one_pos).chainPart N k i (F.toDecoratedFoam.degree N + N)) ∧
    (∀ (r : {r : (curl true 1 one_pos).State // (curl true 1 one_pos).stateDegree r = i}),
      r.1 = smoothing true → ∀ F : FoamBetween PlaneWeb.empty ((curl true 1 one_pos).resolution r.1),
      F.toDecoratedFoam.IsHomogeneous →
      Pi.single r (StateSpace.foamClass N k F) ∈
        (curl true 1 one_pos).chainPart N k i (F.toDecoratedFoam.degree N + (N - 1))) ∧
    (∀ (r : {r : (curl false 1 one_pos).State // (curl false 1 one_pos).stateDegree r = i}),
      r.1 = thick false → ∀ F : FoamBetween PlaneWeb.empty ((curl false 1 one_pos).resolution r.1),
      F.toDecoratedFoam.IsHomogeneous →
      Pi.single r (StateSpace.foamClass N k F) ∈
        (curl false 1 one_pos).chainPart N k i (F.toDecoratedFoam.degree N - N)) ∧
    ∀ (r : {r : (curl false 1 one_pos).State // (curl false 1 one_pos).stateDegree r = i}),
      r.1 = smoothing false → ∀ F : FoamBetween PlaneWeb.empty ((curl false 1 one_pos).resolution r.1),
      F.toDecoratedFoam.IsHomogeneous →
      Pi.single r (StateSpace.foamClass N k F) ∈
        (curl false 1 one_pos).chainPart N k i (F.toDecoratedFoam.degree N - N + 1) := by
  refine ⟨fun r hr F hF => ?_, fun r hr F hF => ?_, fun r hr F hF => ?_, fun r hr F hF => ?_⟩
  all_goals
    convert single_mem_chainPart _ N k r F hF using 2
    simp [hr, stateShift, baseShift, crossingSign, curl_isPositive, thick, smoothing, leftColour,
      rightColour]
  all_goals ring

open Classical in
/-- For `gl_2` some class at the thick resolution of a positive curl is not zero and is in the
degree `d + 2` only. -/
theorem curl_chainPart_only
    (r : {r : (curl true 1 one_pos).State // (curl true 1 one_pos).stateDegree r = -1})
    (hr : r.1 = thick true) :
    ∃ F : FoamBetween PlaneWeb.empty ((curl true 1 one_pos).resolution r.1),
      F.toDecoratedFoam.IsHomogeneous ∧ StateSpace.foamClass 2 ℚ F ≠ 0 ∧
      ∀ j, Pi.single r (StateSpace.foamClass 2 ℚ F) ∈
        (curl true 1 one_pos).chainPart 2 ℚ (-1) j ↔ j = F.toDecoratedFoam.degree 2 + 2 := by
  obtain ⟨r, h⟩ := r
  obtain rfl : r = thick true := hr
  obtain ⟨F, hF, hne⟩ := StateSpace.exists_homogeneous_ne_zero ℚ
    (CurlZip.foamMap_membrane_ne_zero (r := thick true) (r' := smoothing true) rfl rfl
      ((curl true 1 one_pos).isSquareStep_resolution_symm
        (fun d hd => ((positive_step (0 : Fin 1)).1.1 d hd).symm)
        ((if_pos ((curl_isPositive true (0 : Fin 1)).2 rfl)).mp (positive_step (0 : Fin 1)).1.2)))
  have h0 : StateSpace.foamClass 2 ℚ F ≠ 0 := fun h => hne (by rw [h, map_zero])
  refine ⟨F, hF, h0, fun j => ?_⟩
  rw [single_mem_chainPart_iff _ 2 ℚ ⟨thick true, h⟩ F hF h0]
  simp [stateShift, baseShift, crossingSign, curl_isPositive, thick, leftColour, rightColour]

/-- A curl gives a complex, whose differential keeps the degrees. -/
theorem curl_isGradedComplex (b : Bool) (N : ℕ) (k : Type) [CommRing k] :
    IsGradedComplex ((curl b 1 one_pos).differential N k) ((curl b 1 one_pos).chainPart N k) :=
  ⟨curl_differential_sq b N k, (curl b 1 one_pos).map_chainPart_le k N,
    DrawnDiagram.isInternal_chainPart _ N k, fun _ _ h => differential_eq_zero _ N k h⟩

/-- For `gl_2` some homogeneous class at the thick resolution of a positive curl is not zero after
the membrane. -/
theorem curl_class :
    ∃ F : FoamBetween PlaneWeb.empty ((curl true 1 one_pos).resolution (thick true)),
    F.toDecoratedFoam.IsHomogeneous ∧ StateSpace.foamClass 2 ℚ F ≠ 0 ∧
      StateSpace.foamClass 2 ℚ
        (F.stack ((curl true 1 one_pos).stepFoam (positive_step (0 : Fin 1)).1)) ≠ 0 := by
  rw [stepFoam, dif_pos ((curl_isPositive true (0 : Fin 1)).2 rfl)]
  obtain ⟨F, hF, hne⟩ := StateSpace.exists_homogeneous_ne_zero ℚ
    (CurlZip.foamMap_membrane_ne_zero (r := thick true) (r' := smoothing true) rfl rfl
      ((curl true 1 one_pos).isSquareStep_resolution_symm
        (fun d hd => ((positive_step (0 : Fin 1)).1.1 d hd).symm)
        ((if_pos ((curl_isPositive true (0 : Fin 1)).2 rfl)).mp (positive_step (0 : Fin 1)).1.2)))
  refine ⟨F, hF, fun h => hne (by rw [h, map_zero]), ?_⟩
  rwa [← StateSpace.foamMap_foamClass]

/-- For `gl_2` the differential of a positive curl is not zero. -/
theorem curl_differential_ne_zero : (curl true 1 one_pos).differential 2 ℚ (-1) 0 ≠ 0 := by
  classical
  obtain ⟨F, -, -, hne⟩ := curl_class
  intro h
  have h₀ : (curl true 1 one_pos).stateDegree (thick true) = -1 := by
    simp [stateDegree, crossingSign, curl_isPositive, thick]
  have h₁ : (curl true 1 one_pos).stateDegree (smoothing true) = 0 := by
    simp [stateDegree, smoothing]
  rw [← curl_differential 2 ℚ (0 : Fin 1) h₀ h₁ F, h] at hne
  exact hne rfl

/-- On the empty diagram a nonzero polynomial of degree `d` has degree `2 d` and no other. -/
theorem empty_chainPart (N : ℕ) (k : Type) [CommRing k] (p : SymPoly N k) (hp0 : p.1 ≠ 0) (d : ℕ)
    (hp : p.1.IsHomogeneous d) (hr : ∀ r, (emptyDiagram.resolution r).numEdges = 0) (j : ℤ) :
    (fun r : {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} =>
      StateSpace.ofPolynomial N k (hr r.1) p) ∈ emptyDiagram.chainPart N k 0 j ↔ j = 2 * d := by
  have hs : ∀ r, emptyDiagram.stateShift N r = 0 := fun r => by simp [stateShift]
  constructor
  · intro h
    have := h ⟨fun c => c.elim0, by simp [stateDegree]⟩ trivial
    simpa [StateSpace.ofPolynomial_mem_part_iff N k _ hp0 hp, hs] using this
  · rintro rfl r -
    simp [StateSpace.ofPolynomial_mem_part_iff N k _ hp0 hp, hs]

/-- The empty diagram gives a complex. -/
theorem empty_isGradedComplex (N : ℕ) (k : Type) [CommRing k] :
    IsGradedComplex (emptyDiagram.differential N k) (emptyDiagram.chainPart N k) := by
  classical
  have e : ∀ i i', emptyDiagram.differential N k i i' = 0 := by
    intro i i'
    refine LinearMap.ext fun x => funext fun r' => ?_
    simp only [differential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [transition, Finset.sum_eq_zero, LinearMap.zero_apply]
    exact fun c _ => c.elim0
  refine ⟨fun i => by rw [e, e, LinearMap.comp_zero], fun i j => ?_,
    DrawnDiagram.isInternal_chainPart _ N k, fun i i' _ => e i i'⟩
  rw [e]
  rintro _ ⟨x, -, rfl⟩
  exact Submodule.zero_mem _

open Classical in
/-- Of two overlapping circles, with the first crossing thick, the differential takes a class to
minus its image by the membrane at the second crossing. -/
theorem overlap_differential (N : ℕ) (k : Type) [CommRing k]
    (r r' : (twoCircles false 1 1 one_pos one_pos).State)
    (hr : (r (0 : Fin 2) : ℕ) = 1)
    (h : (twoCircles false 1 1 one_pos one_pos).IsStepAt (1 : Fin 2) r r')
    (h₀ : (twoCircles false 1 1 one_pos one_pos).stateDegree r = -1)
    (h₁ : (twoCircles false 1 1 one_pos one_pos).stateDegree r' = 0)
    (x : StateSpace N k ((twoCircles false 1 1 one_pos one_pos).resolution r)) :
    (twoCircles false 1 1 one_pos one_pos).differential N k (-1) 0 (Pi.single ⟨r, h₀⟩ x) ⟨r', h₁⟩ =
      -StateSpace.foamMap N k ((twoCircles false 1 1 one_pos one_pos).stepFoam h) x := by
  simp only [differential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single (⟨r, h₀⟩ : {r : (twoCircles false 1 1 one_pos one_pos).State //
    (twoCircles false 1 1 one_pos one_pos).stateDegree r = -1})]
  · rw [Pi.single_eq_same, transition, Finset.sum_eq_single (1 : Fin 2), dif_pos h,
      LinearMap.smul_apply, second_sign _ (0 : Fin 2) (1 : Fin 2) rfl rfl r hr, neg_one_smul]
    · refine fun c _ hc => dif_neg fun hs => ?_
      have h' := h.2
      have he : (r' (1 : Fin 2) : ℕ) = r (1 : Fin 2) :=
        congrArg Fin.val (hs.1 _ (Ne.symm hc))
      split_ifs at h' <;> omega
    · exact fun hc => absurd (Finset.mem_univ _) hc
  · exact fun s _ hs => by rw [Pi.single_eq_of_ne hs, map_zero]
  · exact fun hs => absurd (Finset.mem_univ _) hs

/-- For every diagram, whatever the number of its crossings, two successive differentials compose
to zero: the membranes at two crossings commute and their signs differ. -/
theorem differential_sq (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k] (i : ℤ) :
    (D.differential N k (i + 1) (i + 1 + 1)).comp (D.differential N k i (i + 1)) = 0 :=
  D.differential_comp N k i

/-- Two circles crossing twice: the two ways round the square of steps cancel. -/
theorem overlap_differential_sq (N : ℕ) (k : Type) [CommRing k] (i : ℤ) :
    ((twoCircles false 1 1 one_pos one_pos).differential N k (i + 1) (i + 1 + 1)).comp
      ((twoCircles false 1 1 one_pos one_pos).differential N k i (i + 1)) = 0 :=
  differential_sq _ N k i

/-- The pieces that are everything in the degree `i` and zero elsewhere make a grading. -/
theorem isInternal_ite (i : ℤ) :
    DirectSum.IsInternal fun j => if j = i then (⊤ : Submodule ℤ ℤ) else ⊥ := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun j => ?_) (eq_top_iff.2 (le_iSup_of_le i (by rw [if_pos rfl])))
  rcases eq_or_ne j i with rfl | hj
  · have e : (⨆ k, ⨆ (_ : k ≠ j), if k = j then (⊤ : Submodule ℤ ℤ) else ⊥) = ⊥ :=
      eq_bot_iff.2 (iSup₂_le fun k hk => by rw [if_neg hk])
    rw [e]
    exact disjoint_bot_right
  · rw [if_neg hj]
    exact disjoint_bot_left

/-- Pieces that do not add up directly make no complex of graded modules, even with zero maps:
neither the pieces that are all zero nor those that are all everything. -/
theorem not_isGradedComplex_pieces :
    ¬ IsGradedComplex (C := fun _ => ℤ) (fun _ _ => (0 : ℤ →ₗ[ℤ] ℤ))
        (fun _ _ => (⊥ : Submodule ℤ ℤ)) ∧
      ¬ IsGradedComplex (C := fun _ => ℤ) (fun _ _ => (0 : ℤ →ₗ[ℤ] ℤ))
        (fun _ _ => (⊤ : Submodule ℤ ℤ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (h.2.2.1 0).submodule_iSup_eq_top
    rw [iSup_const] at h1
    exact bot_ne_top h1
  · exact one_ne_zero (Submodule.disjoint_def.1
      ((h.2.2.1 0).submodule_iSupIndep.pairwiseDisjoint (zero_ne_one (α := ℤ))) (1 : ℤ) trivial
      trivial)

/-- Identities in a row are no complex: their composite is not zero. -/
theorem not_isGradedComplex_id :
    ¬ IsGradedComplex (C := fun _ => ℤ)
      (fun i i' => if i' = i + 1 then (LinearMap.id : ℤ →ₗ[ℤ] ℤ) else 0)
      fun _ j => if j = 0 then (⊤ : Submodule ℤ ℤ) else ⊥ := fun h =>
  by simpa using LinearMap.congr_fun (h.1 0) 1

/-- A map of degree one for the grading is no differential of a complex of graded modules: the
zero maps are, the identity from the degree `0` to a module graded in the degree `1` is not. -/
theorem not_isGradedComplex_shift :
    IsGradedComplex (C := fun _ => ℤ) (fun _ _ => (0 : ℤ →ₗ[ℤ] ℤ))
        (fun i j => if j = i then (⊤ : Submodule ℤ ℤ) else ⊥) ∧
      ¬ IsGradedComplex (C := fun _ => ℤ)
        (fun i i' => if i = 0 ∧ i' = 1 then (LinearMap.id : ℤ →ₗ[ℤ] ℤ) else 0)
        (fun i j => if j = i then (⊤ : Submodule ℤ ℤ) else ⊥) := by
  refine ⟨⟨fun _ => LinearMap.comp_zero _, fun i j => ?_, isInternal_ite, fun _ _ _ => rfl⟩,
    fun h => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact Submodule.zero_mem _
  · have h1 := h.2.1 0 0 ⟨1, by simp, rfl⟩
    simp at h1

/-- Away from the degree `0` too: maps that do not square to zero from the degree `-3`, or that
move the grading from the degree `-1`, form no complex of graded modules. -/
theorem not_isGradedComplex_negative :
    ¬ IsGradedComplex (C := fun _ => ℤ)
        (fun i i' => if i' = i + 1 ∧ (i = -3 ∨ i = -2) then (LinearMap.id : ℤ →ₗ[ℤ] ℤ) else 0)
        (fun _ j => if j = 0 then (⊤ : Submodule ℤ ℤ) else ⊥) ∧
      ¬ IsGradedComplex (C := fun _ => ℤ)
        (fun i i' => if i = -1 ∧ i' = 0 then (LinearMap.id : ℤ →ₗ[ℤ] ℤ) else 0)
        (fun i j => if j = i then (⊤ : Submodule ℤ ℤ) else ⊥) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := LinearMap.congr_fun (h.1 (-3)) 1
    simp at h1
  · have h1 := h.2.1 (-1) (-1) ⟨1, by simp, rfl⟩
    simp at h1

/-- Every drawn diagram, with any colours, gives a complex of graded modules over the symmetric
polynomials: this is the grading `chainPart` of its complex. -/
theorem diagram_isGradedComplex (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k] :
    IsGradedComplex (D.differential N k) (D.chainPart N k) :=
  D.isComplex N k

/-- A map that skips a height is no differential of a complex. -/
theorem not_isGradedComplex_skip :
    ¬ IsGradedComplex (C := fun _ => ℤ)
      (fun i i' => if i = 0 ∧ i' = 2 then (LinearMap.id : ℤ →ₗ[ℤ] ℤ) else 0)
      (fun _ j => if j = 0 then (⊤ : Submodule ℤ ℤ) else ⊥) := fun h => by
  simpa using LinearMap.congr_fun (h.2.2.2 0 2 (by decide)) 1

/-- The multiplication by `2` from height `0` to height `1`, both in the degree `3`, is a complex
of graded modules, and the boundaries in height `1` are the even numbers in the degree `3` and
zero in the others, and no cycle but zero is in height `0`: the cohomology is `ℤ/2` in bidegree
`(1, 3)` only. -/
theorem two_cohomology :
    IsGradedComplex (C := fun _ => ℤ)
        (fun i i' => if i = 0 ∧ i' = 1 then (2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ) else 0)
        (fun _ j => if j = 3 then (⊤ : Submodule ℤ ℤ) else ⊥) ∧
      (∀ j x : ℤ, x ∈ (if j = 3 then (⊤ : Submodule ℤ ℤ) else ⊥).map
        ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ↔ if j = 3 then 2 ∣ x else x = 0) ∧
      ∀ x : ℤ, ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) x = 0 → x = 0 := by
  refine ⟨⟨fun i => ?_, fun i j => ?_, fun i => isInternal_ite 3, fun i i' h => ?_⟩,
    fun j x => ?_, fun x hx => ?_⟩
  · ext
    by_cases h : i = 0
    · subst h
      simp
    · simp [h]
  · rintro _ ⟨x, hx, rfl⟩
    by_cases h : j = 3
    · simp [h]
    · simp only [h, if_false] at hx ⊢
      rw [(Submodule.mem_bot ℤ).1 hx, map_zero]
      exact zero_mem _
  · show (if i = 0 ∧ i' = 1 then (2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ) else 0) = 0
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h rfl
  · by_cases hj : j = 3
    · simp [hj, dvd_iff_exists_eq_mul_left, mul_comm, eq_comm]
    · simp [hj]
  · simpa using hx

section Family

open DirectSum

variable {k : Type} [CommRing k] (G : ℤ → CochainComplex (ModuleCat.{0} k) ℤ)

/-- A family of cochain complexes of modules, one in each degree `j`, gives a complex of graded
modules: the direct sums with the differentials summand by summand.  With `k = ℤ` these are the
complexes of graded abelian groups. -/
theorem family_isGradedComplex :
    IsGradedComplex (R := k) (C := fun i => ⨁ j, (G j).X i)
      (fun i i' => DFinsupp.mapRange.linearMap fun j => ((G j).d i i').hom)
      (fun i j => LinearMap.range (DirectSum.lof k ℤ (fun j => (G j).X i) j)) := by
  classical
  refine ⟨fun i => ?_, fun i j => ?_, fun i => ?_, fun i i' h => ?_⟩
  · refine LinearMap.ext fun x => DFinsupp.ext fun j => ?_
    exact LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom ((G j).d_comp_d i (i + 1) (i + 1 + 1))) (x j)
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨((G j).d i (i + 1)).hom x, DFinsupp.ext fun l => ?_⟩
    show DFinsupp.single (β := fun l => (G l).X (i + 1)) j (((G j).d i (i + 1)).hom x) l =
      ((G l).d i (i + 1)).hom (DFinsupp.single (β := fun l => (G l).X i) j x l)
    rcases eq_or_ne l j with rfl | hl
    · simp
    · simp [DFinsupp.single_eq_of_ne hl]
  · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · refine iSupIndep_def.2 fun j => Submodule.disjoint_def.2 ?_
      rintro _ ⟨x, rfl⟩ hx
      have h0 : (⨆ j' ≠ j, LinearMap.range (DirectSum.lof k ℤ (fun j => (G j).X i) j')) ≤
          LinearMap.ker (DirectSum.component k ℤ (fun j => (G j).X i) j) := by
        refine iSup₂_le fun j' hj' => ?_
        rintro _ ⟨y, rfl⟩
        simp [DirectSum.component.of, hj']
      have hx0 : x = 0 := by simpa using h0 hx
      rw [hx0, map_zero]
    · refine eq_top_iff.2 fun x _ => ?_
      induction x using DirectSum.induction_on with
      | zero => exact zero_mem _
      | of j y => exact Submodule.mem_iSup_of_mem j ⟨y, rfl⟩
      | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  · refine LinearMap.ext fun x => DFinsupp.ext fun j => ?_
    show ((G j).d i i').hom (x j) = 0
    rw [(G j).shape i i' fun e : i + 1 = i' => h e.symm]
    rfl

end Family

section Splitting

open DirectSum

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] {C : ℤ → Type}
  [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module k (C i)]
  [∀ i, IsScalarTower k R (C i)] {d : ∀ i i', C i →ₗ[R] C i'} {P : ∀ i, ℤ → Submodule k (C i)}

/-- The cohomology of a complex of graded modules splits: in height `i` it is the direct sum over
the degrees `j` of the cycles of degree `j` modulo the boundaries of degree `j`. -/
theorem cohomology_splits (h : IsGradedComplex d P) (i : ℤ) :
    Nonempty ((⨁ j, (↥(P i j ⊓ LinearMap.ker ((d i (i + 1)).restrictScalars k)) ⧸
        ((P (i - 1) j).map ((d (i - 1) i).restrictScalars k)).comap
          (P i j ⊓ LinearMap.ker ((d i (i + 1)).restrictScalars k)).subtype)) ≃ₗ[k]
      (↥(LinearMap.ker ((d i (i + 1)).restrictScalars k)) ⧸
        (LinearMap.range ((d (i - 1) i).restrictScalars k)).comap
          (LinearMap.ker ((d i (i + 1)).restrictScalars k)).subtype)) := by
  classical
  have indep : ∀ (l : ℤ) (s : Finset ℤ) (z : ℤ → C l), (∀ j, z j ∈ P l j) →
      ∑ j ∈ s, z j = 0 → ∀ j ∈ s, z j = 0 := fun l s z hz h0 =>
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 (h.2.2.1 l).submodule_iSupIndep s z
      (fun j _ => hz j) h0
  have decomp : ∀ (l : ℤ) (x : C l), ∃ f : ℤ →₀ C l, (∀ j, f j ∈ P l j) ∧ f.sum (fun _ v => v) = x :=
    fun l x => (Submodule.mem_iSup_iff_exists_finsupp _ _).1
      ((h.2.2.1 l).submodule_iSup_eq_top.ge (Submodule.mem_top (x := x)))
  set Z := LinearMap.ker ((d i (i + 1)).restrictScalars k) with hZ
  set B := (LinearMap.range ((d (i - 1) i).restrictScalars k)).comap Z.subtype with hB
  let φ : ∀ j, (↥(P i j ⊓ Z) ⧸ ((P (i - 1) j).map ((d (i - 1) i).restrictScalars k)).comap
      (P i j ⊓ Z).subtype) →ₗ[k] ↥Z ⧸ B := fun j =>
    Submodule.mapQ _ B (Submodule.inclusion inf_le_right) fun x hx =>
      LinearMap.map_le_range (f := (d (i - 1) i).restrictScalars k) hx
  refine ⟨LinearEquiv.ofBijective (DirectSum.toModule k ℤ _ φ)
    ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun q => ?_⟩⟩
  · choose x hx using fun j => Submodule.Quotient.mk_surjective _ (y j)
    have hy' : Submodule.Quotient.mk (∑ j ∈ y.support, Submodule.inclusion inf_le_right (x j) : Z) =
        (0 : ↥Z ⧸ B) := by
      rw [← hy]
      conv_rhs => rw [← DirectSum.sum_support_of y]
      simp only [map_sum, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
      rw [← Submodule.mkQ_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← hx j]; rfl
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero B).1 hy'
    obtain ⟨f, hf, hsum⟩ := decomp _ w
    refine DFinsupp.ext fun j => ?_
    by_cases hj : j ∈ y.support
    swap
    · exact DFinsupp.notMem_support_iff.1 hj
    rw [← hx j]
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨f j, hf j, ?_⟩
    let s := insert j (y.support ∪ f.support)
    let z : ℤ → C i := fun l => (d (i - 1) i).restrictScalars k (f l) -
      (if l ∈ y.support then (x l).1 else 0)
    have hz : ∀ l, z l ∈ P i l := fun l => by
      refine sub_mem ?_ ?_
      · have key : ∀ i₀ i', i₀ + 1 = i' → ∀ v ∈ P i₀ l, (d i₀ i').restrictScalars k v ∈ P i' l := by
          rintro i₀ _ rfl v hv
          exact h.2.1 i₀ l ⟨v, hv, rfl⟩
        exact key _ _ (by omega) _ (hf l)
      · split_ifs
        exacts [(x l).2.1, zero_mem _]
    have h0 : ∑ l ∈ s, z l = 0 := by
      simp only [z, Finset.sum_sub_distrib, sub_eq_zero]
      rw [← map_sum, ← Finset.sum_filter, ← Finsupp.sum_of_support_subset f
        (s := s) (fun l hl => Finset.mem_insert_of_mem (Finset.mem_union_right _ hl))
        (fun _ v => v) (fun _ _ => rfl), hsum, hw,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.2
          fun l hl => Finset.mem_insert_of_mem (Finset.mem_union_left _ hl)]
      simp
    have := indep i s z hz h0 j (Finset.mem_insert_self _ _)
    rw [sub_eq_zero] at this
    rw [this, if_pos hj]
    rfl
  · induction q using Submodule.Quotient.induction_on with | _ x => ?_
    obtain ⟨f, hf, hsum⟩ := decomp i x.1
    have hcyc : ∀ j, (d i (i + 1)).restrictScalars k (f j) = 0 := fun j => by
      refine indep (i + 1) (insert j f.support) _ (fun l => h.2.1 i l ⟨_, hf l, rfl⟩) ?_ j
        (Finset.mem_insert_self _ _)
      rw [← map_sum, ← Finsupp.sum_of_support_subset f (Finset.subset_insert _ _)
        (fun _ v => v) (fun _ _ => rfl), hsum]
      exact x.2
    refine ⟨∑ j ∈ f.support, DirectSum.lof k ℤ _ j
      (Submodule.Quotient.mk ⟨f j, hf j, hcyc j⟩), ?_⟩
    simp only [map_sum, DirectSum.toModule_lof]
    show ∑ j ∈ f.support, φ j (Submodule.Quotient.mk ⟨f j, hf j, hcyc j⟩) = _
    show ∑ j ∈ f.support, B.mkQ (Submodule.inclusion inf_le_right
      (⟨f j, hf j, hcyc j⟩ : ↥(P i j ⊓ Z))) = B.mkQ x
    rw [← map_sum]
    refine congrArg (Submodule.mkQ B) (Subtype.ext ?_)
    rw [Submodule.coe_sum]
    exact hsum

end Splitting

end GlFoam.ComplexTest
