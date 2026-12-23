/-
The route of a generic tight curve and its value.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.DoublePointParity
import Canon.Lemmas.QuantumTrace.SLn.SnakeMonodromy
import Canon.Lemmas.QuantumTrace.SLn.Tighten.GenericRepresentative

/-!
# The value of a tight curve

A generically immersed tight curve with the itinerary `l` gives a closed chain with the steps of
`l`, whose value is the trace of the monodromy along `l` with the sign of the number of double
points of the curve.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_tightRoute`.
-/

open scoped Manifold ContDiff
open Set Skein.SnakePaths

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

open Classical in
/-- The trace of the monodromy along a tight itinerary is the trace of its steps. -/
theorem IsTightLoop.trace_monodromy {β : C(AddCircle (1 : ℝ), S)}
    {l : List (F × Fin 3 × Bool)} (hl : lam.IsTightLoop β l) [Fintype F]
    {A : Type*} [CommRing A] {n : ℕ} (x : lam.smallVertices n → Aˣ)
    (yF : F → SmallVertex n → Aˣ)
    (hy : ∀ v, x v = ∏ p ∈ Finset.univ.filter (fun p : F × SmallVertex n =>
      lam.smallVertex p.1 p.2 = v), yF p.1 p.2) :
    (lam.monodromy n x (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace =
      ((l.map fun t => stepMatrix (yF t.1) t.2.1 t.2.2).prod).trace := by
  obtain ⟨-, t, η, -, h⟩ := hl
  exact Skein.SnakePaths.trace_monodromy x yF hy l fun i hi => by
    obtain ⟨-, -, -, -, -, -, -, h1, h2⟩ := h i hi
    exact ⟨h1, h2⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

open Classical in
/-- **The route of a generic tight curve.**  Its steps are those of the itinerary, its entry word
is that of a cut of the curve, and its value is the trace of the monodromy with the sign of the
number of double points. -/
theorem IsSmooth.exists_tightRoute {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {β : C(AddCircle (1 : ℝ), S)} (hβ : IsGenericLoop (𝓡∂ 2) β)
    {l : List (F × Fin 3 × Bool)} (hl : lam.IsTightLoop β l) [Fintype F]
    {A : Type*} [CommRing A] {n : ℕ} (x : lam.smallVertices n → Aˣ)
    (yF : F → SmallVertex n → Aˣ)
    (hy : ∀ v, x v = ∏ p ∈ Finset.univ.filter (fun p : F × SmallVertex n =>
      lam.smallVertex p.1 p.2 = v), yF p.1 p.2) :
    ∃ (L : List (PlacedStep F)) (t : ℕ → ℝ) (f : ℕ → F) (a b : ℕ → Fin 3)
      (y : ℕ → ℝ → Fin 3 → ℝ),
      lam.IsLiftedLoop (fun s : ℝ => β (s : AddCircle (1 : ℝ))) l.length t f a b y ∧
      L.map Prod.fst = steps l.length f a b ∧
      L.map Prod.fst = l.map (fun s => (s.1, s.2.1, exitSide s.2.1 s.2.2)) ∧
      IsClosedRoute lam.IsMate L ∧ (ends L).Nodup ∧
      (∀ lab : F × Fin 3 → E × Bool,
        entryWord lab L = (steps l.length f a b).map fun s => lab (entry s)) ∧
      chordParity (pieces L) = ({p | ∃ a b, a ≠ b ∧ β a = p ∧ β b = p}.ncard : ZMod 2) ∧
      routeValue yF L = (-1) ^ ((n - 1) * {p | ∃ a b, a ≠ b ∧ β a = p ∧ β b = p}.ncard) *
        (lam.monodromy n x (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace := by
  have : NeZero l.length := ⟨fun h0 => hl.1 (List.length_eq_zero_iff.1 h0)⟩
  obtain ⟨t, y, hlift, hinj, hpos⟩ := hl.exists_isLiftedLoop
  obtain ⟨u, hchain, hnd, -, hpar⟩ :=
    h.exists_positions_chordParity hβ hlift (fun j _ => hpos j) fun j _ => hinj j
  refine ⟨_, t, _, _, _, y, hlift, ?_, ?_, hchain, hnd, fun lab => ?_, hpar, ?_⟩
  · simp [steps, List.map_map, Function.comp_def]
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < l.length := by simpa using h2
    simp [cycleIdx_natCast hi]
  · simp [entryWord, steps, entry, List.map_map, Function.comp_def]
  · rw [routeValue_eq_trace_stepMatrix (y := yF) (steps := l), hpar, signPow_natCast,
      hl.trace_monodromy x yF hy]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < l.length := by simpa using h2
    simp [cycleIdx_natCast hi]

end Surface.IdealTriangulation
