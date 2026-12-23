/-
From the official notions of singular knots, positive resolutions, chord diagrams and symbols to
closed curves in coordinates.
-/
import Canon.Lemmas.Vassiliev.CurveVal
import Canon.Lemmas.Vassiliev.IsolatedChord
import Canon.Lemmas.ChordDiagram.Endpoints

/-!
# Bridge between singular knots and closed curves in coordinates

The one-term relation is proved for plain functions `ℝ → ℝ³` (`Canon/Lemmas/Vassiliev/Curve.lean`).
The file `Canon/Lemmas/Vassiliev/CurveVal.lean` passes between knots and curves. This file
carries the remaining hypotheses and the conclusion across: a positive resolution of a singular
knot is a positive unfolding of curves on the whole of `ℝ ^ k`; the chord diagram of a singular
knot with `k` double points has order `k`; the chord diagram of the singular knot of a curve is
the chord diagram of its chord parameters; an isolated chord of the chord diagram is an isolated
chord of the parameters; and the value `0` of the symbol follows from the vanishing of the
alternating sums over positive unfoldings of curves.
-/

open scoped Manifold ContDiff

namespace Knot.MarkedSingularLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k : ℕ}

/-- The chord diagram of a singular link with `k` double points has order `k`. -/
theorem order_chordDiagram (K : MarkedSingularLink I M n k) : K.chordDiagram.order = k :=
  ChordDiagram.order_ofEndpoints _

end Knot.MarkedSingularLink

namespace Vassiliev

open Knot

variable {k : ℕ} {A : Type*}

/-! ### From positive resolutions to positive unfoldings of curves -/

/-- **Positive resolutions as unfoldings of curves.** A positive complete resolution `T` of a
singular knot `K` in `ℝ³` comes from a family of curves that is a positive unfolding on every
cube, with the double points at the parameters of the two preimages of each double point of `K`;
its centre is the curve of `K` and its corners `(± 1, …, ± 1)` are the curves of the knots
`T ε`. -/
theorem exists_isPosUnfOn_of_isPositiveResolution
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)
    (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hT : K.IsPositiveResolution T) (δ : ℝ) :
    ∃ X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3),
      IsPosUnfOn δ X (fun j => (K.branch j true).2) (fun j => (K.branch j false).2) ∧
      X 0 = K 0 ∧ ∀ ε, X (cubeCorner 1 ε) = T ε 0 := by
  obtain ⟨F, hF, hpos, hTF⟩ := hT
  refine ⟨fun u t => F u 0 t, isPosUnfOn_of_isUnfolding K hF hpos δ,
    funext fun t => hF.apply_zero 0 t, fun ε => funext fun t => ?_⟩
  rw [hTF ε 0 t]
  rfl

/-! ### The chord diagram of the singular knot of a curve -/

/-- The chord diagram of the singular knot of a singular closed curve is the chord diagram of
its chord parameters. -/
theorem IsSingCurve.chordDiagram_singularLink {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {a b : Fin k → ℝ} (hκ : IsSingCurve κ a b) (hab : IsChordParams a b) :
    (hκ.singularLink hab).chordDiagram =
      ChordDiagram.ofEndpoints (fun (j : Fin k) (c : Bool) =>
        ((0 : Fin 1), toIcoMod Real.two_pi_pos 0 (if c then a j else b j))) :=
  rfl

/-! ### Isolated chords -/

/-- Lifting to the period intervals that start at two different points `p`, `q` of the circle:
a point comes before `q` in the interval from `p` exactly when it does not come before `p` in
the interval from `q`. -/
theorem toIcoMod_lt_iff_not_toIcoMod_lt {p q : ℝ} (hpq : ¬ SamePt p q) (x : ℝ) :
    toIcoMod Real.two_pi_pos p x < toIcoMod Real.two_pi_pos p q ↔
      ¬ toIcoMod Real.two_pi_pos q x < toIcoMod Real.two_pi_pos q p := by
  set q' := toIcoMod Real.two_pi_pos p q with hq'
  set x' := toIcoMod Real.two_pi_pos p x with hx'
  have hq1 : p ≤ q' := left_le_toIcoMod _ _ _
  have hq2 : q' < p + 2 * Real.pi := toIcoMod_lt_right _ _ _
  have hx1 : p ≤ x' := left_le_toIcoMod _ _ _
  have hx2 : x' < p + 2 * Real.pi := toIcoMod_lt_right _ _ _
  have hq3 : p < q' := by
    refine lt_of_le_of_ne hq1 fun h => hpq ?_
    have := samePt_toIcoMod p q
    rw [← hq', ← h] at this
    exact this
  -- lifts from `q` and from `q'` differ by a constant
  have hshift : ∀ y, toIcoMod Real.two_pi_pos q y =
      toIcoMod Real.two_pi_pos q' y + toIcoDiv Real.two_pi_pos p q • (2 * Real.pi) := by
    intro y
    have h0 : q = q' + toIcoDiv Real.two_pi_pos p q • (2 * Real.pi) :=
      (toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos p q).symm
    conv_lhs => rw [h0]
    rw [toIcoMod_add_zsmul']
  rw [hshift x, hshift p, add_lt_add_iff_right]
  have hp' : toIcoMod Real.two_pi_pos q' p = p + 2 * Real.pi := by
    rw [toIcoMod_eq_iff]
    refine ⟨⟨hq2.le, by linarith⟩, -1, by simp⟩
  have hxx : toIcoMod Real.two_pi_pos q' x = toIcoMod Real.two_pi_pos q' x' := by
    rw [hx', toIcoMod_toIcoMod]
  rw [hp', hxx]
  by_cases hc : q' ≤ x'
  · have h1 : toIcoMod Real.two_pi_pos q' x' = x' :=
      (toIcoMod_eq_self Real.two_pi_pos).2 ⟨hc, by linarith⟩
    rw [h1]
    exact iff_of_false (not_lt.2 hc) (not_not.2 hx2)
  · have hc' : x' < q' := not_le.1 hc
    have h1 : toIcoMod Real.two_pi_pos q' x' = x' + 2 * Real.pi := by
      rw [toIcoMod_eq_iff]
      refine ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
    rw [h1]
    exact iff_of_true hc' (by linarith)

/-- **Isolated chords, from diagrams to parameters.** If the chord diagram of a singular knot has
an isolated chord, then some chord of the parameters of its double points is isolated: every
other double point has both of its parameters on the same side of that chord. -/
theorem exists_isIsolatedChord_of_hasIsolatedChord {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (K : MarkedSingularLink I M 1 k)
    (h : K.chordDiagram.HasIsolatedChord) :
    ∃ j₀, IsIsolatedChord (fun j => (K.branch j true).2) (fun j => (K.branch j false).2) j₀ := by
  obtain ⟨j₀, b₀, -, -, hiso⟩ := K.exists_isolated_of_hasIsolatedChord h
  refine ⟨j₀, fun j hj => ?_⟩
  cases b₀
  · -- the lifts start at the second preimage of the double point `j₀`
    have hne : ¬ SamePt (K.branch j₀ true).2 (K.branch j₀ false).2 :=
      (isChordParams_branch K).2.2 j₀ j₀
    simp only [Bool.not_false] at hiso
    rw [toIcoMod_lt_iff_not_toIcoMod_lt hne, toIcoMod_lt_iff_not_toIcoMod_lt hne]
    rcases hiso j hj with h1 | h1
    · exact iff_of_false (not_not.2 (h1 true).2) (not_not.2 (h1 false).2)
    · exact iff_of_true (not_lt.2 (h1 true).1.le) (not_lt.2 (h1 false).1.le)
  · simp only [Bool.not_true] at hiso
    rcases hiso j hj with h1 | h1
    · exact iff_of_true (h1 true).2 (h1 false).2
    · exact iff_of_false (not_lt.2 (h1 true).1.le) (not_lt.2 (h1 false).1.le)

/-! ### The one-term relation, from curves to knots -/

/-- **Bridge for the one-term relation.** Let `v` be a Vassiliev invariant of knots in `ℝ³` of
order at most `n` and `D` a chord diagram of order `n` with an isolated chord. If the alternating
sum of `curveVal v` over the corners `(± 1, …, ± 1)` vanishes for every positive unfolding of
curves with `n` double points one of whose chords is isolated, then the symbol of `v` takes the
value `0` at `D`. -/
theorem isSymbolAt_zero_of_cornerSum_eq_zero [AddCommGroup A] {n : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    {D : ChordDiagram.OnCircles 1} (hn : D.order = n) (hD : D.HasIsolatedChord)
    (hv : Link.IsVassilievOfOrderLE n v)
    (hraw : ∀ (a b : Fin n → ℝ) (X : (Fin n → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (j₀ : Fin n),
      IsChordParams a b → IsPosUnfOn 2 X a b → IsIsolatedChord a b j₀ →
        cornerSum (curveVal v) X 1 = 0) : IsSymbolAt v D 0 := by
  refine ⟨hn.symm ▸ hv, fun k K T hKD hT => ?_⟩
  have hk : k = n := by rw [← hn, ← hKD, MarkedSingularLink.order_chordDiagram]
  subst hk
  obtain ⟨X, hX, -, hcorner⟩ := exists_isPosUnfOn_of_isPositiveResolution K T hT 2
  obtain ⟨j₀, hj₀⟩ := exists_isIsolatedChord_of_hasIsolatedChord K (hKD ▸ hD)
  rw [sum_eq_cornerSum_curveVal v T hcorner]
  exact hraw _ _ X j₀ (isChordParams_branch K) hX hj₀

end Vassiliev
