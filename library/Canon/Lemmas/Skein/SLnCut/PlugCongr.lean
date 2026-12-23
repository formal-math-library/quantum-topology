/-
Plugged webs whose edges agree with given curves.
-/
import Canon.Lemmas.Skein.SLnCut.PlugWeb

/-!
# Plugged webs with given edges

If the edges of a plugged web without new arcs agree on `[0, 1]` with given framed curves, the
web records what these record.

## Main results

* `Skein.framedPoints_eq_of_eqOn`: curves which agree have the same framed points.
* `Skein.WallTangle.IsBase.plug_eq_of_eqOn`: the plugged web.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- Curves which agree on a set have the same framed points there. -/
theorem framedPoints_eq_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F G : ℝ → TangentBundle J M} {s : Set ℝ} (h : EqOn F G s) :
    framedPoints F s = framedPoints G s := by
  simp only [framedPoints_eq_iUnion]
  refine iUnion₂_congr fun t ht => framedPointsAt_congr (h ht) one_pos ?_
  rw [one_smul]
  have h1 := mfderivWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := J) (s := s) (x := t)
    (f₁ := fun t => (F t).proj) (f := fun t => (G t).proj)
    (fun u hu => congrArg Bundle.TotalSpace.proj (h hu))
    (congrArg Bundle.TotalSpace.proj (h ht))
  show (mfderivWithin 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s t (1 : ℝ) : E) =
    mfderivWithin 𝓘(ℝ, ℝ) J (fun t => (G t).proj) s t (1 : ℝ)
  rw [h1]
  rfl

namespace WallTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n k nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e e' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ} {line : Fin k → ℝ} {T : Data n k 0}

/-- A plugged web without new arcs whose edges and states agree with given ones records these. -/
theorem IsBase.plug_eq_of_eqOn (hB : IsBase o ψ f n c e loc δ line)
    {s s' : Fin nE → Bool → Fin n} (hT : IsTangle (fun i => (loc i).2) line T)
    (heq : ∀ j, EqOn (windowEdge ψ f e loc δ T j) (e' j) (Icc 0 1))
    (hin : ∀ i, T.state (.inl i) (loc i).2 = s' (loc i).1 (loc i).2)
    (hout : ∀ y, (∀ i, loc i ≠ y) → s y.1 y.2 = s' y.1 y.2) :
    (hB.plug s hT).frames = webFrames c e' ∧ (hB.plug s hT).vertices = webVertices e' ∧
      (hB.plug s hT).states = webStates e' s' := by
  have hedge : ∀ J : Fin (nE + 0), EqOn (plugEdge ψ f e loc δ T J) (e' J) (Icc 0 1) := by
    intro J
    induction J using Fin.addCases with
    | left j => rw [plugEdge_castAdd]; exact heq j
    | right a => exact a.elim0
  have hend : ∀ x, endFrame (plugEdge ψ f e loc δ T) x = endFrame e' x :=
    fun x => hedge x.1 (endTime_mem x.2)
  have hs : plugState s loc T = s' := by
    funext J b
    induction J using Fin.addCases with
    | right a => exact a.elim0
    | left j =>
      simp only [plugState, Fin.append_left]
      split_ifs with h
      · have e1 := h.choose_spec
        have e2 := hin h.choose
        rw [e1] at e2
        exact e2
      · exact hout (j, b) fun i hi => h ⟨i, hi⟩
  refine ⟨?_, ?_, funext fun l => ?_⟩
  · exact congrArg (_ ∪ ·) (iUnion_congr fun J => framedPoints_eq_of_eqOn (hedge J))
  · simp only [IsBase.plug, webVertices, hend]
    rfl
  · simp only [IsBase.plug, webStates, hend, hs]
    rfl

end WallTangle

end Skein
