import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.SingleArc
import Canon.Other.Proofs.LinkHomology.BarNatan.State

/-!
# Crossingless tangles over a disc

In the tangle of a link over a disc without crossings two ends joined by the smoothing are joined
by the link over the disc. If it has no ends, it has a circle as soon as something is over the
disc; it has none if every connected part over the disc is mapped injectively to the line.

## Main results

* `Link.IsFilling.exists_preconnected_join`;
* `Link.IsFilling.numFreeCircles_pos`, `Link.IsFilling.numFreeCircles_eq_zero`.
-/

noncomputable section

open Set Function Sum

namespace Canon.Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {e : Fin m → PictureEnd}
  {T : VirtualTangleDiagram m} {point : Fin T.numCrossings → ℝ × ℝ}
  {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

namespace IsFilling

/-- Without crossings the ends of an arc are joined by the link over the disc. -/
theorem exists_preconnected_join (h : L.IsFilling (.disc c r) e T point ends circle)
    [IsEmpty (Fin T.numCrossings)] (j : Fin m) :
    ∃ S, IsPreconnected S ∧ S ⊆ L.overDisc c r ∧ (e j).1 ∈ S ∧
      (e (T.stateOtherEnd ∅ j)).1 ∈ S := by
  have hP := h.isPiece
  obtain ⟨k, hk⟩ : ∃ k, T.edge (inr j) = inr k := by
    rcases hz : T.edge (inr j) with ⟨z, -⟩ | k
    exacts [isEmptyElim z, ⟨k, rfl⟩]
  have hjk : T.stateOtherEnd ∅ j = k := (T.stateOtherEnd_eq_iff ∅).2 ((T.stateJoins_iff ∅).2
    ⟨fun e => T.edge_ne (inr j) (hk.trans (e ▸ rfl)), .rel _ _ (.inl hk)⟩)
  rw [hjk]
  -- one of the two enters
  suffices key : ∀ o o', T.edge (inr o) = inr o' → (e o).2 = false →
      ∃ S, IsPreconnected S ∧ S ⊆ L.overDisc c r ∧ (e o).1 ∈ S ∧ (e o').1 ∈ S by
    cases hj : (e j).2
    · exact key j k hk hj
    · obtain ⟨S, h₁, h₂, h₃, h₄⟩ := key k j (by rw [← hk, T.edge_edge]) (by
        have := hP.arc_flag (inr j)
        simpa [tangleArc, hk, setsOff, ArcCode.crossingPointEquiv, hj] using this)
      exact ⟨S, h₁, h₂, h₄, h₃⟩
  intro o o' ho hflag
  obtain ⟨i, s, δ, hδ, hx, hy, -, -, hin⟩ := hP.runsThrough (inr o) (by simp [setsOff, hflag])
  have hy' : L.curve i (s + δ) = (e o').1 := hy.trans (by
    simp [tangleArc, ho, setsOff, ArcCode.crossingPointEquiv])
  refine ⟨L.curve i '' Icc s (s + δ),
    isPreconnected_Icc.image _ (L.smooth i).continuous.continuousOn,
    ?_, ⟨s, left_mem_Icc.2 (by linarith), hx⟩, ⟨s + δ, right_mem_Icc.2 (by linarith), hy'⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨mem_iUnion.2 ⟨i, u, rfl⟩, ?_⟩
  have hcl : MapsTo (L.shadow i) (closure (Ioo s (s + δ))) (roundDisc c r) :=
    MapsTo.closure_left (fun v hv => le_of_lt (α := ℝ) (hin v hv).1)
      (L.contDiff_shadow_infty i).continuous (isClosed_le (by fun_prop) continuous_const)
  exact hcl ((closure_Ioo (show s < s + δ by linarith).ne).symm ▸ hu)

/-- Without ends there is a circle as soon as something is over the disc. -/
theorem numFreeCircles_pos (h : L.IsFilling (.disc c r) e T point ends circle)
    [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin m)] (hne : (L.overDisc c r).Nonempty) :
    0 < T.numFreeCircles := by
  obtain ⟨x, hx, hd⟩ := hne
  obtain ⟨i, u, rfl⟩ : ∃ i u, L.curve i u = x := by simpa [Link.image] using hx
  have hP := h.isPiece
  set g : ℝ → ℝ := fun v => ((L.shadow i v).1 - c.1) ^ 2 + ((L.shadow i v).2 - c.2) ^ 2
  have hrim : ∀ v, g v ≠ r ^ 2 := fun v hv =>
    let ⟨j, _⟩ := hP.isRimList.2.1 i v hv
    isEmptyElim j
  have hg : Continuous g :=
    have hsc := (L.contDiff_shadow_infty i).continuous
    ((hsc.fst.sub continuous_const).pow 2).add ((hsc.snd.sub continuous_const).pow 2)
  have hd' : g u ≤ r ^ 2 := hd
  have hall : ∀ v, g v < r ^ 2 := fun v => by
    by_contra hv
    obtain ⟨w, -, hw⟩ := intermediate_value_uIcc (a := u) (b := v) hg.continuousOn
      (mem_uIcc_of_le hd' (not_lt.1 hv))
    exact hrim w hw
  obtain ⟨a, -⟩ : range (L.curve i) ∈ range circle := hP.range_circle.symm.subset
    ⟨i, rfl, fun v => ⟨hall v, fun hv => by simp at hv⟩⟩
  exact a.pos

/-- There is no circle if every connected part over the disc is mapped injectively to the line. -/
theorem numFreeCircles_eq_zero (h : L.IsFilling (.disc c r) e T point ends circle)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContinuousOn f (L.overDisc c r))
    (hinj : ∀ S ⊆ L.overDisc c r, IsPreconnected S → InjOn f S) : T.numFreeCircles = 0 := by
  by_contra hne
  obtain ⟨i, -, hin⟩ := h.isPiece.range_circle.subset
    (mem_range_self (f := circle) ⟨0, Nat.pos_of_ne_zero hne⟩)
  have hsub : range (L.curve i) ⊆ L.overDisc c r := range_subset_iff.2 fun u =>
    ⟨mem_iUnion.2 ⟨i, u, rfl⟩, le_of_lt (α := ℝ) (hin u).1⟩
  set g : ℝ → ℝ := fun u => f (L.curve i u)
  have hg : Continuous g :=
    hf.comp_continuous (L.smooth i).continuous fun u => hsub (mem_range_self u)
  -- a value taken at two opposite parameters
  obtain ⟨u, -, hu⟩ : ∃ u ∈ uIcc (0 : ℝ) (1 / 2), g (u + 1 / 2) - g u = 0 := by
    refine intermediate_value_uIcc (Continuous.continuousOn (by fun_prop)) ?_
    have : g 1 = g 0 := congrArg f (by simpa using L.periodic i 0)
    rw [zero_add, add_halves, this, mem_uIcc]
    rcases le_total (g (1 / 2)) (g 0) with hh | hh
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  obtain ⟨-, q, hq⟩ := L.eq_imp i i (u + 1 / 2) u
    (hinj _ hsub (isPreconnected_range (L.smooth i).continuous) (mem_range_self _)
      (mem_range_self _) (sub_eq_zero.1 hu))
  have h2 : ((2 * q : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [Int.cast_inj] at h2
  omega

end IsFilling

end Canon.Link

end
