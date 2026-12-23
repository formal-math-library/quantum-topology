import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripTrace
import Mathlib.Topology.Order.IntermediateValue

/-!
# A trace from times along curves

An edge of the link that a curve sweeps once in an interval of time is run through in the order
of time or in the opposite one. Endpoints and letters in turn, first and last an endpoint, are so
in both, so the trace of a surface can be given by their times, with no care for the direction.

## Main results

* `Canon.Flyping.FrameCells.exists_chainTime`: the place on an edge at a time.
* `Canon.Flyping.FrameCells.nonempty_trace_of_times`: the trace from times.
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter Topology

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (S : FrameCells F E)

/-- **The place on an edge at a time.** Along a curve that sweeps an edge of the link once the
place on the edge only grows or only falls, and is inside at inner times. -/
theorem exists_chainTime (k : C × Bool) {γ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : ContinuousOn γ (Set.Icc a b)) (hinj : Set.InjOn γ (Set.Icc a b))
    (himage : γ '' Set.Icc a b =
      ⋃ e ∈ chainEdges (S.link k) (S.linkLength k), convexHull ℝ (e : Set E)) :
    ∃ φ : ℝ → ℝ, (StrictMonoOn φ (Set.Icc a b) ∨ StrictAntiOn φ (Set.Icc a b)) ∧
      (∀ τ ∈ Set.Icc a b, chainPoint (S.link k) (S.linkLength k) (φ τ) = γ τ) ∧
      ∀ τ ∈ Set.Ioo a b, φ τ ∈ Set.Ioo (0 : ℝ) (S.linkLength k) := by
  let cp := chainPoint (S.link k) (S.linkLength k)
  set I := Set.Icc (0 : ℝ) (S.linkLength k)
  have hcp : cp '' I = γ '' Set.Icc a b := by
    rw [himage, chainPoint_image (S.linkLength_pos k)]
    simp only [chainEdges, Finset.set_biUnion_finset_image, coe_pair, convexHull_pair]
  have hmem : ∀ τ ∈ Set.Icc a b, γ τ ∈ cp '' I := fun τ hτ => hcp ▸ Set.mem_image_of_mem γ hτ
  have hcpi : Set.InjOn cp I := S.chainPoint_link_injOn k
  have hinv : ContinuousOn (Function.invFunOn cp I) (cp '' I) := by
    refine continuousOn_iff_isClosed.2 fun s hs => ⟨cp '' (I ∩ s),
      ((isCompact_Icc.inter_right hs).image (continuous_chainPoint _ _)).isClosed, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hys, t, ht, rfl⟩
      rw [Set.InjOn.leftInvOn_invFunOn hcpi ht] at hys
      exact ⟨⟨t, ⟨ht, hys⟩, rfl⟩, t, ht, rfl⟩
    · rintro ⟨⟨t, ⟨ht, hts⟩, rfl⟩, h⟩
      exact ⟨by rwa [Set.InjOn.leftInvOn_invFunOn hcpi ht], h⟩
  let φ : ℝ → ℝ := fun τ => Function.invFunOn cp I (γ τ)
  have hφI : ∀ τ ∈ Set.Icc a b, φ τ ∈ I ∧ cp (φ τ) = γ τ := fun τ hτ =>
    Function.invFunOn_pos (hmem τ hτ)
  have hφc : ContinuousOn φ (Set.Icc a b) := hinv.comp hγ hmem
  have hφi : Set.InjOn φ (Set.Icc a b) := fun x hx y hy h =>
    hinj hx hy (by rw [← (hφI x hx).2, ← (hφI y hy).2, h])
  have hmono := hφc.strictMonoOn_of_injOn_Icc' hab.le hφi
  refine ⟨φ, hmono, fun τ hτ => (hφI τ hτ).2, fun τ hτ => ?_⟩
  have ha := (hφI a (Set.left_mem_Icc.2 hab.le)).1
  have hb := (hφI b (Set.right_mem_Icc.2 hab.le)).1
  have hτ' := Set.Ioo_subset_Icc_self hτ
  rcases hmono with h | h
  · exact ⟨ha.1.trans_lt (h (Set.left_mem_Icc.2 hab.le) hτ' hτ.1),
      (h hτ' (Set.right_mem_Icc.2 hab.le) hτ.2).trans_le hb.2⟩
  · exact ⟨hb.1.trans_lt (h hτ' (Set.right_mem_Icc.2 hab.le) hτ.2),
      (h (Set.left_mem_Icc.2 hab.le) hτ' hτ.1).trans_le ha.2⟩

/-- **The trace from times.** Each edge of the link is swept by a curve in a time interval. -/
theorem nonempty_trace_of_times (hred : F.IsReduced) {T : Finset (Finset E)}
    (hT : IsEmbedded T id) (hbd : (⋃ e ∈ boundary T, convexHull ℝ (e : Set E)) = S.linkSet)
    (hvert : ∀ k, S.link k 0 ∈ vertices (boundary T) ∧
      S.link k (S.linkLength k) ∈ vertices (boundary T))
    (M : Marks F) (hband : ∀ c, M.band c = false) (γ : C × Bool → ℝ → E) (a b : C × Bool → ℝ)
    (hsweep : ∀ k, a k < b k ∧ ContinuousOn (γ k) (Set.Icc (a k) (b k)) ∧
      Set.InjOn (γ k) (Set.Icc (a k) (b k)) ∧ γ k '' Set.Icc (a k) (b k) =
        ⋃ e ∈ chainEdges (S.link k) (S.linkLength k), convexHull ℝ (e : Set E))
    (endTime : M.Endpoint → ℝ) (letterTime : M.Letter → ℝ)
    (hlt : ∀ e (i : Fin (M.numEnds e)) (j : Fin (M.numLetters e)), (i : ℕ) ≤ j →
      endTime ⟨e, i⟩ < letterTime ⟨e, j⟩)
    (hlt' : ∀ e (i : Fin (M.numEnds e)) (j : Fin (M.numLetters e)), (j : ℕ) < i →
      letterTime ⟨e, j⟩ < endTime ⟨e, i⟩)
    (hend : ∀ p : M.Endpoint, endTime p ∈ Set.Ioo (a p.1) (b p.1) ∧
      γ p.1 (endTime p) ∈ vertices (boundary T) ∧
      MeetsInRay (⋃ t ∈ T, convexHull ℝ (t : Set E)) S.space
        (⋃ τ ∈ S.white (F.under p.1), convexHull ℝ (τ : Set E)) S.linkSet (γ p.1 (endTime p)))
    (hletter : ∀ l : M.Letter, letterTime l ∈ Set.Ioo (a l.1) (b l.1) ∧
      γ l.1 (letterTime l) ∈ vertices (boundary T) ∧
      MeetsInRay (⋃ t ∈ T, convexHull ℝ (t : Set E)) S.space
        (⋃ τ ∈ S.black l.1, convexHull ℝ (τ : Set E)) S.linkSet (γ l.1 (letterTime l)))
    (hplain : ∀ x ∈ S.linkSet, (∀ p : M.Endpoint, γ p.1 (endTime p) ≠ x) →
      (∀ l : M.Letter, γ l.1 (letterTime l) ≠ x) →
      MeetsOnlyIn (⋃ t ∈ T, convexHull ℝ (t : Set E)) S.space S.linkSet x)
    (hstart : ∀ k, ∀ᶠ y in 𝓝 (S.link k 0), y ∈ (⋃ t ∈ T, convexHull ℝ (t : Set E)) →
      y ∉ S.space → S.parity y = 0) :
    Nonempty (S.Trace T M) := by
  classical
  choose φ hφ hφγ hφmem using fun k =>
    S.exists_chainTime k (hsweep k).1 (hsweep k).2.1 (hsweep k).2.2.1 (hsweep k).2.2.2
  -- an edge swept backwards has its marks counted from the other end
  let endIndex : M.Endpoint → M.Endpoint := fun p =>
    ⟨p.1, if StrictMonoOn (φ p.1) (Set.Icc (a p.1) (b p.1)) then p.2 else p.2.rev⟩
  let letterIndex : M.Letter → M.Letter := fun l =>
    ⟨l.1, if StrictMonoOn (φ l.1) (Set.Icc (a l.1) (b l.1)) then l.2 else l.2.rev⟩
  have hends : ∀ p, endIndex (endIndex p) = p := fun ⟨e, i⟩ => by
    simp only [endIndex]
    split_ifs <;> simp
  have hletters : ∀ l, letterIndex (letterIndex l) = l := fun ⟨e, i⟩ => by
    simp only [letterIndex]
    split_ifs <;> simp
  have hIe : ∀ p, endTime p ∈ Set.Icc (a p.1) (b p.1) := fun p =>
    Set.Ioo_subset_Icc_self (hend p).1
  have hIl : ∀ l, letterTime l ∈ Set.Icc (a l.1) (b l.1) := fun l =>
    Set.Ioo_subset_Icc_self (hletter l).1
  have hx : ∀ p : M.Endpoint,
      chainPoint (S.link p.1) (S.linkLength p.1) (φ p.1 (endTime (endIndex p))) =
        γ p.1 (endTime (endIndex p)) := fun p => hφγ _ _ (hIe (endIndex p))
  have hy : ∀ l : M.Letter,
      chainPoint (S.link l.1) (S.linkLength l.1) (φ l.1 (letterTime (letterIndex l))) =
        γ l.1 (letterTime (letterIndex l)) := fun l => hφγ _ _ (hIl (letterIndex l))
  have hnum : ∀ e, M.numEnds e = 0 ∨ M.numLetters e = M.numEnds e - 1 := fun e => by
    rcases Nat.eq_zero_or_pos (M.numEnds e) with h | h
    · exact .inl h
    · exact .inr (by simp [Marks.numLetters, Marks.listLength, hband, h.ne'])
  refine S.nonempty_trace hred hT hbd hvert M hband (fun p => φ p.1 (endTime (endIndex p)))
    (fun l => φ l.1 (letterTime (letterIndex l))) (fun e i j hij => ?_) (fun e i j hij => ?_)
    (fun p => ⟨hφmem _ _ (hend (endIndex p)).1, ?_⟩)
    (fun l => ⟨hφmem _ _ (hletter (letterIndex l)).1, ?_⟩) (fun x hxl hp hl => ?_) hstart
  · simp only [endIndex, letterIndex]
    split_ifs with h
    · exact h (hIe ⟨e, i⟩) (hIl ⟨e, j⟩) (hlt e i j hij)
    · refine (hφ e).resolve_left h (hIl ⟨e, j.rev⟩) (hIe ⟨e, i.rev⟩) (hlt' e i.rev j.rev ?_)
      simp only [Fin.val_rev]
      rcases hnum e with hn | hn <;> omega
  · simp only [endIndex, letterIndex]
    split_ifs with h
    · exact h (hIl ⟨e, j⟩) (hIe ⟨e, i⟩) (hlt' e i j hij)
    · refine (hφ e).resolve_left h (hIe ⟨e, i.rev⟩) (hIl ⟨e, j.rev⟩) (hlt e i.rev j.rev ?_)
      simp only [Fin.val_rev]
      rcases hnum e with hn | hn <;> omega
  · rw [hx]
    exact (hend (endIndex p)).2
  · rw [hy]
    exact (hletter (letterIndex l)).2
  · refine hplain x hxl (fun p h => hp (endIndex p) ?_) fun l h => hl (letterIndex l) ?_
    · rw [hx, hends]
      exact h
    · rw [hy, hletters]
      exact h

end Canon.Flyping.FrameCells
