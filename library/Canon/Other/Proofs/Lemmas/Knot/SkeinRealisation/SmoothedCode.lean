import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Visits
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Value

/-!
# The code of a link that smooths a crossing

A link in general position with the double points of another away from one crossing, where going
on from a visit at that crossing by the other branch is the successor of the marked points,
projects to the smoothed code.
-/

noncomputable section

open Set Function

namespace Canon.LinkDiagram

open Link SkeinState

variable {D : LinkDiagram} {L L' : Link}

/-- Let the visits of a code of `L` be marked on a link `L'` in general position, so that the
marks away from the crossing `c` are the double points of `L'` and lie at the same points as on
`L` with the same directions, the successor of the smoothed state is the next mark forwards, and
as many components have no mark as components of `L` have no visit. Then the marks away from `c`
are the visits of `L'` as a projection to the code smoothed at `c`. -/
theorem IsVisitList.isVisitList_smooth_of_marks
    {P : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hP : D.IsVisitList L P)
    (c : Fin D.numCrossings)
    {M : Fin D.numCrossings × Bool → Fin L'.numComponents × ℝ}
    (hMmem : ∀ w, (M w).2 ∈ Ico (0 : ℝ) 1) (hM : ∀ x y, SameParam (M x) (M y) → x = y)
    (hMnext : ∀ w, (M (smoothPerm D.visitPerm c w)).1 = (M w).1 ∧ ∀ z, (M z).1 = (M w).1 →
      circleGap (M w).2 (M (smoothPerm D.visitPerm c w)).2 ≤ circleGap (M w).2 (M z).2)
    (hout : ∀ w : Fin D.numCrossings × Bool, w.1 ≠ c →
      L'.curve (M w).1 (M w).2 = L.curve (P w).1 (P w).2 ∧
      ∃ r : ℝ, 0 < r ∧ deriv (L'.shadow (M w).1) (M w).2 =
        r • deriv (L.shadow (P w).1) (P w).2)
    (hdouble : ∀ q : Fin L'.numComponents × ℝ, q.2 ∈ Ico (0 : ℝ) 1 → L'.IsDoublePoint q →
      ∃ w : Fin D.numCrossings × Bool, w.1 ≠ c ∧ SameParam (M w) q)
    (hcircles : Nat.card {k : Fin L.numComponents // ∀ w, (P w).1 ≠ k} =
      Nat.card {i : Fin L'.numComponents // ∀ w, (M w).1 ≠ i}) :
    (D.smooth c).IsVisitList L' (M ∘ Prod.map (D.unskip c) id) := by
  classical
  obtain ⟨-, -, hpartner, hupper, hsign, hfree, -⟩ := hP
  set τ := smoothPerm D.visitPerm c
  set ι : Fin (D.smooth c).numCrossings × Bool → Fin D.numCrossings × Bool :=
    Prod.map (D.unskip c) id
  have hιc : ∀ w, (ι w).1 ≠ c := fun w => (D.mem_range_unskip c).1 ⟨w.1, rfl⟩
  have hιinj : Injective ι := (D.unskip_injective c).prodMap injective_id
  have hιrange : ∀ {w : Fin D.numCrossings × Bool}, w.1 ≠ c → w ∈ range ι := fun {w} h => by
    obtain ⟨i, hi⟩ := (D.mem_range_unskip c).2 h
    exact ⟨(i, w.2), Prod.ext hi rfl⟩
  have hshadow : ∀ w : Fin D.numCrossings × Bool, w.1 ≠ c →
      L'.shadow (M w).1 (M w).2 = L.shadow (P w).1 (P w).2 := fun w hw => by
    simp only [Link.shadow, (hout w hw).1]
  show (D.smooth c).IsVisitList L' (M ∘ ι)
  refine ⟨fun x y h => hιinj (hM _ _ ⟨congrArg Prod.fst h, 0,
      by simp [show (M (ι x)).2 = (M (ι y)).2 from congrArg Prod.snd h]⟩),
    fun q => ⟨?_, ?_⟩, fun w => ?_, fun i => ?_, fun i => ?_, ?_, fun w => ?_⟩
  · rintro ⟨w, rfl⟩
    refine ⟨hMmem _, L'.isDoublePoint_of_eq (q := M (ι (w.1, !w.2))) ?_ fun h => ?_⟩
    · show L'.shadow (M (ι (w.1, !w.2))).1 _ = L'.shadow (M (ι w)).1 (M (ι w)).2
      rw [hshadow _ (hιc _)]
      exact (hpartner (ι w)).symm.trans (hshadow _ (hιc _)).symm
    · exact Bool.not_ne_self w.2 (congrArg Prod.snd (hM _ _ h) :)
  · rintro ⟨hq, hd⟩
    obtain ⟨u, huc, hu⟩ := hdouble q hq hd
    obtain ⟨w, rfl⟩ := hιrange huc
    exact ⟨w, L'.eq_of_sameParam_of_mem (hMmem _) hq hu⟩
  · simp only [Function.comp_apply, hshadow _ (hιc _)]
    exact hpartner (ι w)
  · simp only [Function.comp_apply, (hout _ (hιc _)).1]
    exact hupper (D.unskip c i)
  · obtain ⟨r₁, hr₁, e₁⟩ := (hout _ (hιc (i, false))).2
    obtain ⟨r₂, hr₂, e₂⟩ := (hout _ (hιc (i, true))).2
    simp only [Function.comp_apply, e₁, e₂, Link.planeCross, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    have := mul_pos (mul_pos hr₁ hr₂) (hsign (D.unskip c i))
    rw [show ι (i, false) = (D.unskip c i, false) from rfl,
      show ι (i, true) = (D.unskip c i, true) from rfl]
    simp only [Link.planeCross] at this
    linarith
  · -- the circles without visits
    have hret := D.isReturn_smooth c
    obtain ⟨E, hE, hnd, hav, hhit⟩ := hret.exists_avoiding
    have hlen := D.length_avoiding_eq_loopsAt c hE hnd hav hhit
    show D.numFreeCircles + D.loopsAt c (!D.isPositive c) = _
    rw [hfree, hcircles, ← hlen, ← Nat.card_fin E.length, ← Nat.card_sum]
    have hatc : ∀ x ∈ E.flatten, x.1 = c := fun x hx => by
      by_contra h
      exact hav x hx ((D.mem_range_unskip c).2 h)
    have hblock : ∀ b ∈ E, ∀ x ∈ b, ∀ y, (M y).1 = (M x).1 → y ∈ b := fun b hb x hx y hy =>
      mem_of_forall_apply_mem hMnext hM (b := {v | v ∈ b})
        (fun v hv => (hE b hb).apply_mem_iff.2 hv) hx hy
    have hhead : ∀ e : Fin E.length, ∃ x, x ∈ E[(e : ℕ)] := fun e =>
      List.exists_mem_of_ne_nil _ (hE _ (List.getElem_mem e.2)).1
    choose hd hhd using hhead
    let f : {i : Fin L'.numComponents // ∀ w, (M w).1 ≠ i} ⊕ Fin E.length →
        {i : Fin L'.numComponents // ∀ w, ((M ∘ ι) w).1 ≠ i} := Sum.elim
      (fun i => ⟨i.1, fun w => i.2 (ι w)⟩)
      (fun e => ⟨(M (hd e)).1, fun w h => hιc w (hatc _ (List.mem_flatten.2
        ⟨_, List.getElem_mem e.2, hblock _ (List.getElem_mem e.2) _ (hhd e) _ h⟩))⟩)
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · rintro (j | e) (j' | e') h
      · exact congrArg Sum.inl (Subtype.ext (congrArg Subtype.val h :))
      · exact absurd (congrArg Subtype.val h :).symm (j.2 (hd e'))
      · exact absurd (congrArg Subtype.val h :) (j'.2 (hd e))
      · refine congrArg Sum.inr (Fin.ext ?_)
        by_contra hne₃
        have hin : hd e ∈ E[(e' : ℕ)] := hblock _ (List.getElem_mem e'.2) _ (hhd e') _
          (congrArg Subtype.val h)
        have hpw := List.pairwise_iff_getElem.1 (List.nodup_flatten.1 hnd).2
        rcases lt_or_gt_of_ne hne₃ with hlt | hlt
        · exact hpw _ _ e.2 e'.2 hlt (hhd e) hin
        · exact hpw _ _ e'.2 e.2 hlt hin (hhd e)
    · rintro ⟨i, hi⟩
      by_cases hall : ∀ w, (M w).1 ≠ i
      · exact ⟨.inl ⟨i, hall⟩, rfl⟩
      push Not at hall
      obtain ⟨u, rfl⟩ := hall
      have hin : u ∈ E.flatten := by
        by_contra hn
        obtain ⟨v, l, hl, -⟩ := hhit _ hn
        obtain ⟨w₀, hw₀⟩ : ∃ w₀, τ w₀ = u := ⟨_, τ.apply_symm_apply _⟩
        have := (nearest_of_isPath hMnext hM (S := ∅) (z := w₀) (w := w₀)
          (hw₀ ▸ hl) fun _ _ => notMem_empty _).1
        exact hi v (this.trans ((hMnext w₀).1.symm.trans (by rw [hw₀])))
      obtain ⟨blk, hblk, hmemb⟩ := List.mem_flatten.1 hin
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hblk
      refine ⟨.inr ⟨n, hn⟩, Subtype.ext ?_⟩
      show (M (hd ⟨n, hn⟩)).1 = (M u).1
      obtain ⟨j, hj⟩ := ((hE _ hblk).sameCycle hmemb (hhd ⟨n, hn⟩)).exists_nat_pow_eq
      rw [← hj]
      clear hj
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, (hMnext _).1, ih]
  · obtain ⟨l, hl, hl'⟩ := D.isReturn_smooth c w
    have hl'' : ∀ a ∈ l, a ∉ range ι := fun a ha ⟨v, hv⟩ => hl' a ha ⟨v.1, congrArg Prod.fst hv⟩
    refine ⟨(nearest_of_isPath hMnext hM (z := ι w) hl hl'').1, fun v hv => ?_⟩
    exact (nearest_of_isPath hMnext hM (z := ι v) hl hl'').2 ⟨v, rfl⟩ hv

/-- Under the same hypotheses `L'` projects to the code smoothed at `c`. -/
theorem IsVisitList.isProjectionOf_smooth_of_marks
    {P : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (hP : D.IsVisitList L P)
    (hg' : L'.IsGeneric) (c : Fin D.numCrossings)
    {M : Fin D.numCrossings × Bool → Fin L'.numComponents × ℝ}
    (hMmem : ∀ w, (M w).2 ∈ Ico (0 : ℝ) 1) (hM : ∀ x y, SameParam (M x) (M y) → x = y)
    (hMnext : ∀ w, (M (smoothPerm D.visitPerm c w)).1 = (M w).1 ∧ ∀ z, (M z).1 = (M w).1 →
      circleGap (M w).2 (M (smoothPerm D.visitPerm c w)).2 ≤ circleGap (M w).2 (M z).2)
    (hout : ∀ w : Fin D.numCrossings × Bool, w.1 ≠ c →
      L'.curve (M w).1 (M w).2 = L.curve (P w).1 (P w).2 ∧
      ∃ r : ℝ, 0 < r ∧ deriv (L'.shadow (M w).1) (M w).2 =
        r • deriv (L.shadow (P w).1) (P w).2)
    (hdouble : ∀ q : Fin L'.numComponents × ℝ, q.2 ∈ Ico (0 : ℝ) 1 → L'.IsDoublePoint q →
      ∃ w : Fin D.numCrossings × Bool, w.1 ≠ c ∧ SameParam (M w) q)
    (hcircles : Nat.card {k : Fin L.numComponents // ∀ w, (P w).1 ≠ k} =
      Nat.card {i : Fin L'.numComponents // ∀ w, (M w).1 ≠ i}) :
    (D.smooth c).IsProjectionOf L' :=
  (hP.isVisitList_smooth_of_marks c hMmem hM hMnext hout hdouble hcircles).isProjectionOf hg'

end Canon.LinkDiagram
