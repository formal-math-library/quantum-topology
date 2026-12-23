import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.BarChart
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Reinsert
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Transport

/-!
# A move made in thin boxes

Squeezed towards the bar, an insertion is one of the same braid, and inserting it in a box is
inserting the given one in the squeezed box. So a move with data is, up to isotopy, made with any
chosen insertion in every thin box about a bar with the same data.

## Main results

* `Canon.SlabTangle.IsInsertion.exists_squeezed`
* `Canon.SlabTangle.IsDataMove.exists_thin`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function
open Real (smoothTransition)
open Canon.BraidWord (strand strandX strandY)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N m : ℕ}

private theorem barShrink_barShrink (δ δ' : ℝ) (x : V) :
    barShrink δ (barShrink δ' x) = barShrink (δ * δ') x := by
  ext i
  fin_cases i <;> simp [barShrink] <;> ring

private theorem barShrink_one (x : V) : barShrink 1 x = x := by
  ext i
  fin_cases i <;> simp [barShrink]

private theorem contDiff_barShrink : ContDiff ℝ ∞ fun q : ℝ × V => barShrink q.1 q.2 :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [barShrink] <;> fun_prop

/-- The squeeze by the factor `1/4`. -/
private def quarterShrink : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V where
  toFun := barShrink (1 / 4)
  invFun := barShrink 4
  left_inv x := by rw [barShrink_barShrink]; norm_num [barShrink_one]
  right_inv x := by rw [barShrink_barShrink]; norm_num [barShrink_one]
  contMDiff_toFun :=
    (contDiff_barShrink.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun :=
    (contDiff_barShrink.comp (contDiff_const.prodMk contDiff_id)).contMDiff

/-- A thin box lies in the box. -/
theorem barShrink_mem_slotBox {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (1 / 4)) {x : V}
    (hx : x ∈ slotMargin m) : barShrink δ x ∈ slotBox m := by
  obtain ⟨h0, h1, h2⟩ := hx
  have e1 : |δ * x 1| ≤ 1 / 4 * 2 := by
    rw [abs_mul, abs_of_nonneg hδ.1]
    exact mul_le_mul hδ.2 (abs_le.2 ⟨h1.1.le, h1.2.le⟩) (abs_nonneg _) (by norm_num)
  have e2 : |δ * (x 2 - 1 / 2)| ≤ 1 / 4 * (5 / 2) := by
    rw [abs_mul, abs_of_nonneg hδ.1]
    exact mul_le_mul hδ.2 (abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩) (abs_nonneg _)
      (by norm_num)
  rw [abs_le] at e1 e2
  refine ⟨?_, ?_, ?_⟩ <;> simp [barShrink]
  · exact h0
  · constructor <;> linarith
  · constructor <;> linarith

/-- The point of a straight slot at which a squeezed point lies. -/
private theorem eq_slotLine {δ : ℝ} (hδ : δ ≠ 0) {x : V} {p : Fin m} {z : ℝ}
    (he : barShrink δ x = slotLine p z) : x 0 = (p : ℕ) + 1 ∧ x 1 = 0 := by
  have h0 := congrArg (fun y : V => y 0) he
  have h1 := congrArg (fun y : V => y 1) he
  simp [barShrink, slotLine_eq, hδ] at h0 h1
  exact ⟨h0, h1⟩

/-- A box crossed in straight slots is crossed so, with room, in every thin box. -/
theorem Crosses.crossesStraight_barShrink {e : V → V} {obst : Finset (Fin m)}
    {γ : SlabTangle n h} (hc : Crosses e obst γ) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4)) :
    CrossesStraight (e ∘ barShrink δ) obst γ := by
  have key : ∀ (S : Set V) (o : Fin m → Prop),
      S ∩ e '' slotBox m = e '' ⋃ (p) (_ : o p), slot p → ∀ x ∈ slotMargin m,
      e (barShrink δ x) ∈ S ↔ ∃ p, o p ∧ x 0 = (p : ℕ) + 1 ∧ x 1 = 0 := fun S o hS x hx => by
    have hb := barShrink_mem_slotBox ⟨hδ.1.le, hδ.2⟩ hx
    constructor
    · intro hm
      obtain ⟨y, hy, hye⟩ := hS.subset ⟨hm, _, hb, rfl⟩
      obtain ⟨p, hp, z, -, rfl⟩ := mem_iUnion₂.1 hy
      exact ⟨p, hp, eq_slotLine hδ.1.ne' (hc.injective hye).symm⟩
    · rintro ⟨p, hp, h0, h1⟩
      have e1 : barShrink δ x = slotLine p (1 / 2 + δ * (x 2 - 1 / 2)) := by
        ext i
        fin_cases i <;> simp [barShrink, slotLine_eq, h0, h1]
      refine (hS.superset ⟨_, mem_iUnion₂.2 ⟨p, hp, ?_⟩, congrArg e e1.symm⟩).1
      exact ⟨_, by simpa [barShrink] using hb.2.2, rfl⟩
  exact ⟨fun x hx => hc.height _ (barShrink_mem_slotBox ⟨hδ.1.le, hδ.2⟩ hx),
    key _ (fun p => p ∈ obst) hc.fixed, key _ (fun p => p ∉ obst) hc.straight⟩

/-- The arcs `A` squeezed towards the bar by the factor `1/4`. -/
def squeezedArcs (A : Fin m → ℝ → V) (p : Fin m) (z : ℝ) : V :=
  barShrink (1 / 4) (A p (1 / 2 + 4 * (z - 1 / 2)))

/-- An insertion squeezed towards the bar is an insertion of the same braid. -/
theorem IsInsertion.exists_squeezed {obst : Finset (Fin m)} {g : BraidGroup m}
    {X : Fin m → Set V} (hX : IsInsertion obst g X) (hg : BraidGroup.toPerm g = 1) :
    ∃ A, IsSlotArcs obst A ∧ (∀ p, X p = A p '' Icc (-1 : ℝ) 2) ∧
      IsSlotArcs obst (squeezedArcs A) ∧
      IsInsertion obst g fun p => squeezedArcs A p '' Icc (-1 : ℝ) 2 := by
  obtain ⟨w, Φ, hw, hΦ, hXw, hXo⟩ := id hX
  have hwp : BraidGroup.toPerm (BraidGroup.ofWord w) = 1 := by rw [hw, hg]
  have hA := isSlotArcs_map_strand hΦ hwp fun q hq => (hXw q).symm.trans (hXo q hq)
  set A : Fin m → ℝ → V := fun p z => Φ (strand w p z) with hAdef
  let φ : ℝ → ℝ → ℝ := fun s z =>
    (w.length : ℝ) * (1 - (1 / 2 + (1 + 3 * smoothTransition s) * (z - 1 / 2)))
  let c : ℝ → ℝ := fun s => 1 - 3 / 4 * smoothTransition s
  have hc : ∀ s, c s ∈ Ioc (0 : ℝ) 1 := fun s =>
    ⟨show 0 < 1 - 3 / 4 * smoothTransition s by linarith [smoothTransition.le_one s],
      show 1 - 3 / 4 * smoothTransition s ≤ 1 by linarith [smoothTransition.nonneg s]⟩
  let P : ℝ → Fin m → ℝ → V := fun s p z =>
    !₂[strandX w p (φ s z), c s * strandY w p (φ s z), z]
  have hPs : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2 := fun p => by
    have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ => smoothTransition x.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have hφ : ContDiff ℝ ∞ fun x : ℝ × ℝ => φ x.1 x.2 :=
      contDiff_const.mul (contDiff_const.sub (contDiff_const.add
        ((contDiff_const.add (contDiff_const.mul hσ)).mul (contDiff_snd.sub contDiff_const))))
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [P]
    exacts [(contDiff_strandXY w p).1.comp hφ, (contDiff_const.sub (contDiff_const.mul hσ)).mul
      ((contDiff_strandXY w p).2.comp hφ), contDiff_snd]
  have hPout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = slotLine p z := fun s p z hz => by
    simp only [mem_Ioo, not_and_or, not_lt] at hz
    have hperm : bottomPerm w = 1 := by simp [bottomPerm, hwp]
    rcases hz with hz | hz
    · have hd : (w.length : ℝ) ≤ φ s z := le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by nlinarith [smoothTransition.nonneg s])
      simp [P, slotLine_eq, (coord_below w p hd).1, (coord_below w p hd).2, hperm]
    · have hd : φ s z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (by nlinarith [smoothTransition.nonneg s])
      simp [P, slotLine_eq, BraidWord.strandX_above w p hd, BraidWord.strandY_above w p hd]
  obtain ⟨D, hD, hDP⟩ := exists_boxDiffeo_of_graphs hPs (fun s p z => by simp [P])
    (fun s p z hz => (hPout s p z hz).trans (hPout 0 p z hz).symm) fun s _ z _ =>
    ⟨fun p q e => BraidWord.strandXY_injective w
      (by simpa [P] using congrArg (fun x : V => x 0) e)
      (by simpa [P, (hc s).1.ne'] using congrArg (fun x : V => x 1) e), fun p => by
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := BraidWord.strand_mem_box w p (φ s z)
      rw [abs_le] at h₃
      have e1 : |c s * strandY w p (φ s z)| ≤ 1 * (1 / 2) := by
        rw [abs_mul, abs_of_pos (hc s).1]
        exact mul_le_mul (hc s).2 (abs_le.2 h₃) (abs_nonneg _) zero_le_one
      rw [abs_le] at e1
      simp only [P, mem_Ioo]
      simp
      exact ⟨⟨by linarith, by linarith⟩, by linarith [e1.1], by linarith [e1.2]⟩⟩
  have hP0 : ∀ p z, P 0 p z = strand w p z := fun p z => by
    simp [P, φ, c, smoothTransition.zero, strand]
  have hP1 : ∀ p z, P 1 p z = barShrink (1 / 4) (strand w p (1 / 2 + 4 * (z - 1 / 2))) :=
    fun p z => by
    ext j
    fin_cases j <;> simp [P, φ, c, smoothTransition.one, strand, barShrink] <;> norm_num
  set R := D.trans (conjugate quarterShrink Φ)
  have hRA : ∀ p z, R (strand w p z) = squeezedArcs A p z := fun p z => by
    show conjugate quarterShrink Φ (D (strand w p z)) = _
    rw [← hP0, hDP, hP1]
    exact conjugate_apply quarterShrink Φ _
  have hR : ∀ x ∉ slotBox m, R x = x := fun x hx => trans_eq_self
    (fun y hy => hD y fun hb => hy (box_subset_slotBox hb))
    (fun y hy => conjugate_eq_self _ hΦ fun ⟨u, hu, huy⟩ =>
      hy (huy ▸ barShrink_mem_slotBox ⟨by norm_num, le_rfl⟩ (slotBox_subset_slotMargin hu))) hx
  have hobst : ∀ q ∈ obst, R '' (strand w q '' Icc (-1 : ℝ) 2) = slot q := fun q hq => by
    rw [image_image, image_congr fun z _ => hRA q z]
    have hslot : A q '' Icc (-1 : ℝ) 2 = slot q := by
      rw [← hXo q hq, hXw, image_image]
    have hline : ∀ v, barShrink (1 / 4) (slotLine q v) = slotLine q (1 / 2 + (v - 1 / 2) / 4) :=
      fun v => by
      ext i
      fin_cases i <;> simp [barShrink, slotLine_eq]
      ring
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      set u : ℝ := 1 / 2 + 4 * (z - 1 / 2)
      obtain ⟨v, hv, hvA⟩ : ∃ v ∈ Icc (-11 / 2 : ℝ) (13 / 2), A q u = slotLine q v := by
        by_cases hu : u ∈ Icc (-1 : ℝ) 2
        · obtain ⟨v, hv, hvA⟩ := hslot.subset (mem_image_of_mem _ hu)
          exact ⟨v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, hvA.symm⟩
        · exact ⟨u, ⟨by simp only [u]; linarith [hz.1], by simp only [u]; linarith [hz.2]⟩,
            hA.straight q u fun h => hu (Ioo_subset_Icc_self h)⟩
      show barShrink (1 / 4) (A q u) ∈ slot q
      rw [hvA, hline]
      exact ⟨_, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, hu, huA⟩ : ∃ u ∈ Icc (-11 / 2 : ℝ) (13 / 2),
          A q u = slotLine q (1 / 2 + 4 * (z - 1 / 2)) := by
        by_cases hu : 1 / 2 + 4 * (z - 1 / 2) ∈ Icc (-1 : ℝ) 2
        · obtain ⟨v, hv, hvA⟩ := hslot.superset ⟨_, hu, rfl⟩
          exact ⟨v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, hvA⟩
        · exact ⟨_, ⟨by linarith [hz.1], by linarith [hz.2]⟩,
            hA.straight q _ fun h => hu (Ioo_subset_Icc_self h)⟩
      refine ⟨1 / 2 + (u - 1 / 2) / 4, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      show barShrink (1 / 4) (A q _) = slotLine q z
      rw [show (1 : ℝ) / 2 + 4 * (1 / 2 + (u - 1 / 2) / 4 - 1 / 2) = u by ring, huA, hline]
      congr 1
      ring
  refine ⟨A, hA, fun p => by rw [hXw, image_image], ?_, w, R, hw, hR, fun p => ?_, fun q hq => ?_⟩
  · have := isSlotArcs_map_strand hR hwp hobst
    rwa [show (fun p z => R (strand w p z)) = squeezedArcs A from
      funext fun p => funext (hRA p)] at this
  · rw [image_image]
    exact image_congr fun z _ => (hRA p z).symm
  · show squeezedArcs A q '' Icc (-1 : ℝ) 2 = slot q
    rw [← hobst q hq, image_image]
    exact image_congr fun z _ => (hRA q z).symm

/-- Up to isotopy a move with data is made with any chosen insertion in every thin box about a
bar with the same data, which no component meets away from the middles of the slots. -/
theorem IsDataMove.exists_thin {d : MoveData n h N} {γ γ' : SlabTangle n h}
    {X : Fin (N + 2) → Set V} (hg : BraidGroup.toPerm (BraidGroup.ofWord d.word) = 1)
    (hX : IsInsertion d.obstacles (BraidGroup.ofWord d.word) X) (hd : IsDataMove d γ γ') :
    ∃ (γ₁ : SlabTangle n h) (e : V → V) (r : Fin (N + 2) → ℝ),
      γ₁.IsIsotopic γ ∧ IsBarChart d γ₁ e r ∧
      (∀ x ∈ Icc (0 : ℝ) (N + 2 + 1), ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
        e (barPoint x) = γ₁.component k t → ∃ p : Fin (N + 2), x = (p : ℕ) + 1) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ x,
        IsInserted (e ∘ barShrink δ) d.obstacles X γ₁ x ∧ x.IsIsotopic γ' := by
  obtain ⟨A, hA, hXA, hA', hX'⟩ := hX.exists_squeezed hg
  obtain ⟨e, γ₁, γ₁', s, h1, h1', hI, hs, hle⟩ := hd.exists_reinserted hg hX'
  obtain ⟨r, hr, hfree⟩ := hI.exists_isBarChart hs hle
  refine ⟨γ₁, e, r, h1, hr, hfree, ?_⟩
  have hc := hI.crosses
  have hq : (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) (1 / 4) := by norm_num
  have hcq := (hc.crossesStraight_barShrink hq).crosses
    (isPositiveEmbedding_comp_barShrink hc.isPositiveEmbedding hq.1)
  -- inserting the squeezed arcs is inserting the arcs in the squeezed box
  have hpt : ∀ i t, (hc.insertArcs hA').toFun i t = (hcq.insertArcs hA).toFun i t := fun i t => by
    have hsub : (e ∘ barShrink (1 / 4)) '' slotBox (N + 2) ⊆ e '' slotBox (N + 2) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, barShrink_mem_slotBox ⟨hq.1.le, hq.2⟩ (slotBox_subset_slotMargin hx), rfl⟩
    simp only [Crosses.insertArcs_toFun]
    by_cases hb : γ₁.toFun i t ∈ e '' slotBox (N + 2)
    · obtain ⟨p, -, z, hz, he⟩ := hc.exists_slot (Ioo_subset_Icc_self (hc.time_mem hb)) hb
      have hline : slotLine p z = barShrink (1 / 4) (slotLine p (1 / 2 + 4 * (z - 1 / 2))) := by
        ext i
        fin_cases i <;> simp [barShrink, slotLine_eq]
      rw [he, hc.replaceSlots_slot _ p hz]
      by_cases hu : 1 / 2 + 4 * (z - 1 / 2) ∈ Icc (-1 : ℝ) 2
      · conv_rhs => rw [hline]
        exact (hcq.replaceSlots_slot A p hu).symm
      · rw [replaceSlots_of_notMem, squeezedArcs,
          hA.straight p _ fun h => hu (Ioo_subset_Icc_self h), ← hline]
        rintro ⟨x, hx, hxe⟩
        have h2 := congrArg (fun y : V => y 2) (hc.injective hxe)
        simp [barShrink, slotLine_eq] at h2
        exact hu ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
    · rw [replaceSlots_of_notMem _ hb, replaceSlots_of_notMem _ fun h => hb (hsub h)]
  have hgoal : (hcq.insertArcs hA).IsIsotopic γ' :=
    .trans _ _ _ (.trans _ _ _
      (isIsotopic_of_image_eq fun i => image_congr fun t _ => hpt i t)
      ((hc.isInserted_insertArcs hA').isIsotopic hg hX' hI)) h1'
  obtain ⟨η, hη, hmargin⟩ := hc.exists_margin
  filter_upwards [Ioo_mem_nhdsGT hq.1] with δ hδ
  let σ : ℝ → ℝ := fun u => δ + (1 / 4 - δ) * smoothTransition u
  have hσm : ∀ u, σ u ∈ Ioc (0 : ℝ) (1 / 4) := fun u =>
    ⟨show 0 < δ + _ by nlinarith [smoothTransition.nonneg u, hδ.1, hδ.2],
      show δ + _ ≤ 1 / 4 by nlinarith [smoothTransition.le_one u, hδ.1, hδ.2]⟩
  obtain ⟨G, hGs, hGv, hG⟩ := exists_insertion_family (e := fun u => e ∘ barShrink (σ u))
    (Ψ := fun _ => γ₁)
    (hc.contDiff.comp (contDiff_barShrink.comp
      ((((contDiff_const.add (contDiff_const.mul smoothTransition.contDiff)).comp
        contDiff_fst)).prodMk contDiff_snd)))
    (fun u => isPositiveEmbedding_comp_barShrink hc.isPositiveEmbedding (hσm u).1)
    (fun i => (γ₁.smooth i).comp contDiff_snd) hη
    (fun u i t ht => ⟨(hmargin i t ht).1, fun ⟨x, hx, hxe⟩ => (hmargin i t ht).2
      ⟨_, barShrink_mem_slotBox ⟨(hσm u).1.le, (hσm u).2⟩ (slotBox_subset_slotMargin hx), hxe⟩⟩)
    (fun u => hc.crossesStraight_barShrink (hσm u)) hg hX
  have hσ0 : σ 0 = δ := by simp [σ, smoothTransition.zero]
  have hσ1 : σ 1 = 1 / 4 := by simp [σ, smoothTransition.one]
  refine ⟨G 0, hσ0 ▸ hG 0, .trans _ _ _
    (.rel _ _ ⟨G, hGs, ⟨η, hη, hGv⟩, fun i t _ => ⟨rfl, rfl⟩⟩) (.trans _ _ _ ?_ hgoal)⟩
  have hG1 : IsInserted (e ∘ barShrink (1 / 4)) d.obstacles X γ₁ (G 1) := hσ1 ▸ hG 1
  exact hG1.isIsotopic hg hX (funext hXA ▸ hcq.isInserted_insertArcs hA)

end Canon.SlabTangle
