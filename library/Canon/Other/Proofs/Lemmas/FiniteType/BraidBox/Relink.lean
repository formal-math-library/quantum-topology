import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.GeometricStrands

/-!
# Putting other strands in the place of a braid

Where closed curves in space meet the image of a box in a braid, the strands of the braid may be
replaced by any other strands with the same ends that keep their heights. The new curves are
smooth, also jointly in a parameter of the strands.
-/

noncomputable section

open scoped ContDiff
open Set Topology Filter
open Canon.BraidGroup (ofWord)

namespace Canon.BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {c m : ℕ}

lemma strand_two (w : BraidWord m) (p : Fin m) (z : ℝ) : strand w p z 2 = z := by simp [strand]

lemma strand_nil (p : Fin m) (z : ℝ) : strand ([] : BraidWord m) p z = !₂[(p : ℝ) + 1, 0, z] := by
  simp [strand, strandX, strandY]

lemma strand_eq_nil (w : BraidWord m) (hw : BraidGroup.toPerm (ofWord w) = 1) (p : Fin m) {z : ℝ}
    (h : z ∉ Ioo (0 : ℝ) 1) : strand w p z = strand ([] : BraidWord m) p z := by
  rw [strand_nil]
  simp only [mem_Ioo, not_and_or, not_lt] at h
  rcases h with h | h
  · have hu : (w.length : ℝ) ≤ w.length * (1 - z) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
    simp [strand, strandX_below w p hu, strandY_below w p hu, hw]
  · have hu : (w.length : ℝ) * (1 - z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    simp [strand, strandX_above w p hu, strandY_above w p hu]

lemma strand_mem (w : BraidWord m) (p : Fin m) {z : ℝ} (h : z ∈ Icc (0 : ℝ) 1) :
    strand w p z ∈ box m :=
  geometricBraid_subset_box w (mem_iUnion.2 ⟨p, z, h, rfl⟩)

lemma strand_injective (w : BraidWord m) {p q : Fin m} {z z' : ℝ}
    (h : strand w p z = strand w q z') : p = q ∧ z = z' := by
  obtain rfl : z = z' := by simpa [strand] using congrArg (fun x : V => x 2) h
  exact ⟨strandXY_injective w (by simpa [strand] using congrArg (fun x : V => x 0) h)
    (by simpa [strand] using congrArg (fun x : V => x 1) h), rfl⟩

lemma isCompact_box (m : ℕ) : IsCompact (box m) := by
  have h : box m = (EuclideanSpace.equiv (Fin 3) ℝ).symm '' pi univ
      ![Icc (0 : ℝ) (m + 1), Icc (-1 : ℝ) 1, Icc (0 : ℝ) 1] := by
    rw [ContinuousLinearEquiv.image_symm_eq_preimage]
    ext x
    simp [box, Fin.forall_fin_succ]
  rw [h]
  refine (isCompact_univ_pi fun i => ?_).image (ContinuousLinearEquiv.continuous _)
  fin_cases i <;> exact isCompact_Icc

/-- Closed curves meet the image of the box in the braid of a pure word. -/
structure SeesBraid (e : V → V) (w : BraidWord m) (g : Fin c → ℝ → V) : Prop where
  isOpenEmbedding : IsOpenEmbedding e
  contDiff_map : ContDiff ℝ ∞ e
  fderiv_injective : ∀ x, Function.Injective (fderiv ℝ e x)
  isPure : BraidGroup.toPerm (ofWord w) = 1
  contDiff : ∀ i, ContDiff ℝ ∞ (g i)
  periodic : ∀ i, Function.Periodic (g i) 1
  deriv_ne_zero : ∀ i t, deriv (g i) t ≠ 0
  injective : ∀ i j s t, g i s = g j t → i = j ∧ ∃ k : ℤ, t = s + k
  inter_box : (⋃ i, range (g i)) ∩ e '' box m = e '' geometricBraid w

open Classical in
/-- The strands `P` in the place of the strands `S` in the chart `e`. -/
def relink {M : Type*} (e : V → M) (S P : Fin m → ℝ → V) (x : M) : M :=
  if h : ∃ p, ∃ z ∈ Icc (0 : ℝ) 1, e (S p z) = x then e (P h.choose h.choose_spec.choose) else x

variable {e : V → V} {w : BraidWord m} {g : Fin c → ℝ → V}

namespace SeesBraid

lemma relink_strand (h : SeesBraid e w g) (P : Fin m → ℝ → V) (p : Fin m) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : relink e (strand w) P (e (strand w p z)) = e (P p z) := by
  have hx : ∃ q y, y ∈ Icc (0 : ℝ) 1 ∧ e (strand w q y) = e (strand w p z) := ⟨p, z, hz, rfl⟩
  rw [relink, dif_pos hx]
  have key : ∀ q y, strand w q y = strand w p z → e (P q y) = e (P p z) := fun q y hq => by
    obtain ⟨rfl, rfl⟩ := strand_injective w hq
    rfl
  exact key _ _ (h.isOpenEmbedding.injective hx.choose_spec.choose_spec.2)

lemma relink_of_notMem (P : Fin m → ℝ → V) {x : V} (hx : x ∉ e '' box m) :
    relink e (strand w) P x = x :=
  dif_neg fun ⟨p, _, hz, e'⟩ => hx ⟨_, strand_mem w p hz, e'⟩

lemma inside_or_outside (h : SeesBraid e w g) (i : Fin c) (t : ℝ) :
    (∃ p z, z ∈ Icc (0 : ℝ) 1 ∧ g i t = e (strand w p z)) ∨ g i t ∉ e '' box m := by
  by_cases ht : g i t ∈ e '' box m
  · obtain ⟨x, hx, hxe⟩ := h.inter_box.subset ⟨mem_iUnion.2 ⟨i, mem_range_self t⟩, ht⟩
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact Or.inl ⟨p, z, hz, hxe.symm⟩
  · exact Or.inr ht

/-- Near a time at which a curve is on a strand it is read in the chart, and it is on that strand
or beyond the ends. -/
lemma exists_chart (h : SeesBraid e w g) {i : Fin c} {t₀ : ℝ} {p : Fin m} {z₀ : ℝ}
    (ht₀ : g i t₀ = e (strand w p z₀)) :
    ∃ y : ℝ → V, ContDiffAt ℝ ∞ y t₀ ∧ y t₀ = strand w p z₀ ∧
      ∀ᶠ t in 𝓝 t₀, g i t = e (y t) ∧ (y t ∈ box m → y t = strand w p (y t 2)) ∧
        (y t ∉ box m → y t 2 ∉ Ioo (0 : ℝ) 1) := by
  have : Nonempty V := ⟨0⟩
  set H := h.isOpenEmbedding.toOpenPartialHomeomorph e with hH
  have hsymm : ∀ x, H.symm (e x) = x := fun x =>
    h.isOpenEmbedding.toOpenPartialHomeomorph_left_inv e (x := x)
  have hy₀ : H.symm (g i t₀) = strand w p z₀ := by rw [ht₀, hsymm]
  have hmem : g i t₀ ∈ H.target := by simp [hH, ht₀]
  set L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ e (strand w p z₀)).toLinearMap
    (h.fderiv_injective _)).toContinuousLinearEquiv
  have hd : HasFDerivAt e (L : V →L[ℝ] V) (strand w p z₀) :=
    ((h.contDiff_map.differentiable (by simp) _).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun x => rfl)
  have hy : ContDiffAt ℝ ∞ (fun t => H.symm (g i t)) t₀ := by
    refine ContDiffAt.comp t₀ (H.contDiffAt_symm (f₀' := L) hmem ?_ ?_) (h.contDiff i).contDiffAt
    · rw [hy₀]; exact hd
    · exact h.contDiff_map.contDiffAt
  refine ⟨fun t => H.symm (g i t), hy, hy₀, ?_⟩
  set others : Set V := ⋃ q ∈ {q : Fin m | q ≠ p}, strand w q '' Icc 0 1 with ho
  have hclosed : IsClosed others := ((Set.toFinite _).isCompact_biUnion fun q _ =>
    isCompact_Icc.image (contDiff_strand w q).continuous).isClosed
  have hnot : strand w p z₀ ∉ others := fun hc => by
    obtain ⟨q, hq, z, -, hqz⟩ := mem_iUnion₂.1 hc
    exact hq (strand_injective w hqz).1
  obtain ⟨⟨hx1, hx2⟩, hy1⟩ := strand_mem_box w p (w.length * (1 - z₀))
  rw [abs_le] at hy1
  have hopen : IsOpen ((fun x : V => x 0) ⁻¹' Ioo (0 : ℝ) (m + 1) ∩
      (fun x : V => x 1) ⁻¹' Ioo (-1 : ℝ) 1) :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  have hin : strand w p z₀ ∈ (fun x : V => x 0) ⁻¹' Ioo (0 : ℝ) (m + 1) ∩
      (fun x : V => x 1) ⁻¹' Ioo (-1 : ℝ) 1 := by
    simp only [mem_inter_iff, mem_preimage, mem_Ioo, strand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith, by linarith⟩, by linarith [hy1.1], by linarith [hy1.2]⟩
  have hnhd : _ ∩ othersᶜ ∈ 𝓝 (H.symm (g i t₀)) :=
    hy₀.symm ▸ (hopen.inter hclosed.isOpen_compl).mem_nhds ⟨hin, hnot⟩
  filter_upwards [(h.contDiff i).continuous.continuousAt (H.open_target.mem_nhds hmem),
    hy.continuousAt.preimage_mem_nhds hnhd] with t ht hnear
  have hge : g i t = e (H.symm (g i t)) := (H.right_inv ht).symm
  refine ⟨hge, fun hb => ?_, fun hb hz => hb ?_⟩
  · obtain ⟨x, hx, hxe⟩ := h.inter_box.subset
      ⟨mem_iUnion.2 ⟨i, mem_range_self t⟩, H.symm (g i t), hb, hge.symm⟩
    obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hx
    have hq : H.symm (g i t) = strand w q z := by rw [← hxe, hsymm]
    rcases eq_or_ne q p with rfl | hqp
    · rw [hq, strand_two]
    · exact absurd (show H.symm (g i t) ∈ others from mem_iUnion₂.2 ⟨q, hqp, z, hz, hq.symm⟩)
        hnear.2
  · exact ⟨Ioo_subset_Icc_self hnear.1.1, Ioo_subset_Icc_self hnear.1.2, Ioo_subset_Icc_self hz⟩

/-- Other strands in the chart give curves that are smooth, also in a parameter. -/
lemma contDiff_relink (h : SeesBraid e w g) {P : ℝ → Fin m → ℝ → V}
    (hP : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2)
    (hout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = strand ([] : BraidWord m) p z) (i : Fin c) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => relink e (strand w) (P x.1) (g i x.2) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨s₀, t₀⟩ => ?_
  rcases h.inside_or_outside i t₀ with ⟨p, z₀, hz₀, ht₀⟩ | ht₀
  · obtain ⟨y, hy, -, hev⟩ := h.exists_chart ht₀
    have hz : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => y x.2 2) (s₀, t₀) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp t₀ hy).comp
        (s₀, t₀) contDiffAt_snd
    have hF : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ =>
        e (y x.2 + (P x.1 p (y x.2 2) - strand w p (y x.2 2)))) (s₀, t₀) :=
      h.contDiff_map.contDiffAt.comp (s₀, t₀) ((hy.comp (s₀, t₀) contDiffAt_snd).add
        (((hP p).contDiffAt.comp (s₀, t₀) (contDiffAt_fst.prodMk hz)).sub
          ((contDiff_strand w p).contDiffAt.comp (s₀, t₀) hz)))
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually hev] with x ⟨hge, hin, hbeyond⟩
    by_cases hb : y x.2 ∈ box m
    · rw [hge, hin hb, h.relink_strand _ _ hb.2.2]
      simp [strand_two]
    · rw [hge, relink_of_notMem _ (fun ⟨a, ha, hae⟩ => hb (h.isOpenEmbedding.injective hae ▸ ha)),
        hout _ _ _ (hbeyond hb), strand_eq_nil w h.isPure p (hbeyond hb), sub_self, add_zero]
  · have hopen : ∀ᶠ t in 𝓝 t₀, g i t ∉ e '' box m :=
      (h.contDiff i).continuous.continuousAt (((isCompact_box m).image
        h.contDiff_map.continuous).isClosed.isOpen_compl.mem_nhds ht₀)
    refine ((h.contDiff i).contDiffAt.comp (s₀, t₀) contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually hopen] with x hx
    exact relink_of_notMem _ hx

lemma relink_periodic (h : SeesBraid e w g) (P : Fin m → ℝ → V) (i : Fin c) :
    Function.Periodic (fun t => relink e (strand w) P (g i t)) 1 := fun t => by
  simp only [h.periodic i t]

end SeesBraid

end Canon.BraidWord
