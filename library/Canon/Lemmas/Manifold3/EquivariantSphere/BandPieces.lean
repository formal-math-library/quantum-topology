/-
A band replacing the ends of two pieces of a trace in a triangle.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.Setting
import Canon.Lemmas.Jordan.Theta
import Canon.Lemmas.Jordan.ArcChain
import Mathlib.Topology.Order.IntermediateValue

/-!
# Band pieces

In a triangle, cut off from the arcs and circles of a trace two disjoint initial parts at the rim
and join the new ends by an arc which meets the trace only there.  The result is again made of
finitely many disjoint arcs and circles: the remainders of the two pieces with the joining arc
form an arc, or a circle when both initial parts lie on one piece.

## Main results

* `EquivariantSphere.exists_pieces_of_band`
-/

open Set

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {F : Finset V}

/-- An arc in a triangle with just its ends on the rim is an arc piece. -/
theorem isArcPiece_of_isArc {A : Set (V → ℝ)} {p q : V → ℝ} (hA : Jordan.IsArc A p q)
    (hcell : A ⊆ cell F) (hrim : A ∩ rim F = {p, q}) : IsArcPiece F A := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := hA
  refine ⟨γ, hγ, hinj, rfl, hcell, fun t ht => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases hrim.le ⟨mem_image_of_mem γ ht, h⟩ with e | e
    · exact Or.inl (hinj ht (left_mem_Icc.2 zero_le_one) e)
    · exact Or.inr (hinj ht (right_mem_Icc.2 zero_le_one) e)
  · exact (hrim.ge (by rcases h with rfl | rfl <;> simp)).2

/-- An initial sub-arc of an arc is the image of an initial interval. -/
theorem exists_eq_image_Icc {X : Type*} [TopologicalSpace X] [T2Space X] {γ : ℝ → X}
    (hγ : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1)) {σ : Set X} {q : X}
    (hσ : Jordan.IsArc σ (γ 0) q) (hsub : σ ⊆ γ '' Icc 0 1) :
    ∃ t ∈ Ioc (0 : ℝ) 1, γ t = q ∧ σ = γ '' Icc 0 t := by
  obtain ⟨α, hα, hαi, rfl, hα0, rfl⟩ := hσ
  have hmaps : MapsTo α (Icc 0 1) (γ '' Icc 0 1) := fun u hu => hsub (mem_image_of_mem α hu)
  set φ : ℝ → ℝ := fun u => Function.invFunOn γ (Icc 0 1) (α u) with hφ
  have hφc : ContinuousOn φ (Icc 0 1) :=
    (Jordan.continuousOn_invFunOn isCompact_Icc hγ hinj).comp hα hmaps
  have hγφ : ∀ u ∈ Icc (0 : ℝ) 1, γ (φ u) = α u := fun u hu => Function.invFunOn_eq (hmaps hu)
  have hφm : ∀ u ∈ Icc (0 : ℝ) 1, φ u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    Function.invFunOn_mem (hmaps hu)
  have hφi : InjOn φ (Icc 0 1) := fun u hu v hv e => hαi hu hv (by rw [← hγφ u hu, e, hγφ v hv])
  have h0 : φ 0 = 0 := by
    rw [hφ]
    simp only [hα0]
    exact hinj.leftInvOn_invFunOn (left_mem_Icc.2 zero_le_one)
  have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hle : φ 0 ≤ φ 1 := h0.symm ▸ (hφm 1 h1').1
  have hmono := hφc.strictMonoOn_of_injOn_Icc zero_le_one hle hφi
  have himg : φ '' Icc 0 1 = Icc 0 (φ 1) := by
    refine Subset.antisymm ?_ (by simpa [h0] using intermediate_value_Icc zero_le_one hφc)
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(hφm u hu).1, hmono.monotoneOn hu h1' hu.2⟩
  refine ⟨φ 1, ⟨?_, (hφm 1 h1').2⟩, hγφ 1 h1', ?_⟩
  · calc (0 : ℝ) = φ 0 := h0.symm
      _ < φ 1 := hmono h0' h1' zero_lt_one
  · rw [← himg, image_image]
    exact image_congr fun u hu => (hγφ u hu).symm

/-- The piece through the end of a band is an arc, met by the band in an initial part. -/
theorem exists_band_end {S : Set (Set (V → ℝ))} (hS : S.Finite)
    (hpc : ∀ A ∈ S, IsArcPiece F A ∨ IsCirclePiece F A) (hdis : S.PairwiseDisjoint id)
    {σ : Set (V → ℝ)} {a a' : V → ℝ} (hσ : Jordan.IsArc σ a a') (hσS : σ ⊆ ⋃₀ S)
    (hσr : σ ∩ rim F = {a}) :
    ∃ A ∈ S, ∃ (γ : ℝ → V → ℝ) (t : ℝ), ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = A ∧ A ⊆ cell F ∧ (∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ rim F ↔ u = 0 ∨ u = 1) ∧
      t ∈ Ioo (0 : ℝ) 1 ∧ γ 0 = a ∧ γ t = a' ∧ σ = γ '' Icc 0 t := by
  obtain ⟨A, hA, haA⟩ := hσS hσ.left_mem
  have har : a ∈ rim F := (hσr.ge rfl).2
  have hclosed : ∀ B ∈ S, IsClosed B := by
    intro B hB
    rcases hpc B hB with ⟨γ, hγ, -, rfl, -⟩ | ⟨f, hf, rfl, -⟩
    · exact (isCompact_Icc.image_of_continuousOn hγ).isClosed
    · exact (isCompact_range hf.continuous).isClosed
  have hrest : IsClosed (⋃₀ (S \ {A})) := by
    rw [sUnion_eq_biUnion]
    exact (hS.subset sdiff_subset).isClosed_biUnion fun B hB => hclosed B hB.1
  have hAsub : σ ⊆ A := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hσ.isPreconnected A _ (hclosed A hA)
      hrest (fun x hx => by
        obtain ⟨B, hB, hxB⟩ := hσS hx
        by_cases hBA : B = A
        · exact Or.inl (hBA ▸ hxB)
        · exact Or.inr ⟨B, ⟨hB, hBA⟩, hxB⟩)
      (eq_empty_of_forall_notMem fun x ⟨_, hxA, B, hB, hxB⟩ =>
        disjoint_left.1 (show Disjoint A B from hdis hA hB.1 (Ne.symm hB.2)) hxA hxB) with h | h
    · exact h
    · obtain ⟨B, hB, haB⟩ := h hσ.left_mem
      exact absurd haB (disjoint_left.1 (show Disjoint A B from hdis hA hB.1 (Ne.symm hB.2)) haA)
  rcases hpc A hA with ⟨γ₀, hγ₀, hinj₀, himg₀, hcell, hr₀⟩ | ⟨f, -, -, hfr⟩
  swap
  · exact absurd har (hfr haA).2
  obtain ⟨γ, hγ, hinj, himg, hr, hγ0⟩ : ∃ γ : ℝ → V → ℝ, ContinuousOn γ (Icc 0 1) ∧
      InjOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = A ∧
      (∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ rim F ↔ u = 0 ∨ u = 1) ∧ γ 0 = a := by
    obtain ⟨u, hu, rfl⟩ := himg₀.ge haA
    rcases (hr₀ u hu).1 har with rfl | rfl
    · exact ⟨γ₀, hγ₀, hinj₀, himg₀, hr₀, rfl⟩
    · have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨fun t => γ₀ (1 - t), hγ₀.comp (by fun_prop) hm, ?_, ?_, ?_, by simp⟩
      · intro s hs t ht e
        linarith [hinj₀ (hm hs) (hm ht) e]
      · rw [← himg₀, ← image_image γ₀ (fun t : ℝ => 1 - t), image_const_sub_Icc]
        simp
      · intro v hv
        rw [hr₀ _ (hm hv)]
        constructor <;> rintro (h | h)
        exacts [Or.inr (by linarith), Or.inl (by linarith), Or.inr (by linarith),
          Or.inl (by linarith)]
  obtain ⟨t, ht, hta, hσeq⟩ := exists_eq_image_Icc hγ hinj (q := a') (hγ0.symm ▸ hσ)
    (himg.symm ▸ hAsub)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun e => by
    subst e
    have h1 : γ 1 ∈ rim F := (hr 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)
    exact hσ.ne (hσr.le ⟨hσ.right_mem, hta ▸ h1⟩).symm
  exact ⟨A, hA, γ, t, hγ, hinj, himg, hcell, hr, ⟨ht.1, ht1⟩, hγ0, hta, hσeq⟩

/-- **A band gives pieces.**  Replace two disjoint initial parts at the rim of the pieces of a
trace in a triangle by an arc between their other ends which meets the pieces only there. -/
theorem exists_pieces_of_band {S : Set (Set (V → ℝ))} (hS : S.Finite)
    (hpc : ∀ A ∈ S, IsArcPiece F A ∨ IsCirclePiece F A) (hdis : S.PairwiseDisjoint id)
    {σa σb H : Set (V → ℝ)} {a a' b b' : V → ℝ} (ha : Jordan.IsArc σa a a')
    (hb : Jordan.IsArc σb b b') (hH : Jordan.IsArc H a' b') (haS : σa ⊆ ⋃₀ S)
    (hbS : σb ⊆ ⋃₀ S) (hσ : Disjoint σa σb) (har : σa ∩ rim F = {a}) (hbr : σb ∩ rim F = {b})
    (hHc : H ⊆ cell F) (hHr : Disjoint H (rim F)) (hHS : H ∩ ⋃₀ S = {a', b'}) :
    ∃ S' : Set (Set (V → ℝ)), S'.Finite ∧ (∀ A ∈ S', IsArcPiece F A ∨ IsCirclePiece F A) ∧
      S'.PairwiseDisjoint id ∧ ⋃₀ S' = ⋃₀ S \ (σa ∪ σb) ∪ H := by
  obtain ⟨A, hA, γ, t, hγ, hγi, hγA, hAc, hγr, ht, hγ0, hγt, hσa⟩ :=
    exists_band_end hS hpc hdis ha haS har
  obtain ⟨B, hB, δ, u, hδ, hδi, hδB, hBc, hδr, hu, hδ0, hδu, hσb⟩ :=
    exists_band_end hS hpc hdis hb hbS hbr
  have hit : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := fun h => Ioo_subset_Icc_self h
  -- a new piece `C` replaces `A` and `B`
  suffices key : ∃ C, (IsArcPiece F C ∨ IsCirclePiece F C) ∧
      C = (A ∪ B) \ (σa ∪ σb) ∪ H by
    obtain ⟨C, hC, hCeq⟩ := key
    have hout : ∀ D ∈ S, D ≠ A → D ≠ B → Disjoint C D := fun D hD hDA hDB => by
      refine disjoint_left.2 fun x hxC hxD => ?_
      have hAD : x ∉ A := fun h => disjoint_left.1 (show Disjoint D A from hdis hD hA hDA) hxD h
      have hBD : x ∉ B := fun h => disjoint_left.1 (show Disjoint D B from hdis hD hB hDB) hxD h
      rw [hCeq] at hxC
      rcases hxC with ⟨hx | hx, -⟩ | hx
      · exact hAD hx
      · exact hBD hx
      · rcases hHS.le ⟨hx, D, hD, hxD⟩ with rfl | rfl
        · exact hAD (hγA ▸ hγt ▸ mem_image_of_mem γ (hit ht))
        · exact hBD (hδB ▸ hδu ▸ mem_image_of_mem δ (hit hu))
    refine ⟨insert C (S \ {A, B}), (hS.subset sdiff_subset).insert C, ?_, ?_, ?_⟩
    · rintro D (rfl | hD)
      exacts [hC, hpc D hD.1]
    · refine pairwiseDisjoint_insert.2 ⟨hdis.subset sdiff_subset, fun D hD _ => ?_⟩
      exact hout D hD.1 (fun e => hD.2 (Or.inl e)) fun e => hD.2 (Or.inr e)
    · rw [sUnion_insert, hCeq]
      ext x
      constructor
      · rintro ((⟨hx, hxσ⟩ | hx) | ⟨D, ⟨hD, hDAB⟩, hxD⟩)
        · exact Or.inl ⟨hx.elim (fun h => ⟨A, hA, h⟩) fun h => ⟨B, hB, h⟩, hxσ⟩
        · exact Or.inr hx
        · refine Or.inl ⟨⟨D, hD, hxD⟩, ?_⟩
          rintro (h | h)
          · exact disjoint_left.1 (show Disjoint D A from hdis hD hA fun e => hDAB (Or.inl e)) hxD
              (hγA ▸ image_mono (Icc_subset_Icc le_rfl ht.2.le) (hσa ▸ h))
          · exact disjoint_left.1 (show Disjoint D B from hdis hD hB fun e => hDAB (Or.inr e)) hxD
              (hδB ▸ image_mono (Icc_subset_Icc le_rfl hu.2.le) (hσb ▸ h))
      · rintro (⟨⟨D, hD, hxD⟩, hxσ⟩ | hx)
        · by_cases hDA : D = A
          · exact Or.inl (Or.inl ⟨Or.inl (hDA ▸ hxD), hxσ⟩)
          · by_cases hDB : D = B
            · exact Or.inl (Or.inl ⟨Or.inr (hDB ▸ hxD), hxσ⟩)
            · exact Or.inr ⟨D, ⟨hD, by simp [hDA, hDB]⟩, hxD⟩
        · exact Or.inl (Or.inr hx)
  have hHγ : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → γ s ∈ H → γ s = a' ∨ γ s = b' := fun hs h =>
    hHS.le ⟨h, A, hA, hγA ▸ mem_image_of_mem γ hs⟩
  have hHδ : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → δ s ∈ H → δ s = a' ∨ δ s = b' := fun hs h =>
    hHS.le ⟨h, B, hB, hδB ▸ mem_image_of_mem δ hs⟩
  have hsplit : ∀ {e : ℝ → V → ℝ}, InjOn e (Icc 0 1) → ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 →
      e '' Icc 0 1 \ e '' Icc 0 r = e '' Ioc r 1 := fun hi r hr => by
    rw [← hi.image_sdiff_subset (Icc_subset_Icc le_rfl hr.2)]
    congr 1
    ext x
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨not_le.1 fun h => h2 ⟨h1.1, h⟩, h1.2⟩
    · exact fun ⟨h1, h2⟩ => ⟨⟨hr.1.trans h1.le, h2⟩, fun h => not_le.2 h1 h.2⟩
  by_cases hAB : A = B
  · -- both parts on one piece: a circle
    subst hAB
    have hb1 : b = γ 1 := by
      obtain ⟨s, hs, rfl⟩ : b ∈ γ '' Icc 0 1 := hγA ▸ hδB ▸ hδ0 ▸ mem_image_of_mem δ (by simp)
      rcases (hγr s hs).1 (hbr.ge rfl).2 with rfl | rfl
      · exact absurd hb.left_mem (disjoint_left.1 hσ (hγ0 ▸ ha.left_mem))
      · rfl
    have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have himg : (fun s => γ (1 - s)) '' Icc 0 1 = A := by
      rw [← hγA, ← image_image γ (fun t : ℝ => 1 - t), image_const_sub_Icc]
      simp
    obtain ⟨w, hw, hwb, hσb'⟩ := exists_eq_image_Icc (hγ.comp (by fun_prop) hm)
      (fun x hx y hy e => by linarith [hγi (hm hx) (hm hy) e])
      (show Jordan.IsArc σb ((fun s => γ (1 - s)) 0) b' by simpa [← hb1] using hb)
      (by
        change σb ⊆ (fun s => γ (1 - s)) '' Icc 0 1
        rw [himg, ← hδB, hσb]
        exact image_mono (Icc_subset_Icc le_rfl hu.2.le))
    set tb := 1 - w with htb
    have hσb'' : σb = γ '' Icc tb 1 := by
      rw [hσb']
      change (fun s => γ (1 - s)) '' Icc 0 w = _
      rw [← image_image γ (fun s : ℝ => 1 - s), image_const_sub_Icc, sub_zero]
    have htt : t < tb := by
      by_contra! h
      have h1 : γ t ∈ σa := hσa.symm ▸ mem_image_of_mem γ (⟨ht.1.le, le_rfl⟩ : t ∈ Icc (0 : ℝ) t)
      have h2 : γ t ∈ σb := hσb''.symm ▸ mem_image_of_mem γ (⟨h, ht.2.le⟩ : t ∈ Icc tb 1)
      exact disjoint_left.1 hσ h1 h2
    have hsub : Icc t tb ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht.1.le (by linarith [hw.1])
    have hmid := Jordan.IsArc.of_Icc htt (hγ.mono hsub) (hγi.mono hsub)
    rw [hγt, show γ tb = b' from hwb] at hmid
    have hinter : γ '' Icc t tb ∩ H = {a', b'} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨s, hs, rfl⟩, hsH⟩
        exact hHγ (hsub hs) hsH
      · rintro x (rfl | rfl)
        exacts [⟨hmid.left_mem, hH.left_mem⟩, ⟨hmid.right_mem, hH.right_mem⟩]
    obtain ⟨f, hf, hfi, hfeq⟩ := hmid.isJordanCurve_union hH.symm hinter
    refine ⟨_, Or.inr ⟨f, (hf.isClosedEmbedding hfi).isEmbedding, rfl, ?_⟩, ?_⟩
    · rw [hfeq]
      rintro x (⟨s, hs, rfl⟩ | hx)
      · refine ⟨hAc (hγA ▸ mem_image_of_mem γ (hsub hs)), fun h => ?_⟩
        rcases (hγr s (hsub hs)).1 h with rfl | rfl
        exacts [absurd hs.1 (not_le.2 ht.1), absurd hs.2 (not_le.2 (by linarith [hw.1]))]
      · exact ⟨hHc hx, fun h => disjoint_left.1 hHr hx h⟩
    · rw [hfeq, union_self, ← hγA, hσa, hσb'']
      ext x
      constructor
      · rintro (⟨s, hs, rfl⟩ | hx)
        · rcases eq_or_lt_of_le hs.1 with rfl | h1
          · exact Or.inr (hγt ▸ hH.left_mem)
          rcases eq_or_lt_of_le hs.2 with rfl | h2
          · exact Or.inr ((show γ tb = b' from hwb) ▸ hH.right_mem)
          refine Or.inl ⟨mem_image_of_mem γ (hsub hs), ?_⟩
          rintro (⟨r, hr, e⟩ | ⟨r, hr, e⟩)
          · linarith [hr.2, hγi ⟨hr.1, hr.2.trans ht.2.le⟩ (hsub hs) e]
          · linarith [hr.1, hγi ⟨le_trans (by linarith [ht.1, htt]) hr.1, hr.2⟩ (hsub hs) e]
        · exact Or.inr hx
      · rintro (⟨⟨s, hs, rfl⟩, hns⟩ | hx)
        · refine Or.inl (mem_image_of_mem γ ⟨?_, ?_⟩)
          · exact not_lt.1 fun h => hns (Or.inl (mem_image_of_mem γ ⟨hs.1, h.le⟩))
          · exact not_lt.1 fun h => hns (Or.inr (mem_image_of_mem γ ⟨h.le, hs.2⟩))
        · exact Or.inr hx
  · -- two pieces: an arc
    have hABd : Disjoint A B := hdis hA hB hAB
    have hsa : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht.1.le le_rfl
    have hsb : Icc u 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1.le le_rfl
    have hra := Jordan.IsArc.of_Icc ht.2 (hγ.mono hsa) (hγi.mono hsa)
    have hrb := Jordan.IsArc.of_Icc hu.2 (hδ.mono hsb) (hδi.mono hsb)
    rw [hγt] at hra
    rw [hδu] at hrb
    have haA : a' ∈ A := hγA ▸ hγt ▸ mem_image_of_mem γ (hit ht)
    have hbB : b' ∈ B := hδB ▸ hδu ▸ mem_image_of_mem δ (hit hu)
    have h1 : γ '' Icc t 1 ∩ H = {a'} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hra.left_mem, hH.left_mem⟩)
      rintro _ ⟨⟨s, hs, rfl⟩, hsH⟩
      exact (hHγ (hsa hs) hsH).resolve_right fun e =>
        disjoint_left.1 hABd (hγA ▸ mem_image_of_mem γ (hsa hs)) (e.symm ▸ hbB)
    have h2 : (γ '' Icc t 1 ∪ H) ∩ δ '' Icc u 1 = {b'} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨Or.inr hH.right_mem, hrb.left_mem⟩)
      rintro x ⟨hx | hx, s, hs, rfl⟩
      · exact (disjoint_left.1 hABd (hγA ▸ image_mono hsa hx)
          (hδB ▸ mem_image_of_mem δ (hsb hs))).elim
      · exact (hHδ (hsb hs) hx).resolve_left fun e =>
          disjoint_left.1 hABd haA (e ▸ hδB ▸ mem_image_of_mem δ (hsb hs))
    refine ⟨_, Or.inl (isArcPiece_of_isArc ((hra.symm.union hH h1).union hrb h2) ?_ ?_), ?_⟩
    · refine union_subset (union_subset ?_ hHc) ?_
      exacts [fun x hx => hAc (hγA ▸ image_mono hsa hx), fun x hx => hBc (hδB ▸ image_mono hsb hx)]
    · refine Subset.antisymm ?_ ?_
      · rintro x ⟨(⟨s, hs, rfl⟩ | hx) | ⟨s, hs, rfl⟩, hxr⟩
        · rcases (hγr s (hsa hs)).1 hxr with rfl | rfl
          exacts [absurd hs.1 (not_le.2 ht.1), Or.inl rfl]
        · exact (disjoint_left.1 hHr hx hxr).elim
        · rcases (hδr s (hsb hs)).1 hxr with rfl | rfl
          exacts [absurd hs.1 (not_le.2 hu.1), Or.inr rfl]
      · rintro x (rfl | rfl)
        exacts [⟨Or.inl (Or.inl hra.right_mem), (hγr 1 (by simp)).2 (Or.inr rfl)⟩,
          ⟨Or.inr hrb.right_mem, (hδr 1 (by simp)).2 (Or.inr rfl)⟩]
    · have hσA : σa ⊆ A := hσa ▸ hγA ▸ image_mono (Icc_subset_Icc le_rfl ht.2.le)
      have hσB : σb ⊆ B := hσb ▸ hδB ▸ image_mono (Icc_subset_Icc le_rfl hu.2.le)
      have eA : γ '' Icc t 1 = insert a' (A \ σa) := by
        rw [← Ioc_insert_left ht.2.le, image_insert_eq, hγt, hσa, ← hγA, hsplit hγi (hit ht)]
      have eB : δ '' Icc u 1 = insert b' (B \ σb) := by
        rw [← Ioc_insert_left hu.2.le, image_insert_eq, hδu, hσb, ← hδB, hsplit hδi (hit hu)]
      rw [eA, eB]
      ext x
      constructor
      · rintro (((rfl | ⟨hx, hxa⟩) | hx) | (rfl | ⟨hx, hxb⟩))
        · exact Or.inr hH.left_mem
        · exact Or.inl ⟨Or.inl hx, fun h => h.elim hxa fun h' =>
            disjoint_left.1 hABd hx (hσB h')⟩
        · exact Or.inr hx
        · exact Or.inr hH.right_mem
        · exact Or.inl ⟨Or.inr hx, fun h => h.elim
            (fun h' => disjoint_left.1 hABd (hσA h') hx) hxb⟩
      · rintro (⟨hx | hx, hn⟩ | hx)
        · exact Or.inl (Or.inl (Or.inr ⟨hx, fun h => hn (Or.inl h)⟩))
        · exact Or.inr (Or.inr ⟨hx, fun h => hn (Or.inr h)⟩)
        · exact Or.inl (Or.inr hx)

end EquivariantSphere
