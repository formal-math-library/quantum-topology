/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Chords

/-!
# Whiskers at the crossings of the fans

At every crossing of the closed-up drawing a crossing arc is chosen, so that the two ends which
cross there read it in opposite directions: at an end of an arc of the surface it continues the
arc, and at an end of a strand one of its halves lifts to the triangle of the strand, starting
at the end of the chord.

## Main statement

* `Surface.ClosurePattern.IsFanInput.exists_whiskers`: the whiskers and the mating of the ends.
-/

universe u t

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e} {n m : ℕ}
  {c : Fin n → ℝ → IdealRealization side₀} {γ : Fin m → ℝ → IdealRealization side₀}
  {e : Fin m × Bool ≃ P.End} {σ : P.End → ℝ}

/-- A crossing arc which begins as an arc of the surface at the end on the boundary side `b`
continues, run backwards, in the first triangle of the fan of `b`. -/
theorem IsEndParam.exists_isWhiskerLift_comp_neg (hσ : P.IsEndParam hsurj γ e σ) (z : P.End)
    {w : ℝ → IdealRealization P.side} (hw : (P.triangulation hsurj).IsCrossingArc w) {δ : ℝ}
    (hδ : 0 < δ)
    (hwγ : ∀ x ∈ Icc (0 : ℝ) δ, w x = P.incl (IdealTriangulation.arcEnd γ (e.symm z) x)) :
    ∃ y, (P.triangulation hsurj).IsWhiskerLift (Sum.inr ⟨z.1, 0⟩) 2 (1 - σ z)
      (fun x => w (-x)) y := by
  set lam := P.triangulation hsurj with hlam
  have hsm := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  set p := P.incl (IdealTriangulation.arcEnd γ (e.symm z) 0) with hpdef
  have hw0 : w 0 = p := hwγ 0 ⟨le_rfl, hδ.le⟩
  have hp : lam.IsSidePoint (Sum.inl z.1.1.1) z.1.1.2 (σ z) p := hσ.isSidePoint z
  have hp' : lam.IsSidePoint (Sum.inr ⟨z.1, 0⟩) 2 (1 - σ z) p :=
    hp.opposite (by simp) (P.earSide_zero_two z.1).symm
  have hpe : p ∈ lam.edgeSet (Label.old (side₀ z.1.1.1 z.1.1.2)) := hp.mem_edgeSet
  have hw' := hw.comp_neg
  obtain ⟨f₁, k₁, y₁, hs₁, hy₁sm, hy₁l, hy₁pos, hy₁k, -⟩ :=
    hsm.exists_lift_of_isEdgeTransverse hw.contMDiff hw.isEdgeTransverse (hw0.symm ▸ hpe)
      fun x hx e' => hw.notMem_edgeSet x hx.1.ne' e'
  obtain ⟨f₂, k₂, y₂, hs₂, hy₂sm, hy₂l, hy₂pos, hy₂k, hy₂d⟩ :=
    hsm.exists_lift_of_isEdgeTransverse hw'.contMDiff hw'.isEdgeTransverse
      (e := Label.old (side₀ z.1.1.1 z.1.1.2)) (by simpa [hw0] using hpe)
      fun x hx e' => hw'.notMem_edgeSet x hx.1.ne' e'
  have hneg : ContinuousOn (fun x : ℝ => y₂ (-x)) (Icc (-1) 0) :=
    hy₂sm.continuousOn.comp continuous_neg.continuousOn fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsides := hw.isEdgeTransverse.side_eq_and_ne (u := -1) (τ := 0) (v := 1) (by norm_num)
    (by norm_num) (f := f₂) (g := f₁) (y := fun x => y₂ (-x)) (z := y₁) (k := k₂) (l := k₁) hneg
    (fun s hs' => by
      obtain ⟨hy, hys⟩ := hy₂l (-s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
      exact ⟨hy, by simpa using hys⟩)
    (fun s hs' => hy₂pos (-s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩)
    hy₁sm.continuousOn hy₁l hy₁pos (by simpa using hy₂k) hy₁k
  -- the first half runs in the surface
  set x₀ := min δ (1 / 2) with hx₀
  have hx₀pos : 0 < x₀ := lt_min hδ (by norm_num)
  have hx₀mem : x₀ ∈ Ioo (0 : ℝ) 1 := ⟨hx₀pos, (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨g, X, hgX⟩ := exists_rep (IdealTriangulation.arcEnd γ (e.symm z) x₀)
  obtain ⟨hy, hyx⟩ := hy₁l x₀ (Ioo_subset_Icc_self hx₀mem)
  rw [hwγ x₀ ⟨hx₀pos.le, min_le_left _ _⟩, ← hgX, incl_mk] at hyx
  obtain ⟨hf₁, -⟩ := lam.eq_of_faceMap_eq_of_pos (x := ⟨y₁ x₀, hy⟩) (f' := Sum.inl g) (x' := X)
    (hy₁pos x₀ hx₀mem) hyx
  have h₁ : (f₁, k₁) = (Sum.inl z.1.1.1, z.1.1.2) := by
    rcases (P.side_eq_old_iff (p := (f₁, k₁))).1 hs₁ with
      ⟨f, k, hfk, hfs⟩ | ⟨b, hb, -⟩
    · have hbd := z.1.2 (f, k) hfs
      rw [hfk]
      simp only [Prod.ext_iff] at hbd ⊢
      exact ⟨congrArg Sum.inl hbd.1, hbd.2⟩
    · rw [hf₁] at hb
      simp at hb
  have h₂ : (f₂, k₂) = (Sum.inr ⟨z.1, 0⟩, 2) := by
    rcases (P.side_eq_old_iff (p := (f₂, k₂))).1 hs₂ with
      ⟨f, k, hfk, hfs⟩ | ⟨b, hb, hbs⟩
    · refine absurd ?_ hsides.2
      have hbd := z.1.2 (f, k) hfs
      rw [h₁, hfk]
      simp only [Prod.ext_iff] at hbd ⊢
      exact ⟨congrArg Sum.inl hbd.1, hbd.2⟩
    · have hbb : b = z.1 := Subtype.ext (z.1.2 b.1 hbs)
      rw [hb, hbb]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
  obtain ⟨hy0, hy0w⟩ := hy₂l 0 ⟨le_rfl, zero_le_one⟩
  have hstart : y₂ 0 = sideAt 2 (1 - σ z) := by
    refine IdealTriangulation.eq_sideAt_of_isSidePoint (lam := lam) (f := Sum.inr ⟨z.1, 0⟩) hy0
      hy₂k ?_
    rw [hy0w, neg_zero, hw0]
    exact hp'
  exact ⟨y₂, hy₂sm, hstart, hy₂l, hy₂pos, hy₂d⟩

/-- **Whiskers at the crossings of the fans.**  The ends of the arcs and of the strands are mated
at the crossings, and at every end `q` there is a crossing arc `W q`, reverse to the one at the
mated end, which begins as the arc at an end of an arc, and whose first half lifts to the
triangle of the strand from the end of its chord at an end of a strand. -/
theorem IsFanInput.exists_whiskers (h : P.IsFanInput hsurj c γ e)
    (hσ : P.IsEndParam hsurj γ e σ) :
    ∃ (mate : (Fin m ⊕ P.StrandArc) × Bool → (Fin m ⊕ P.StrandArc) × Bool)
      (W : (Fin m ⊕ P.StrandArc) × Bool → ℝ → IdealRealization P.side)
      (Y : P.StrandArc × Bool → ℝ → Fin 3 → ℝ) (δ : ℝ),
      (∀ q, mate q ≠ q) ∧ (∀ q, mate (mate q) = q) ∧
      (∀ q, P.endCrossing e (mate q) = P.endCrossing e q) ∧
      (∀ q q', P.endCrossing e q = P.endCrossing e q' → q' = q ∨ q' = mate q) ∧
      (∀ q x, W (mate q) x = W q (-x)) ∧ (∀ q, (P.triangulation hsurj).IsCrossingArc (W q)) ∧
      0 < δ ∧
      (∀ k β, ∀ x ∈ Icc (0 : ℝ) δ,
        W (Sum.inl k, β) x = P.incl (IdealTriangulation.arcEnd γ (k, β) x)) ∧
      ∀ s β, (P.triangulation hsurj).IsWhiskerLift (Sum.inr s.1) (P.strandSide (s, β))
        (P.strandParam σ (s, β)) (W (Sum.inr s, β)) (Y (s, β)) := by
  classical
  set lam := P.triangulation hsurj
  have hsm := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  -- what is asked of the crossing arc at an end
  set G : (Fin m ⊕ P.StrandArc) × Bool → (ℝ → IdealRealization P.side) → Prop := fun q w =>
    Sum.elim
      (fun k => ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ Icc (0 : ℝ) δ, w x = P.incl (IdealTriangulation.arcEnd γ (k, q.2) x))
      (fun s => ∃ y, lam.IsWhiskerLift (Sum.inr s.1) (P.strandSide (s, q.2))
        (P.strandParam σ (s, q.2)) w y) q.1 with hG
  have key : ∀ x : P.Crossing, ∃ (q q' : (Fin m ⊕ P.StrandArc) × Bool)
      (w : ℝ → IdealRealization P.side), q ≠ q' ∧ P.endCrossing e q = x ∧
      P.endCrossing e q' = x ∧ lam.IsCrossingArc w ∧ G q w ∧ G q' fun x => w (-x) := by
    rintro (z | w | s)
    · obtain ⟨w, δ, hδ, hw, hwγ⟩ := h.exists_crossingArc (e.symm z)
      obtain ⟨y, hy⟩ := hσ.exists_isWhiskerLift_comp_neg z hw hδ hwγ
      refine ⟨_, _, w, by simp, (P.endCrossing_eq_inl_iff e _ z).2 (Or.inl rfl),
        (P.endCrossing_eq_inl_iff e _ z).2 (Or.inr rfl), hw, ⟨δ, hδ, hwγ⟩, y, ?_⟩
      simpa [strandSide, strandParam] using hy
    · obtain ⟨h0, h1⟩ := hσ.mem_Ioo ⟨w.1.1, w.2.1⟩
      obtain ⟨u, y, z, hu, hy, hz⟩ := hsm.exists_whisker
        (f := Sum.inr (P.earOf w.1)) (k := 0) (f' := Sum.inr (P.earNext w.1)) (l := 2) (by simp)
        ((P.earSide_earOf_zero w.1).trans (P.earSide_earNext_two w.1).symm) h0 h1
      refine ⟨_, _, u, by simp, (P.endCrossing_eq_thread_iff e _ w).2 (Or.inl rfl),
        (P.endCrossing_eq_thread_iff e _ w).2 (Or.inr rfl), hu, ⟨y, ?_⟩, z, ?_⟩
      · simpa [strandSide, strandParam, w.2.2, lam] using hy
      · simpa [strandSide, strandParam, lam] using hz
    · obtain ⟨s, x, rfl⟩ := s
      have hne : P.earOf x ≠ P.earOf (P.partner x) := fun h1 =>
        P.partner_ne x (end_ext (congrArg Sigma.fst h1).symm
          (congrArg (fun y : P.Ear => (y.2 : ℕ)) h1).symm)
      obtain ⟨u, y, z, hu, hy, hz⟩ := hsm.exists_whisker
        (f := Sum.inr (P.earOf x)) (k := 1) (f' := Sum.inr (P.earOf (P.partner x))) (l := 1)
        (τ := 1 / 2) (fun h1 => hne (Sum.inr.inj (congrArg Prod.fst h1)))
        (by simp [IdealTriangulation.ofSide, P.pair_partner]) (by norm_num) (by norm_num)
      refine ⟨(Sum.inr ⟨P.earOf x, ⟨x.2, le_rfl⟩⟩, true),
        (Sum.inr ⟨P.earOf (P.partner x), ⟨(P.partner x).2, le_rfl⟩⟩, true), u, ?_,
        (P.endCrossing_eq_pair_iff e _ _).2 ⟨x, rfl, rfl⟩,
        (P.endCrossing_eq_pair_iff e _ _).2 ⟨P.partner x, P.pair_partner x, rfl⟩, hu,
        ⟨y, ?_⟩, z, ?_⟩
      · exact fun h1 => hne (congrArg Sigma.fst (Sum.inr.inj (congrArg Prod.fst h1)))
      · simpa [strandSide, strandParam, lam] using hy
      · have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [e2] at hz
        simpa [strandSide, strandParam, lam] using hz
  choose fst snd w hne hfst hsnd hw hGf hGs using key
  have honly : ∀ q, q = fst (P.endCrossing e q) ∨ q = snd (P.endCrossing e q) := by
    intro q
    obtain ⟨a, b, -, -, -, huniq⟩ := P.exists_endCrossing_eq e (P.endCrossing e q)
    rcases huniq q rfl with h1 | h1 <;> rcases huniq _ (hfst (P.endCrossing e q)) with h2 | h2 <;>
      rcases huniq _ (hsnd (P.endCrossing e q)) with h3 | h3 <;>
      first
      | exact absurd (h2.trans h3.symm) (hne _)
      | exact Or.inl (h1.trans h2.symm)
      | exact Or.inr (h1.trans h3.symm)
  set mate : (Fin m ⊕ P.StrandArc) × Bool → (Fin m ⊕ P.StrandArc) × Bool := fun q =>
    if q = fst (P.endCrossing e q) then snd (P.endCrossing e q) else fst (P.endCrossing e q)
    with hmate
  set W : (Fin m ⊕ P.StrandArc) × Bool → ℝ → IdealRealization P.side := fun q =>
    if q = fst (P.endCrossing e q) then w (P.endCrossing e q)
    else fun x => w (P.endCrossing e q) (-x) with hW
  have hcr : ∀ q, P.endCrossing e (mate q) = P.endCrossing e q := by
    intro q
    simp only [mate]
    split_ifs
    · exact hsnd _
    · exact hfst _
  have hGW : ∀ q, G q (W q) := by
    intro q
    rcases honly q with h1 | h1
    · simp only [W, if_pos h1]
      have h2 := hGf (P.endCrossing e q)
      rwa [← h1] at h2
    · have h0 : q ≠ fst (P.endCrossing e q) := fun h2 => hne _ (h2.symm.trans h1)
      simp only [W, if_neg h0]
      have h2 := hGs (P.endCrossing e q)
      rwa [← h1] at h2
  have hδ : ∀ q : Fin m × Bool, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Icc (0 : ℝ) δ, W (Sum.inl q.1, q.2) x = P.incl (IdealTriangulation.arcEnd γ q x) :=
    fun q => hGW (Sum.inl q.1, q.2)
  choose δ hδpos hδW using hδ
  obtain ⟨δ₀, hδ₀, hle⟩ := exists_pos_forall_le δ hδpos
  have hY : ∀ q : P.StrandArc × Bool, ∃ y, lam.IsWhiskerLift (Sum.inr q.1.1) (P.strandSide q)
      (P.strandParam σ q) (W (Sum.inr q.1, q.2)) y := fun q => hGW (Sum.inr q.1, q.2)
  choose Y hY using hY
  refine ⟨mate, W, Y, δ₀, fun q hq => ?_, fun q => ?_, hcr, fun q q' hq => ?_, fun q x => ?_,
    fun q => ?_, hδ₀,
    fun k β x hx => hδW (k, β) x ⟨hx.1, hx.2.trans (hle _)⟩, fun s β => hY (s, β)⟩
  · simp only [mate] at hq
    rcases honly q with h1 | h1
    · rw [if_pos h1] at hq
      exact hne _ (h1.symm.trans hq.symm)
    · by_cases h0 : q = fst (P.endCrossing e q)
      · exact hne _ (h0.symm.trans h1)
      · rw [if_neg h0] at hq
        exact h0 hq.symm
  · by_cases h0 : q = fst (P.endCrossing e q)
    · have hm : mate q = snd (P.endCrossing e q) := if_pos h0
      change (if mate q = fst _ then snd _ else fst _) = q
      rw [hcr, hm, if_neg (hne _).symm, ← h0]
    · have hm : mate q = fst (P.endCrossing e q) := if_neg h0
      change (if mate q = fst _ then snd _ else fst _) = q
      rw [hcr, hm, if_pos rfl]
      exact ((honly q).resolve_left h0).symm
  · by_cases h0 : q = fst (P.endCrossing e q)
    · have hm : mate q = snd (P.endCrossing e q) := if_pos h0
      rcases honly q' with h1 | h1
      · exact Or.inl (by rw [h1, ← hq, ← h0])
      · exact Or.inr (by rw [h1, ← hq, hm])
    · have hm : mate q = fst (P.endCrossing e q) := if_neg h0
      rcases honly q' with h1 | h1
      · exact Or.inr (by rw [h1, ← hq, hm])
      · exact Or.inl (by rw [h1, ← hq, ← (honly q).resolve_left h0])
  · change (if mate q = fst (P.endCrossing e (mate q)) then _ else _ : ℝ → _) x = W q (-x)
    rw [hcr]
    by_cases h0 : q = fst (P.endCrossing e q)
    · have hm : mate q = snd (P.endCrossing e q) := if_pos h0
      simp only [hm, if_neg (hne _).symm, W, if_pos h0]
    · have hm : mate q = fst (P.endCrossing e q) := if_neg h0
      simp only [hm, if_true, W, if_neg h0, neg_neg]
  · simp only [W]
    split_ifs
    · exact hw _
    · exact (hw _).comp_neg

end Surface.ClosurePattern
