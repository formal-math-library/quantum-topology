/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Whiskers
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Rounding
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Inclusion
import Canon.Lemmas.Surface.NormalRealisation.Curves

/-!
# The arcs of the surface and of the fans, mated at the crossings

An arc of the surface is continued at its two ends by the whiskers there, and so is every
rounded strand of the fans.  These curves are arcs with mated ends of the closure, the mates
being the two ends at one crossing.

## Main statement

* `Surface.ClosurePattern.IsFanInput.exists_isMatedArcs`: the arcs with mated ends.
-/

universe u t

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A crossing arc run backwards from the parameter `1` is smooth and regular and crosses the
edges transversally. -/
theorem IdealTriangulation.IsCrossingArc.one_sub {w : ℝ → S} (hw : lam.IsCrossingArc w) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s => w (1 - s)) ∧
      (∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => w (1 - s)) s ≠ 0) ∧
      lam.IsEdgeTransverse fun s => w (1 - s) := by
  have e1 : (fun s : ℝ => w (1 - s)) = fun s => w (1 + -1 * s) := by
    funext s
    congr 1
    ring
  have hsub : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => 1 - s :=
    (contDiff_const.sub contDiff_id).contMDiff
  refine ⟨hw.contMDiff.comp hsub, fun s h0 => ?_, ?_⟩
  · apply hw.mfderiv_ne_zero (1 - s)
    have hφ : DifferentiableAt ℝ (fun s : ℝ => 1 - s) s := differentiableAt_id.const_sub 1
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (w ∘ fun s : ℝ => 1 - s) s =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) w (1 - s)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 1 - s) s) :=
      mfderiv_comp s (hw.contMDiff.mdifferentiableAt (by simp)) hφ.mdifferentiableAt
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) w (1 - s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 1 - s) s (1 : ℝ)) = 0 :=
      DFunLike.congr_fun (hcomp.symm.trans h0) (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 1 - s) s (1 : ℝ) = -1 := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun s : ℝ => 1 - s) s 1 = -1
      rw [fderiv_apply_one_eq_deriv, deriv_const_sub, deriv_id'']
    rw [h2, map_neg, neg_eq_zero] at h1
    exact ContinuousLinearMap.ext_ring h1
  · rw [e1]
    exact hw.isEdgeTransverse.comp_affine 1 (by norm_num)

namespace ClosurePattern

open IdealRealization
open IdealTriangulation (arcEnd)

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e} {n m : ℕ}
  {c : Fin n → ℝ → IdealRealization side₀} {γ : Fin m → ℝ → IdealRealization side₀}
  {e : Fin m × Bool ≃ P.End}

/-- **The arcs with mated ends of a closed-up drawing.**  For an input of fans there are a drawing
without crossings `A`, whose strands join the ends of their chords,
and arcs with mated ends `α` of the closure, which are the arcs of the
surface and the strands of the drawing; a strand meets the surface only at ends of arcs; the
strands cross the edges transversally, and so does an arc at every crossing, if the crossing
is at one of its ends or is a transverse crossing of an interior edge. -/
theorem IsFanInput.exists_isMatedArcs (h : P.IsFanInput hsurj c γ e) :
    ∃ (A : P.StrandArc → ℝ → Fin 3 → ℝ) (α : Fin m ⊕ P.StrandArc → ℝ → IdealRealization P.side)
      (mate : (Fin m ⊕ P.StrandArc) × Bool → (Fin m ⊕ P.StrandArc) × Bool) (ρ : ℝ),
      P.IsFanDrawing A ∧ (∃ σ, P.IsEndParam hsurj γ e σ ∧
        (∀ s, A s 0 = P.strandPt σ (s, false)) ∧ ∀ s, A s 1 = P.strandPt σ (s, true)) ∧
      IsMatedArcs α mate ρ ∧
      (∀ k, ∀ x ∈ Icc (0 : ℝ) 1, α (Sum.inl k) x = P.incl (γ k x)) ∧
      (∀ s, ∀ x ∈ Icc (0 : ℝ) 1, ∃ hx : A s x ∈ idealTriangle,
        IdealRealization.mk P.side (Sum.inr s.1) ⟨A s x, hx⟩ = α (Sum.inr s) x) ∧
      (∀ s, ∀ x ∈ Icc (0 : ℝ) 1, ∀ z, α (Sum.inr s) x = P.incl z →
        ∃ q : Fin m × Bool, z = arcEnd γ q 0) ∧
      (∀ s, (P.triangulation hsurj).IsEdgeTransverse (α (Sum.inr s))) ∧
      ∀ k x e', α (Sum.inl k) x ∈ (P.triangulation hsurj).edgeSet e' →
        (x ∈ Ioo (0 : ℝ) 1 → ∀ e₀,
          γ k x ∈ (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e₀ →
          Skein.IsTransverseAtB (𝓡∂ 2)
            ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e₀) (γ k) x) →
        Skein.IsTransverseAtB (𝓡∂ 2) ((P.triangulation hsurj).edgeSet e') (α (Sum.inl k)) x := by
  classical
  set lam := P.triangulation hsurj
  have hsm := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  obtain ⟨σ, hσ⟩ := h.exists_isEndParam
  obtain ⟨pt, hpt, hptγ, hpts⟩ := hσ.exists_crossingPoint
  obtain ⟨mate, W, Y, δ, hmne, hmm, -, hmonly, hWrev, hW, hδ, hWγ, hY⟩ := h.exists_whiskers hσ
  obtain ⟨A, ε, hA, hface, hA0, hA1⟩ :=
    hσ.exists_isFanDrawing (W := fun q => W (Sum.inr q.1, q.2)) (fun q => hW _) fun q => hY q.1 q.2
  set δ₁ := min δ (1 / 4)
  have hδ₁pos : 0 < δ₁ := lt_min hδ (by norm_num)
  have hδ₁le : δ₁ ≤ δ := min_le_left _ _
  have hδ₁4 : δ₁ ≤ 1 / 4 := min_le_right _ _
  -- the arcs of the surface continued by their whiskers
  set β : Fin m → ℝ → IdealRealization P.side := fun k s =>
    if s ≤ 0 then W (Sum.inl k, false) s
    else if s < 1 then P.incl (γ k s) else W (Sum.inl k, true) (1 - s) with hβ
  set α : Fin m ⊕ P.StrandArc → ℝ → IdealRealization P.side := Sum.elim β fun s =>
    lam.faceCurve (Sum.inr s.1) (A s) (W (Sum.inr s, false)) (W (Sum.inr s, true)) with hα
  have hβl : ∀ k, ∀ s ≤ δ₁, β k s = W (Sum.inl k, false) s := by
    intro k s hs
    by_cases h0 : s ≤ 0
    · simp only [β, if_pos h0]
    · push Not at h0
      simp only [β, if_neg (not_le.2 h0), if_pos (show s < 1 by linarith)]
      exact (hWγ k false s ⟨h0.le, hs.trans hδ₁le⟩).symm
  have hβr : ∀ k, ∀ s, 1 - δ₁ ≤ s → β k s = W (Sum.inl k, true) (1 - s) := by
    intro k s hs
    by_cases h1 : s < 1
    · simp only [β, if_neg (show ¬ s ≤ 0 by linarith), if_pos h1]
      rw [hWγ k true (1 - s) ⟨by linarith, by linarith⟩]
      simp [arcEnd]
    · simp only [β, if_neg h1, if_neg (show ¬ s ≤ 0 by linarith)]
  have hβm : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, β k s = P.incl (γ k s) := by
    intro k s hs
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [hβl k s (by linarith), hWγ k false s ⟨hs.1, by linarith⟩]
      simp [arcEnd]
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [hβr k s (by linarith), hWγ k true (1 - s) ⟨by linarith, by linarith⟩]
      simp [arcEnd]
    · simp only [β, if_neg (not_le.2 h0), if_pos h1]
  -- near every parameter such an arc is one of its three parts
  have hcase : ∀ k s, (s < δ₁ ∧ β k =ᶠ[𝓝 s] W (Sum.inl k, false)) ∨
      (1 - δ₁ < s ∧ β k =ᶠ[𝓝 s] fun x => W (Sum.inl k, true) (1 - x)) ∨
      (s ∈ Ioo (0 : ℝ) 1 ∧ β k =ᶠ[𝓝 s] fun x => P.incl (γ k x)) := by
    intro k s
    by_cases h0 : s < δ₁
    · refine Or.inl ⟨h0, ?_⟩
      filter_upwards [Iio_mem_nhds h0] with x hx using hβl k x (le_of_lt hx)
    by_cases h1 : 1 - δ₁ < s
    · refine Or.inr (Or.inl ⟨h1, ?_⟩)
      filter_upwards [Ioi_mem_nhds h1] with x hx using hβr k x (le_of_lt hx)
    refine Or.inr (Or.inr ⟨⟨by linarith, by linarith⟩, ?_⟩)
    filter_upwards [Ioo_mem_nhds (show 0 < s by linarith) (show s < 1 by linarith)] with x hx
    exact hβm k x ⟨hx.1.le, hx.2.le⟩
  have hγat : ∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k) s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) s ≠ 0 := fun k s hs => by
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have h1 := h.mfderivWithin_ne_zero k s (Ioo_subset_Icc_self hs)
    rw [mfderivWithin_of_mem_nhds hnhds] at h1
    exact ⟨(h.contMDiffOn k).contMDiffAt hnhds, h1⟩
  have hαsm : ∀ p, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α p) := by
    rintro (k | s)
    · intro s
      rcases hcase k s with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨hs, h1⟩
      · exact ((hW _).contMDiff s).congr_of_eventuallyEq h1
      · exact ((hW _).one_sub.1 s).congr_of_eventuallyEq h1
      · exact (((P.contMDiff_incl) _).comp s (hγat k s hs).1).congr_of_eventuallyEq h1
    · exact (hface s).contMDiff hsm
  have hαne : ∀ p s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (α p) s ≠ 0 := by
    rintro (k | s) x
    · change mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (β k) x ≠ 0
      rcases hcase k x with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨hs, h1⟩
      · rw [h1.mfderiv_eq]
        exact (hW _).mfderiv_ne_zero x
      · rw [h1.mfderiv_eq]
        exact (hW _).one_sub.2.1 x
      · rw [h1.mfderiv_eq]
        intro h0
        have hc : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (P.incl ∘ γ k) x =
            (mfderiv (𝓡∂ 2) (𝓡∂ 2) P.incl (γ k x)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) x) :=
          mfderiv_comp x (P.contMDiff_incl.mdifferentiableAt (by simp))
            ((hγat k x hs).1.mdifferentiableAt (by simp))
        refine (hγat k x hs).2 (ContinuousLinearMap.ext fun v =>
          P.mfderiv_incl_injective (γ k x) ?_)
        have h2 := DFunLike.congr_fun (hc.symm.trans h0) v
        exact h2.trans (map_zero _).symm
    · exact (hface s).mfderiv_ne_zero hsm x
  -- read from an end, an arc is the whisker there
  set ρ := min δ₁ ε
  set ρ' := if Nonempty P.StrandArc then ρ else δ₁
  have hρ'pos : 0 < ρ' := by
    simp only [ρ']
    split_ifs with hne
    · exact lt_min hδ₁pos (hface hne.some).delta_pos
    · exact hδ₁pos
  have hρ'δ : ρ' ≤ δ₁ := by
    simp only [ρ']
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have harcEnd : ∀ q : (Fin m ⊕ P.StrandArc) × Bool, ∀ x ≤ ρ', arcEnd α q x = W q x := by
    rintro ⟨k | s, _ | _⟩ x hx
    · exact hβl k x (by linarith)
    · have h1 := hβr k (1 - x) (by linarith)
      rw [sub_sub_cancel] at h1
      exact h1
    · have hxε : x ≤ ε := hx.trans (by simp [ρ', Nonempty.intro s, ρ])
      exact (hface s).faceCurve_of_le hxε
    · have hxε : x ≤ ε := hx.trans (by simp [ρ', Nonempty.intro s, ρ])
      have h1 := (hface s).faceCurve_of_ge (s := 1 - x) (by linarith)
      rw [sub_sub_cancel] at h1
      exact h1
  have hαinr : ∀ s, ∀ x ∈ Icc (0 : ℝ) 1, ∃ hx : A s x ∈ idealTriangle,
      IdealRealization.mk P.side (Sum.inr s.1) ⟨A s x, hx⟩ = α (Sum.inr s) x := fun s x hx =>
    ⟨hA.mem s x hx, ((hface s).faceCurve_eq_faceMap hx).symm⟩
  have hend : ∀ p β', α p (if β' then 1 else 0) = pt (P.endCrossing e (p, β')) := by
    rintro (k | s) β'
    · have h1 : P.endCrossing e (Sum.inl k, β') = Sum.inl (e (k, β')) := by cases β' <;> rfl
      rw [h1, hptγ]
      refine (hβm k _ (by cases β' <;> simp)).trans ?_
      cases β' <;> simp [arcEnd]
    · obtain ⟨hx, hxα⟩ := hαinr s (if β' then 1 else 0) (by cases β' <;> simp)
      have hpA : A s (if β' then 1 else 0) = P.strandPt σ (s, β') := by
        cases β'
        · exact hA0 s
        · exact hA1 s
      refine IdealTriangulation.IsSidePoint.eq (T := lam) ⟨⟨_, hx⟩, ?_, ?_, hxα⟩ (hpts s β')
      · change A s (if β' then 1 else 0) (P.strandSide (s, β') + 2) = 0
        rw [hpA]
        exact sideAt_add_two _ _
      · change A s (if β' then 1 else 0) (P.strandSide (s, β') + 1) = P.strandParam σ (s, β')
        rw [hpA]
        exact sideAt_add_one _ _
  have hendpt : ∀ x ∈ Icc (0 : ℝ) 1, x ∉ Ioo (0 : ℝ) 1 → ∃ b : Bool, x = if b then 1 else 0 := by
    intro x hx hx'
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · exact ⟨false, by simpa using h0.symm⟩
    rcases eq_or_lt_of_le hx.2 with h1 | h1
    · exact ⟨true, by simpa using h1⟩
    · exact absurd ⟨h0, h1⟩ hx'
  have hmeet : ∀ s, ∀ x ∈ Icc (0 : ℝ) 1, ∀ z, α (Sum.inr s) x = P.incl z →
      ∃ q : Fin m × Bool, z = arcEnd γ q 0 := by
    intro s x hx z hz
    obtain ⟨hmem, hmk⟩ := hαinr s x hx
    obtain ⟨f, X, rfl⟩ := exists_rep z
    rw [← hmk, incl_mk] at hz
    by_cases hin : x ∈ Ioo (0 : ℝ) 1
    · obtain ⟨hf, -⟩ := lam.eq_of_faceMap_eq_of_pos (x := ⟨A s x, hmem⟩) (hA.pos s x hin) hz
      simp at hf
    obtain ⟨b, rfl⟩ := hendpt x hx hin
    rcases (mk_eq_mk_iff (P.sideLeTwo_side hs₀.out)).1 hz with
      ⟨hf, -⟩ | ⟨k, l, -, hkl, hk, -, -, -⟩
    · simp at hf
    rcases (P.side_eq_old_iff (p := (Sum.inr s.1, k))).1 hkl with ⟨g, j, hg, -⟩ | ⟨b', hb', -⟩
    · simp at hg
    rw [Prod.mk.injEq] at hb'
    obtain ⟨hb', rfl⟩ := hb'
    cases b with
    | true =>
      exfalso
      have hk0 : P.strandPt σ (s, true) (2 + 2) = 0 := by
        rw [← hA1 s]
        exact hk
      have h2 := side_unique (hσ.strandPt_mem (s, true)) hk0 (sideAt_add_two _ _)
      simp only [strandSide, if_true] at h2
      split_ifs at h2 <;> simp at h2
    | false =>
      obtain ⟨y, i, hi⟩ := s
      obtain rfl : y = ⟨b', 0⟩ := Sum.inr.inj hb'
      refine ⟨e.symm ⟨b', i⟩, P.incl_injective ?_⟩
      have h1 := (hend (Sum.inr ⟨⟨b', 0⟩, i, hi⟩) false)
      have h2 : P.endCrossing e (Sum.inr ⟨⟨b', 0⟩, i, hi⟩, false) =
          Sum.inl (e (e.symm ⟨b', i⟩)) := by
        rw [e.apply_symm_apply]
        exact (P.endCrossing_eq_inl_iff e _ ⟨b', i⟩).2 (Or.inr rfl)
      rw [h2, hptγ, ← hmk, hz, ← incl_mk] at h1
      exact h1
  refine ⟨A, α, mate, ρ', hA, ⟨σ, hσ, hA0, hA1⟩,
      ⟨hρ'pos, by linarith, hαsm, hαne, hmne, hmm, fun q x hx => ?_,
    fun p p' x hx x' hx' heq => ?_⟩, hβm, hαinr, hmeet, fun s => (hface s).isEdgeTransverse,
    fun k x e' hte hγ => ?_⟩
  · have hx' := abs_lt.1 hx
    rw [harcEnd _ x hx'.2.le, harcEnd _ (-x) (by linarith [hx'.1]), hWrev]
  · -- two points coincide only at mated ends
    have hends : ∀ b b' : Bool, x = (if b then 1 else 0) → x' = (if b' then 1 else 0) →
        (p = p' ∧ x = x') ∨ ∃ β β', mate (p, β) = (p', β') ∧ x = (if β then 1 else 0) ∧
          x' = (if β' then 1 else 0) := by
      intro b b' hb hb'
      rw [hb, hb', hend p b, hend p' b'] at heq
      rcases hmonly (p, b) (p', b') (hpt heq) with h1 | h1
      · rw [Prod.mk.injEq] at h1
        exact Or.inl ⟨h1.1.symm, by rw [hb, hb', h1.2]⟩
      · exact Or.inr ⟨b, b', h1.symm, hb, hb'⟩
    by_cases hin : x ∈ Ioo (0 : ℝ) 1
    · rcases p with k | s
      · change β k x = _ at heq
        rw [hβm k x hx] at heq
        rcases p' with k' | s'
        · change _ = β k' x' at heq
          rw [hβm k' x' hx'] at heq
          obtain ⟨rfl, rfl⟩ := h.eq_imp k k' x hx x' hx' (P.incl_injective heq)
          exact Or.inl ⟨rfl, rfl⟩
        · exfalso
          obtain ⟨⟨k', b⟩, hq⟩ := hmeet s' x' hx' _ heq.symm
          obtain ⟨-, hxe⟩ := h.eq_imp k k' x hx (if b then 1 else 0) (by cases b <;> simp)
            (by cases b <;> simpa [arcEnd] using hq)
          cases b <;> simp only [if_true, if_false, Bool.false_eq_true] at hxe <;>
            linarith [hin.1, hin.2]
      · obtain ⟨hmem, hmk⟩ := hαinr s x hx
        rcases p' with k' | s'
        · exfalso
          change _ = β k' x' at heq
          rw [hβm k' x' hx', ← hmk] at heq
          obtain ⟨f, X, hX⟩ := exists_rep (γ k' x')
          rw [← hX, incl_mk] at heq
          obtain ⟨hf, -⟩ := lam.eq_of_faceMap_eq_of_pos (x := ⟨A s x, hmem⟩) (hA.pos s x hin) heq
          simp at hf
        · obtain ⟨hmem', hmk'⟩ := hαinr s' x' hx'
          rw [← hmk, ← hmk'] at heq
          obtain ⟨hf, hAA⟩ :=
            lam.eq_of_faceMap_eq_of_pos (x := ⟨A s x, hmem⟩) (hA.pos s x hin) heq
          have hAA' : A s x = A s' x' := congrArg Subtype.val hAA
          obtain rfl : s = s' := by
            by_contra hne
            exact Set.disjoint_left.1 (hA.disjoint s s' (Sum.inr.inj hf) hne) ⟨x, hx, rfl⟩
              ⟨x', hx', hAA'.symm⟩
          exact Or.inl ⟨rfl, hA.injOn s hx hx' hAA'⟩
    obtain ⟨b, hb⟩ := hendpt x hx hin
    by_cases hin' : x' ∈ Ioo (0 : ℝ) 1
    · exfalso
      rcases p' with k' | s'
      · change _ = β k' x' at heq
        rw [hβm k' x' hx'] at heq
        have hz : ∃ q : Fin m × Bool, γ k' x' = arcEnd γ q 0 := by
          rcases p with k | s
          · change β k x = _ at heq
            rw [hβm k x hx] at heq
            refine ⟨(k, b), (P.incl_injective heq).symm.trans ?_⟩
            rw [hb]
            cases b <;> simp [arcEnd]
          · exact hmeet s x hx _ heq
        obtain ⟨⟨k, b'⟩, hq⟩ := hz
        obtain ⟨-, hxe⟩ := h.eq_imp k' k x' hx' (if b' then 1 else 0) (by cases b' <;> simp)
          (by cases b' <;> simpa [arcEnd] using hq)
        cases b' <;> simp only [if_true, if_false, Bool.false_eq_true] at hxe <;>
          linarith [hin'.1, hin'.2]
      · obtain ⟨hmem', hmk'⟩ := hαinr s' x' hx'
        rw [← hmk'] at heq
        rcases p with k | s
        · change β k x = _ at heq
          rw [hβm k x hx] at heq
          obtain ⟨f, X, hX⟩ := exists_rep (γ k x)
          rw [← hX, incl_mk] at heq
          obtain ⟨hf, -⟩ :=
            lam.eq_of_faceMap_eq_of_pos (x := ⟨A s' x', hmem'⟩) (hA.pos s' x' hin') heq.symm
          simp at hf
        · obtain ⟨hmem, hmk⟩ := hαinr s x hx
          rw [← hmk] at heq
          obtain ⟨hf, hAA⟩ :=
            lam.eq_of_faceMap_eq_of_pos (x := ⟨A s' x', hmem'⟩) (hA.pos s' x' hin') heq.symm
          have hAA' : A s' x' = A s x := congrArg Subtype.val hAA
          obtain rfl : s' = s := by
            by_contra hne
            exact Set.disjoint_left.1 (hA.disjoint s' s (Sum.inr.inj hf) hne) ⟨x', hx', rfl⟩
              ⟨x, hx, hAA'.symm⟩
          exact hin (hA.injOn s' hx' hx hAA' ▸ hin')
    obtain ⟨b', hb'⟩ := hendpt x' hx' hin'
    exact hends b b' hb hb'
  · change β k x ∈ lam.edgeSet e' at hte
    change Skein.IsTransverseAtB (𝓡∂ 2) (lam.edgeSet e') (β k) x
    rcases hcase k x with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨hs, h1⟩
    · rw [h1.self_of_nhds] at hte
      exact ((hW _).isEdgeTransverse x e' hte).congr_of_eventuallyEq h1
    · rw [h1.self_of_nhds] at hte
      exact ((hW _).one_sub.2.2 x e' hte).congr_of_eventuallyEq h1
    · rw [h1.self_of_nhds] at hte
      have hnb : γ k x ∉ (𝓡∂ 2).boundary (IdealRealization side₀) := fun hb => by
        rcases (h.mem_boundary_iff k x (Ioo_subset_Icc_self hs)).1 hb with h2 | h2 <;>
          linarith [hs.1, hs.2]
      obtain ⟨f, l, X, hfl, hXl, hX⟩ := hte
      rcases f with g | y
      · have hX' : IdealRealization.mk side₀ g X = γ k x := P.incl_injective hX
        have hmem₀ : γ k x ∈ (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet (side₀ g l) :=
          ⟨g, l, X, rfl, hXl, hX'⟩
        obtain rfl : Label.old (side₀ g l) = e' := hfl
        exact (P.isTransverseAtB_incl hsurj hnb hmem₀ (hγ hs _ hmem₀)).congr_of_eventuallyEq h1
      · exact absurd (P.mem_boundary_of_incl_mem_wall ⟨y, X, l + 2, hXl, hX⟩) hnb

end ClosurePattern

end Surface
