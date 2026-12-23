/-
The resolutions of two strands of a link at a puncture are links with fewer arcs.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Join
import Canon.Lemmas.Skein.RibbonSurgery.RectExtension

/-!
# The resolutions of two strands at a puncture are links

The two arcs through a puncture ball become one arc, and an arc with both ends in the ball closes
up to a knot.

## Main statement

* `Skein.RogerYang.Merge.IsPairIn.exists_isLinkParam_band`, `exists_isLinkParam_join`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Merge

open Straighten RibbonSurgery

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
  {a : Fin m → ℝ × ℝ → Sbar × ℝ} {j₁ j₂ : Fin m} {c₁ c₂ e : ℝ} {X : ℝ → ℝ}
  {K : Set (EuclideanSpace ℝ (Fin 3))} {W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

namespace IsPairIn

variable (h : IsPairIn o V v φ K c a j₁ j₂ c₁ c₂)
include h

/-- Two strands on two different arcs: the joined arc is an arc. -/
theorem isLinkParam_joinArc (hX : IsWindowScale c₁ c₂ X) (hne : j₁ ≠ j₂) (hW : IsInnerBand K W) :
    IsLinkParam V (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun _ : Fin 1 => fun p => joinBand φ W X c₁ c₂ (a j₁) (a j₂) (2 * p.1 - 1, p.2)) ∧
    bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun _ : Fin 1 => fun p => joinBand φ W X c₁ c₂ (a j₁) (a j₂) (2 * p.1 - 1, p.2)) =
      joinBand φ W X c₁ c₂ (a j₁) (a j₂) '' (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  set B := joinBand φ W X c₁ c₂ (a j₁) (a j₂)
  have hl : ((1 : ℝ) = 1 ∧ j₁ ≠ j₂) ∨ ((1 : ℝ) = 1 / 2 ∧ j₁ = j₂) := Or.inl ⟨rfl, hne⟩
  obtain ⟨g1, g2, -⟩ := isLinkParam_empty (Sbar := Sbar) (V := V)
  obtain ⟨-, -, -, -, -, h6, h7, h8, -⟩ := h.isLinkParam
  have hc₁ := h.left_mem
  have hc₂ := h.right_mem
  have hcd : ContDiff ℝ ∞ fun p : ℝ × ℝ => (2 * p.1 - 1, p.2) := by fun_prop
  have hmaps : MapsTo (fun p : ℝ × ℝ => ((2 * p.1 - 1, p.2) : ℝ × ℝ)) bandRect
      (Icc (-1) 1 ×ˢ Icc (-1) 1) := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have h0 : ∀ s ∈ Icc (-1 : ℝ) 1, B (2 * 0 - 1, s) = a j₁ (0, s) := fun s hs => by
    norm_num
    simpa [B] using h.joinBand_left hX hW (u := -1) (by linarith [hc₁.2]) hs
  have h1 : ∀ s ∈ Icc (-1 : ℝ) 1, B (2 * 1 - 1, s) = a j₂ (1, s) := fun s hs => by
    norm_num
    exact h.joinBand_right hX hW (by linarith [hc₂.2]) hs
  refine ⟨⟨g1, g2, fun _ => (h.contMDiffOn_joinBand hX hW).comp hcd.contMDiff.contMDiffOn hmaps,
    fun _ p hp => ?_, fun j j' p hp p' hp' heq => ⟨Subsingleton.elim j j', ?_⟩,
    fun _ p hp => ⟨fun hV => ?_, fun ht => ?_⟩, fun _ t ht s hs => ?_,
    fun _ t ht => ?_, by simp [bandSet]⟩, ?_⟩
  · refine KRel.injective_mfderivWithin_comp (h.contMDiffOn_joinBand hX hW)
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) hmaps hp
      (hcd.differentiable (by simp) p) ?_ (h.injective_mfderivWithin_joinBand hX hW (hmaps hp))
    have hd : HasFDerivAt (fun p : ℝ × ℝ => ((2 * p.1 - 1, p.2) : ℝ × ℝ))
        (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      ((hasFDerivAt_fst.const_mul (2 : ℝ)).sub_const 1).prodMk hasFDerivAt_snd
    rw [hd.fderiv]
    rintro ⟨x, y⟩ ⟨x', y'⟩ h'
    simpa using h'
  · obtain ⟨e₁, e₂ | ⟨e₂, -⟩⟩ := h.joinBand_inj hX hl hW (hmaps hp).1 hp.2 (hmaps hp').1 hp'.2 heq
    · exact Prod.ext (by linarith [show 2 * p.1 - 1 = 2 * p'.1 - 1 from e₂]) e₁
    · exact absurd e₂ hne
  · rcases h.joinBand_fst_mem hX hl hW (hmaps hp).1 hp.2 hV with h' | h'
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · change (B (2 * p.1 - 1, p.2)).1 ∈ V
    rcases ht with h' | h' <;> rw [h']
    · rw [h0 _ hp.2]
      exact (h6 j₁ (0, p.2) ⟨by norm_num, hp.2⟩).2 (Or.inl rfl)
    · rw [h1 _ hp.2]
      exact (h6 j₂ (1, p.2) ⟨by norm_num, hp.2⟩).2 (Or.inr rfl)
  · change (B (2 * t - 1, s)).1 = (B (2 * t - 1, 0)).1
    have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    rcases ht with rfl | rfl
    · rw [h0 s hs, h0 0 hz]
      exact h7 j₁ 0 (Or.inl rfl) s hs
    · rw [h1 s hs, h1 0 hz]
      exact h7 j₂ 1 (Or.inr rfl) s hs
  · change StrictMonoOn (fun s => (B (2 * t - 1, s)).2) (Icc (-1) 1)
    rcases ht with rfl | rfl
    · exact (h8 j₁ 0 (Or.inl rfl)).congr fun s hs => congrArg Prod.snd (h0 s hs).symm
    · exact (h8 j₂ 1 (Or.inr rfl)).congr fun s hs => congrArg Prod.snd (h1 s hs).symm
  · rw [bandSystemSet, arcBandSet, iUnion_const, show bandSet (fun i : Fin 0 =>
      (i.elim0 : ℝ × ℝ → Sbar × ℝ)) = ∅ by simp [bandSet], empty_union]
    refine Subset.antisymm (image_subset_iff.2 fun p hp => mem_image_of_mem B (hmaps hp)) ?_
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨((q.1 + 1) / 2, q.2), ⟨⟨?_, ?_⟩, hq.2⟩, congrArg B (Prod.ext ?_ rfl)⟩
    · linarith [hq.1.1]
    · linarith [hq.1.2]
    · change 2 * ((q.1 + 1) / 2) - 1 = q.1
      ring

/-- Two strands on one arc: the joined band closes up, with the same transversals. -/
theorem exists_isBandFamily_joinLoop (hX : IsWindowScale c₁ c₂ X) (heq : j₁ = j₂)
    (hW : IsInnerBand K W) :
    ∃ (n' : ℕ) (c' : Fin n' → ℝ × ℝ → Sbar × ℝ), IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c' ∧
      bandSet c' = joinBand φ W X c₁ c₂ (a j₁) (a j₂) '' (Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-1) 1) ∧
      (∀ i x t, |t| ≤ 1 → ∃ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
        c' i (x, t) = joinBand φ W X c₁ c₂ (a j₁) (a j₂) (u, t)) ∧
      ∃ (i : Fin n') (s₀ w : ℝ), w ≠ 0 ∧
        ∀ x ∈ Ioo (-(1 / 8) : ℝ) (9 / 8), ∀ t ∈ Icc (-1 : ℝ) 1,
          (x ≤ 1 / 2 → c' i (s₀ + w * x, t) = joinBand φ W X c₁ c₂ (a j₁) (a j₂) (x, t)) ∧
          (c₂ ≤ x → x ≤ 1 - c₁ → c' i (s₀ + w * x, t) = a j₁ (x, t)) := by
  set B := joinBand φ W X c₁ c₂ (a j₁) (a j₂) with hB
  have hl : ((1 / 2 : ℝ) = 1 ∧ j₁ ≠ j₂) ∨ ((1 / 2 : ℝ) = 1 / 2 ∧ j₁ = j₂) := Or.inr ⟨rfl, heq⟩
  have hc₁ := h.left_mem
  have hc₂ := h.right_mem
  set R : ℝ × ℝ → Sbar × ℝ := fun q => if q.1 ≤ 1 / 2 then B q else B (q.1 - 1, q.2) with hR
  have hRl : ∀ q : ℝ × ℝ, q.1 ≤ 1 - c₁ → q.2 ∈ Icc (-1 : ℝ) 1 → R q = B q := by
    intro q hq hs
    by_cases h' : q.1 ≤ 1 / 2
    · exact if_pos h'
    · rw [hR]
      simp only [if_neg h', hB]
      rw [h.joinBand_left hX hW (by linarith) hs, h.joinBand_right hX hW
        (by linarith [hc₂.2]) hs, heq, add_sub_cancel]
  have hRr : ∀ q : ℝ × ℝ, c₂ ≤ q.1 → q.2 ∈ Icc (-1 : ℝ) 1 → R q = B (q.1 - 1, q.2) := by
    intro q hq hs
    by_cases h' : q.1 ≤ 1 / 2
    · rw [hR]
      simp only [if_pos h', hB]
      change joinBand φ W X c₁ c₂ (a j₁) (a j₂) (q.1, q.2) = _
      rw [h.joinBand_right hX hW hq hs, h.joinBand_left hX hW (by linarith [hc₁.2]) hs, heq,
        add_sub_cancel]
    · exact if_neg h'
  -- the piece is smooth and immersed on a rectangle with a margin
  set D : Set (ℝ × ℝ) := Icc (-(1 / 4)) (5 / 4) ×ˢ Icc (-1) 1
  have hnear : ∀ q ∈ D, (q.1 < 1 - c₁ ∧ R =ᶠ[𝓝[D] q] B) ∨
      (c₂ < q.1 ∧ R =ᶠ[𝓝[D] q] fun p => B (p.1 - 1, p.2)) := by
    intro q _
    rcases lt_or_ge q.1 (1 - c₁) with h' | h'
    · refine Or.inl ⟨h', eventually_nhdsWithin_iff.2 ?_⟩
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h'] with p hp hpD
      exact hRl p (le_of_lt hp) hpD.2
    · have h'' : c₂ < q.1 := by linarith [hc₁.2, hc₂.2]
      refine Or.inr ⟨h'', eventually_nhdsWithin_iff.2 ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h''] with p hp hpD
      exact hRr p (le_of_lt hp) hpD.2
  have hBS := h.contMDiffOn_joinBand hX hW
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ R D := by
    intro q hq
    rcases hnear q hq with ⟨hu, hR'⟩ | ⟨hu, hR'⟩
    · refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ hR' (hR'.self_of_nhdsWithin hq)
      refine (hBS q ⟨⟨by linarith [hq.1.1], by linarith [hc₁.1]⟩, hq.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds hu)] with p hp hp'
      exact ⟨⟨by linarith [hp.1.1], by linarith [show p.1 < 1 - c₁ from hp', hc₁.1]⟩, hp.2⟩
    · refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ hR' (hR'.self_of_nhdsWithin hq)
      have hcd : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 - 1, p.2) := by fun_prop
      refine ((hBS (q.1 - 1, q.2) ⟨⟨by linarith [hc₂.1], by linarith [hq.1.2]⟩, hq.2⟩).comp q
        (hcd.contMDiff q).contMDiffWithinAt (s := D ∩ {p | c₂ < p.1})
        fun p hp => ?_).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_const continuous_fst).mem_nhds hu)))
      exact ⟨⟨show -1 ≤ p.1 - 1 by linarith [show c₂ < p.1 from hp.2, hc₂.1],
        show p.1 - 1 ≤ 1 by linarith [hp.1.1.2]⟩, hp.1.2⟩
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ D := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
  have hval : ∀ x ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      (∀ s, R (x, s) = B (u, s)) ∧ ((x ≤ 1 / 2 ∧ u = x) ∨ (1 / 2 < x ∧ u = x - 1)) := by
    intro x hx
    by_cases h' : x ≤ 1 / 2
    · exact ⟨x, ⟨by linarith [hx.1], h'⟩, fun s => if_pos h', Or.inl ⟨h', rfl⟩⟩
    · exact ⟨x - 1, ⟨by linarith, by linarith [hx.2]⟩, fun s => if_neg h',
        Or.inr ⟨not_le.1 h', rfl⟩⟩
  have hint : ∀ x : Sbar × ℝ, ((𝓡 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint x := fun x =>
    BoundarylessManifold.isInteriorPoint
  let mate : Unit × Bool → Option (Unit × Bool) := fun f => some (f.1, !f.2)
  have hsys : IsPieceSystem ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun _ : Unit => R) (fun _ => 1) mate (1 / 8) := by
    refine ⟨by norm_num, fun _ => by norm_num, fun f f' hf => ?_, fun f f' hf => ?_,
      fun _ => hsm.mono hsub, fun f f' _ => ?_, fun f f' hf x t hx ht => ?_,
      fun _ z hz => ?_, fun _ _ x y t t' hx hy ht ht' hxy => ?_, fun _ x hx t ht => ?_,
      fun _ x hx t ht _ => ?_⟩
    · obtain ⟨p, b⟩ := f
      obtain rfl := Option.some_inj.1 hf
      simp
    · obtain ⟨p, b⟩ := f
      obtain rfl := Option.some_inj.1 hf
      simp [mate]
    · obtain ⟨p, _ | _⟩ := f
      · exact hsm.mono fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
      · exact hsm.comp (f := fun q : ℝ × ℝ => (1 - q.1, q.2))
          ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
          fun q hq => ⟨⟨show -(1 / 4) ≤ 1 - q.1 by linarith [hq.1.2],
            show 1 - q.1 ≤ 5 / 4 by linarith [hq.1.1]⟩, hq.2⟩
    · have key : ∀ y : ℝ, |y| < 1 / 8 → R (1 + y, t) = R (y, t) := fun y hy => by
        obtain ⟨hy₁, hy₂⟩ := abs_lt.1 hy
        rw [hR]
        simp only
        rw [if_neg (by linarith), if_pos (by linarith), add_sub_cancel_left]
      obtain ⟨p, _ | _⟩ := f <;> obtain rfl := Option.some_inj.1 hf <;> simp only [endChart]
      · simpa [sub_eq_add_neg] using key (-x) (by simpa using hx)
      · simpa using (key x hx).symm
    · rcases hnear z (hsub hz) with ⟨hu, hR'⟩ | ⟨hu, hR'⟩
      all_goals have hS : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) z :=
        (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) z
          hz).uniqueMDiffWithinAt
      all_goals have hSU : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
        ((uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn
      · have hz' : ((0 + 1 * z.1, z.2) : ℝ × ℝ) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
          ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
        refine injective_mfderivWithin_of_eventuallyEq_window (τ := 0) (w := 1) one_ne_zero hS
          ((hR'.filter_mono (nhdsWithin_mono z hsub)).trans
            (Eventually.of_forall fun p => by simp [hB]))
          (by simpa using hR'.self_of_nhdsWithin (hsub hz))
          ((hBS _ hz').mdifferentiableWithinAt (by simp)) ?_ eventually_mem_nhdsWithin
          (hSU _ hz') (h.injective_mfderivWithin_joinBand hX hW hz')
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
      · have hz' : ((-1 + 1 * z.1, z.2) : ℝ × ℝ) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
          ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
        refine injective_mfderivWithin_of_eventuallyEq_window (τ := -1) (w := 1) one_ne_zero hS
          ((hR'.filter_mono (nhdsWithin_mono z hsub)).trans
            (Eventually.of_forall fun p => by simp [sub_eq_neg_add, hB]))
          (by simpa [sub_eq_neg_add] using hR'.self_of_nhdsWithin (hsub hz))
          ((hBS _ hz').mdifferentiableWithinAt (by simp)) ?_ eventually_mem_nhdsWithin
          (hSU _ hz') (h.injective_mfderivWithin_joinBand hX hW hz')
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
    · obtain ⟨u, hu, hxu, hbx⟩ := hval x hx
      obtain ⟨u', hu', hyu, hby⟩ := hval y hy
      simp only [hxu, hyu] at hxy
      obtain ⟨e₁, e₂ | ⟨-, e₂⟩⟩ := h.joinBand_inj hX hl hW hu ht hu' ht' hxy
      · refine ⟨e₁, ?_⟩
        rcases hbx with ⟨hx', rfl⟩ | ⟨hx', rfl⟩ <;> rcases hby with ⟨hy', rfl⟩ | ⟨hy', rfl⟩
        · exact Or.inl ⟨rfl, e₂⟩
        · refine Or.inr ⟨false, true, rfl, ?_, ?_⟩ <;> simp only [endPos] <;>
            norm_num <;> linarith [hx.1, hy.2]
        · refine Or.inr ⟨true, false, rfl, ?_, ?_⟩ <;> simp only [endPos] <;>
            norm_num <;> linarith [hx.2, hy.1]
        · exact Or.inl ⟨rfl, by linarith⟩
      · refine absurd e₂ ?_
        rcases hbx with ⟨hx', rfl⟩ | ⟨hx', rfl⟩ <;> rcases hby with ⟨hy', rfl⟩ | ⟨hy', rfl⟩ <;>
          rintro (e₃ | e₃) <;> linarith [hx.1, hy.1, hx.2, hy.2]
    · refine iff_of_false ?_ fun ⟨β, hβ, _⟩ => Option.some_ne_none _ hβ
      exact fun hb => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint _) hb
    · exact exists_extension_of_contMDiffOn_rect (u := -(1 / 4)) (v := 5 / 4) hsm
        ⟨by linarith [hx.1], by linarith [hx.2]⟩ ht (hint _)
  obtain ⟨n', m', c', a', hsys', hset, hpiece, hends, -⟩ :=
    exists_isBandSystem_of_isPieceSystem_of_forall_mate_self hsys fun f f' hf => by
      obtain rfl := Option.some_inj.1 hf
      rfl
  have hm : m' = 0 := by
    rcases Nat.eq_zero_or_pos m' with hm | hm
    · exact hm
    · obtain ⟨f, hf, -⟩ := hends ⟨0, hm⟩ false
      exact absurd hf (Option.some_ne_none _)
  subst hm
  have harc : arcBandSet a' = (∅ : Set (Sbar × ℝ)) := iUnion_of_empty _
  rw [bandSystemSet, harc, union_empty, iUnion_const] at hset
  refine ⟨n', c', hsys'.1, ?_, fun i x t ht => ?_, ?_⟩
  rotate_left
  · obtain ⟨⟨x', t'⟩, ⟨hx', ht'⟩, he'⟩ := hset.subset ⟨i, x, t, ht, rfl⟩
    obtain ⟨k, s₀, w, -, hk⟩ := hpiece ()
    obtain ⟨-, hk'⟩ := hk x' (Or.inl hx'.1) (Or.inl hx'.2)
    rcases k with k | k
    · have e₁ : c' k (s₀ + w * x', t') = c' i (x, t) := (hk' t' ht').trans he'
      obtain ⟨-, rfl, -⟩ := hsys'.1.2.2.2.1 _ _ _ _ _ _ (abs_le.2 ht') ht e₁
      obtain ⟨u, hu, hxu, -⟩ := hval x' hx'
      exact ⟨u, hu, he'.symm.trans (hxu _)⟩
    · exact k.elim0
  · obtain ⟨k, s₀, w, hw, hk⟩ := hpiece ()
    rcases k with k | k
    · refine ⟨k, s₀, w, hw, fun x hx t ht => ?_⟩
      have e₁ : c' k (s₀ + w * x, t) = R (x, t) :=
        (hk x (Or.inr ⟨Option.some_ne_none _, hx.1⟩)
          (Or.inr ⟨Option.some_ne_none _, by linarith [hx.2]⟩)).2 t ht
      refine ⟨fun h' => e₁.trans (if_pos h'), fun h₁' h₂' => ?_⟩
      rw [e₁, hRl (x, t) h₂' ht, hB, h.joinBand_right hX hW h₁' ht, heq]
    · exact k.elim0
  rw [hset]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    obtain ⟨u, hu, hxu, -⟩ := hval x hx
    exact ⟨(u, s), ⟨hu, hs⟩, (hxu s).symm⟩
  · rintro _ ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    rcases le_or_gt 0 u with hu₀ | hu₀
    · exact ⟨(u, s), ⟨⟨hu₀, by linarith [hu.2]⟩, hs⟩, hRl (u, s) (by linarith [hu.2, hc₁.2]) hs⟩
    · refine ⟨(u + 1, s), ⟨⟨by linarith [hu.1], by linarith⟩, hs⟩, ?_⟩
      rw [hRr (u + 1, s) (by linarith [hu.1, hc₂.2]) hs, add_sub_cancel_right]

/-- **An inner band joins two strands of a link into a link with fewer arcs.**  The straight
pieces of the band in its middle, of the arcs outside `K` and of the closed components are
straight pieces of components of the new link. -/
theorem exists_isLinkParam_band (hW : IsInnerBand K W) :
    ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → Sbar × ℝ) (a' : Fin m' → ℝ × ℝ → Sbar × ℝ),
      IsLinkParam V c' a' ∧ m' < m ∧ bandSystemSet c' a' =
        (bandSystemSet c a \ φ '' K) ∪ φ '' (W '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∧
      ∀ (χ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (e : ℝ),
        |e| = 1 →
        ((∃ (i : Fin n) (t₀ w : ℝ), w ≠ 0 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
              c i (t₀ + w * t, e * s) = χ (σ (t, s))) ∨
          (∃ t₀ w : ℝ, w ≠ 0 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
              |t₀ + w * t| ≤ 3 / 4 ∧ φ (W (t₀ + w * t, e * s)) = χ (σ (t, s))) ∨
          ∃ (j : Fin m) (t₀ w : ℝ), w ≠ 0 ∧
            ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, t₀ + w * t ∈ Icc (0 : ℝ) 1 ∧
              a j (t₀ + w * t, e * s) = χ (σ (t, s)) ∧ χ (σ (t, s)) ∉ φ '' K) →
        ∃ (k : Fin n' ⊕ Fin m') (t₀ w : ℝ), w ≠ 0 ∧
          ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
            t₀ + w * t ∈ KRel.coreDom (n := n') (m := m') k ∧
              Sum.elim c' a' k (t₀ + w * t, e * s) = χ (σ (t, s)) := by
  classical
  obtain ⟨X, hX, hlin⟩ := exists_isWindowScale h.left_mem.1 h.right_mem.1
  set γ := min c₁ c₂
  have hγ : 0 < γ ∧ γ ≤ c₁ ∧ γ ≤ c₂ :=
    ⟨lt_min h.left_mem.1 h.right_mem.1, min_le_left _ _, min_le_right _ _⟩
  have hc₁ := h.left_mem
  have hc₂ := h.right_mem
  have hes : ∀ {e s : ℝ}, |e| = 1 → s ∈ Icc (-1 : ℝ) 1 → e * s ∈ Icc (-1 : ℝ) 1 :=
    fun {e s} he hs => abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs)
  -- the middle of the band is straight in the parameter of the joined component
  have hmid : ∀ {x s : ℝ}, |x| ≤ 3 / 4 → s ∈ Icc (-1 : ℝ) 1 →
      γ * x ∈ Ioo (-(1 / 8) : ℝ) (1 / 8) ∧
        joinBand φ W X c₁ c₂ (a j₁) (a j₂) (γ * x, s) = φ (W (x, s)) := by
    intro x s hx hs
    obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
    have h1 := mul_le_mul_of_nonneg_left hx₁ hγ.1.le
    have h2 := mul_le_mul_of_nonneg_left hx₂ hγ.1.le
    obtain ⟨hγ₀, hγ₁, hγ₂⟩ := hγ
    refine ⟨⟨by linarith [hc₁.2], by linarith [hc₁.2]⟩, ?_⟩
    rw [h.joinBand_mid hX hW ⟨by linarith, by linarith⟩ hs, hlin x (by linarith)]
  -- outside `K` an arc is before and after its germs
  have hgerm : ∀ {t s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      (a j₁ (t, s) ∉ φ '' K → t ≤ 1 - c₁) ∧ (a j₂ (t, s) ∉ φ '' K → c₂ ≤ t) := by
    intro t s hs ht
    have hball : ∀ {x z : ℝ}, |x| ≤ 3 → |z| ≤ 3 →
        (!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun {x z} hx hz k => by
      fin_cases k <;> simp [hx, hz]
    constructor <;> intro hn <;> by_contra hlt <;> rw [not_le] at hlt <;>
      refine hn (h.inter_ball.symm.subset ?_).2
    · have hx : (t - 1) / c₁ ∈ Icc (-3 : ℝ) 0 :=
        ⟨(le_div_iff₀ hc₁.1).2 (by linarith), (div_le_iff₀ hc₁.1).2 (by linarith [ht.2])⟩
      refine ⟨!₂[(t - 1) / c₁, 0, 1 + s / 4], ⟨Or.inl ⟨by simp, by simpa using hx.2,
        by simp [abs_le]; constructor <;> linarith [hs.1, hs.2]⟩, hball
          (abs_le.2 ⟨hx.1, by linarith [hx.2]⟩)
          (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)⟩,
        ?_⟩
      rw [← h.upper _ hx s hs, mul_div_cancel₀ _ hc₁.1.ne', add_sub_cancel]
    · have hx : t / c₂ ∈ Icc (0 : ℝ) 3 :=
        ⟨(le_div_iff₀ hc₂.1).2 (by linarith [ht.1]), (div_le_iff₀ hc₂.1).2 (by linarith)⟩
      refine ⟨!₂[t / c₂, 0, -1 + s / 4], ⟨Or.inr ⟨by simp, by simpa using hx.1,
        by simp [abs_le]; constructor <;> linarith [hs.1, hs.2]⟩, hball
          (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)
          (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)⟩,
        ?_⟩
      rw [← h.lower _ hx s hs, mul_div_cancel₀ _ hc₂.1.ne']
  set J : Finset (Fin m) := (Finset.univ.erase j₁).erase j₂ with hJ
  set k := J.orderEmbOfFin rfl
  have hk : range k = {j | j ≠ j₁ ∧ j ≠ j₂} := by
    rw [Finset.range_orderEmbOfFin]
    ext j
    simp [hJ]
  have hrest := h.isLinkParam.comp_injective k.injective
  rcases eq_or_ne j₁ j₂ with heq | hne
  · obtain ⟨n', c', hc', hset, -, i₀, s₀, w₀, hw₀, hc₀⟩ :=
      h.exists_isBandFamily_joinLoop hX heq hW
    have hl : ((1 / 2 : ℝ) = 1 ∧ j₁ ≠ j₂) ∨ ((1 / 2 : ℝ) = 1 / 2 ∧ j₁ = j₂) :=
      Or.inr ⟨rfl, heq⟩
    have hV : ∀ p ∈ bandSet c', p.1 ∉ V := by
      rw [hset]
      rintro _ ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩ hp
      rcases h.joinBand_fst_mem hX hl hW hu hs hp with rfl | rfl
      · linarith [hu.1]
      · linarith [hu.2]
    have hL : IsLinkParam V c' (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Sbar × ℝ)) :=
      ⟨hc', hV, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        fun j => j.elim0, fun j => j.elim0, by simp [arcBandSet]⟩
    have hLset : bandSystemSet c' (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Sbar × ℝ)) = bandSet c' := by
      simp [bandSystemSet, arcBandSet]
    refine ⟨_, _, _, _, hrest.append hL ?_, ?_, ?_, fun χ σ e he hσ => ?_⟩
    · rw [hLset, hset]
      exact h.disjoint_joinBand hX hl hW hk
    · rw [add_zero]
      refine (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _,
        fun hJu => ?_⟩)).trans_eq (Finset.card_fin m)
      have := hJu ▸ Finset.mem_univ j₂
      simp [hJ] at this
    · rw [TangleStack.bandSystemSet_append, hLset, hset]
      exact h.union_image_joinBand hX hl hW hk
    rcases hσ with ⟨i, t₀, w, hw, hi⟩ | ⟨t₀, w, hw, hi⟩ | ⟨j, t₀, w, hw, hi⟩
    · exact ⟨Sum.inl (Fin.castAdd _ i), t₀, w, hw,
        fun t ht s hs => ⟨mem_univ _, by simpa using hi t ht s hs⟩⟩
    · refine ⟨Sum.inl (Fin.natAdd _ i₀), s₀ + w₀ * γ * t₀, w₀ * γ * w,
        mul_ne_zero (mul_ne_zero hw₀ hγ.1.ne') hw, fun t ht s hs => ⟨mem_univ _, ?_⟩⟩
      rw [Sum.elim_inl]
      obtain ⟨hb, hv⟩ := hi t ht s hs
      obtain ⟨hr, hB⟩ := hmid hb (hes he hs)
      rw [Fin.append_right, ← hv, ← hB, show s₀ + w₀ * γ * t₀ + w₀ * γ * w * t =
        s₀ + w₀ * (γ * (t₀ + w * t)) by ring]
      exact (hc₀ _ ⟨hr.1, by linarith [hr.2]⟩ _ (hes he hs)).1 (by linarith [hr.2])
    · by_cases hj : j = j₁
      · subst hj
        refine ⟨Sum.inl (Fin.natAdd _ i₀), s₀ + w₀ * t₀, w₀ * w, mul_ne_zero hw₀ hw,
          fun t ht s hs => ⟨mem_univ _, ?_⟩⟩
        rw [Sum.elim_inl]
        obtain ⟨hb, hv, hn⟩ := hi t ht s hs
        rw [← hv] at hn
        obtain ⟨h₁', h₂'⟩ := hgerm (hes he hs) hb
        rw [Fin.append_right, ← hv,
          show s₀ + w₀ * t₀ + w₀ * w * t = s₀ + w₀ * (t₀ + w * t) by ring]
        exact (hc₀ _ ⟨by linarith [hb.1], by linarith [hb.2]⟩ _ (hes he hs)).2
          (h₂' (heq ▸ hn)) (h₁' hn)
      · obtain ⟨i, rfl⟩ := hk.symm.subset ⟨hj, heq ▸ hj⟩
        exact ⟨Sum.inr (Fin.castAdd 0 i), t₀, w, hw, fun t ht s hs =>
          ⟨(hi t ht s hs).1, by simpa using (hi t ht s hs).2.1⟩⟩
  · obtain ⟨hA, hAset⟩ := h.isLinkParam_joinArc hX hne hW
    have hl : ((1 : ℝ) = 1 ∧ j₁ ≠ j₂) ∨ ((1 : ℝ) = 1 / 2 ∧ j₁ = j₂) := Or.inl ⟨rfl, hne⟩
    refine ⟨_, _, _, _, hrest.append hA ?_, ?_, ?_, fun χ σ e he hσ => ?_⟩
    · rw [hAset]
      exact h.disjoint_joinBand hX hl hW hk
    · have h₁ : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
      have h₂ := Finset.card_erase_add_one h₁
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_fin, ← hJ] at h₂
      omega
    · rw [TangleStack.bandSystemSet_append, hAset]
      exact h.union_image_joinBand hX hl hW hk
    rcases hσ with ⟨i, t₀, w, hw, hi⟩ | ⟨t₀, w, hw, hi⟩ | ⟨j, t₀, w, hw, hi⟩
    · exact ⟨Sum.inl (Fin.castAdd _ i), t₀, w, hw,
        fun t ht s hs => ⟨mem_univ _, by simpa using hi t ht s hs⟩⟩
    · refine ⟨Sum.inr (Fin.natAdd _ 0), (γ * t₀ + 1) / 2, γ * w / 2,
        div_ne_zero (mul_ne_zero hγ.1.ne' hw) two_ne_zero, fun t ht s hs => ?_⟩
      obtain ⟨hb, hv⟩ := hi t ht s hs
      obtain ⟨hr, hB⟩ := hmid hb (hes he hs)
      refine ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
      rw [Sum.elim_inr, Fin.append_right, ← hv, ← hB]
      congr 2
      ring
    · by_cases hj₁ : j = j₁
      · subst hj₁
        refine ⟨Sum.inr (Fin.natAdd _ 0), t₀ / 2, w / 2, div_ne_zero hw two_ne_zero,
          fun t ht s hs => ?_⟩
        obtain ⟨hb, hv, hn⟩ := hi t ht s hs
        rw [← hv] at hn
        refine ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_⟩
        have ht' := (hgerm (hes he hs) hb).1 hn
        rw [Sum.elim_inr, Fin.append_right, ← hv]
        change joinBand φ W X c₁ c₂ _ _ (2 * (t₀ / 2 + w / 2 * t) - 1, e * s) = _
        rw [show 2 * (t₀ / 2 + w / 2 * t) - 1 = t₀ + w * t - 1 by ring,
          h.joinBand_left hX hW (by linarith) (hes he hs), add_sub_cancel]
      by_cases hj₂ : j = j₂
      · subst hj₂
        refine ⟨Sum.inr (Fin.natAdd _ 0), (t₀ + 1) / 2, w / 2, div_ne_zero hw two_ne_zero,
          fun t ht s hs => ?_⟩
        obtain ⟨hb, hv, hn⟩ := hi t ht s hs
        rw [← hv] at hn
        refine ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_⟩
        have ht' := (hgerm (hes he hs) hb).2 hn
        rw [Sum.elim_inr, Fin.append_right, ← hv]
        change joinBand φ W X c₁ c₂ _ _ (2 * ((t₀ + 1) / 2 + w / 2 * t) - 1, e * s) = _
        rw [show 2 * ((t₀ + 1) / 2 + w / 2 * t) - 1 = t₀ + w * t by ring,
          h.joinBand_right hX hW ht' (hes he hs)]
      obtain ⟨i, rfl⟩ := hk.symm.subset ⟨hj₁, hj₂⟩
      exact ⟨Sum.inr (Fin.castAdd 1 i), t₀, w, hw, fun t ht s hs =>
        ⟨(hi t ht s hs).1, by simpa using (hi t ht s hs).2.1⟩⟩

end IsPairIn

/-- **The resolutions of two strands of a link at a puncture are links with fewer arcs.** -/
theorem IsPairIn.exists_isLinkParam_join (h : IsStrandPair o V v φ c a j₁ j₂ c₁ c₂)
    (he : |e| = 1) :
    ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → Sbar × ℝ) (a' : Fin m' → ℝ × ℝ → Sbar × ℝ),
      IsLinkParam V c' a' ∧ m' < m ∧ bandSystemSet c' a' =
        (bandSystemSet c a \ φ '' standardBall) ∪
          φ '' (punctureResolution e ∩ standardBall) := by
  obtain ⟨n', m', c', a', hp, hm, hset, -⟩ :=
    h.exists_isLinkParam_band (isInnerBand_resBand he)
  exact ⟨n', m', c', a', hp, hm, by rw [hset, punctureResolution_inter_standardBall he]⟩

end Skein.RogerYang.Merge
