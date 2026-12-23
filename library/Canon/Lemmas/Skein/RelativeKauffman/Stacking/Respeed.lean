/-
Respeeding the ends of the rectangles of a family of relative links of the cylinder.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Defs
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Monotone
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ShellParam

/-!
# Respeeding the ends of rectangles

The rectangles of a relative link of the cylinder may be reparametrised lengthwise, each by its
own smooth increasing function that fixes `0` and `1`.  If a rectangle runs along the chords over
its ends at some speed `κ`, a reparametrisation that is `s ↦ s / κ` near `0`, the identity in the
middle and `s ↦ 1 - (1 - s) / κ` near `1` makes it straight at both ends.

## Main results

* `Skein.RelKauffmanCylinder.exists_respeed`: the reparametrisation.
* `Skein.RelKauffmanCylinder.isRelLinkParam_respeed`, `Skein.RelKauffmanCylinder.arcSet_respeed`,
  `Skein.RelKauffmanCylinder.isRelFamily_respeed`: the rectangles of a relative link, and of a
  family of relative links, may be reparametrised lengthwise, each by its own function.
* `Skein.RelKauffmanCylinder.exists_isStraight_of_speed`: a family whose rectangles run along the
  chords over their ends at given speeds can be reparametrised to a family of straight links.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable {k : ℕ} {ξ : Fin k → ℝ → E3}

/-- **The change of speed.**  A smooth function with positive derivative that is `w ↦ w / κ` up
to `ε`, the identity on `[δ, 1 - δ]` and `w ↦ 1 - (1 - w) / κ` from `1 - ε` on. -/
theorem exists_respeed {κ δ ε : ℝ} (hκ : 0 < κ) (hδ' : δ < 1 / 2) (hεδ : ε < δ)
    (hεκ : ε / κ < δ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ w, 0 < deriv θ w) ∧ (∀ w, w ≤ ε → θ w = w / κ) ∧
      (∀ w, δ ≤ w → w ≤ 1 - δ → θ w = w) ∧ ∀ w, 1 - ε ≤ w → θ w = 1 - (1 - w) / κ := by
  have hκ' : 0 < 1 / κ := one_div_pos.2 hκ
  have e1 : 1 / κ * ε + 0 = ε / κ := by ring
  have e2 : 1 / κ * (1 - ε) + (1 - 1 / κ) = 1 - ε / κ := by ring
  obtain ⟨f, hf, hf', hfl, hfr⟩ := exists_smooth_interp (m₁ := 1 / κ) (m₂ := 1) (q₁ := 0)
    (q₂ := 0) (a := ε) (b := δ) hκ' one_pos hεδ (by rw [e1]; linarith)
  obtain ⟨g, hg, hg', hgl, hgr⟩ := exists_smooth_extend hf hf' (m := 1) (q := 0) (c := δ) one_pos
    (fun w hw => hfr w hw) (m' := 1 / κ) (q' := 1 - 1 / κ) (a := 1 - δ) (b := 1 - ε) hκ'
    (by linarith) (by linarith) (by rw [e2]; linarith)
  refine ⟨g, hg, hg', fun w hw => ?_, fun w hw hw' => ?_, fun w hw => ?_⟩
  · rw [hgl w (by linarith), hfl w hw]
    ring
  · rw [hgl w hw', hfr w hw]
    ring
  · rw [hgr w hw]
    ring

/-- Reparametrising rectangles lengthwise, each by its own increasing function that fixes `0`
and `1`, does not change the set that they sweep out. -/
theorem arcSet_respeed {m : ℕ} (a : Fin m → ℝ × ℝ → E3) {τ : Fin m → ℝ → ℝ}
    (hc : ∀ j, Continuous (τ j)) (hτ : ∀ j, StrictMono (τ j)) (h0 : ∀ j, τ j 0 = 0)
    (h1 : ∀ j, τ j 1 = 1) : arcSet (fun j p => a j (τ j p.1, p.2)) = arcSet a := by
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    have hm := reparam_mem (hτ j) (h0 j) (h1 j) ⟨hs0, hs1⟩
    exact ⟨j, τ j s, t, hm.1, hm.2, ht, rfl⟩
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    obtain ⟨s', hs', rfl⟩ := exists_reparam_eq (hc j) (h0 j) (h1 j) ⟨hs0, hs1⟩
    exact ⟨j, s', t, hs'.1, hs'.2, ht, rfl⟩

/-- **The rectangles of a relative link may be reparametrised lengthwise**, each by its own
smooth function with positive derivative that fixes `0` and `1`. -/
theorem isRelLinkParam_respeed {N : Set E3} {n m : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a) {τ : Fin m → ℝ → ℝ}
    (hτ : ∀ j, ContDiff ℝ ∞ (τ j)) (hτ' : ∀ j s, 0 < deriv (τ j) s) (h0 : ∀ j, τ j 0 = 0)
    (h1 : ∀ j, τ j 1 = 1) :
    IsRelLinkParam 𝓘(ℝ, E3) N ξ b (fun j p => a j (τ j p.1, p.2)) := by
  have hmono : ∀ j, StrictMono (τ j) := fun j => strictMono_of_deriv_pos (hτ' j)
  have hmem : ∀ j, MapsTo (fun p : ℝ × ℝ => ((τ j p.1, p.2) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun j p hp => ⟨reparam_mem (hmono j) (h0 j) (h1 j) hp.1, hp.2⟩
  have hT : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => ((τ j p.1, p.2) : ℝ × ℝ) :=
    fun j => ((hτ j).comp contDiff_fst).prodMk contDiff_snd
  obtain ⟨hb, hbint, hsm, hinj, hemb, hba, hN, hends, hall⟩ := h
  refine ⟨hb, hbint, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' e => ?_,
    fun i j s t ht p hp => ?_, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · have h2 : ContDiffOn ℝ ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      contMDiffOn_iff_contDiffOn.1 (hsm j)
    have h3 : ContDiffOn ℝ ∞ ((a j) ∘ (fun p : ℝ × ℝ => ((τ j p.1, p.2) : ℝ × ℝ)))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := ContDiffOn.comp h2 (hT j).contDiffOn (hmem j)
    exact contMDiffOn_iff_contDiffOn.2 h3
  · have hinj' : Function.Injective
        (fderivWithin ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (τ j p.1, p.2)) := by
      have h2 := hinj j _ (hmem j hp)
      rwa [mfderivWithin_eq_fderivWithin] at h2
    have hda : HasFDerivWithinAt (a j)
        (fderivWithin ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (τ j p.1, p.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (τ j p.1, p.2) :=
      ((contMDiffOn_iff_contDiffOn.1 (hsm j)).differentiableOn (by simp) _
        (hmem j hp)).hasFDerivWithinAt
    have hA : HasFDerivAt (fun q : ℝ × ℝ => ((τ j q.1, q.2) : ℝ × ℝ))
        ((deriv (τ j) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => τ j q.1)
          (deriv (τ j) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (((hτ j).differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_fst
      exact h2.prodMk hasFDerivAt_snd
    have hcomp : HasFDerivWithinAt (fun q : ℝ × ℝ => a j (τ j q.1, q.2))
        ((fderivWithin ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (τ j p.1, p.2)).comp
          ((deriv (τ j) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      hda.comp p hA.hasFDerivWithinAt (hmem j)
    have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      (uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc (by norm_num))) p hp
    have key : Function.Injective (fderivWithin ℝ (fun q : ℝ × ℝ => a j (τ j q.1, q.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
      rw [hcomp.fderivWithin hud]
      intro v v' hvv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul] at hvv
      have h2 := hinj' hvv
      rw [Prod.mk.injEq] at h2
      exact Prod.ext (mul_left_cancel₀ (hτ' j p.1).ne' h2.1) h2.2
    rw [mfderivWithin_eq_fderivWithin]
    exact key
  · obtain ⟨rfl, e2⟩ := hemb j j' _ (hmem j hp) _ (hmem j' hp') e
    rw [Prod.mk.injEq] at e2
    exact ⟨rfl, Prod.ext ((hmono j).injective e2.1) e2.2⟩
  · exact hba i j s t ht _ (hmem j hp)
  · obtain ⟨hn, hbd⟩ := hN j _ (hmem j hp)
    refine ⟨hn, hbd.trans ⟨?_, ?_⟩⟩
    · rintro (e | e)
      · exact Or.inl ((hmono j).injective (e.trans (h0 j).symm))
      · exact Or.inr ((hmono j).injective (e.trans (h1 j).symm))
    · rintro (e | e)
      · left
        show τ j p.1 = 0
        rw [e, h0]
      · right
        show τ j p.1 = 1
        rw [e, h1]
  · obtain ⟨i, i', hi⟩ := hends j
    refine ⟨i, i', fun t ht => ?_⟩
    show a j (τ j 0, t) = ξ i (-t) ∧ a j (τ j 1, t) = ξ i' t
    rw [h0, h1]
    exact hi t ht
  · obtain ⟨j, hj⟩ := hall i
    refine ⟨j, ?_⟩
    show a j (τ j 0, 0) = ξ i 0 ∨ a j (τ j 1, 0) = ξ i 0
    rw [h0, h1]
    exact hj

/-- **The rectangles of a family of relative links may be reparametrised lengthwise**, each by
its own smooth function with positive derivative that fixes `0` and `1`, the same at all
times. -/
theorem isRelFamily_respeed {n m : ℕ} {b : ℝ → Fin n → ℝ × ℝ → E3}
    {a : ℝ → Fin m → ℝ × ℝ → E3} (h : IsRelFamily ξ b a) {τ : Fin m → ℝ → ℝ}
    (hτ : ∀ j, ContDiff ℝ ∞ (τ j)) (hτ' : ∀ j s, 0 < deriv (τ j) s) (h0 : ∀ j, τ j 0 = 0)
    (h1 : ∀ j, τ j 1 = 1) : IsRelFamily ξ b (fun u j p => a u j (τ j p.1, p.2)) := by
  obtain ⟨hb, ha, hp⟩ := h
  refine ⟨hb, fun j => ?_, fun u hu => isRelLinkParam_respeed (hp u hu) hτ hτ' h0 h1⟩
  have hmono : StrictMono (τ j) := strictMono_of_deriv_pos (hτ' j)
  have hT : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.1, τ j q.2.1, q.2.2) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk (((hτ j).comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hmem : MapsTo (fun q : ℝ × ℝ × ℝ => ((q.1, τ j q.2.1, q.2.2) : ℝ × ℝ × ℝ))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    fun q hq => ⟨mem_univ _, reparam_mem hmono (h0 j) (h1 j) hq.2.1, hq.2.2⟩
  exact (ha j).comp hT.contDiffOn hmem

/-- Finitely many positive numbers have a positive lower bound. -/
private theorem exists_pos_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c, 0 < c ∧ ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- **Respeeding.**  A family of relative links of the cylinder whose rectangles run along the
chords over their ends to the depth `δ` of the lengthwise variable, the rectangle `a u j` at the
speed `κ j`, can be reparametrised lengthwise to a family of straight links, without changing the
rectangles on `δ ≤ s ≤ 1 - δ` nor the sets they sweep out. -/
theorem exists_isStraight_of_speed {n m : ℕ} {b : ℝ → Fin n → ℝ × ℝ → E3}
    {a : ℝ → Fin m → ℝ × ℝ → E3} (h : IsRelFamily ξ b a) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    {κ : Fin m → ℝ} (hκ : ∀ j, 0 < κ j)
    (hs : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      a u j (s, t) = chordPoint (κ j * s) (a u j (0, t)) ∧
      a u j (1 - s, t) = chordPoint (κ j * s) (a u j (1, t))) :
    ∃ (a' : ℝ → Fin m → ℝ × ℝ → E3) (d' : ℝ), 0 < d' ∧ IsRelFamily ξ b a' ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsStraight d' (a' u)) ∧
      (∀ u j, ∀ s ∈ Icc δ (1 - δ), ∀ t, a' u j (s, t) = a u j (s, t)) ∧
      ∀ u, arcSet (a' u) = arcSet (a u) := by
  -- a depth `ε` below `δ` at which every rectangle, respeeded, is still within the depth `δ`
  obtain ⟨c, hc, hcκ⟩ := exists_pos_le (fun j => κ j * δ) fun j => mul_pos (hκ j) hδ
  set ε : ℝ := min c δ / 2 with hε
  have hε0 : 0 < ε := by
    rw [hε]
    exact half_pos (lt_min hc hδ)
  have hεδ : ε < δ := by
    have := min_le_right c δ
    rw [hε]
    linarith
  have hεκ : ∀ j, ε / κ j < δ := fun j => by
    rw [div_lt_iff₀ (hκ j)]
    have h1 := min_le_left c δ
    have h2 := hcκ j
    rw [hε]
    linarith [mul_comm (κ j) δ]
  choose θ hθ hθ' hθl hθm hθr using fun j => exists_respeed (hκ j) hδ' hεδ (hεκ j)
  have h0 : ∀ j, θ j 0 = 0 := fun j => by rw [hθl j 0 hε0.le, zero_div]
  have h1 : ∀ j, θ j 1 = 1 := fun j => by rw [hθr j 1 (by linarith), sub_self, zero_div, sub_zero]
  have hmono : ∀ j, StrictMono (θ j) := fun j => strictMono_of_deriv_pos (hθ' j)
  refine ⟨fun u j p => a u j (θ j p.1, p.2), ε, hε0, isRelFamily_respeed h hθ hθ' h0 h1,
    fun u hu j s hs' t ht => ?_, fun u j s hs' t => ?_,
    fun u => arcSet_respeed (a u) (fun j => (hθ j).continuous) hmono h0 h1⟩
  · -- straight to the depth `ε`
    have hsκ : s / κ j ∈ Icc (0 : ℝ) δ :=
      ⟨div_nonneg hs'.1 (hκ j).le, ((div_le_div_of_nonneg_right hs'.2 (hκ j).le).trans
        (hεκ j).le)⟩
    have hκs : κ j * (s / κ j) = s := mul_div_cancel₀ s (hκ j).ne'
    obtain ⟨e0, e1⟩ := hs u hu j (s / κ j) hsκ t ht
    rw [hκs] at e0 e1
    constructor
    · show a u j (θ j s, t) = chordPoint s (a u j (θ j 0, t))
      rw [h0, hθl j s hs'.2]
      exact e0
    · show a u j (θ j (1 - s), t) = chordPoint s (a u j (θ j 1, t))
      rw [h1, hθr j (1 - s) (by linarith [hs'.2]), sub_sub_cancel]
      exact e1
  · show a u j (θ j s, t) = a u j (s, t)
    rw [hθm j s hs'.1 hs'.2]

end RelKauffmanCylinder

end Skein
