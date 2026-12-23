import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSurfaceType
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A tame non-separating surface is replaced by a smooth one

Inside the collar of a tame closed surface of an oriented closed smooth 3-manifold lies the end
surface of a smooth function, of the same type. It separates the ends of the collar, so when the
complement of the first surface is connected so is that of the second, and it is the regular level
`1` of a map to the circle.

## Main results

* `Canon.Sutured.exists_smooth_surface`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- When the middle of an openly embedded product has connected complement, so has every closed
subset of a band of it whose two sides in the product are connected and contain the two ends. -/
theorem isConnected_compl_of_sides {A X : Type*} [TopologicalSpace A] [CompactSpace A]
    [Nonempty A] [TopologicalSpace X] [T2Space X] {e : A × ℝ → X} (he : IsOpenEmbedding e)
    (hQ : IsConnected (e '' (univ ×ˢ {0}))ᶜ) {Z P N : Set X} {R : ℝ} (hR : 0 < R)
    (hZB : Z ⊆ e '' (univ ×ˢ Icc (-R) R)) (hsides : range e \ Z = P ∪ N)
    (hP : IsConnected P) (hN : IsConnected N) (hPR : ∀ a t, R ≤ t → e (a, t) ∈ P)
    (hNR : ∀ a t, t ≤ -R → e (a, t) ∈ N) : IsConnected Zᶜ := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have hPZ : P ⊆ Zᶜ := fun x hx => (hsides.symm.subset (.inl hx)).2
  have hNZ : N ⊆ Zᶜ := fun x hx => (hsides.symm.subset (.inr hx)).2
  refine ⟨⟨_, hPZ (hPR a₀ R le_rfl)⟩, fun U V hU hV hcov hne₁ hne₂ => ?_⟩
  by_contra hint
  rw [not_nonempty_iff_eq_empty] at hint
  have hdis : ∀ x ∈ Zᶜ, x ∈ U → x ∉ V := fun x hx hxU hxV =>
    eq_empty_iff_forall_notMem.1 hint x ⟨hx, hxU, hxV⟩
  -- each side lies in one of the two sets
  have hside : ∀ {S : Set X}, IsConnected S → S ⊆ Zᶜ → S ⊆ U ∨ S ⊆ V := fun {S} hS hSZ => by
    by_contra! hc
    obtain ⟨⟨x, hx, hxU⟩, ⟨y, hy, hyV⟩⟩ := not_subset.1 hc.1, not_subset.1 hc.2
    obtain ⟨z, hz, hzU, hzV⟩ := hS.isPreconnected U V hU hV (hSZ.trans hcov)
      ⟨y, hy, (hcov (hSZ hy)).resolve_right hyV⟩ ⟨x, hx, (hcov (hSZ hx)).resolve_left hxU⟩
    exact hdis z (hSZ hz) hzU hzV
  set B := e '' (univ ×ˢ Icc (-R) R)
  have hB : IsClosed B := ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed
  let part : Set X → Set X := fun D =>
    (D \ B) ∪ e '' (univ ×ˢ ({t | 0 < t ∧ P ⊆ D} ∪ {t | t < 0 ∧ N ⊆ D}))
  have hopen : ∀ D, IsOpen D → IsOpen (part D) := fun D hD => by
    refine (hD.sdiff hB).union (he.isOpenMap _ (isOpen_univ.prod (IsOpen.union ?_ ?_)))
    · exact isOpen_lt continuous_const continuous_id |>.inter isOpen_const
    · exact isOpen_lt continuous_id continuous_const |>.inter isOpen_const
  have hends : ∀ a t, e (a, t) ∉ B → R < t ∧ e (a, t) ∈ P ∨ t < -R ∧ e (a, t) ∈ N :=
    fun a t h => by
      rcases lt_or_ge R t with ht | ht
      · exact .inl ⟨ht, hPR a t ht.le⟩
      rcases lt_or_ge t (-R) with ht' | ht'
      · exact .inr ⟨ht', hNR a t ht'.le⟩
      exact absurd ⟨(a, t), ⟨trivial, ht', ht⟩, rfl⟩ h
  have key : ∀ {D D' : Set X}, (∀ x ∈ Zᶜ, x ∈ D → x ∉ D') →
      ∀ x ∈ part D, x ∈ part D' → False := by
    rintro D D' hDD x (⟨hxD, hxB⟩ | ⟨⟨a, t⟩, ⟨-, hat⟩, rfl⟩) hx'
    · rcases hx' with ⟨hxD', -⟩ | ⟨⟨a, t⟩, ⟨-, hat⟩, rfl⟩
      · exact hDD x (fun hxZ => hxB (hZB hxZ)) hxD hxD'
      · rcases hends a t hxB with ⟨ht, hm⟩ | ⟨ht, hm⟩ <;> rcases hat with ⟨h, hsub⟩ | ⟨h, hsub⟩
        exacts [hDD _ (hPZ hm) hxD (hsub hm), by linarith, by linarith,
          hDD _ (hNZ hm) hxD (hsub hm)]
    · rcases hx' with ⟨hxD', hxB⟩ | ⟨q, ⟨-, hat'⟩, hq⟩
      · rcases hends a t hxB with ⟨ht, hm⟩ | ⟨ht, hm⟩ <;> rcases hat with ⟨h, hsub⟩ | ⟨h, hsub⟩
        exacts [hDD _ (hPZ hm) (hsub hm) hxD', by linarith, by linarith,
          hDD _ (hNZ hm) (hsub hm) hxD']
      · obtain rfl := he.injective hq
        rcases hat with ⟨h, hsub⟩ | ⟨h, hsub⟩ <;> rcases hat' with ⟨h', hsub'⟩ | ⟨h', hsub'⟩
        exacts [hDD _ (hPZ (hPR a₀ R le_rfl)) (hsub (hPR a₀ R le_rfl)) (hsub' (hPR a₀ R le_rfl)),
          lt_asymm h h', lt_asymm h h',
          hDD _ (hNZ (hNR a₀ (-R) le_rfl)) (hsub (hNR a₀ (-R) le_rfl))
            (hsub' (hNR a₀ (-R) le_rfl))]
  have hcov' : (e '' (univ ×ˢ {0}))ᶜ ⊆ part U ∪ part V := fun x hx => by
    by_cases hxe : x ∈ range e
    · obtain ⟨⟨a, t⟩, rfl⟩ := hxe
      have ht : t ≠ 0 := fun h => hx ⟨(a, t), ⟨trivial, h⟩, rfl⟩
      rcases ht.lt_or_gt with h | h
      · rcases hside hN hNZ with hs | hs
        exacts [.inl (.inr ⟨(a, t), ⟨trivial, .inr ⟨h, hs⟩⟩, rfl⟩),
          .inr (.inr ⟨(a, t), ⟨trivial, .inr ⟨h, hs⟩⟩, rfl⟩)]
      · rcases hside hP hPZ with hs | hs
        exacts [.inl (.inr ⟨(a, t), ⟨trivial, .inl ⟨h, hs⟩⟩, rfl⟩),
          .inr (.inr ⟨(a, t), ⟨trivial, .inl ⟨h, hs⟩⟩, rfl⟩)]
    · have hxB : x ∉ B := fun h => hxe (image_subset_range _ _ h)
      exact (hcov fun hxZ => hxB (hZB hxZ)).imp (fun h => .inl ⟨h, hxB⟩) fun h => .inl ⟨h, hxB⟩
  have hmeet : ∀ {D D' : Set X}, (∀ x ∈ Zᶜ, x ∈ D → x ∉ D') →
      (∀ {S : Set X}, IsConnected S → S ⊆ Zᶜ → S ⊆ D ∨ S ⊆ D') → (Zᶜ ∩ D).Nonempty →
      ((e '' (univ ×ˢ {0}))ᶜ ∩ part D).Nonempty := fun {D D'} hDD hs ⟨x, hxZ, hxD⟩ => by
    by_cases hxe : x ∈ range e
    · obtain ⟨s, hs0, hsD⟩ : ∃ s : ℝ, s ≠ 0 ∧ ((0 < s ∧ P ⊆ D) ∨ (s < 0 ∧ N ⊆ D)) := by
        rcases hsides.subset ⟨hxe, hxZ⟩ with hxP | hxN
        · exact ⟨1, one_ne_zero, .inl ⟨one_pos, (hs hP hPZ).resolve_right fun h =>
            hDD x hxZ hxD (h hxP)⟩⟩
        · exact ⟨-1, by norm_num, .inr ⟨by norm_num, (hs hN hNZ).resolve_right fun h =>
            hDD x hxZ hxD (h hxN)⟩⟩
      exact ⟨e (a₀, s), fun ⟨q, hq, hqe⟩ => hs0 (he.injective hqe ▸ hq).2,
        .inr ⟨(a₀, s), ⟨trivial, hsD⟩, rfl⟩⟩
    · exact ⟨x, fun h => hxe (image_subset_range _ _ h),
        .inl ⟨hxD, fun h => hxe (image_subset_range _ _ h)⟩⟩
  obtain ⟨z, -, hzU, hzV⟩ := hQ.isPreconnected _ _ (hopen U hU) (hopen V hV) hcov'
    (hmeet hdis hside hne₁)
    (hmeet (fun x hx h h' => hdis x hx h' h)
      (fun hS hSZ => (hside hS hSZ).symm) hne₂)
  exact key hdis z hzU hzV

/-- A tame closed surface with connected complement in an oriented closed smooth 3-manifold is
replaced by the regular level `1` of a map to the circle, of the same type and with connected
complement. -/
theorem exists_smooth_surface {M : ClosedOrientedManifold 3} {Q : Set M.carrier} {g : ℕ}
    (hQ : IsSurfaceOfType g 0 Q) (h2 : IsTwoSided Q) (hns : IsConnected Qᶜ) :
    ∃ (f : M.carrier → ℂ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f ∧ (∀ x, ‖f x‖ = 1) ∧
      (∀ x, f x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) x ≠ 0) ∧
      IsSurfaceOfType g 0 {x | f x = 1} ∧ IsConnected {x | f x = 1}ᶜ := by
  have := hQ.compactSpace
  have := hQ.connectedSpace
  obtain ⟨c₀, hc₀, hc₀'⟩ := h2
  let line : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    Homeomorph.unitBall.trans (Homeomorph.setCongr (by simp [Real.ball_eq_Ioo]))
  let e : Q × ℝ → M.carrier := c₀ ∘ (Homeomorph.refl Q).prodCongr line
  have he : IsOpenEmbedding e := hc₀.comp (Homeomorph.isOpenEmbedding _)
  have hz : line 0 = ⟨0, by simp⟩ := Subtype.ext (Homeomorph.coe_unitBall_apply_zero (E := ℝ))
  have he0 : e '' (univ ×ˢ {0}) = Q := by
    have hv : ∀ a : Q, e (a, 0) = (a : M.carrier) := fun a => by
      show c₀ (a, line 0) = _
      rw [hz]
      exact hc₀' a
    ext x
    refine ⟨fun ⟨⟨a, t⟩, ⟨_, ht⟩, h⟩ => ?_, fun hx => ⟨(⟨x, hx⟩, 0), ⟨trivial, rfl⟩, hv _⟩⟩
    obtain rfl : t = 0 := ht
    exact h ▸ (hv a).symm ▸ a.2
  obtain ⟨H, hH⟩ := exists_isEndSurface he
  obtain ⟨R₀, hR₀⟩ := hH.eq_sign
  set R := max R₀ 1
  have hR : ∀ a t, (t ≤ -R → H (e (a, t)) = -1) ∧ (R ≤ t → H (e (a, t)) = 1) := fun a t =>
    ⟨fun h => (hR₀ a t).1 (h.trans (neg_le_neg (le_max_left _ _))),
      fun h => (hR₀ a t).2 ((le_max_left _ _).trans h)⟩
  set B := e '' (univ ×ˢ Icc (-R) R)
  have hB : IsClosed B := (isCompact_endBand he.continuous (-R) R).isClosed
  obtain ⟨σ, hσ, hσid, hσp, hσn, hσle, hσpos, hσ0⟩ := exists_signProfile
  let θ : M.carrier → ℝ := fun x => σ (H x) * Real.pi
  let f : M.carrier → ℂ := fun x => by
    classical exact if x ∈ range e then Complex.exp (θ x * Complex.I) else -1
  have hfB : ∀ x ∉ B, f x = -1 := fun x hx => by
    by_cases hxe : x ∈ range e
    · obtain ⟨⟨a, t⟩, rfl⟩ := hxe
      have hH1 : σ (H (e (a, t))) = 1 ∨ σ (H (e (a, t))) = -1 := by
        rcases lt_or_ge R t with ht | ht
        · exact .inl (((hR a t).2 ht.le).symm ▸ hσp 1 le_rfl)
        · refine .inr (((hR a t).1 (le_of_lt (lt_of_not_ge fun h => hx ?_))).symm ▸ hσn (-1) le_rfl)
          exact ⟨(a, t), ⟨trivial, h, ht⟩, rfl⟩
      simp only [f, θ, if_pos (mem_range_self _)]
      rcases hH1 with h | h <;> rw [h] <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    · simp [f, hxe]
  have hfe : ∀ x ∈ range e, f =ᶠ[𝓝 x] fun y => Complex.exp (θ y * Complex.I) := fun x hx =>
    eventuallyEq_of_mem (he.isOpen_range.mem_nhds hx) fun y hy => if_pos hy
  have hθs : ∀ x ∈ range e, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ x := fun x hx =>
    (hσ.mul contDiff_const).contMDiff.contMDiffAt.comp x
      (hH.smooth.contMDiffAt (he.isOpen_range.mem_nhds hx))
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f := fun x => by
    by_cases hxe : x ∈ range e
    · have hexp : ContDiff ℝ ∞ fun u : ℝ => Complex.exp (u * Complex.I) :=
        (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
      exact (hexp.contMDiff.contMDiffAt.comp x (hθs x hxe)).congr_of_eventuallyEq (hfe x hxe)
    · exact contMDiffAt_const.congr_of_eventuallyEq (eventuallyEq_of_mem
        (hB.isOpen_compl.mem_nhds fun h => hxe (image_subset_range _ _ h)) hfB)
  have hf1 : {x | f x = 1} = endZeros e H := by
    ext x
    refine ⟨fun h => ?_, fun ⟨hx, h⟩ => ?_⟩
    · by_cases hxe : x ∈ range e
      · refine ⟨hxe, (hσ0 _).1 ?_⟩
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (((hfe x hxe).eq_of_nhds.symm).trans h)
        have hn' : θ x = (2 * n : ℤ) * Real.pi := by
          have := congrArg Complex.im hn
          simp at this
          push_cast
          linarith
        have hn'' : σ (H x) = ((2 * n : ℤ) : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hn'
        have hle := hσle (H x)
        rw [hn'', ← Int.cast_abs] at hle
        have : |2 * n| ≤ 1 := by exact_mod_cast hle
        obtain rfl : n = 0 := by
          rw [abs_le] at this
          omega
        simpa using hn''
      · rw [mem_ofPred_eq, hfB x fun h' => hxe (image_subset_range _ _ h')] at h
        norm_num at h
    · show f x = 1
      rw [(hfe x hx).eq_of_nhds]
      simp [θ, (hσ0 _).2 h]
  refine ⟨f, hf, fun x => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hxe : x ∈ range e
    · rw [(hfe x hxe).eq_of_nhds]
      exact Complex.norm_exp_ofReal_mul_I _
    · simp [f, hxe]
  · obtain ⟨hxe, h0⟩ := hf1.subset hx
    have hev : (fun y => (f y).im) =ᶠ[𝓝 x] fun y => Real.sin (H y * Real.pi) := by
      filter_upwards [hfe x hxe,
        (hH.smooth.contMDiffAt (he.isOpen_range.mem_nhds hxe)).continuousAt.preimage_mem_nhds
          (Icc_mem_nhds (show -(1 / 2 : ℝ) < H x by rw [h0]; norm_num)
            (show H x < 1 / 2 by rw [h0]; norm_num))] with y hy hy'
      rw [hy, Complex.exp_ofReal_mul_I_im]
      simp [θ, hσid _ (abs_le.2 hy')]
    rw [hev.mfderiv_eq]
    have hd : HasDerivAt (fun u : ℝ => Real.sin (u * Real.pi)) Real.pi (H x) := by
      simpa [h0] using ((hasDerivAt_id (H x)).mul_const Real.pi).sin
    have hHd := ((hH.smooth.contMDiffAt (he.isOpen_range.mem_nhds hxe)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    rw [show (fun y => Real.sin (H y * Real.pi)) = (fun u : ℝ => Real.sin (u * Real.pi)) ∘ H
      from rfl, (hd.hasFDerivAt.hasMFDerivAt.comp x hHd).mfderiv]
    intro h
    refine hH.regular x hxe h0 (ContinuousLinearMap.ext fun v => ?_)
    have := DFunLike.congr_fun h v
    let w : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x v
    have h2 : w * Real.pi = 0 := this
    exact (mul_eq_zero.1 h2).resolve_right Real.pi_ne_zero
  · rw [hf1]
    exact hH.isSurfaceOfType M.orientation he hQ
  · rw [hf1]
    refine isConnected_compl_of_sides he (he0.symm ▸ hns)
      (show (0 : ℝ) < R from lt_max_of_lt_right one_pos) ?_ ?_
      hH.isConnected_pos hH.isConnected_neg ?_ ?_
    · rintro x ⟨⟨⟨a, t⟩, rfl⟩, h0⟩
      by_contra hxB
      have := hfB _ hxB
      rw [show f (e (a, t)) = 1 from hf1.symm.subset ⟨mem_range_self _, h0⟩] at this
      norm_num at this
    · ext x
      simp only [endZeros, Set.mem_sdiff, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨hx, hne⟩
        rcases lt_trichotomy (H x) 0 with h | h | h
        exacts [.inr ⟨hx, h⟩, absurd ⟨hx, h⟩ hne, .inl ⟨hx, h⟩]
      · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
        exacts [⟨hx, fun h' => h.ne' h'.2⟩, ⟨hx, fun h' => h.ne h'.2⟩]
    · exact fun a t ht => ⟨mem_range_self _, by rw [(hR a t).2 ht]; norm_num⟩
    · exact fun a t ht => ⟨mem_range_self _, by rw [(hR a t).1 ht]; norm_num⟩

end Canon.Sutured

end
