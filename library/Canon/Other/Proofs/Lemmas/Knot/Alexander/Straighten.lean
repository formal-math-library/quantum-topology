import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Knot.Alexander.DefiningFunction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Surfaces vertical near regular levels

A compact surface is made vertical near finitely many regular levels of the height by a
diffeomorphism of space that keeps the heights and fixes those levels: the flow of a field of
vertical speed one, tangent to the surface near the levels, followed for a time given by the height.

## Main results

* `Canon.Alexander.DefiningFunction.exists_straighten`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology NNReal

namespace Canon.Alexander

/-- A diffeomorphism that keeps heights and moves the point at height `z` along a flow of vertical
speed one for the time `s z`, projected back to its height. -/
lemma exists_diffeomorph_flow {w : ℂ × ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hws : HasCompactSupport w) :
    ∃ Φ : ℝ → ℂ × ℝ → ℂ × ℝ, Continuous (fun q : ℝ × (ℂ × ℝ) => Φ q.1 q.2) ∧
      (∀ p, Φ 0 p = p) ∧ (∀ a b p, Φ (a + b) p = Φ a (Φ b p)) ∧
      (∀ a p, (Φ a p).2 = p.2 + a) ∧
      (∀ p a, HasDerivAt (fun t => Φ t p) (w (Φ a p), 1) a) ∧
      ∀ s : ℝ → ℝ, ContDiff ℝ ∞ s →
        ∃ L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), ∀ p, L p = ((Φ (s p.2) p).1, p.2) := by
  set V : ℂ × ℝ → ℂ × ℝ := fun p => (w p, 1)
  obtain ⟨B, hB⟩ := hws.exists_bound_of_continuous hw.continuous
  obtain ⟨K, hK⟩ := (hw.of_le (by simp) : ContDiff ℝ 1 w).lipschitzWith_of_hasCompactSupport hws
    one_ne_zero
  have hV : LipschitzWith K V := LipschitzWith.of_dist_le_mul fun p q => by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hK.dist_le_mul p q
  have hB0 : 0 ≤ max B 1 := le_max_of_le_right zero_le_one
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦ⟩ := exists_smoothFlow hV (L := ⟨max B 1, hB0⟩)
    (fun p => by
      show ‖((w p, 1) : ℂ × ℝ)‖ ≤ max B 1
      rw [Prod.norm_def, norm_one]
      exact max_le_max (hB p) le_rfl) (hw.prodMk contDiff_const)
  have h2 : ∀ a p, (Φ a p).2 = p.2 + a := fun a p => by
    have hd : ∀ u, HasDerivAt (fun u => (Φ u p).2 - u) 0 u := fun u => by
      simpa [V, comp_def, Pi.sub_def] using
        ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt u (hΦ p u)).sub
          (hasDerivAt_id u)
    have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) a 0
    simp only [hΦ0, sub_zero] at this
    linarith
  refine ⟨Φ, hΦs.continuous, hΦ0, hΦa, h2, hΦ, fun s hs => ?_⟩
  let f : ℂ × ℝ → ℂ × ℝ := fun p => ((Φ (s p.2) p).1, p.2)
  let g : ℂ × ℝ → ℂ × ℝ := fun p => ((Φ (-s p.2) (p.1, p.2 + s p.2)).1, p.2)
  have hgf : ∀ p, g (f p) = p := fun p => by
    refine Prod.ext ?_ rfl
    show (Φ (-s p.2) ((Φ (s p.2) p).1, p.2 + s p.2)).1 = p.1
    rw [← h2, ← hΦa, neg_add_cancel, hΦ0]
  have hfg : ∀ p, f (g p) = p := fun p => by
    refine Prod.ext ?_ rfl
    show (Φ (s p.2) ((Φ (-s p.2) (p.1, p.2 + s p.2)).1, p.2)).1 = p.1
    have e : ((Φ (-s p.2) (p.1, p.2 + s p.2)).1, p.2) = Φ (-s p.2) (p.1, p.2 + s p.2) :=
      Prod.ext rfl (by rw [h2]; ring)
    rw [e, ← hΦa, add_neg_cancel, hΦ0]
  exact ⟨⟨⟨f, g, hgf, hfg⟩,
    ((hΦs.comp ((hs.comp contDiff_snd).prodMk contDiff_id)).fst.prodMk contDiff_snd).contMDiff,
    ((hΦs.comp ((hs.comp contDiff_snd).neg.prodMk (contDiff_fst.prodMk
      (contDiff_snd.add (hs.comp contDiff_snd))))).fst.prodMk contDiff_snd).contMDiff⟩,
    fun p => rfl⟩

namespace DefiningFunction

variable {S : Set (ℂ × ℝ)} (u : DefiningFunction S)

/-- Off the critical points of the height a horizontal vector keeps the function fixed along with
the vertical one. -/
lemma exists_tangent_field {A : Set ℝ} (hK : IsCompact (S ∩ Prod.snd ⁻¹' A))
    (hreg : ∀ x ∈ S, x.2 ∈ A → ¬ u.IsCritical x) :
    ∃ (w : ℂ × ℝ → ℂ) (N : Set (ℂ × ℝ)), ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ IsOpen N ∧
      S ∩ Prod.snd ⁻¹' A ⊆ N ∧ N ⊆ u.dom ∧ ∀ x ∈ N, fderiv ℝ u.toFun x (w x, 1) = 0 := by
  set R : ℂ × ℝ → ℝ := fun x =>
    fderiv ℝ u.toFun x (1, 0) ^ 2 + fderiv ℝ u.toFun x (Complex.I, 0) ^ 2
  have hd : ∀ v : ℂ × ℝ, ContDiffOn ℝ ∞ (fun x => fderiv ℝ u.toFun x v) u.dom := fun v =>
    (u.contDiffOn.fderiv_of_isOpen u.isOpen_dom (by simp)).clm_apply contDiffOn_const
  have hR : ContDiffOn ℝ ∞ R u.dom := ((hd _).pow 2).add ((hd _).pow 2)
  set O : Set (ℂ × ℝ) := u.dom ∩ R ⁻¹' {0}ᶜ
  have hO : IsOpen O :=
    hR.continuousOn.isOpen_inter_preimage u.isOpen_dom isOpen_compl_singleton
  have hKO : S ∩ Prod.snd ⁻¹' A ⊆ O := fun x hx => by
    refine ⟨u.subset_dom hx.1, fun h0 => hreg x hx.1 hx.2 fun a => ?_⟩
    have h0' : R x = 0 := h0
    have h1 : fderiv ℝ u.toFun x (1, 0) = 0 := by
      nlinarith [sq_nonneg (fderiv ℝ u.toFun x (Complex.I, 0)),
        sq_nonneg (fderiv ℝ u.toFun x (1, 0))]
    have h2 : fderiv ℝ u.toFun x (Complex.I, 0) = 0 := by
      nlinarith [sq_nonneg (fderiv ℝ u.toFun x (Complex.I, 0)),
        sq_nonneg (fderiv ℝ u.toFun x (1, 0))]
    rw [show ((a, 0) : ℂ × ℝ) = a.re • ((1 : ℂ), (0 : ℝ)) + a.im • (Complex.I, (0 : ℝ)) by simp,
      map_add, map_smul, map_smul, h1, h2]
    simp
  obtain ⟨χ, hχ, hχ1, hχs, hχO⟩ := exists_contDiff_bump hK hO hKO
  set w : ℂ × ℝ → ℂ := fun x => χ x •
    ((-fderiv ℝ u.toFun x (0, 1) / R x) • (fderiv ℝ u.toFun x (1, 0) • (1 : ℂ) +
      fderiv ℝ u.toFun x (Complex.I, 0) • Complex.I)) with hwdef
  have hw : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport χ
    · have hxd := u.isOpen_dom.mem_nhds (hχO hx).1
      exact hχ.contDiffAt.smul
        ((((hd _).contDiffAt hxd).neg.div (hR.contDiffAt hxd) (hχO hx).2).smul
          ((((hd _).contDiffAt hxd).smul contDiffAt_const).add
            (((hd _).contDiffAt hxd).smul contDiffAt_const)))
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx) fun y hy => by
          simp [hwdef, image_eq_zero_of_notMem_tsupport hy])
  obtain ⟨N, hN, hKN, hN1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  refine ⟨w, N ∩ O, hw, hχs.smul_right, hN.inter hO, subset_inter hKN hKO,
    fun x hx => hx.2.1, fun x hx => ?_⟩
  set c := -fderiv ℝ u.toFun x (0, 1) / R x
  set r1 := fderiv ℝ u.toFun x (1, 0)
  set rI := fderiv ℝ u.toFun x (Complex.I, 0)
  have e : ((w x, 1) : ℂ × ℝ) = (c * r1) • ((1 : ℂ), (0 : ℝ)) + (c * rI) • (Complex.I, (0 : ℝ)) +
      ((0 : ℂ), (1 : ℝ)) := by
    refine Prod.ext ?_ (by simp)
    simp [hwdef, hN1 x hx.1, c, r1, rI, smul_add, mul_assoc]
  rw [e, map_add, map_add, map_smul, map_smul]
  have hR0 : R x ≠ 0 := hx.2.2
  show c * r1 * r1 + c * rI * rI + fderiv ℝ u.toFun x (0, 1) = 0
  rw [show c * r1 * r1 + c * rI * rI = c * R x by simp only [R, r1, rI]; ring,
    div_mul_cancel₀ _ hR0]
  ring

/-- A surface that is compact in a band about each of finitely many regular levels is made vertical
near them by a diffeomorphism that keeps the heights and fixes those levels. -/
theorem exists_straighten (A : Finset ℝ)
    (hS : ∀ a ∈ A, ∃ r > 0, IsCompact (S ∩ Prod.snd ⁻¹' Icc (a - r) (a + r)))
    (hreg : ∀ x ∈ S, x.2 ∈ A → ¬ u.IsCritical x) :
    ∃ (L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (δ : ℝ), 0 < δ ∧ (∀ p, (L p).2 = p.2) ∧
      (∀ a ∈ A, ∀ x, L (x, a) = (x, a)) ∧
      ∀ a ∈ A, ∀ x z, |z - a| ≤ δ → ((x, z) ∈ L '' S ↔ (x, a) ∈ S) := by
  choose! r hr hSr using hS
  have hK : IsCompact (S ∩ Prod.snd ⁻¹' (A : Set ℝ)) := by
    have e : S ∩ Prod.snd ⁻¹' (A : Set ℝ) =
        ⋃ a ∈ A, S ∩ Prod.snd ⁻¹' Icc (a - r a) (a + r a) ∩ Prod.snd ⁻¹' {a} := by
      ext p
      simp only [mem_inter_iff, mem_preimage, Finset.mem_coe, mem_iUnion, mem_singleton_iff,
        mem_Icc, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨p.2, h2, ⟨h1, by linarith [hr _ h2], by linarith [hr _ h2]⟩, rfl⟩
      · rintro ⟨a, ha, ⟨h1, -⟩, rfl⟩
        exact ⟨h1, ha⟩
    rw [e]
    exact A.isCompact_biUnion fun a ha =>
      (hSr a ha).inter_right (isClosed_singleton.preimage continuous_snd)
  obtain ⟨w, N, hw, hws, hNo, hKN, hNd, hwN⟩ := u.exists_tangent_field hK hreg
  obtain ⟨Φ, hΦc, hΦ0, hΦa, h2, hΦ, hdiffeo⟩ := exists_diffeomorph_flow hw hws
  obtain ⟨T, W, hTo, hWo, h0T, hKW, hTW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hK (hNo.preimage hΦc)
    (by rintro ⟨t, p⟩ ⟨rfl, hp⟩; simpa [hΦ0] using hKN hp)
  -- levels near those of `A` lie in the tube, and those of `A` are apart
  have hgap : ∀ a ∈ A, ∀ᶠ δ in 𝓝 (0 : ℝ), Icc (-δ) δ ⊆ T ∧
      (∀ x ∈ S, |x.2 - a| ≤ δ → x ∈ W) ∧ ∀ b ∈ A, b ≠ a → 3 * δ < |b - a| := fun a ha => by
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · obtain ⟨ε, hε, hT⟩ := Metric.isOpen_iff.1 hTo 0 (h0T rfl)
      filter_upwards [Iio_mem_nhds hε] with δ hδ t ht
      refine hT ?_
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1, mem_Iio.1 hδ], by linarith [ht.2, mem_Iio.1 hδ]⟩
    · set B := Prod.snd '' ((S ∩ Prod.snd ⁻¹' Icc (a - r a) (a + r a)) \ W)
      have hB : IsClosed B := (((hSr a ha).diff hWo).image continuous_snd).isClosed
      have haB : a ∉ B := by
        rintro ⟨x, ⟨⟨hx, -⟩, hxW⟩, rfl⟩
        exact hxW (hKW ⟨hx, ha⟩)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hB.isOpen_compl a haB
      filter_upwards [Iio_mem_nhds hε, Iio_mem_nhds (hr a ha)] with δ hδ hδr x hx hxa
      by_contra hn
      have hxr := abs_le.1 (hxa.trans (mem_Iio.1 hδr).le)
      exact hball (mem_ball.2 (by rw [Real.dist_eq]; linarith [mem_Iio.1 hδ]))
        ⟨x, ⟨⟨hx, by linarith [hxr.1], by linarith [hxr.2]⟩, hn⟩, rfl⟩
    · refine A.eventually_all.2 fun b _ => ?_
      rcases eq_or_ne b a with rfl | hb
      · exact Eventually.of_forall fun _ h => absurd rfl h
      · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < |b - a| / 3 by
          have := abs_pos.2 (sub_ne_zero.2 hb); linarith)] with δ hδ _
        linarith [mem_Iio.1 hδ]
  obtain ⟨δ, hδ, hδA⟩ := ((eventually_all_finset A).2 hgap |>.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists |>.imp
      fun _ h => And.intro h.2 h.1
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let s : ℝ → ℝ := fun z => ∑ a ∈ A, (a - z) * b ((z - a) / δ)
  have hs : ContDiff ℝ ∞ s := ContDiff.sum fun a _ =>
    (contDiff_const.sub contDiff_id).mul
      (b.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ))
  obtain ⟨L, hL⟩ := hdiffeo s hs
  have hband : ∀ a ∈ A, ∀ z, |z - a| ≤ δ → s z = a - z := fun a ha z hz => by
    simp only [s]
    rw [Finset.sum_eq_single a (fun c hc hca => ?_) fun h => absurd ha h]
    · rw [b.one_of_mem_closedBall, mul_one]
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
      show |z - a| ≤ 1 * δ
      linarith
    · refine mul_eq_zero_of_right _ (b.zero_of_le_dist ?_)
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
      show 2 * δ ≤ |z - c|
      have := (hδA a ha).2.2 c hc hca
      linarith [abs_sub_le c z a, abs_sub_comm z c]
  -- the surface is kept by the flow near the levels
  have hkeep : ∀ a ∈ A, ∀ p : ℂ × ℝ, ∀ t, p ∈ S → |p.2 - a| ≤ δ → |t| ≤ δ → Φ t p ∈ S := by
    intro a ha p t hp hpa ht
    have hmem : ∀ v ∈ Icc (-δ) δ, Φ v p ∈ N := fun v hv =>
      @hTW (v, p) ⟨(hδA a ha).1 hv, (hδA a ha).2.1 p hp hpa⟩
    have hd : ∀ v ∈ Icc (-δ) δ, HasDerivWithinAt (fun v => u.toFun (Φ v p)) 0 (Icc (-δ) δ) v :=
      fun v hv => by
        have hat := (u.contDiffAt (hNd (hmem v hv))).differentiableAt (by simp)
        have h := hat.hasFDerivAt.comp_hasDerivAt v
            (hΦ p v)
        rw [hwN _ (hmem v hv)] at h
        exact h.hasDerivWithinAt
    have ht' : t ∈ Icc (-δ) δ := abs_le.1 ht
    have h0' : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
    have hle := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun v _ => by simp) h0' ht'
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hΦ0, (u.mem_iff p (u.subset_dom hp)).1 hp] at hle
    exact (u.mem_iff _ (hNd (hmem t ht'))).2 hle
  have hfix : ∀ a ∈ A, ∀ x, L (x, a) = (x, a) := fun a ha x => by
    rw [hL, hband a ha a (by simpa using hδ.le), sub_self, hΦ0]
  refine ⟨L, δ, hδ, fun p => by rw [hL], hfix, fun a ha x z hz => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨p, hp, e⟩
    rw [hL, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [hband a ha p.2 hz]
    have hh : Φ (a - p.2) p = ((Φ (a - p.2) p).1, a) := Prod.ext rfl (by rw [h2]; ring)
    rw [← hh]
    exact hkeep a ha p _ hp hz (by rwa [abs_sub_comm])
  · refine ⟨Φ (z - a) (x, a), hkeep a ha _ _ h (by simpa using hδ.le) hz, ?_⟩
    have hz' : (Φ (z - a) (x, a)).2 = z := by rw [h2]; ring
    rw [hL, hz', hband a ha z hz, ← hΦa, show a - z + (z - a) = 0 by ring, hΦ0]

end DefiningFunction

end Canon.Alexander

end
