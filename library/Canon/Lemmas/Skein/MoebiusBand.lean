/-
An embedded Möbius band is not a framed link.
-/
import Canon.Lemmas.Skein.BandTransition

/-!
# Möbius bands are not framed links

A framed link is a union of annuli.  An embedded Möbius band is not one, because its edge is
connected: the edge points of a surface do not depend on the parametrisation, and the two edges of
an annulus are disjoint.

## Main results

* `Skein.abs_snd_lt_one_of_eventually`: if one immersed band lies in a second one near a point,
  the point is not on the edge of the second.
* `Skein.FramedLink.coe_ne_image_of_halfTwist`: no framed link is an embedded band that closes up
  with half a twist.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Interior points are intrinsic.**  Let `f` and `g` be smooth maps of the plane with
`f p₀ = g q₀`, immersions at these points.  If all points `f p` near `f p₀` are of the form `g q`
with `q` near `q₀` in the strip `|t| ≤ 1`, then `q₀` is not on the edge of the strip. -/
theorem abs_snd_lt_one_of_eventually [IsManifold I ∞ M] {f g : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) {p₀ q₀ : ℝ × ℝ}
    (h0 : f p₀ = g q₀) (hfi : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p₀))
    (hgi : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g q₀))
    (h : ∀ N ∈ 𝓝 q₀, ∀ᶠ p in 𝓝 p₀, ∃ q ∈ N, |q.2| ≤ 1 ∧ g q = f p) : |q₀.2| < 1 := by
  obtain ⟨θ, hθ, hθ0, N, hN, hθN⟩ := exists_contDiffAt_transition hf hg h0 hgi
  have hev : ∀ᶠ p in 𝓝 p₀, |(θ p).2| ≤ 1 ∧ g (θ p) = f p := by
    filter_upwards [h N hN] with p ⟨q, hqN, hq, hqp⟩
    rw [hθN p q hqN hqp]
    exact ⟨hq, hqp⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f p₀ = x₀ := ⟨_, rfl⟩
  have hsrc : f p₀ ∈ (extChartAt I x₀).source := hx₀ ▸ mem_extChartAt_source (I := I) x₀
  have hsrc' : g q₀ ∈ (extChartAt I x₀).source := h0 ▸ hsrc
  have hdg : DifferentiableAt ℝ (extChartAt I x₀ ∘ g) (θ p₀) := by
    rw [hθ0]
    exact ((contDiffOn_extChartAt_comp hg x₀).contDiffAt
      ((isOpen_preimage_extChartAt_source hg.continuous x₀).mem_nhds hsrc')).differentiableAt
      (by simp)
  have hdθ : DifferentiableAt ℝ θ p₀ := hθ.differentiableAt (by simp)
  have heq : (extChartAt I x₀ ∘ g) ∘ θ =ᶠ[𝓝 p₀] extChartAt I x₀ ∘ f := by
    filter_upwards [hev] with p hp
    simp only [Function.comp_apply, hp.2]
  have hinj := (injective_mfderiv_iff_fderiv_extChartAt_comp hf x₀ hsrc).1 hfi
  rw [← heq.fderiv_eq, fderiv_comp p₀ hdg hdθ, ContinuousLinearMap.coe_comp] at hinj
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_of_injective _ (Function.Injective.of_comp hinj)
  have hmap := (hθ.hasStrictFDerivAt' (hA ▸ hdθ.hasFDerivAt) (by simp)).map_nhds_eq_of_equiv
  have hS : {q : ℝ × ℝ | |q.2| ≤ 1} ∈ 𝓝 q₀ := by
    rw [← hθ0, ← hmap, Filter.mem_map]
    exact hev.mono fun p hp => hp.1
  have hline : Icc (-1 : ℝ) 1 ∈ 𝓝 q₀.2 := by
    have hc : ContinuousAt (fun t : ℝ => (q₀.1, t)) q₀.2 := by fun_prop
    filter_upwards [hc.preimage_mem_nhds hS] with t ht using abs_le.1 ht
  exact abs_lt.2 (Icc_mem_nhds_iff.1 hline)

section HalfTwist

variable {X : Type*} {m : ℝ × ℝ → X}

/-- A band that closes up with half a twist, after any number of turns. -/
theorem apply_add_int_of_halfTwist (htwist : ∀ s t, m (s + 1, t) = m (s, -t)) (k : ℤ) (s t : ℝ) :
    m (s + k, t) = m (s, (-1) ^ k * t) := by
  induction k generalizing s t with
  | zero => simp
  | succ k ih =>
    have h1 := ih s (-t)
    push_cast at h1 ⊢
    rw [← add_assoc, htwist, h1, zpow_add_one₀ (by norm_num)]
    ring_nf
  | pred k ih =>
    have h1 := htwist (s + (-(k : ℤ) - 1 : ℤ)) (-t)
    have h2 := ih s (-t)
    rw [neg_neg] at h1
    rw [← h1, zpow_sub_one₀ (by norm_num)]
    push_cast at h2 ⊢
    rw [show s + (-(k : ℝ) - 1) + 1 = s + -(k : ℝ) by ring, h2]
    ring_nf

/-- Every point of an embedded Möbius band near `m q₀` has parameters near `q₀`. -/
theorem exists_nhds_of_halfTwist [TopologicalSpace X] [T2Space X] (hm : Continuous m)
    (htwist : ∀ s t, m (s + 1, t) = m (s, -t))
    (hinj : ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → m (s, t) = m (s', t') →
      ∃ k : ℤ, s' = s + k ∧ t' = (-1) ^ k * t)
    {q₀ : ℝ × ℝ} (hq₀ : |q₀.2| ≤ 1) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 q₀) :
    ∃ V ∈ 𝓝 (m q₀), ∀ x ∈ V, x ∈ m '' (univ ×ˢ Icc (-1) 1) → ∃ q ∈ N, |q.2| ≤ 1 ∧ m q = x := by
  set K : Set (ℝ × ℝ) := (Icc (q₀.1 - 1 / 2) (q₀.1 + 1 / 2) ×ˢ Icc (-1) 1) \ interior N with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).diff isOpen_interior
  refine ⟨(m '' K)ᶜ, (hKc.image hm).isClosed.isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨q, ⟨⟨hq1, hq2⟩, hqN⟩, hq⟩
    obtain ⟨k, hk, hk'⟩ := hinj q₀.1 q₀.2 q.1 q.2 hq₀ (abs_le.2 hq2) hq.symm
    obtain rfl : k = 0 := by
      have h1 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hq1.1, hq1.2]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    have : q = q₀ := Prod.ext (by simpa using hk) (by simpa using hk')
    exact hqN (this ▸ mem_interior_iff_mem_nhds.2 hN)
  · rintro x hx ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    set k : ℤ := round (s - q₀.1) with hk
    have hr := abs_le.1 (abs_sub_round (s - q₀.1))
    have hq : m (s - k, (-1) ^ k * t) = m (s, t) := by
      rw [← apply_add_int_of_halfTwist htwist k (s - k) t, sub_add_cancel]
    have ht' : |(-1 : ℝ) ^ k * t| ≤ 1 := by
      rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      exact abs_le.2 ht
    refine ⟨_, ?_, ht', hq⟩
    by_contra hnN
    exact hx ⟨_, ⟨⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, abs_le.1 ht'⟩,
      fun h => hnN (interior_subset h)⟩, hq⟩

end HalfTwist

/-- **A Möbius band is not a framed link.**  Let `m` be a smooth map of the plane into a manifold
with `m (s + 1, t) = m (s, -t)`, an immersion on the strip `|t| ≤ 1`, on which it has no double
points but those.  The image of the strip, a smoothly embedded Möbius band, is not a framed
link. -/
theorem FramedLink.coe_ne_image_of_halfTwist {m : ℝ × ℝ → M} (hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ m)
    (htwist : ∀ s t, m (s + 1, t) = m (s, -t))
    (himm : ∀ s t, |t| ≤ 1 → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I m (s, t)))
    (hinj : ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → m (s, t) = m (s', t') →
      ∃ k : ℤ, s' = s + k ∧ t' = (-1) ^ k * t) (L : FramedLink I M) :
    (L : Set M) ≠ m '' (univ ×ˢ Icc (-1) 1) := by
  intro hL
  have := L.isManifold
  have := L.t2Space
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hS : bandSet b = m '' (univ ×ˢ Icc (-1) 1) := hLb.symm.trans hL
  -- The surface is connected, so there is one band.
  have hconn : ConnectedSpace (bandSet b) := isConnected_iff_connectedSpace.1 (by
    rw [hS]
    exact (isConnected_univ.prod (isConnected_Icc (by norm_num))).image _
      hm.continuous.continuousOn)
  obtain rfl : n = 1 := by
    rw [← hb.card_connectedComponents, Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, inferInstance⟩
  rw [bandSet_eq_iUnion, iUnion_eq_const fun i => congrArg (band b) (Subsingleton.elim i 0)] at hS
  -- An edge point of either parametrisation is an edge point of the other.
  have hopen {p : ℝ × ℝ} (hp : |p.2| < 1) : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.2| < 1 :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hp
  have hedge {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : b 0 (s, t) = m (s', t')) :
      |t| = 1 ↔ |t'| = 1 := by
    constructor <;> intro h1 <;> by_contra hne
    · refine h1.not_lt (abs_snd_lt_one_of_eventually (q₀ := (s, t)) hm (hb.1 0) h.symm
        (himm s' t' ht') (hb.2.2.1 0 s t ht) fun N hN => ?_)
      obtain ⟨V, hV, hVN⟩ := hb.exists_nhds_forall_exists 0 (p₀ := (s, t)) ht hN
      filter_upwards [hm.continuous.continuousAt.preimage_mem_nhds (h ▸ hV),
        hopen (p := (s', t')) (ht'.lt_of_ne hne)] with p hpV hp
      exact hVN _ hpV (hS ▸ ⟨p, ⟨mem_univ _, abs_le.1 hp.le⟩, rfl⟩)
    · refine h1.not_lt (abs_snd_lt_one_of_eventually (q₀ := (s', t')) (hb.1 0) hm h
        (hb.2.2.1 0 s t ht) (himm s' t' ht') fun N hN => ?_)
      obtain ⟨V, hV, hVN⟩ := exists_nhds_of_halfTwist (q₀ := (s', t')) hm.continuous htwist hinj
        ht' hN
      filter_upwards [(hb.continuous 0).continuousAt.preimage_mem_nhds (h ▸ hV),
        hopen (p := (s, t)) (ht.lt_of_ne hne)] with p hpV hp
      exact hVN _ hpV (hS ▸ ⟨p, ⟨mem_univ _, abs_le.1 hp.le⟩, rfl⟩)
  -- The edge of the Möbius band is connected, the edge of the annulus is not.
  have hcl (c : ℝ) : IsClosed (b 0 '' (Icc 0 1 ×ˢ {c})) :=
    ((isCompact_Icc.prod isCompact_singleton).image (hb.continuous 0)).isClosed
  have hmem (s c : ℝ) : b 0 (s, c) ∈ b 0 '' (Icc 0 1 ×ˢ {c}) := by
    refine ⟨(Int.fract s, c), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩, ?_⟩
    rw [← hb.apply_add_int 0 _ c ⌊s⌋, Int.fract_add_floor]
  have hne {c : ℝ} (hc : |c| = 1) :
      (m '' (univ ×ˢ {1}) ∩ b 0 '' (Icc 0 1 ×ˢ {c})).Nonempty := by
    obtain ⟨⟨s, t⟩, ⟨-, ht⟩, h⟩ : b 0 (0, c) ∈ m '' (univ ×ˢ Icc (-1) 1) :=
      hS ▸ ⟨(0, c), ⟨mem_univ _, abs_le.1 hc.le⟩, rfl⟩
    refine ⟨b 0 (0, c), ?_, hmem 0 c⟩
    rcases (abs_eq one_pos.le).1 ((hedge hc.le (abs_le.2 ht) h.symm).1 hc) with rfl | rfl
    · exact ⟨(s, 1), ⟨mem_univ _, rfl⟩, h⟩
    · exact ⟨(s + 1, 1), ⟨mem_univ _, rfl⟩, (htwist s 1).trans h⟩
  have hE : IsPreconnected (m '' (univ ×ˢ {1})) :=
    (isPreconnected_univ.prod isPreconnected_singleton).image _ hm.continuous.continuousOn
  obtain ⟨_, -, ⟨⟨s, t⟩, ⟨-, rfl⟩, rfl⟩, ⟨s', t'⟩, ⟨-, rfl⟩, h⟩ :=
    isPreconnected_closed_iff.1 hE _ _ (hcl 1) (hcl (-1)) (by
      rintro _ ⟨⟨s', _⟩, ⟨-, rfl⟩, rfl⟩
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, h⟩ : m (s', 1) ∈ band b 0 :=
        hS ▸ ⟨(s', 1), ⟨mem_univ _, by norm_num⟩, rfl⟩
      rw [← h]
      rcases (abs_eq one_pos.le).1 ((hedge (abs_le.2 ht) (by simp) h).2 (by simp)) with rfl | rfl
      · exact Or.inl (hmem s 1)
      · exact Or.inr (hmem s (-1))) (hne (by simp)) (hne (by simp))
  have h1 := congrArg (bandHeight b 0) h
  rw [hb.bandHeight_apply 0 (by simp), hb.bandHeight_apply 0 (by simp)] at h1
  norm_num at h1

end Skein
