/-
A chord across the corner of a side, with its lift to the cover.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CornerSector

/-!
# Chords across corners

A small circular arc across the sector of a corner lies in the side, and its points have one
preimage each in the solid torus. So it lifts to the cover as a path from the lift of the first arc
to that of the next one, in the open cover off its ends.

## Main results

* `Manifold3.SeifertIsotopy.IsGraphSide.exists_cornerChord`
-/

open Set Function Topology Filter Metric Port Surface
open scoped unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {S : Type} [TopologicalSpace S] {M : Type*} [TopologicalSpace M]
  {n : ℕ} {j : C(S, M)} {P : Finset S} {c : ZMod n → C(I, S)} {U : Set M}
  {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t : ℤ}

/-- A lift `X` to the cover of the curve `x` of the surface. -/
def IsSideLift (j : C(S, M)) (Φ : C(SolidTorus, M)) {X₀ X₁ : Cover} {x₀ x₁ : S}
    (X : Path X₀ X₁) (x : Path x₀ x₁) : Prop :=
  ∀ s, Φ (coverMap (X s)) = j (x s)

theorem IsSideLift.trans {X₀ X₁ X₂ : Cover} {x₀ x₁ x₂ : S} {X : Path X₀ X₁} {Y : Path X₁ X₂}
    {x : Path x₀ x₁} {y : Path x₁ x₂} (hX : IsSideLift j Φ X x) (hY : IsSideLift j Φ Y y) :
    IsSideLift j Φ (X.trans Y) (x.trans y) := fun s => by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with h
  exacts [hX _, hY _]

/-- A positive point of the ray after a root, in polar coordinates. -/
theorem exp_step_mul (k : ℕ) (u : ℂ) :
    Complex.exp ((((2 * π / k : ℝ)) : ℂ) * Complex.I) * u = u * rayStep k := by
  rw [mul_comm, rayStep]
  congr 2
  push_cast
  ring

namespace IsGraphSide

variable [T2Space M] [T2Space S] [NeZero n] (h : IsGraphSide j P c U Φ b sh q t)
  (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
include h hP hj hends

/-- **The sector of a corner lies in the side near the vertex.** -/
theorem exists_ball_mem_side {e : ℂ → S} {k : ℕ} {l : ℤ} {u : ℂ} (he : IsFan (graph P c) e k)
    (hu : IsCornerSector j c Φ b sh e k l u) :
    ∃ R > 0, ∀ z ∈ sector k u ∩ ball 0 R, j (e z) ∈ U := by
  have hk := he.two_le
  have hec := he.isOpenEmbedding.continuous
  have hvG : e 0 ∈ graph P c := Or.inl (hu.centre_out ▸ (hP.ends _).1)
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.1 (hec.continuousAt.preimage_mem_nhds
    (h.near (e 0) hvG))
  have hoff : ∀ z ∈ sector k u, e z ∉ graph P c := fun z hz hzG =>
    notMem_star_of_mem_sector hk hu.pow_eq hz ((he.mem_iff z).1 hzG)
  refine ⟨R, hR, ?_⟩
  have hpre : IsPreconnected ((fun z => j (e z)) '' (sector k u ∩ ball 0 R)) :=
    ((convex_sector k u).inter (convex_ball _ _)).isPreconnected.image _
      (j.continuous.comp hec).continuousOn
  obtain ⟨z₁, hz₁, hz₁U⟩ : ∃ z₁ ∈ sector k u ∩ ball 0 R, j (e z₁) ∈ U := by
    obtain ⟨O, hO, hOe⟩ := hj.isInducing.isOpen_iff.1
      (he.isOpenEmbedding.isOpenMap _ (isOpen_ball (x := (0 : ℂ)) (ε := R)))
    have := h.neBot_sideTrace hP hj hends (l + sh) 0
    obtain ⟨x, ⟨hxg, hxO⟩, hxT⟩ := Filter.nonempty_of_mem
      (f := 𝓝[sideTrace j Φ] b (l + sh) 0) (inter_mem (inter_mem hu.germs
        (mem_nhdsWithin_of_mem_nhds ((Φ.continuous.comp coverMap.continuous).continuousAt
          |>.preimage_mem_nhds (show O ∈ 𝓝 (Φ (coverMap (b (l + sh) 0))) by
            rw [h.lift, hu.centre_out]
            exact hO.mem_nhds (hOe.ge (mem_image_of_mem e (mem_ball_self hR)))))))
        self_mem_nhdsWithin)
    obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hxg
    obtain ⟨z', hz', he'⟩ : e z ∈ e '' ball 0 R := hOe.le (show j (e z) ∈ O from hzx ▸ hxO)
    rw [he.isOpenEmbedding.injective he'] at hz'
    exact ⟨z, ⟨hz, hz'⟩, hzx ▸ h.image_eq.le (mem_image_of_mem Φ hxT.1)⟩
  intro z hz
  refine hpre.subset_left_of_subset_union h.isOpen isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) ?_ ⟨_, mem_image_of_mem _ hz₁, hz₁U⟩
    (mem_image_of_mem _ hz)
  rintro _ ⟨w, hw, rfl⟩
  by_contra hc
  rw [mem_union, not_or, mem_compl_iff, not_not] at hc
  exact hoff w hw.1 (hRsub hw.2 ⟨hc.2, fun hi => hc.1 (interior_subset hi)⟩)

/-- **A chord across a corner**, with its lift. -/
theorem exists_cornerChord {e : ℂ → S} {k : ℕ} {l : ℤ} {u : ℂ} (he : IsFan (graph P c) e k)
    (hu : IsCornerSector j c Φ b sh e k l u) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s₁ s₀ : I) (γ : Path (c l s₁) (c (l + sh : ℤ) s₀))
      (X : Path (b l s₁) (shift t (b (l + sh) s₀))),
      (1 / 2 : ℝ) < s₁ ∧ s₁ < 1 ∧ 0 < s₀ ∧ (s₀ : ℝ) < 1 / 2 ∧ Injective γ ∧
      IsSideLift j Φ X γ ∧ (∀ s, 0 < s → s < 1 →
        γ s ∈ e '' sector k u ∧ coverMap (X s) ∈ openSolidTorus) ∧
      (∀ s, X s ∈ ball (b l 1) ε) ∧ (∀ s, s₁ ≤ s → b l s ∈ ball (b l 1) ε) ∧
      ∀ s, s ≤ s₀ → shift t (b (l + sh) s) ∈ ball (b l 1) ε := by
  classical
  have hk := he.two_le
  have hk0 : k ≠ 0 := by omega
  have hec := he.isOpenEmbedding.continuous
  have hheP : e 0 ∈ P := hu.centre_out ▸ (hP.ends _).1
  set v := e 0 with hv
  set X₁ := b l 1
  have hjv : Φ (coverMap X₁) = j v := by rw [h.lift, hu.centre_in]
  have hX₁ : X₁ = shift t (b (l + sh) 0) := h.glue l
  -- an open set on which the covering is one to one
  obtain ⟨φ, hφ, hφe⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph X₁.1
  set ψ : OpenPartialHomeomorph Cover SolidTorus :=
    (φ.prod (OpenPartialHomeomorph.refl ClosedDisc)).restrOpen (ball (b l 1) ε) isOpen_ball
  have hψe : ∀ x, ψ x = coverMap x := fun x => by
    show (φ x.1, x.2) = (Circle.exp x.1, x.2)
    rw [hφe]
  have hψ₁ : X₁ ∈ ψ.source := ⟨⟨hφ, mem_univ _⟩, mem_ball_self hε⟩
  -- the other preimages of the vertex
  set C : Finset SolidTorus := ((Finset.univ : Finset (ZMod n)).image fun i =>
    coverMap (b i.cast 0)).erase (coverMap X₁)
  obtain ⟨G, G', hG, hG', hwG, hCG, hGG⟩ : ∃ G G' : Set SolidTorus, IsOpen G ∧ IsOpen G' ∧
      coverMap X₁ ∈ G ∧ ↑C ⊆ G' ∧ Disjoint G G' := by
    obtain ⟨G, G', hG, hG', h1, h2, hd⟩ := SeparatedNhds.of_isCompact_isCompact
      (isCompact_singleton (x := coverMap X₁)) C.finite_toSet.isCompact
      (disjoint_singleton_left.2 fun hw => (Finset.mem_erase.1 (Finset.mem_coe.1 hw)).1 rfl)
    exact ⟨G, G', hG, hG', h1 rfl, h2, hd⟩
  set G₀ : Set SolidTorus := G ∩ ψ.target
  have hG₀ : IsOpen G₀ := hG.inter ψ.open_target
  have hwG₀ : coverMap X₁ ∈ G₀ := ⟨hwG, hψe X₁ ▸ ψ.map_source hψ₁⟩
  set V : Set M := (Φ '' (G₀ ∪ G')ᶜ)ᶜ
  have hV : IsOpen V :=
    ((hG₀.union hG').isClosed_compl.isCompact.image Φ.continuous).isClosed.isOpen_compl
  have hvV : j v ∈ V := by
    rintro ⟨x, hx, hxv⟩
    obtain ⟨i, rfl⟩ := h.fibre_vertex v hheP x hxv
    by_cases hh : coverMap (b i 0) = coverMap X₁
    · exact hx (Or.inl (hh ▸ hwG₀))
    · exact hx (Or.inr (hCG (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hh, Finset.mem_image.2
        ⟨(i : ZMod n), Finset.mem_univ _, h.coverMap_congr (ZMod.intCast_zmod_cast _) 0⟩⟩))))
  -- a disc of the fan
  have hvG : v ∈ graph P c := Or.inl hheP
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.1 (hec.continuousAt.preimage_mem_nhds
    (inter_mem (j.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hvV)) (h.near v hvG)))
  have hoff : ∀ z ∈ sector k u, e z ∉ graph P c := fun z hz hzG =>
    notMem_star_of_mem_sector hk hu.pow_eq hz ((he.mem_iff z).1 hzG)
  have hnorm : ∀ (r θ : ℝ), 0 ≤ r → ‖(r : ℂ) * Complex.exp (θ * Complex.I) * u‖ = r :=
    fun r θ hr => by
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_eq_one_of_pow_eq_one hu.pow_eq hk0, mul_one, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr]
  obtain ⟨R', hR', hsec'⟩ := h.exists_ball_mem_side hP hj hends he hu
  -- the angles of the two rays
  obtain ⟨θ₁, θ₀, hθ, hd, hne, v₁, v₀, hv₁, hv₀, hi, ho⟩ : ∃ θ₁ θ₀ : ℝ,
      (∀ τ : ℝ, 0 < τ → τ < 1 → 0 < (1 - τ) * θ₁ + τ * θ₀ ∧
        (1 - τ) * θ₁ + τ * θ₀ < 2 * π / k) ∧ |θ₀ - θ₁| ≤ π ∧ θ₁ ≠ θ₀ ∧ ∃ v₁ v₀ : ℂ,
      v₁ = Complex.exp (θ₁ * Complex.I) * u ∧ v₀ = Complex.exp (θ₀ * Complex.I) * u ∧
      IsRayEnd e (c l) 1 v₁ ∧ IsRayEnd e (c (l + sh : ℤ)) 0 v₀ := by
    have hpos : 0 < 2 * π / k := by positivity
    rcases hu.rays with ⟨hi, ho⟩ | ⟨hi, ho⟩
    · refine ⟨0, 2 * π / k, fun τ h0 h1 => ?_, by
        rw [sub_zero, abs_of_pos hpos]
        exact step_le_pi hk, hpos.ne, u, u * rayStep k, by simp,
        (exp_step_mul k u).symm, hi, ho⟩
      rw [mul_zero, zero_add]
      exact ⟨mul_pos h0 hpos, mul_lt_of_lt_one_left hpos h1⟩
    · refine ⟨2 * π / k, 0, fun τ h0 h1 => ?_, by
        rw [zero_sub, abs_neg, abs_of_pos hpos]
        exact step_le_pi hk, hpos.ne', u * rayStep k, u,
        (exp_step_mul k u).symm, by simp, hi, ho⟩
      rw [mul_zero, add_zero]
      exact ⟨mul_pos (by linarith) hpos, mul_lt_of_lt_one_left hpos (by linarith)⟩
  -- the ends of the chord
  have hT₁ : ∀ᶠ s in 𝓝 (1 : I), (∀ s', s ≤ s' → b l s' ∈ ψ.source) ∧
      coverMap (b l s) ∈ G₀ ∧ (1 / 2 : ℝ) < s := by
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1
      ((b l).continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hψ₁))
    filter_upwards [ball_mem_nhds (1 : I) hδ,
      (coverMap.continuous.comp (b l).continuous).continuousAt.preimage_mem_nhds
        (hG₀.mem_nhds hwG₀), continuous_subtype_val.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < ((1 : I) : ℝ)))] with s h1 h2 h3
    refine ⟨fun s' hs' => hδs ?_, h2, h3⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_one, abs_sub_lt_iff] at h1 ⊢
    have : (s : ℝ) ≤ s' := hs'
    constructor <;> linarith [h1.1, h1.2, s'.2.2]
  have hT₀ : ∀ᶠ s in 𝓝 (0 : I), (∀ s', s' ≤ s → shift t (b (l + sh) s') ∈ ψ.source) ∧
      (s : ℝ) < 1 / 2 := by
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1
      (((shift t).continuous.comp (b (l + sh)).continuous).continuousAt.preimage_mem_nhds
        (ψ.open_source.mem_nhds (show shift t (b (l + sh) 0) ∈ ψ.source from hX₁ ▸ hψ₁)))
    filter_upwards [ball_mem_nhds (0 : I) hδ, continuous_subtype_val.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by norm_num : ((0 : I) : ℝ) < 1 / 2))] with s h1 h2
    refine ⟨fun s' hs' => hδs ?_, h2⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero] at h1 ⊢
    rw [abs_of_nonneg s'.2.1]
    exact (show (s' : ℝ) ≤ s from hs').trans_lt (lt_of_abs_lt h1)
  obtain ⟨ρ₁, hρ₁, hs₁⟩ := hi.2 _ hT₁
  obtain ⟨ρ₀, hρ₀, hs₀⟩ := ho.2 _ hT₀
  set r := min (min ρ₁ ρ₀) (min R R' / 2)
  have hr : 0 < r := lt_min (lt_min hρ₁ hρ₀) (half_pos (lt_min hR hR'))
  have hrR : r < min R R' := (min_le_right _ _).trans_lt (half_lt_self (lt_min hR hR'))
  obtain ⟨s₁, ⟨hs₁all, hs₁G, hs₁h⟩, hs₁0, hs₁1, hc₁⟩ :=
    hs₁ r ⟨hr, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨s₀, ⟨hs₀all, hs₀h⟩, hs₀0, hs₀1, hc₀⟩ :=
    hs₀ r ⟨hr, (min_le_left _ _).trans (min_le_right _ _)⟩
  -- the chord
  let g : I → ℂ := fun s =>
    (r : ℂ) * Complex.exp (((1 - (s : ℝ)) * θ₁ + (s : ℝ) * θ₀ : ℝ) * Complex.I) * u
  have hg : Continuous g := by fun_prop
  have hgR' : ∀ s, g s ∈ ball (0 : ℂ) (min R R') := fun s => by
    rw [mem_ball_zero_iff, hnorm _ _ hr.le]
    exact hrR
  have hgR : ∀ s, g s ∈ ball (0 : ℂ) R := fun s => ball_subset_ball (min_le_left _ _) (hgR' s)
  have hgin : ∀ s : I, 0 < s → s < 1 → g s ∈ sector k u := fun s h0 h1 =>
    polar_mem_sector hk hu.pow_eq hr (hθ s h0 h1).1 (hθ s h0 h1).2
  have hg0 : c l s₁ = e (g 0) := by
    rw [hc₁, hv₁]
    simp [g, mul_assoc]
  have hg1 : c (l + sh : ℤ) s₀ = e (g 1) := by
    rw [hc₀, hv₀]
    simp [g, mul_assoc]
  let γ : Path (c l s₁) (c (l + sh : ℤ) s₀) :=
    ⟨⟨fun s => e (g s), hec.comp hg⟩, hg0.symm, hg1.symm⟩
  have hγi : Injective γ := fun s s' hss => by
    by_contra hne'
    have he' : g s = g s' := he.isOpenEmbedding.injective hss
    have he'' : Complex.exp ((((1 - (s : ℝ)) * θ₁ + (s : ℝ) * θ₀ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((1 - (s' : ℝ)) * θ₁ + (s' : ℝ) * θ₀ : ℝ) : ℂ) * Complex.I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')
        (mul_right_cancel₀ (ne_zero_of_pow_eq_one hk0 hu.pow_eq) he')
    obtain ⟨i, hi'⟩ := Complex.exp_eq_exp_iff_exists_int.1 he''
    have hi'' := congrArg Complex.im hi'
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
      mul_one, mul_zero, zero_mul, add_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at hi''
    have hss' : |(s : ℝ) - s'| ≤ 1 := abs_le.2 ⟨by linarith [s.2.1, s'.2.2],
      by linarith [s.2.2, s'.2.1]⟩
    have hprod : ((s : ℝ) - s') * (θ₀ - θ₁) = i * (2 * π) := by linear_combination hi''
    have hle : |((i : ℤ) : ℝ) * (2 * π)| ≤ π := by
      rw [← hprod, abs_mul]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hss') hd
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hle
    have hi0 : i = 0 := by
      have h2 : |((i : ℤ) : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at h2
      exact Int.abs_lt_one_iff.1 h2
    rw [hi0, Int.cast_zero, zero_mul, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hprod
    exact hprod.elim (fun hh => hne' (Subtype.ext hh)) fun hh => hne hh.symm
  -- its preimage in the solid torus
  set T : Set SolidTorus := Φ ⁻¹' range fun s => j (γ s)
  have hTc : IsClosed T :=
    ((isCompact_range (j.continuous.comp γ.continuous)).isClosed).preimage Φ.continuous
  have hTG : ∀ w ∈ T, w ∈ G₀ ∪ G' := by
    rintro w ⟨s, hs⟩
    by_contra hw
    exact (hRsub (hgR s)).1 ⟨w, hw, hs.symm⟩
  have hpre : ∀ s, ∃ w, Φ w = j (γ s) ∧ (∀ w', Φ w' = j (γ s) → w' = w) ∧
      (0 < s → s < 1 → w ∈ openSolidTorus) := by
    intro s
    rcases eq_or_ne s 0 with rfl | h0
    · refine ⟨coverMap (b l s₁), by rw [h.lift, γ.source], fun w' hw' => h.fibre_arc l s₁ hs₁0
        hs₁1 w' (hw'.trans (by rw [γ.source])), fun h0 => absurd h0 (lt_irrefl _)⟩
    rcases eq_or_ne s 1 with rfl | h1
    · refine ⟨coverMap (b (l + sh) s₀), by rw [h.lift, γ.target], fun w' hw' =>
        h.fibre_arc _ s₀ hs₀0 hs₀1 w' (hw'.trans (by rw [γ.target])),
        fun _ h1 => absurd h1 (lt_irrefl _)⟩
    have hU : j (γ s) ∈ U := hsec' _ ⟨hgin s (unitInterval.pos_iff_ne_zero.2 h0)
      (unitInterval.lt_one_iff_ne_one.2 h1), ball_subset_ball (min_le_right _ _) (hgR' s)⟩
    obtain ⟨w, hw, hws⟩ := h.image_eq.ge hU
    refine ⟨w, hws, fun w' hw' => ?_, fun _ _ => hw⟩
    have hw'o : w' ∈ openSolidTorus := by_contra fun hh => h.boundary_notMem _ hh (hw' ▸ hU)
    exact congrArg Subtype.val (h.isOpenEmbedding.injective
      (a₁ := ⟨w', hw'o⟩) (a₂ := ⟨w, hw⟩) (hw'.trans hws.symm))
  choose w hw hwuniq hwo using hpre
  have hwc : Continuous w := by
    refine continuous_iff_isClosed.2 fun A hA => ?_
    rw [show w ⁻¹' A = (fun s => j (γ s)) ⁻¹' (Φ '' A) from ext fun s =>
      ⟨fun hs => ⟨w s, hs, hw s⟩, fun ⟨a, ha, has⟩ => show w s ∈ A from hwuniq s a has ▸ ha⟩]
    exact ((hA.isCompact.image Φ.continuous).isClosed).preimage (j.continuous.comp γ.continuous)
  have hw₁ : coverMap (b l s₁) = w 0 := hwuniq 0 _ (by rw [h.lift, γ.source])
  have hwG : ∀ s, w s ∈ G₀ := fun s => by
    refine (isPreconnected_range hwc).subset_left_of_subset_union hG₀ hG'
      (hGG.mono_left inter_subset_left) ?_ ⟨w 0, mem_range_self 0, hw₁ ▸ hs₁G⟩ (mem_range_self s)
    rintro _ ⟨s', rfl⟩
    exact hTG _ ⟨s', (hw s').symm⟩
  have hw₀ : coverMap (shift t (b (l + sh) s₀)) = w 1 :=
    hwuniq 1 _ (by rw [coverMap_shift, h.lift, γ.target])
  let X : Path (b l s₁) (shift t (b (l + sh) s₀)) :=
    ⟨⟨fun s => ψ.symm (w s),
      ψ.continuousOn_symm.comp_continuous hwc fun s => (hwG s).2⟩,
      show ψ.symm (w 0) = _ by rw [← hw₁, ← hψe, ψ.left_inv (hs₁all _ le_rfl)],
      show ψ.symm (w 1) = _ by rw [← hw₀, ← hψe, ψ.left_inv (hs₀all _ le_rfl)]⟩
  have hXw : ∀ s, coverMap (X s) = w s := fun s => by
    show coverMap (ψ.symm (w s)) = w s
    rw [← hψe, ψ.right_inv (hwG s).2]
  exact ⟨s₁, s₀, γ, X, hs₁h, hs₁1, hs₀0, hs₀h, hγi, fun s => by rw [hXw, hw],
    fun s h0 h1 => ⟨mem_image_of_mem e (hgin s h0 h1), hXw s ▸ hwo s h0 h1⟩,
    fun s => (ψ.map_target (hwG s).2).2, fun s hs => (hs₁all s hs).2, fun s hs => (hs₀all s hs).2⟩

end IsGraphSide

end Manifold3.SeifertIsotopy

end
