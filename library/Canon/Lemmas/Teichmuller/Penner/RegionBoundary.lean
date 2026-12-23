/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsLens
import Canon.Lemmas.Teichmuller.Penner.RegionLine

/-!
# The boundary of a component over a piece

Let the lifts of the curves of a pants system be lines of the half-plane and let `R` be a
component of the points over the pieces.  A lift that touches `R` lies in the boundary of `R`
and has `R` on one side, and every point outside the closure of `R` lies beyond such a lift.

## Main statements

* `Teichmuller.exists_side_of_mem_frontier`: a boundary lift and the side of `R`.
* `Teichmuller.exists_beyond_of_notMem_closure`: the points outside.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  [Finite κ] [T2Space S] {c : κ → C(Circle, S)}
  (hp : IsUniformization Δ p) (hc : IsPantsSystem c)
  (hline : ∀ (i : κ) (l : C(ℝ, ℍ)), (∀ s, p (l s) = turns (c i) s) → IsLine (range l))
  {R : Set ℍ} (hR : IsOpen R) (hconn : IsPreconnected R)
  (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
  (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i))

include hp hc in
/-- A lift in a cone is a line. -/
theorem isLine_range_of_cone {Φ : ℍ ≃ₜ ℍ} (hΦ : IsConeCoordinate Δ Φ) {i : κ} {l : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = turns (c i) s) {k : ℝ}
    (hk : ∀ z ∈ range l, |(Φ z).re| ≤ k * (Φ z).im) : IsLine (range l) := by
  obtain ⟨Ψ, hΨ, -⟩ :=
    exists_homeomorph_arc_to_axis (exists_isArc_of_cone hp hc hΦ hl hk).1
  exact ⟨Φ.trans Ψ, (image_comp Ψ Φ (range l)).trans hΨ⟩

omit hp hc [Finite κ] [T2Space S] in
/-- A component over the pieces misses every lift. -/
theorem disjoint_range_of_free (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i)) {i : κ} {l : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = turns (c i) s) : Disjoint R (range l) := by
  refine disjoint_left.2 ?_
  rintro _ hu ⟨s, rfl⟩
  exact hfree _ hu (mem_iUnion.2 ⟨i, _, (hl s).symm⟩)

include hp hc in
/-- Near a point of a lift there are no other lifts. -/
theorem exists_nhds_free {i : κ} {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) {z : ℍ}
    (hz : z ∈ range l) : ∃ N ∈ 𝓝 z, ∀ u ∈ N, p u ∈ ⋃ i, range (c i) → u ∈ range l := by
  obtain ⟨K, hK, hKz⟩ := exists_compact_mem_nhds z
  set F := {L : Set ℍ | ∃ (j : κ) (m : C(ℝ, ℍ)), (∀ s, p (m s) = turns (c j) s) ∧ range m = L ∧
    (L ∩ K).Nonempty} \ {range l}
  have hF : F.Finite := (finite_lifts_meeting hp hc hK).sdiff
  have hcl : IsClosed (⋃ L ∈ F, L) := hF.isClosed_biUnion fun L hL => by
    obtain ⟨⟨j, m, hm, rfl, -⟩, -⟩ := hL
    exact isClosed_range_lift hp hc hm
  refine ⟨K ∩ (⋃ L ∈ F, L)ᶜ, inter_mem hKz (hcl.isOpen_compl.mem_nhds fun h => ?_),
    fun u hu hpu => ?_⟩
  · obtain ⟨L, ⟨⟨j, m, hm, rfl, -⟩, hne⟩, hzL⟩ := mem_iUnion₂.1 h
    obtain ⟨t, ht⟩ := hzL
    obtain ⟨s, rfl⟩ := hz
    exact hne (range_eq_of_lift_eq hp hc hm hl ht)
  · obtain ⟨j, m, hm, hum⟩ := exists_lift_of_mem hp hpu
    by_contra hul
    exact hu.2 (mem_iUnion₂.2 ⟨range m,
      ⟨⟨j, m, hm, rfl, u, hum, hu.1⟩, fun e => hul (e ▸ hum)⟩, hum⟩)

include hp hc hline hR hconn hfree hfr

/-- **A boundary lift.** A lift through a boundary point of `R` lies in the boundary, `R` is on
one side of it, and near each of its points that side belongs to `R`. -/
theorem exists_side_of_mem_frontier {i : κ} {l : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = turns (c i) s) (hne : (range l ∩ frontier R).Nonempty) :
    range l ⊆ frontier R ∧ ∃ V W : Set ℍ, IsOpen V ∧ IsOpen W ∧ IsPreconnected V ∧
      IsPreconnected W ∧ Disjoint V W ∧ V ∪ W = (range l)ᶜ ∧ range l ⊆ closure W ∧ R ⊆ V ∧
      beyond (range l) R = W ∧ Disjoint W (closure R) ∧
      ∀ z ∈ range l, ∃ B ∈ 𝓝 z, B ∩ V ⊆ R := by
  obtain ⟨z₀, hz₀l, hz₀⟩ := hne
  have hRne : R.Nonempty := closure_nonempty_iff.1 ⟨z₀, hz₀.1⟩
  have hRl : Disjoint R (range l) := disjoint_range_of_free hfree hl
  obtain ⟨V, W, hV, hW, hVp, hWp, hd, hVW, hlV, hlW, hball, hRV⟩ : ∃ V W : Set ℍ, IsOpen V ∧
      IsOpen W ∧ IsPreconnected V ∧ IsPreconnected W ∧ Disjoint V W ∧ V ∪ W = (range l)ᶜ ∧
      range l ⊆ closure V ∧ range l ⊆ closure W ∧ (∀ z ∈ range l, ∀ N ∈ 𝓝 z, ∃ B ⊆ N,
        B ∈ 𝓝 z ∧ IsPreconnected (B ∩ V) ∧ IsPreconnected (B ∩ W)) ∧ R ⊆ V := by
    obtain ⟨V, W, hV, hW, hVp, hWp, hd, hVW, hlV, hlW, hball⟩ := (hline i l hl).exists_sides
    rcases subset_or_subset_of_sides hV hW hd hVW hconn hRl with h | h
    · exact ⟨V, W, hV, hW, hVp, hWp, hd, hVW, hlV, hlW, hball, h⟩
    · refine ⟨W, V, hW, hV, hWp, hVp, hd.symm, union_comm W V ▸ hVW, hlW, hlV, fun z hz N hN => ?_,
        h⟩
      obtain ⟨B, hB, hBz, h1, h2⟩ := hball z hz N hN
      exact ⟨B, hB, hBz, h2, h1⟩
  have hstep : ∀ z ∈ range l, z ∈ closure R → ∃ B ∈ 𝓝 z, B ∩ V ⊆ R := by
    intro z hz hzR
    obtain ⟨N, hN, hNfree⟩ := exists_nhds_free hp hc hl hz
    obtain ⟨B, hBN, hBz, hBV, -⟩ := hball z hz N hN
    refine ⟨B, hBz, mem_of_isPreconnected hR hfr hBV (fun u hu hpu => ?_) ?_⟩
    · exact (hVW ▸ Or.inl hu.2 : u ∈ (range l)ᶜ) (hNfree u (hBN hu.1) hpu)
    · obtain ⟨u, huB, huR⟩ := mem_closure_iff_nhds.1 hzR B hBz
      exact ⟨u, huR, huB, hRV huR⟩
  -- the set of points of the lift in the closure is open in it
  have hopen : ∀ z ∈ range l, z ∈ closure R → ∀ᶠ u in 𝓝 z, u ∈ range l → u ∈ closure R := by
    intro z hz hzR
    obtain ⟨B, hBz, hBR⟩ := hstep z hz hzR
    filter_upwards [interior_mem_nhds.2 hBz] with u hu hul
    exact closure_mono hBR ((isOpen_interior.inter_closure.trans
      (closure_mono (inter_subset_inter_left _ interior_subset))) ⟨hu, hlV hul⟩)
  have hall : range l ⊆ closure R := by
    intro z hz
    by_contra hzR
    obtain ⟨O, hO, hOe⟩ : ∃ O : Set ℍ, IsOpen O ∧ ∀ u ∈ range l, (u ∈ O ↔ u ∈ closure R) := by
      refine ⟨interior {u | u ∈ range l → u ∈ closure R}, isOpen_interior, fun u hu =>
        ⟨fun h => interior_subset h hu, fun h => mem_interior_iff_mem_nhds.2 (hopen u hu h)⟩⟩
    obtain ⟨u, hu, huO, huc⟩ := (isPreconnected_range l.continuous) O (closure R)ᶜ hO
      isClosed_closure.isOpen_compl (fun u hu => (em (u ∈ closure R)).imp (hOe u hu).2 id)
      ⟨z₀, hz₀l, (hOe z₀ hz₀l).2 hz₀.1⟩ ⟨z, hz, hzR⟩
    exact huc ((hOe u hu).1 huO)
  refine ⟨fun z hz => ⟨hall hz, fun h => disjoint_left.1 hRl (interior_subset h) hz⟩, V, W, hV, hW,
    hVp, hWp, hd, hVW, hlW, hRV, beyond_eq_of_sides hV hW hVp hd hVW hRne hRV, ?_,
    fun z hz => hstep z hz (hall hz)⟩
  exact ((hd.mono_left hRV).symm.closure_right hW)

/-- **The points outside.** A point outside the closure of `R` lies beyond a boundary lift. -/
theorem exists_beyond_of_notMem_closure (hRne : R.Nonempty) {z : ℍ} (hz : z ∉ closure R) :
    ∃ (i : κ) (l : C(ℝ, ℍ)), (∀ s, p (l s) = turns (c i) s) ∧ range l ⊆ frontier R ∧
      z ∈ beyond (range l) R := by
  obtain ⟨r, hr⟩ := hRne
  obtain ⟨γ⟩ := PathConnectedSpace.joined z r
  set f : ℝ → ℍ := fun t => γ.extend t
  have hf : Continuous f := γ.extend.continuous
  set T := Icc (0 : ℝ) 1 ∩ f ⁻¹' closure R
  have hT : IsClosed T := isClosed_Icc.inter (isClosed_closure.preimage hf)
  have hTne : T.Nonempty := ⟨1, right_mem_Icc.2 zero_le_one, by
    simpa [f, γ.extend_one] using subset_closure hr⟩
  have hTb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  set t₀ := sInf T
  have ht₀ : t₀ ∈ T := hT.csInf_mem hTne hTb
  have hpos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀.1.1 fun h => hz ?_
    have := ht₀.2
    rwa [mem_preimage, ← h, show f 0 = z from γ.extend_zero] at this
  have hbefore : ∀ t ∈ Ico 0 t₀, f t ∉ closure R := fun t ht h =>
    (csInf_le hTb ⟨⟨ht.1, ht.2.le.trans ht₀.1.2⟩, h⟩).not_gt ht.2
  have hfr₀ : f t₀ ∈ frontier R := by
    refine ⟨ht₀.2, fun h => ?_⟩
    obtain ⟨t, htR, ht⟩ := (Filter.Eventually.and
      ((hf.tendsto t₀).mono_left nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 h))
      (Ioo_mem_nhdsLT hpos) : ∀ᶠ t in 𝓝[<] t₀, f t ∈ R ∧ t ∈ Ioo 0 t₀).exists
    exact hbefore t ⟨ht.1.le, ht.2⟩ (subset_closure htR)
  obtain ⟨i, l, hl, hlz⟩ := exists_lift_of_mem hp (hfr _ hfr₀)
  obtain ⟨hsub, V, W, hV, hW, -, -, hd, hVW, -, hRV, hbey, -, hloc⟩ :=
    exists_side_of_mem_frontier hp hc hline hR hconn hfree hfr hl ⟨_, hlz, hfr₀⟩
  refine ⟨i, l, hl, hsub, hbey ▸ ?_⟩
  have hA : IsPreconnected (f '' Ico 0 t₀) := isPreconnected_Ico.image _ hf.continuousOn
  have hAl : Disjoint (f '' Ico 0 t₀) (range l) := disjoint_left.2 fun u ⟨t, ht, e⟩ hu =>
    hbefore t ht (e ▸ (hsub hu).1)
  have h0 : z ∈ f '' Ico 0 t₀ := ⟨0, left_mem_Ico.2 hpos, γ.extend_zero⟩
  rcases subset_or_subset_of_sides hV hW hd hVW hA hAl with h | h
  · exfalso
    obtain ⟨B, hB, hBR⟩ := hloc _ hlz
    obtain ⟨t, htB, ht⟩ := (Filter.Eventually.and
      ((hf.tendsto t₀).mono_left nhdsWithin_le_nhds hB)
      (Ioo_mem_nhdsLT hpos) : ∀ᶠ t in 𝓝[<] t₀, f t ∈ B ∧ t ∈ Ioo 0 t₀).exists
    exact hbefore t ⟨ht.1.le, ht.2⟩
      (subset_closure (hBR ⟨htB, h ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩⟩))
  · exact h h0

end Teichmuller
