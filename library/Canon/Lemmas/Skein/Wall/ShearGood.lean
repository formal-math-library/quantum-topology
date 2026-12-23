/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CupDefs
import Canon.Lemmas.Skein.Wall.GermDiffeo
import Canon.Lemmas.Skein.Wall.Tangency
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.WallComponents
import Canon.Lemmas.Skein.Wall.WallGap

/-!
# Good position of a sheared germ

A shear of `ℝ³` along the first coordinate, implanted through a wall chart, moves the points of
the thickened surface across the wall without changing their heights.  This file shows that the
cores of the image of a germ of a tangle under such a map are in good position with respect to
the wall, when the map moves only one strand of the cores, the first coordinate of the sheared
strand has only simple zeros, and the rest of the cores is in good position away from the
heights of the strand.

* `Skein.KRel.IsWallChart.isCoreGood_comp_of_xShear`: good position of a sheared germ.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {n m : ℕ}

/-- **Good position of a sheared germ.**  Let `Ξ` be a map of the thickened surface which, in
the wall chart `ψ`, is the shear along the first coordinate with the profile `g`, and which
fixes the points outside the image of the compact set `K`.  Let `(c, a)` be a germ of a tangle, and
`[s₁, s₂]` an arc of parameters of the component `k`, the *strand*, such that

* `hiso`: the points of the cores in the image of `K` are points of the strand;
* `hsrc`: the strand lies over the chart;
* `htr`, `hht`: off the strand the cores cross the wall transversally and their wall points
  over one component of the wall have distinct heights;
* `hgap`: no wall point off the strand, over the component of the wall through the chart, has
  the height of a point of the strand;
* `hzero`: the first coordinate of the sheared strand has only simple zeros;
* `hinj`: the height is injective along the strand.

Then the cores of the sheared germ are in good position. -/
theorem IsWallChart.isCoreGood_comp_of_xShear [T2Space S] (hψ : IsWallChart o W e ψ)
    {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I X c a) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (Ξ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hΞ : ∀ q, Ξ (ψ q) = ψ (xShear g q)) (hΞK : ∀ x, x ∉ ψ '' K → Ξ x = x)
    (hfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → Ξ x = x)
    {k : Fin n ⊕ Fin m} {s₁ s₂ : ℝ}
    (hI : Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k))
    (hiso : ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k', core c a k' s' ∈ ψ '' K →
      ∃ s ∈ Icc s₁ s₂, SameParam k' k s' s)
    (hsrc : ∀ s ∈ Icc s₁ s₂, (core c a k s).1 ∈ e.source)
    (htr : ∀ e' ψ', IsWallChart o W e' ψ' → ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k',
      (core c a k' s').1 ∈ e'.source → e' (core c a k' s').1 0 = 0 →
      (¬∃ s ∈ Icc s₁ s₂, SameParam k' k s' s) →
      deriv (fun t => e' (core c a k' t).1 0) s' ≠ 0)
    (hht : ∀ k' k'', ∀ s' ∈ coreDom (n := n) (m := m) k',
      ∀ s'' ∈ coreDom (n := n) (m := m) k'', (core c a k' s').1 ∈ W → (core c a k'' s'').1 ∈ W →
      (¬∃ s ∈ Icc s₁ s₂, SameParam k' k s' s) → (¬∃ s ∈ Icc s₁ s₂, SameParam k'' k s'' s) →
      connectedComponentIn W (core c a k' s').1 = connectedComponentIn W (core c a k'' s'').1 →
      (core c a k' s').2 = (core c a k'' s'').2 → SameParam k' k'' s' s'')
    (hgap : ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k', (core c a k' s').1 ∈ W →
      (¬∃ s ∈ Icc s₁ s₂, SameParam k' k s' s) →
      connectedComponentIn W (core c a k' s').1 = connectedComponentIn W (e.symm 0) →
      ∀ s ∈ Icc s₁ s₂, (core c a k' s').2 ≠ (core c a k s).2)
    (hzero : ∀ s ∈ Icc s₁ s₂, g (Fibred.fibreInv ψ (core c a k s)) = 0 →
      deriv (fun t => g (Fibred.fibreInv ψ (core c a k t))) s ≠ 0)
    (hinj : InjOn (fun s => (core c a k s).2) (Icc s₁ s₂)) :
    IsCoreGood o W (fun i q => Ξ (c i q)) fun j q => Ξ (a j q) := by
  have hF := hψ.isFibreChart
  have hg' : IsTangleGerm I X (fun i q => Ξ (c i q)) (fun j q => Ξ (a j q)) :=
    hg.comp_diffeomorph Ξ hfix
  have hcore : ∀ k' t, core (fun i q => Ξ (c i q)) (fun j q => Ξ (a j q)) k' t =
      Ξ (core c a k' t) := core_comp Ξ c a
  have hKc : IsClosed (ψ '' K) := (hK.image hF.contMDiff.continuous).isClosed
  -- the map `Ξ` does not change heights
  have hheight : ∀ x : S × ℝ, (Ξ x).2 = x.2 := by
    intro x
    by_cases hx : x ∈ ψ '' K
    · obtain ⟨q, -, rfl⟩ := hx
      rw [hΞ, hψ.height, hψ.height]
      simp
    · rw [hΞK x hx]
  -- over the chart, `Ξ` is the shear
  have hchart : ∀ x : S × ℝ, x.1 ∈ e.source →
      (Ξ x).1 ∈ e.source ∧ e (Ξ x).1 0 = g (Fibred.fibreInv ψ x) := by
    intro x hx
    have hx' : Ξ x = ψ (xShear g (Fibred.fibreInv ψ x)) := by
      rw [← hΞ, hF.apply_fibreInv (hψ.mem_range_iff.2 hx)]
    have hsrc' : (ψ (xShear g (Fibred.fibreInv ψ x))).1 ∈ e.source :=
      hψ.mem_range_iff.1 (mem_range_self _)
    rw [hx']
    refine ⟨hsrc', ?_⟩
    rw [hψ.chart_fst_apply_zero hsrc', hF.fibreInv_apply]
    simp
  -- off the strand, `Ξ` is the identity near the core
  have hoff : ∀ k', ∀ s' ∈ coreDom (n := n) (m := m) k',
      (¬∃ s ∈ Icc s₁ s₂, SameParam k' k s' s) → core c a k' s' ∉ ψ '' K :=
    fun k' s' hs' hn hmem => hn (hiso k' s' hs' hmem)
  have hdom : ∀ s ∈ Icc s₁ s₂, s ∈ coreDom (n := n) (m := m) k := fun s hs =>
    interior_subset (hI hs)
  -- transversality along the strand
  have key : ∀ e' ψ', IsWallChart o W e' ψ' → ∀ s ∈ Icc s₁ s₂,
      (Ξ (core c a k s)).1 ∈ e'.source → e' (Ξ (core c a k s)).1 0 = 0 →
      deriv (fun t => e' (Ξ (core c a k t)).1 0) s ≠ 0 := by
    intro e' ψ' hψ' s hs hsrc' h0'
    obtain ⟨hsrcΞ, hval⟩ := hchart _ (hsrc s hs)
    have hW : (Ξ (core c a k s)).1 ∈ W := (hψ'.mem_wall_iff _ hsrc').2 h0'
    have h0 : e (Ξ (core c a k s)).1 0 = 0 := (hψ.mem_wall_iff _ hsrcΞ).1 hW
    have hcont : ContinuousAt (core c a k) s :=
      (hψ.contMDiffAt_core hg (hdom s hs) (hsrc s hs)).continuousAt
    have hev : ∀ᶠ t in 𝓝 s, (core c a k t).1 ∈ e.source :=
      (continuous_fst.continuousAt.comp hcont).eventually (e.open_source.mem_nhds (hsrc s hs))
    have heq : (fun t => e (Ξ (core c a k t)).1 0) =ᶠ[𝓝 s]
        fun t => g (Fibred.fibreInv ψ (core c a k t)) := by
      filter_upwards [hev] with t ht
      exact (hchart _ ht).2
    have hd : deriv (fun t => e (Ξ (core c a k t)).1 0) s ≠ 0 := by
      rw [heq.deriv_eq]
      exact hzero s hs (hval ▸ h0)
    have := hψ.deriv_ne_zero_of_deriv_ne_zero hψ' hg' (k := k) (s := s) (hdom s hs)
      (by rw [hcore]; exact hsrcΞ) (by rw [hcore]; exact hsrc') (by rw [hcore]; exact h0)
      (by simpa only [hcore] using hd)
    simpa only [hcore] using this
  refine ⟨fun e' ψ' hψ' k' s' hs' hsrc' h0' => ?_,
    fun k' k'' s' hs' s'' hs'' hW' hW'' hcc hh => ?_⟩
  · simp only [hcore] at hsrc' h0' ⊢
    by_cases hstr : ∃ s ∈ Icc s₁ s₂, SameParam k' k s' s
    · obtain ⟨s, hs, rfl, rfl | ⟨hk, z, rfl⟩⟩ := hstr
      · exact key e' ψ' hψ' s' hs hsrc' h0'
      · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
        have hper : Function.Periodic (fun s : ℝ => c i (s, 0)) 1 := fun s => hg.closed.2.1 i s 0
        have hz : ∀ t : ℝ, core c a (Sum.inl i) (t + z) = core c a (Sum.inl i) t := fun t => by
          simpa using hper.int_mul z t
        have hF' : (fun t => e' (Ξ (core c a (Sum.inl i) t)).1 0) =
            fun t => e' (Ξ (core c a (Sum.inl i) (t + z))).1 0 := by
          funext t
          rw [hz]
        rw [hF', deriv_comp_add_const (f := fun t => e' (Ξ (core c a (Sum.inl i) t)).1 0)]
        refine key e' ψ' hψ' (s' + z) hs ?_ ?_
        · rw [hz]
          exact hsrc'
        · rw [hz]
          exact h0'
    · have hx := hoff k' s' hs' hstr
      rw [hΞK _ hx] at hsrc' h0'
      have hcont : ContinuousAt (core c a k') s' :=
        (hψ'.contMDiffAt_core hg hs' hsrc').continuousAt
      have heq : (fun t => e' (Ξ (core c a k' t)).1 0) =ᶠ[𝓝 s']
          fun t => e' (core c a k' t).1 0 := by
        filter_upwards [hcont.eventually (hKc.isOpen_compl.mem_nhds hx)] with t ht
        rw [hΞK _ ht]
      rw [heq.deriv_eq]
      exact htr e' ψ' hψ' k' s' hs' hsrc' h0' hstr
  · simp only [hcore] at hW' hW'' hcc hh
    rw [hheight, hheight] at hh
    -- the wall points of the sheared strand lie over the component of the wall of the chart
    have h0src : e.symm 0 ∈ e.source := e.map_target (by rw [hF.target_eq]; exact mem_univ _)
    have h0W : e.symm 0 ∈ W := by
      rw [hψ.mem_wall_iff _ h0src, e.right_inv (by rw [hF.target_eq]; exact mem_univ _)]
      rfl
    have hcomp : ∀ s ∈ Icc s₁ s₂, (Ξ (core c a k s)).1 ∈ W →
        connectedComponentIn W (Ξ (core c a k s)).1 = connectedComponentIn W (e.symm 0) :=
      fun s hs hW => (connectedComponentIn_eq (inter_source_subset_connectedComponentIn
        hF.target_eq hψ.mem_wall_iff h0W h0src ⟨hW, (hchart _ (hsrc s hs)).1⟩)).symm
    by_cases h1 : ∃ s ∈ Icc s₁ s₂, SameParam k' k s' s
    · obtain ⟨s, hs, hsame⟩ := h1
      have e1 : core c a k' s' = core c a k s := hsame.core_eq hg
      rw [e1] at hW' hcc hh
      by_cases h2 : ∃ t ∈ Icc s₁ s₂, SameParam k'' k s'' t
      · obtain ⟨t, ht, hsame'⟩ := h2
        have e2 : core c a k'' s'' = core c a k t := hsame'.core_eq hg
        rw [e2] at hh
        have hst : s = t := hinj hs ht hh
        subst hst
        exact hsame.trans hsame'.symm
      · have hx := hoff k'' s'' hs'' h2
        rw [hΞK _ hx] at hW'' hcc
        exact absurd hh.symm (hgap k'' s'' hs'' hW'' h2 (hcc.symm.trans (hcomp s hs hW')) s hs)
    · have hx := hoff k' s' hs' h1
      rw [hΞK _ hx] at hW' hcc
      by_cases h2 : ∃ t ∈ Icc s₁ s₂, SameParam k'' k s'' t
      · obtain ⟨t, ht, hsame'⟩ := h2
        have e2 : core c a k'' s'' = core c a k t := hsame'.core_eq hg
        rw [e2] at hW'' hcc hh
        exact absurd hh (hgap k' s' hs' hW' h1 (hcc.trans (hcomp t ht hW'')) t ht)
      · have hx' := hoff k'' s'' hs'' h2
        rw [hΞK _ hx'] at hW'' hcc
        exact hht k' k'' s' hs' s'' hs'' hW' hW'' h1 h2 hcc hh

end Skein.KRel
