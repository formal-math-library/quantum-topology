/-
The half-twist number and the value of a regular relative band germ.
-/
import Canon.Lemmas.Skein.Fibred.TwistInvariance
import Canon.Lemmas.Skein.RelFibred.CollarRegular
import Canon.Lemmas.Skein.RelFibred.ShadowDiagram

/-!
# The half-twist number and the value of a relative band germ

Let `p : W → F` be a smoothly fibred map with a section from an oriented three-manifold to a
surface with boundary, and let a relative band germ with ends in standard position be regular.
This file shows that it has a half-twist number (`Skein.RelFibred.IsHalfTwistNumberOn`): its
vertical points are finitely many, none of them lies in a collar, and the sign of each does not
depend on the fibre chart.  If the germ is moreover clean over the zone of its collars it has a
shadow diagram, hence a value (`Skein.RelFibred.IsValueOn`) in the module of link diagrams of
the marked surface.

The twist function of a system of maps of the strip is read along one curve, and near a
parameter in the interior of its window a map of a relative band germ agrees with a smooth map
of the whole plane.  So the facts on the twist function of smooth band germs in two fibre charts
are transferred to systems which near one parameter have such a smooth representative.

## Main results

* `Skein.RelFibred.twistDet_eq_zero_of_eventuallyEq`,
  `Skein.RelFibred.twistSign_eq_of_eventuallyEq`: at a parameter near which the map has a smooth
  representative, being a zero of the twist function and the sign of a vertical point do not
  depend on the fibre chart.
* `Skein.RelFibred.exists_mem_nhds_forall_isVerticalAt_eq_of_eventuallyEq`: near a parameter
  with a smooth representative at which the twist function has at most a simple zero there is
  no other vertical point.
* `Skein.RelFibred.IsRelBandGerm.twistDet_eq_zero`, `Skein.RelFibred.IsRelBandGerm.twistSign_eq`,
  `Skein.RelFibred.IsRelBandGerm.exists_mem_nhds_forall_isVerticalAt_eq`: the same for a
  relative band germ at a parameter in the interior of its window.
* `Skein.RelFibred.IsRegularGermOn.exists_isHalfTwistNumberOn`: regular relative band germs
  have a half-twist number.
* `Skein.RelFibred.IsRegularGermOn.exists_isValueOn`: regular clean relative band germs have a
  value.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Systems with a smooth representative near a parameter -/

section Representative

variable {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M} {N : ℕ} {g : Fin N → ℝ × ℝ → M} {x : Fin N} {σ : ℝ}
  {r : ℝ × ℝ → M}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A map of the strip which agrees with a map of a system near a point of a centre line has
the same transverse germs along the centre line near this point. -/
theorem eventually_eventually_eq_of_eventuallyEq (h : r =ᶠ[𝓝 (σ, 0)] g x) :
    ∀ᶠ s' in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), g x (s', t) = (fun _ : Fin 1 => r) 0 (s', t) := by
  have h' : ∀ᶠ q in 𝓝 σ ×ˢ 𝓝 (0 : ℝ), g x q = r q := by
    rw [← nhds_prod_eq]
    exact h.symm
  exact h'.curry

/-- Being a zero of the twist function does not depend on the fibre chart, at a parameter near
which the map of the system agrees with a smooth map of the plane. -/
theorem twistDet_eq_zero_of_eventuallyEq (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') (hr : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ r)
    (hint : I.IsInteriorPoint (r (σ, 0))) (heq : r =ᶠ[𝓝 (σ, 0)] g x)
    (hsrc : p (g x (σ, 0)) ∈ e.source) (hsrc' : p (g x (σ, 0)) ∈ e'.source)
    (h0 : twistDet p e g x σ = 0) : twistDet p e' g x σ = 0 := by
  have hpt : r (σ, 0) = g x (σ, 0) := heq.self_of_nhds
  have hev := eventually_eventually_eq_of_eventuallyEq heq
  rw [twistDet_eq_of_eventually_eventually_eq (g := fun _ : Fin 1 => r) (i := 0) hev] at h0 ⊢
  rw [← hpt] at hsrc hsrc'
  exact h.twistDet_eq_zero_of_twistDet_eq_zero h' (fun _ => hr) 0 (h.mem_range _ hint hsrc)
    (h'.mem_range _ hint hsrc') h0

/-- The sign of a vertical point with nonzero horizontal velocity of the centre line does not
depend on the fibre chart, at a parameter near which the map of the system agrees with a smooth
map of the plane. -/
theorem twistSign_eq_of_eventuallyEq (h : IsFibreChart o p e ψ) (h' : IsFibreChart o p e' ψ')
    (hr : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ r) (hint : I.IsInteriorPoint (r (σ, 0)))
    (heq : r =ᶠ[𝓝 (σ, 0)] g x) (hsrc : p (g x (σ, 0)) ∈ e.source)
    (hsrc' : p (g x (σ, 0)) ∈ e'.source) (h0 : twistDet p e g x σ = 0)
    (hne : deriv (fun s => e (p (g x (s, 0)))) σ ≠ 0) :
    twistSign p e' ψ' g x σ = twistSign p e ψ g x σ := by
  have hpt : r (σ, 0) = g x (σ, 0) := heq.self_of_nhds
  have hev := eventually_eventually_eq_of_eventuallyEq heq
  have hcore : (fun s => e (p (g x (s, 0)))) =ᶠ[𝓝 σ] fun s => e (p (r (s, 0))) := by
    filter_upwards [hev] with s hs
    rw [hs.self_of_nhds]
  rw [twistDet_eq_of_eventually_eventually_eq (g := fun _ : Fin 1 => r) (i := 0) hev] at h0
  rw [hcore.deriv_eq] at hne
  rw [← hpt] at hsrc hsrc'
  rw [twistSign_eq_of_eventually_eventually_eq (g := fun _ : Fin 1 => r) (i := 0) hev,
    twistSign_eq_of_eventually_eventually_eq (g := fun _ : Fin 1 => r) (i := 0) hev]
  exact h.twistSign_eq h' (fun _ => hr) 0 (h.mem_range _ hint hsrc) (h'.mem_range _ hint hsrc')
    h0 hne

/-- Near a parameter at which the map of a system agrees with a smooth map of the plane whose
centre line lies in the interior, and at which the twist function has at most a simple zero,
there is no other vertical point. -/
theorem exists_mem_nhds_forall_isVerticalAt_eq_of_eventuallyEq (h : IsFibreChart o p e ψ)
    (hr : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ r) (hint : ∀ s, I.IsInteriorPoint (r (s, 0)))
    (heq : r =ᶠ[𝓝 (σ, 0)] g x) (hsrc : p (g x (σ, 0)) ∈ e.source)
    (hsimple : twistDet p e g x σ = 0 → deriv (twistDet p e g x) σ ≠ 0) :
    ∃ U ∈ 𝓝 σ, ∀ s ∈ U, IsVerticalAt o p g x s → s = σ := by
  have hpt : r (σ, 0) = g x (σ, 0) := heq.self_of_nhds
  have hev := eventually_eventually_eq_of_eventuallyEq heq
  rw [← hpt] at hsrc
  have hs : r (σ, 0) ∈ range ψ := h.mem_range _ (hint σ) hsrc
  have hcont : ContinuousAt (fun s : ℝ => r (s, 0)) σ :=
    hr.continuous.continuousAt.comp (by fun_prop)
  have hS : ∀ᶠ s in 𝓝 σ, r (s, 0) ∈ range ψ :=
    hcont.preimage_mem_nhds (h.isOpen_range.mem_nhds hs)
  have hdet : twistDet p e g x =ᶠ[𝓝 σ] twistDet p e (fun _ : Fin 1 => r) 0 := by
    filter_upwards [hev.eventually_nhds] with s hs
    exact twistDet_eq_of_eventually_eventually_eq (g := fun _ : Fin 1 => r) (i := 0) hs
  have hvert : ∀ᶠ s in 𝓝 σ, IsVerticalAt o p g x s →
      twistDet p e (fun _ : Fin 1 => r) 0 s = 0 := by
    filter_upwards [hev.eventually_nhds, hS] with s hs hsψ hv
    obtain ⟨e', ψ', h', hsrc', h0⟩ := (isVerticalAt_iff_of_eventually_eventually_eq
      (g := fun _ : Fin 1 => r) (i := 0) hs).1 hv
    exact h'.twistDet_eq_zero_of_twistDet_eq_zero h (fun _ => hr) 0
      (h'.mem_range _ (hint s) hsrc') hsψ h0
  have hT := h.differentiableAt_twistDet (fun _ : Fin 1 => hr) 0 hs
  by_cases h0 : twistDet p e g x σ = 0
  · have hd : deriv (twistDet p e (fun _ : Fin 1 => r) 0) σ ≠ 0 := by
      rw [← hdet.deriv_eq]
      exact hsimple h0
    have hne := hT.hasDerivAt.eventually_ne (c := 0) hd
    rw [eventually_nhdsWithin_iff] at hne
    refine ⟨_, hvert.and hne, fun s hsU hv => ?_⟩
    by_contra hcon
    exact hsU.2 hcon (hsU.1 hv)
  · rw [hdet.self_of_nhds] at h0
    have hne : ∀ᶠ s in 𝓝 σ, twistDet p e (fun _ : Fin 1 => r) 0 s ≠ 0 :=
      hT.continuousAt.eventually_ne h0
    exact ⟨_, hvert.and hne, fun s hsU hv => absurd (hsU.1 hv) hsU.2⟩

end Representative

/-! ### Relative band germs -/

variable {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [ChartedSpace (EuclideanHalfSpace 2) F] {o : Manifold.Orientation I W} {p : W → F} {s : F → W}
  {k : ℕ} {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {δ : ℝ} {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → W} {x : Fin (n + m)} {σ : ℝ}

namespace IsRelBandGerm

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Being a zero of the twist function of a relative band germ at a parameter in the interior of
its window does not depend on the fibre chart. -/
theorem twistDet_eq_zero (hba : IsRelBandGerm I s χ δ b a) (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') (hσ : window (relPer n m) x ∈ 𝓝 σ)
    (hsrc : p (relGerm b a x (σ, 0)) ∈ e.source) (hsrc' : p (relGerm b a x (σ, 0)) ∈ e'.source)
    (h0 : twistDet p e (relGerm b a) x σ = 0) : twistDet p e' (relGerm b a) x σ = 0 := by
  obtain ⟨r, hr, hint, heq⟩ := hba.exists_contMDiff_eventuallyEq hσ
  exact twistDet_eq_zero_of_eventuallyEq h h' hr (hint σ) heq hsrc hsrc' h0

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The sign of a vertical point of a relative band germ with nonzero horizontal velocity of the
centre line does not depend on the fibre chart. -/
theorem twistSign_eq (hba : IsRelBandGerm I s χ δ b a) (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') (hσ : window (relPer n m) x ∈ 𝓝 σ)
    (hsrc : p (relGerm b a x (σ, 0)) ∈ e.source) (hsrc' : p (relGerm b a x (σ, 0)) ∈ e'.source)
    (h0 : twistDet p e (relGerm b a) x σ = 0)
    (hne : deriv (fun t => e (p (relGerm b a x (t, 0)))) σ ≠ 0) :
    twistSign p e' ψ' (relGerm b a) x σ = twistSign p e ψ (relGerm b a) x σ := by
  obtain ⟨r, hr, hint, heq⟩ := hba.exists_contMDiff_eventuallyEq hσ
  exact twistSign_eq_of_eventuallyEq h h' hr (hint σ) heq hsrc hsrc' h0 hne

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Near a parameter in the interior of its window at which the twist function of a relative
band germ has at most a simple zero there is no other vertical point. -/
theorem exists_mem_nhds_forall_isVerticalAt_eq (hba : IsRelBandGerm I s χ δ b a)
    (h : IsFibreChart o p e ψ) (hσ : window (relPer n m) x ∈ 𝓝 σ)
    (hsrc : p (relGerm b a x (σ, 0)) ∈ e.source)
    (hsimple : twistDet p e (relGerm b a) x σ = 0 →
      deriv (twistDet p e (relGerm b a) x) σ ≠ 0) :
    ∃ U ∈ 𝓝 σ, ∀ t ∈ U, IsVerticalAt o p (relGerm b a) x t → t = σ := by
  obtain ⟨r, hr, hint, heq⟩ := hba.exists_contMDiff_eventuallyEq hσ
  exact exists_mem_nhds_forall_isVerticalAt_eq_of_eventuallyEq h hr hint heq hsrc hsimple

end IsRelBandGerm

/-- **Regular relative band germs have a half-twist number.**  Let `p : W → F` be smoothly
fibred over the surface `F` with a section `s`, let the framed points `ξ i` be in standard
position with respect to the charts `χ i`, and let `b`, `a` be a regular relative band germ with
collars at these charts.  Then its vertical points, each counted once, are finitely many, none
is an end of an arc, and the sign of each does not depend on the fibre chart: the germ has a
half-twist number. -/
theorem IsRegularGermOn.exists_isHalfTwistNumberOn (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hba : IsRelBandGerm I s χ δ b a) (hreg : IsRegularGermOn o p (relGerm b a) (relPer n m)) :
    ∃ h : ℤ, IsHalfTwistNumberOn o p (relGerm b a) (relPer n m) h := by
  classical
  have hδ := hba.isCollared.1
  have hδ' := hba.isCollared.2.1
  -- near every parameter of `[0, 1]` there is at most one vertical point
  have hloc : ∀ x : Fin (n + m), ∀ σ₀ ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 σ₀, ∀ σ ∈ U,
      σ ∈ Icc (0 : ℝ) 1 → IsVerticalAt o p (relGerm b a) x σ → σ = σ₀ := by
    intro x σ₀ hσ₀
    by_cases hint : window (relPer n m) x ∈ 𝓝 σ₀
    · obtain ⟨e, ψ, h, hsrc⟩ := hp.1 _ (hba.isInteriorPoint_relGerm hint)
      obtain ⟨U, hU, hUv⟩ := hba.exists_mem_nhds_forall_isVerticalAt_eq h hint hsrc
        (hreg.2 e ψ h x σ₀ (mem_of_mem_nhds hint) hsrc)
      exact ⟨U, hU, fun σ hσ _ hv => hUv σ hσ hv⟩
    · obtain ⟨hx, h01⟩ := eq_zero_or_eq_one_of_window_notMem_nhds
        (Icc_subset_window (relPer n m) x hσ₀) hint
      rcases h01 with rfl | rfl
      · exact ⟨Iio δ, Iio_mem_nhds hδ, fun σ hσ hσI hv => absurd hv
          (hba.not_isVerticalAt_of_mem_collar hp hps hst hx
            (Or.inl ⟨hσI.1, (mem_Iio.1 hσ).le⟩))⟩
      · exact ⟨Ioi (1 - δ), Ioi_mem_nhds (by linarith), fun σ hσ hσI hv => absurd hv
          (hba.not_isVerticalAt_of_mem_collar hp hps hst hx
            (Or.inr ⟨(mem_Ioi.1 hσ).le, hσI.2⟩))⟩
  -- so the vertical points counted once are finitely many
  have hfin : ∀ x : Fin (n + m),
      {σ : ℝ | σ ∈ Icc (0 : ℝ) 1 ∧ IsVerticalAt o p (relGerm b a) x σ}.Finite := by
    intro x
    choose! U hU hUeq using hloc x
    obtain ⟨t, ht, htU⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).elim_nhds_subcover U hU
    refine t.finite_toSet.subset fun σ hσ => ?_
    obtain ⟨σ₀, hσ₀, hσU⟩ := mem_iUnion₂.1 (htU hσ.1)
    rw [hUeq σ₀ (ht σ₀ hσ₀) σ hσU hσ.1 hσ.2]
    exact hσ₀
  have hV : {x : Fin (n + m) × ℝ | x.2 ∈ countWindow (relPer n m) x.1 ∧
      IsVerticalAt o p (relGerm b a) x.1 x.2}.Finite := by
    refine (finite_iUnion fun x : Fin (n + m) => (hfin x).image fun σ => (x, σ)).subset ?_
    rintro ⟨x, σ⟩ ⟨hσ, hv⟩
    exact mem_iUnion.2 ⟨x, σ, ⟨countWindow_subset_Icc _ _ hσ, hv⟩, rfl⟩
  -- the sign of a vertical point, read in a chosen fibre chart
  set sgn : Fin (n + m) × ℝ → ℤ := fun x =>
    if h : ∃ e ψ, IsFibreChart o p e ψ ∧ p (relGerm b a x.1 (x.2, 0)) ∈ e.source then
      twistSign p h.choose h.choose_spec.choose (relGerm b a) x.1 x.2 else 0 with hsgn
  refine ⟨∑ x ∈ hV.toFinset, sgn x, hV.toFinset, sgn, fun x => ?_, ?_, rfl⟩
  · rw [Set.Finite.mem_toFinset]
    rfl
  intro x hx e' ψ' h' hsrc'
  rw [Set.Finite.mem_toFinset] at hx
  obtain ⟨e₁, ψ₁, h₁, hsrc₁, h0₁⟩ := hx.2
  have hwin : x.2 ∈ window (relPer n m) x.1 :=
    Icc_subset_window _ _ (countWindow_subset_Icc _ _ hx.1)
  have hint := hba.window_mem_nhds_of_mem_source hps hst h₁ hwin hsrc₁
  have hex : ∃ e ψ, IsFibreChart o p e ψ ∧ p (relGerm b a x.1 (x.2, 0)) ∈ e.source :=
    ⟨e₁, ψ₁, h₁, hsrc₁⟩
  obtain ⟨h₀, hsrc₀⟩ := hex.choose_spec.choose_spec
  have h0 : twistDet p hex.choose (relGerm b a) x.1 x.2 = 0 :=
    hba.twistDet_eq_zero h₁ h₀ hint hsrc₁ hsrc₀ h0₁
  have hne : deriv (fun t => hex.choose (p (relGerm b a x.1 (t, 0)))) x.2 ≠ 0 :=
    hreg.1.1 _ _ h₀ x.1 x.2 hwin (mem_univ _) hsrc₀
  rw [hsgn]
  simp only [dif_pos hex]
  exact (hba.twistSign_eq h₀ h' hint hsrc₀ hsrc' h0 hne).symm

/-- **Regular clean relative band germs have a value.**  Let `p : W → F` be smoothly fibred over
the surface `F` with a section `s`, let the framed points `ξ i` be in standard position with
respect to the charts `χ i`, and let `b`, `a` be a relative band germ with collars of size `δ`
at these charts which is regular and is clean over the zone of size `δ`.  Then it has a value in
the module of link diagrams of the surface `F` marked by the boundary points which are not
shadows of the framed points: the class of its shadow diagram times `-A³` to the power half its
half-twist number, rounded down. -/
theorem IsRegularGermOn.exists_isValueOn [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hba : IsRelBandGerm I s χ δ b a) (hclean : IsClean p s χ δ b a)
    (hreg : IsRegularGermOn o p (relGerm b a) (relPer n m)) (R : Type*) [CommRing R] (A : Rˣ)
    (T : Set F → Prop) :
    ∃ x : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}),
      IsValueOn R A T o p (relGerm b a) (relPer n m) x := by
  obtain ⟨D, hD⟩ := hreg.exists_isShadowDiagramOn hp hps hst hba hclean
  obtain ⟨h, hh⟩ := hreg.exists_isHalfTwistNumberOn hp hps hst hba
  exact ⟨_, D, h, hD, hh, rfl⟩

end Skein.RelFibred
