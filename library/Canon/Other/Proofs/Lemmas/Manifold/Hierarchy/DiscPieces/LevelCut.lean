import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.DiscUnion
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.Shell
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapChain
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Cutting off a tube at a level

Near the boundary of a tetrahedron an edge is a family of tubes over the circles at the level `ε`.
While discs are cut off, it consists at the heights up to some `hi` of finished discs below a
height `lo` and of some of the tubes. A swap at a circle at a height between them finishes one more
disc or drops the tube, with all tubes that are in the region, and fewer tubes stay.

## Main definitions

* `Canon.Chartwise.tube`
* `Canon.Chartwise.IsShellPart`

## Main results

* `Canon.Chartwise.IsShellPart.exists_cut`
* `Canon.Chartwise.finite_connectedComponents`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] {ε : ℝ}

/-- The tubes over the components in `A`, up to the height `r`. -/
def tube (G : X × Icc (0 : ℝ) ε → E3) (A : Set (ConnectedComponents X)) (r : ℝ) : Set E3 :=
  G '' {q | ConnectedComponents.mk q.1 ∈ A ∧ (q.2 : ℝ) ≤ r}

/-- In the tetrahedron of `b`, at heights up to `hi`, the zeros of `f` are discs below the height
`lo`, with rims on the boundary, and the tubes over `A`; along these from `lo` on `f` has the signs
of `f₀`. -/
structure IsShellPart (b : AffineBasis (Fin 4) ℝ E3) (G : X × Icc (0 : ℝ) ε → E3) (f f₀ : E3 → ℝ)
    (lo hi : ℝ) (A : Set (ConnectedComponents X)) : Prop where
  exists_discs : ∃ D, IsClosed D ∧ (∀ x ∈ D, baryHeight b x < lo) ∧
    AreDiscs (frontier (convexHull ℝ (range b))) D ∧ Disjoint D (tube G A hi) ∧
    {x | f x = 0} ∩ convexHull ℝ (range b) ∩ {x | baryHeight b x ≤ hi} = D ∪ tube G A hi
  eventually_sign : ∀ x ∈ tube G A hi, lo ≤ baryHeight b x →
    ∀ᶠ y in 𝓝 x, (0 < f y ↔ 0 < f₀ y) ∧ (f y = 0 ↔ f₀ y = 0)

/-- A connected part of the edge off the slab that meets the region of a swap lies in it. -/
theorem IsDiscSwap.subset_of_isPreconnected {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace E3 N] {O : Set N} {f f' : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ s : ℝ}
    {R : Set N}
    (hS : IsDiscSwap O f e τ s f' R) {S : Set N} (hS' : IsPreconnected S)
    (hSf : S ⊆ {x | f x = 0}) (hSs : Disjoint S (e '' slab τ)) (hne : (S ∩ R).Nonempty) :
    S ⊆ R := fun y hy => by_contra fun hyR => by
  set U := {z | ∀ᶠ w in 𝓝 z, f w = 0 → w ∈ R}
  have hmem : ∀ z ∈ S, z ∈ R → z ∈ U := fun z hz hzR =>
    hS.eventually_mem z hzR (hSf hz) (disjoint_left.1 hSs hz)
  obtain ⟨x, hx, hxR⟩ := hne
  obtain ⟨z, hz, hzU, hzR⟩ := hS' U Rᶜ isOpen_setOfPred_eventually_nhds
    hS.isCompact.isClosed.isOpen_compl (fun z hz => (em (z ∈ R)).imp (hmem z hz) id)
    ⟨x, hx, hmem x hx hxR⟩ ⟨y, hy, hyR⟩
  exact hzR (hzU.self_of_nhds (hSf hz))

/-- The base of tubes whose open tubes are open in a locally path connected space has finitely
many components. -/
theorem finite_connectedComponents [CompactSpace X] {Y : Type*} [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] (hε : 0 < ε) {k : X × Ioo (0 : ℝ) ε → Y}
    (hk : IsOpenEmbedding k) : Finite (ConnectedComponents X) := by
  have := hk.locallyPathConnectedSpace
  have : Nonempty (Ioo (0 : ℝ) ε) := ⟨⟨ε / 2, by constructor <;> linarith⟩⟩
  have hq : IsQuotientMap (Prod.fst : X × Ioo (0 : ℝ) ε → X) :=
    isOpenMap_fst.isQuotientMap continuous_fst Prod.fst_surjective
  have := hq.locallyPathConnectedSpace
  have : DiscreteTopology (ConnectedComponents X) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  exact finite_of_compact_of_discrete

variable {G : X × Icc (0 : ℝ) ε → E3} {b : AffineBasis (Fin 4) ℝ E3} {f f₀ : E3 → ℝ}
  {A : Set (ConnectedComponents X)} {lo hi : ℝ}

/-- The tubes are closed. -/
theorem isClosed_tube [CompactSpace X] (hG : Continuous G) {U : Set (ConnectedComponents X)}
    (hU : IsClosed (ConnectedComponents.mk ⁻¹' U : Set X)) (r : ℝ) : IsClosed (tube G U r) :=
  (((hU.preimage continuous_fst).inter
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact.image
      hG).isClosed

/-- A narrower range of heights. -/
theorem IsShellPart.mono (hp : IsShellPart b G f f₀ lo hi A)
    (hht : ∀ q, baryHeight b (G q) = q.2) {lo' hi' : ℝ} (h₁ : lo ≤ lo') (h₂ : hi' ≤ hi)
    (h₃ : lo ≤ hi') : IsShellPart b G f f₀ lo' hi' A := by
  have hsub : tube G A hi' ⊆ tube G A hi := image_mono fun q hq => ⟨hq.1, hq.2.trans h₂⟩
  refine ⟨?_, fun x hx hl => hp.eventually_sign x (hsub hx) (h₁.trans hl)⟩
  obtain ⟨D, hDc, hDlo, hD, hdisj, heq⟩ := hp.exists_discs
  refine ⟨D, hDc, fun x hx => (hDlo x hx).trans_le h₁, hD, hdisj.mono_right hsub,
    Subset.antisymm (fun x hx => ?_) ?_⟩
  · rcases heq.subset ⟨hx.1, le_trans hx.2 h₂⟩ with h | ⟨q, hq, rfl⟩
    · exact .inl h
    · exact .inr ⟨q, ⟨hq.1, hht q ▸ hx.2⟩, rfl⟩
  · rintro x (hx | ⟨q, hq, rfl⟩)
    · exact ⟨(heq.symm.subset (.inl hx)).1, ((hDlo x hx).trans_le h₃).le⟩
    · exact ⟨(heq.symm.subset (.inr (hsub ⟨q, hq, rfl⟩))).1,
        show baryHeight b (G q) ≤ hi' from (hht q).trans_le hq.2⟩

/-- A swap at a circle at a height between finished discs and the top keeps the form of the edge
with fewer tubes. -/
theorem IsShellPart.exists_cut [CompactSpace X] [Finite (ConnectedComponents X)]
    (hp : IsShellPart b G f f₀ lo hi A) (hG : IsEmbedding G)
    (hht : ∀ q, baryHeight b (G q) = q.2) (hlo : 0 < lo) (hhi : hi ≤ ε) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {e : OpenPartialHomeomorph (ℂ × ℝ) E3}
    (he : IsMeridianChart (fun x => σ * f x) e) {m : ℝ}
    (hheight : ∀ p ∈ e.source, baryHeight b (e p) = m + p.2)
    (hint : e.target ⊆ interior (convexHull ℝ (range b))) {τ : ℝ} (hτ : 0 < τ)
    (hsrc : slab (2 * τ) ⊆ e.source) (hm₁ : lo < m - 2 * τ) (hm₂ : m + 2 * τ < hi) {N : Type*}
    [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N] {ψ : OpenPartialHomeomorph E3 N}
    (hψ : convexHull ℝ (range b) ⊆ ψ.source) {F : N → ℝ}
    (hF : F ∘ ψ =ᶠ[𝓝ˢ (convexHull ℝ (range b))] f) {O : Set N} {s : ℝ} {F' : N → ℝ} {RN : Set N}
    (hS : IsDiscSwap O (fun x => σ * F x) (e.trans ψ) τ s F' RN) :
    ∃ lo' hi' A', lo ≤ lo' ∧ lo' < hi' ∧ hi' ≤ hi ∧ lo ≤ hi' ∧ A' ⊂ A ∧
      IsShellPart b G (fun x => σ * F' (ψ x)) f₀ lo' hi' A' := by
  classical
  obtain ⟨D, hDc, hDlo, hD, hdisj, heq⟩ := hp.exists_discs
  set Δ := convexHull ℝ (range b)
  have hΔ : IsClosed Δ := ((finite_range b).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hzero : {x | σ * f x = 0} = {x | f x = 0} := by simp [hσ0]
  have : T1Space (ConnectedComponents X) :=
    ⟨fun x => connectedComponent_eq_singleton x ▸ isClosed_connectedComponent⟩
  have hdiscr : DiscreteTopology (ConnectedComponents X) :=
    inferInstance
  have hpre : ∀ U : Set (ConnectedComponents X),
      IsClosed (ConnectedComponents.mk ⁻¹' U : Set X) := fun U =>
    (isClosed_discrete U).preimage ConnectedComponents.continuous_coe
  have hmem : ∀ q, ConnectedComponents.mk q.1 ∈ A → (q.2 : ℝ) ≤ hi → f (G q) = 0 ∧ G q ∈ Δ :=
    fun q h1 h2 => (heq.symm.subset (.inr ⟨q, ⟨h1, h2⟩, rfl⟩)).1
  have hsub : slab τ ⊆ e.source := fun p hp' => hsrc
    ⟨closedBall_subset_closedBall (by linarith) hp'.1,
      Icc_subset_Icc (by linarith) (by linarith) hp'.2⟩
  have hsrc' : ∀ {u : ℂ} {t : ℝ}, ‖u‖ = 1 → |t| ≤ 2 * τ → (u, t) ∈ e.source := fun hu ht =>
    hsrc ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 ht⟩
  have hcapH : ∀ w ∈ closedBall (0 : ℂ) 1, capMap e τ (-s) w ∈ interior Δ ∧
      baryHeight b (capMap e τ (-s) w) = m - s * handleHeight τ w := fun w hw => by
    have hp' := hsub (mem_slab_of_height hτ (mem_closedBall_zero_iff.1 hw)
      (u := -s) (by rcases hS.side_eq with h | h <;> simp [h]))
    refine ⟨hint (e.map_source hp'), (hheight _ hp').trans ?_⟩
    ring
  -- the swap read in the tetrahedron
  set f' : E3 → ℝ := fun x => F' (ψ x)
  set R : Set E3 := Δ ∩ ψ ⁻¹' RN
  have hRc : IsClosed R :=
    (ψ.continuousOn.mono hψ).preimage_isClosed_of_isClosed hΔ hS.isCompact.isClosed
  have hfF : ∀ x ∈ Δ, F (ψ x) = f x := fun x hx => hF.self_of_nhdsSet hx
  have hsgn : ∀ x ∈ Δ, x ∉ R → (0 < σ * f' x ↔ 0 < f x) ∧ (σ * f' x = 0 ↔ f x = 0) :=
    fun x hx hxR => hfF x hx ▸ hS.sign_iff hσ fun h => hxR ⟨hx, h⟩
  have hslabΔ : e '' slab τ ⊆ Δ := by
    rintro _ ⟨p, hp', rfl⟩
    exact interior_subset (hint (e.map_source (hsub hp')))
  have hRband : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ 2 * τ → (e (u, t) ∈ R ↔ -τ ≤ s * t) :=
    fun u t hu ht => Iff.trans (and_iff_right (interior_subset (hint (e.map_source
      (hsrc ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 ht⟩))))) (hS.mem_band_iff u t hu ht)
  have hRsub : ∀ S ⊆ Δ, IsPreconnected S → S ⊆ {x | σ * f x = 0} → Disjoint S (e '' slab τ) →
      (S ∩ R).Nonempty → S ⊆ R := fun S hSΔ hSc hS0 hSs hSR x hx =>
    ⟨hSΔ hx, hS.subset_of_isPreconnected (hSc.image ψ (ψ.continuousOn.mono (hSΔ.trans hψ)))
      (by rintro _ ⟨y, hy, rfl⟩; exact (congrArg (σ * ·) (hfF y (hSΔ hy))).trans (hS0 hy))
      (disjoint_left.2 (by
        rintro _ ⟨y, hy, rfl⟩ ⟨p, hp', hpy⟩
        exact disjoint_left.1 hSs hy ⟨p, hp',
          ψ.injOn (hψ (hslabΔ (mem_image_of_mem e hp'))) (hψ (hSΔ hy)) hpy⟩))
      (let ⟨y, hy, hyR⟩ := hSR; ⟨ψ y, mem_image_of_mem ψ hy, hyR.2⟩) (mem_image_of_mem ψ hx)⟩
  have hRev : ∀ x ∈ R, σ * f x = 0 → x ∉ e '' slab τ →
      ∀ᶠ y in 𝓝 x, y ∈ Δ → σ * f y = 0 → y ∈ R := fun x hx h0 hxs => by
    have := hS.eventually_mem (ψ x) hx.2 ((congrArg (σ * ·) (hfF x hx.1)).trans h0) (by
      rintro ⟨p, hp', hpx⟩
      exact hxs ⟨p, hp', ψ.injOn (hψ (hslabΔ (mem_image_of_mem e hp'))) (hψ hx.1) hpx⟩)
    filter_upwards [(ψ.continuousAt (hψ hx.1)).eventually this] with y hy hyΔ hy0
    exact ⟨hyΔ, hy ((congrArg (σ * ·) (hfF y hyΔ)).trans hy0)⟩
  have hRcap : R ∩ {x | f' x = 0} = capMap e τ (-s) '' closedBall 0 1 := by
    refine Subset.antisymm (fun x ⟨⟨hxΔ, hxR⟩, hx0⟩ => ?_) ?_
    · obtain ⟨w, hw, hwx⟩ := hS.cap_eq.subset ⟨hxR, hx0⟩
      exact ⟨w, hw, ψ.injOn (hψ (interior_subset (hcapH w hw).1)) (hψ hxΔ) hwx⟩
    · rintro _ ⟨w, hw, rfl⟩
      have := hS.cap_eq.symm.subset (mem_image_of_mem _ hw)
      exact ⟨⟨interior_subset (hcapH w hw).1, this.1⟩, this.2⟩
  -- the band is a part of one tube
  have hband : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| ≤ 2 * τ → ∃ q : X × Icc (0 : ℝ) ε,
      ConnectedComponents.mk q.1 ∈ A ∧ (q.2 : ℝ) = m + t ∧ G q = e (u, t) := by
    intro u t hu ht
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have hh : baryHeight b (e (u, t)) = m + t := hheight _ (hsrc' hu ht)
    have hz : f (e (u, t)) = 0 :=
      (mul_eq_zero.1 ((he.eq_zero_iff _ (hsrc' hu ht)).2 hu)).resolve_left hσ0
    rcases heq.subset ⟨⟨hz, interior_subset (hint (e.map_source (hsrc' hu ht)))⟩,
      show baryHeight b (e (u, t)) ≤ hi by linarith⟩ with h | ⟨q, hq, hqe⟩
    · linarith [hDlo _ h]
    · exact ⟨q, hq.1, by rw [← hht q, hqe, hh], hqe⟩
  choose Q hQA hQt hQe using hband
  have hu1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have ht0 : |(0 : ℝ)| ≤ 2 * τ := by simp [hτ.le]
  set c := ConnectedComponents.mk (Q 1 0 hu1 ht0).1
  have hcA : c ∈ A := hQA 1 0 hu1 ht0
  set S := sphere (0 : ℂ) 1 ×ˢ Icc (-(2 * τ)) (2 * τ)
  let Qf : S → X × Icc (0 : ℝ) ε := fun p =>
    Q p.1.1 p.1.2 (mem_sphere_zero_iff_norm.1 p.2.1) (abs_le.2 p.2.2)
  have hQc : Continuous Qf := hG.continuous_iff.2 <| by
    rw [show G ∘ Qf = fun p : S => e p.1 from funext fun p => hQe _ _ _ _]
    exact e.continuousOn.comp_continuous continuous_subtype_val fun p =>
      hsrc' (mem_sphere_zero_iff_norm.1 p.2.1) (abs_le.2 p.2.2)
  have hQcl : ∀ u t hu ht, ConnectedComponents.mk (Q u t hu ht).1 = c := fun u t hu ht => by
    have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1
      ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).prod isPreconnected_Icc)
    exact PreconnectedSpace.constant inferInstance
      (f := fun p => ConnectedComponents.mk (Qf p).1)
      (ConnectedComponents.continuous_coe.comp (continuous_fst.comp hQc))
      (x := ⟨(u, t), mem_sphere_zero_iff_norm.2 hu, abs_le.1 ht⟩)
      (y := ⟨((1 : ℂ), (0 : ℝ)), mem_sphere_zero_iff_norm.2 hu1, abs_le.1 ht0⟩)
  -- conversely that tube is a band at these heights
  have hline : ∀ x : X, ConnectedComponents.mk x = c → ∀ r : Icc (0 : ℝ) ε, |(r : ℝ) - m| ≤ 2 * τ →
      ∃ u : ℂ, ‖u‖ = 1 ∧ G (x, r) = e (u, (r : ℝ) - m) := by
    intro x hx r hr
    set T : Set X := {y | ∃ u : ℂ, ‖u‖ = 1 ∧ G (y, r) = e (u, (r : ℝ) - m)}
    have hcont : Continuous fun y => G (y, r) := hG.continuous.comp (by fun_prop)
    have hTc : IsClosed T := by
      have h1 : IsCompact ((fun u => e (u, (r : ℝ) - m)) '' sphere 0 1) :=
        (isCompact_sphere _ _).image_of_continuousOn (e.continuousOn.comp (by fun_prop) fun u hu =>
          hsrc' (mem_sphere_zero_iff_norm.1 hu) hr)
      rw [show T = (fun y => G (y, r)) ⁻¹' ((fun u => e (u, (r : ℝ) - m)) '' sphere 0 1) from
        Set.ext fun y => ⟨fun ⟨u, hu, h⟩ => ⟨u, mem_sphere_zero_iff_norm.2 hu, h.symm⟩,
          fun ⟨u, hu, h⟩ => ⟨u, mem_sphere_zero_iff_norm.1 hu, h.symm⟩⟩]
      exact h1.isClosed.preimage hcont
    have hPeq : ConnectedComponents.mk ⁻¹' {c} = connectedComponent x := by
      ext y
      rw [mem_preimage, mem_singleton_iff, ← hx, ConnectedComponents.coe_eq_coe']
    obtain ⟨ht1, ht2⟩ := abs_le.1 hr
    have hq0 := hQt 1 ((r : ℝ) - m) hu1 hr
    set x₁ := (Q 1 ((r : ℝ) - m) hu1 hr).1
    have hx₁ : x₁ ∈ connectedComponent x := hPeq ▸ hQcl 1 _ hu1 hr
    have hx₁T : x₁ ∈ T := ⟨1, hu1, by
      rw [← hQe 1 ((r : ℝ) - m) hu1 hr]
      exact congrArg G (Prod.ext rfl (Subtype.ext (show (r : ℝ) = _ by rw [hq0]; ring)))⟩
    by_contra hno
    obtain ⟨y, hyx, hyT, hy⟩ := isPreconnected_connectedComponent
      ((fun y => G (y, r)) ⁻¹' e.target) Tᶜ (e.open_target.preimage hcont) hTc.isOpen_compl
      (fun y _ => (em (y ∈ T)).imp (fun ⟨u, hu, h⟩ => show G (y, r) ∈ e.target from
        h ▸ e.map_source (hsrc' hu hr)) id)
      ⟨x₁, hx₁, by
        obtain ⟨u, hu, h⟩ := hx₁T
        exact show G (x₁, r) ∈ e.target from h ▸ e.map_source (hsrc' hu hr)⟩
      ⟨x, mem_connectedComponent, fun ⟨u, hu, h⟩ => hno ⟨u, hu, h⟩⟩
    have hz : f (G (y, r)) = 0 := (hmem (y, r) (by
      have : ConnectedComponents.mk y = c := by rwa [← hPeq] at hyx
      rw [this]; exact hcA) (show (r : ℝ) ≤ hi by linarith)).1
    have hp' := e.map_target hyT
    refine hy ⟨(e.symm (G (y, r))).1, (he.eq_zero_iff _ hp').1 ?_, ?_⟩
    · rw [e.right_inv hyT]
      exact mul_eq_zero.2 (.inr hz)
    · have h2 : (e.symm (G (y, r))).2 = (r : ℝ) - m := by
        have := hheight _ hp'
        rw [e.right_inv hyT, hht] at this
        exact eq_sub_of_add_eq' this.symm
      exact (e.right_inv hyT).symm.trans (congrArg e (Prod.ext rfl h2))
  -- zeros of the edge in the slab lie on that tube
  have hslab : ∀ q : X × Icc (0 : ℝ) ε, ConnectedComponents.mk q.1 ∈ A → (q.2 : ℝ) ≤ hi →
      G q ∈ e '' slab τ → ConnectedComponents.mk q.1 = c ∧ |(q.2 : ℝ) - m| ≤ τ := by
    rintro q hqA hqh ⟨⟨u, t⟩, hp', hpq⟩
    have hu : ‖u‖ = 1 := (he.eq_zero_iff _ (hsub hp')).1 (by
      rw [hpq]; exact mul_eq_zero.2 (.inr (hmem q hqA hqh).1))
    have ht : |t| ≤ τ := abs_le.2 hp'.2
    have hq : q = Q u t hu (by linarith) := hG.injective (hpq.symm.trans (hQe _ _ _ _).symm)
    refine ⟨hq ▸ hQcl _ _ _ _, ?_⟩
    rw [hq, hQt, add_sub_cancel_left]
    exact ht
  have hDs : Disjoint D (e '' slab τ) := disjoint_left.2 fun x hx ⟨p, hp', hpx⟩ => by
    have := hheight p (hsub hp')
    rw [hpx] at this
    linarith [hDlo x hx, hp'.2.1]
  -- the old edge at one level in a tube is connected
  have hconn : ∀ (x : X) (I : Set (Icc (0 : ℝ) ε)), IsPreconnected I →
      IsPreconnected (G '' (connectedComponent x ×ˢ I)) := fun x I hI =>
    (isPreconnected_connectedComponent.prod hI).image G hG.continuous.continuousOn
  have hIcc : ∀ P : ℝ → Prop, OrdConnected {t : ℝ | P t} →
      IsPreconnected {r : Icc (0 : ℝ) ε | P r} := fun P hP => by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [show (Subtype.val '' {r : Icc (0 : ℝ) ε | P r}) = Icc 0 ε ∩ {t | P t} from
      Set.ext fun t => ⟨fun ⟨r, hr, h⟩ => h ▸ ⟨r.2, hr⟩, fun h => ⟨⟨t, h.1⟩, h.2, rfl⟩⟩]
    exact (ordConnected_Icc.inter hP).isPreconnected
  set A' := {d | d ∈ A ∧ d ≠ c ∧
    ∀ q : X × Icc (0 : ℝ) ε, ConnectedComponents.mk q.1 = d → (q.2 : ℝ) ≤ hi → G q ∉ R}
  have hA' : A' ⊂ A := ⟨fun d hd => hd.1, fun h => (h hcA).2.1 rfl⟩
  -- a tube not kept is in the region
  have hout : ∀ q : X × Icc (0 : ℝ) ε, ConnectedComponents.mk q.1 ∈ A →
      ConnectedComponents.mk q.1 ≠ c → ConnectedComponents.mk q.1 ∉ A' →
        (q.2 : ℝ) ≤ hi → G q ∈ R := by
    intro q hqA hqc hqA' hqh
    obtain ⟨q', hq', hq'h, hq'R⟩ : ∃ q' : X × Icc (0 : ℝ) ε,
        ConnectedComponents.mk q'.1 = ConnectedComponents.mk q.1 ∧ (q'.2 : ℝ) ≤ hi ∧ G q' ∈ R := by
      by_contra! hne
      exact hqA' ⟨hqA, hqc, fun q' h1 h2 => hne q' h1 h2⟩
    refine hRsub _ (by
        rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
        exact (hmem p (by rwa [ConnectedComponents.coe_eq_coe'.2 hp1]) hp2).2)
      (hconn q.1 {r | (r : ℝ) ≤ hi} (hIcc (· ≤ hi) ordConnected_Iic)) ?_ ?_
      ⟨G q', ⟨q', ⟨ConnectedComponents.coe_eq_coe'.1 hq', hq'h⟩, rfl⟩, hq'R⟩
      ⟨q, ⟨mem_connectedComponent, hqh⟩, rfl⟩
    · rw [hzero]
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      exact (hmem p (by rwa [ConnectedComponents.coe_eq_coe'.2 hp1]) hp2).1
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ hps
      have h1 : ConnectedComponents.mk p.1 = ConnectedComponents.mk q.1 :=
        ConnectedComponents.coe_eq_coe'.2 hp1
      exact hqc (h1 ▸ (hslab p (h1 ▸ hqA) hp2 hps).1)
  -- the tube of the circle below the slab is in the region exactly on the lower side
  have hlow : ∀ q : X × Icc (0 : ℝ) ε, ConnectedComponents.mk q.1 = c → (q.2 : ℝ) < m - τ →
      (G q ∈ R ↔ s = -1) := by
    intro q hq hqm
    set I : Set (Icc (0 : ℝ) ε) := {r | (r : ℝ) < m - τ}
    have hI : IsPreconnected I := hIcc (· < m - τ) ordConnected_Iio
    have hm0 : m - 2 * τ ∈ Icc (0 : ℝ) ε := ⟨by linarith, by linarith⟩
    obtain ⟨u, hu, hue⟩ := hline q.1 hq ⟨m - 2 * τ, hm0⟩ (by
      rw [show m - 2 * τ - m = -(2 * τ) by ring, abs_neg, abs_of_pos (by linarith)])
    have hmid : G (q.1, ⟨m - 2 * τ, hm0⟩) ∈ R ↔ s = -1 := by
      rw [hue]
      refine (hRband u _ hu (by
        simp [show m - 2 * τ - m = -(2 * τ) by ring, abs_of_pos hτ])).trans ?_
      rcases hS.side_eq with rfl | rfl
      · exact iff_of_false (by simp; linarith) (by norm_num)
      · exact iff_of_true (by simp; linarith) rfl
    have hsubS : G '' (connectedComponent q.1 ×ˢ I) ⊆ {x | σ * f x = 0} := by
      rw [hzero]
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      exact (hmem p (by rw [ConnectedComponents.coe_eq_coe'.2 hp1, hq]; exact hcA)
        (by linarith [show (p.2 : ℝ) < m - τ from hp2])).1
    have hsubΔ : G '' (connectedComponent q.1 ×ˢ I) ⊆ Δ := by
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      exact (hmem p (by rw [ConnectedComponents.coe_eq_coe'.2 hp1, hq]; exact hcA)
        (by linarith [show (p.2 : ℝ) < m - τ from hp2])).2
    have hdis : Disjoint (G '' (connectedComponent q.1 ×ˢ I)) (e '' slab τ) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ hps
      have hp2' : (p.2 : ℝ) < m - τ := hp2
      have := abs_le.1 (hslab p (by rw [ConnectedComponents.coe_eq_coe'.2 hp1, hq]; exact hcA)
        (by linarith) hps).2
      linarith
    have hqI : G q ∈ G '' (connectedComponent q.1 ×ˢ I) := ⟨q, ⟨mem_connectedComponent, hqm⟩, rfl⟩
    have hmI : G (q.1, ⟨m - 2 * τ, hm0⟩) ∈ G '' (connectedComponent q.1 ×ˢ I) :=
      ⟨(q.1, ⟨m - 2 * τ, hm0⟩), ⟨mem_connectedComponent, show m - 2 * τ < m - τ by linarith⟩, rfl⟩
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ hmid
    · exact hRsub _ hsubΔ (hconn q.1 I hI) hsubS hdis ⟨_, hqI, h⟩ hmI
    · exact hRsub _ hsubΔ (hconn q.1 I hI) hsubS hdis ⟨_, hmI, h⟩ hqI
  -- the band of the slab is in the region
  have hbandR : ∀ q : X × Icc (0 : ℝ) ε, ConnectedComponents.mk q.1 = c → |(q.2 : ℝ) - m| ≤ τ →
      G q ∈ R := by
    intro q hq hqm
    obtain ⟨u, hu, hue⟩ := hline q.1 hq q.2 (by linarith)
    rw [show q = (q.1, q.2) from rfl, hue]
    refine (hRband u _ hu (by linarith)).2 ?_
    obtain ⟨h1, h2⟩ := abs_le.1 hqm
    rcases hS.side_eq with rfl | rfl <;> linarith
  -- discs off the region
  set D₁ := D \ R
  have hD₁ : IsClopenPart D₁ D := by
    refine ⟨sdiff_subset, isClosed_iff_clusterPt.2 fun x hx => ?_, fun x hx =>
      (hRc.isOpen_compl.eventually_mem hx.2).mono fun y hy hyD => ⟨hyD, hy⟩⟩
    have hxD : x ∈ D := (isClosed_iff_clusterPt.1 hDc) x (hx.mono (principal_mono.2 sdiff_subset))
    refine ⟨hxD, fun hxR => ?_⟩
    have h0 : σ * f x = 0 := mul_eq_zero.2 (.inr (heq.symm.subset (.inl hxD)).1.1)
    obtain ⟨y, hy, hyD, hyR⟩ := (clusterPt_principal_iff.1 hx) _
      (hRev x hxR h0 (disjoint_left.1 hDs hxD))
    exact hyR (hy (heq.symm.subset (.inl hyD)).1.2
      (mul_eq_zero.2 (.inr (heq.symm.subset (.inl hyD)).1.1)))
  have hD₁d : AreDiscs (frontier Δ) D₁ := hD.of_isClopenPart hD₁
  -- the new edge is the old one off the region and the cap
  have hnew : ∀ x, σ * f' x = 0 ∧ x ∈ Δ ↔
      (f x = 0 ∧ x ∈ Δ ∧ x ∉ R) ∨ x ∈ capMap e τ (-s) '' closedBall 0 1 := fun x => by
    constructor
    · rintro ⟨hx0, hxΔ⟩
      by_cases hxR : x ∈ R
      · exact .inr (hRcap.subset ⟨hxR, (mul_eq_zero.1 hx0).resolve_left hσ0⟩)
      · exact .inl ⟨(hsgn x hxΔ hxR).2.1 hx0, hxΔ, hxR⟩
    · rintro (⟨h0, hΔ', hxR⟩ | hx)
      · exact ⟨(hsgn x hΔ' hxR).2.2 h0, hΔ'⟩
      · refine ⟨mul_eq_zero.2 (.inr (hRcap.symm.subset hx).2), ?_⟩
        obtain ⟨w, hw, rfl⟩ := hx
        exact interior_subset (hcapH w hw).1
  have hsign : ∀ r ≤ hi, ∀ x ∈ tube G A' r, lo ≤ baryHeight b x →
      ∀ᶠ y in 𝓝 x, (0 < σ * f' y ↔ 0 < f₀ y) ∧ (σ * f' y = 0 ↔ f₀ y = 0) := by
    rintro r hr _ ⟨q, ⟨hqA, hqr⟩, rfl⟩ hl
    have hqR : G q ∉ R := hqA.2.2 q rfl (hqr.trans hr)
    have hqi : G q ∈ interior Δ := (mem_interior_convexHull_iff_baryHeight_pos b _).2
      ⟨(hmem q hqA.1 (hqr.trans hr)).2, hlo.trans_le hl⟩
    filter_upwards [hp.eventually_sign _ ⟨q, ⟨hqA.1, hqr.trans hr⟩, rfl⟩ hl,
      hRc.isOpen_compl.eventually_mem hqR, isOpen_interior.mem_nhds hqi] with y hy hyR hyi
    have := hsgn y (interior_subset hyi) hyR
    exact ⟨this.1.trans hy.1, this.2.trans hy.2⟩
  have hD₁lo : ∀ x ∈ D₁, baryHeight b x < m := fun x hx => by linarith [hDlo x hx.1]
  have hfrontier : ∀ q : X × Icc (0 : ℝ) ε, G q ∈ Δ → (G q ∈ frontier Δ ↔ (q.2 : ℝ) = 0) := by
    intro q hq
    rw [hΔ.frontier_eq, Set.mem_sdiff, and_iff_right hq,
      mem_interior_convexHull_iff_baryHeight_pos, and_iff_right hq, hht]
    exact ⟨fun h => le_antisymm (not_lt.1 h) q.2.2.1, fun h => h.le.not_gt⟩
  rcases hS.side_eq with rfl | rfl
  · -- the upper part is in the region: one more disc
    have hcap := isDiscMap_capMap (e := e) hτ hsub (s := -1) (by simp)
    have hmτ : m - τ ∈ Icc (0 : ℝ) ε := ⟨by linarith, by linarith⟩
    have hγ : ∀ u : ℂ, ‖u‖ = 1 → ∃ x : X, ConnectedComponents.mk x = c ∧
        G (x, ⟨m - τ, hmτ⟩) = e (u, -τ) := fun u hu => by
      have ht : |(-τ : ℝ)| ≤ 2 * τ := by rw [abs_neg, abs_of_pos hτ]; linarith
      refine ⟨(Q u (-τ) hu ht).1, hQcl _ _ _ _, ?_⟩
      rw [← hQe u (-τ) hu ht]
      exact congrArg G (Prod.ext rfl (Subtype.ext (show m - τ = _ by rw [hQt]; ring)))
    choose γ hγc hγe using hγ
    -- the disc: the cap inside, the tube outside
    set a₁ := {z : ℂ | ‖z‖ ≤ 1 / 2}
    set a₂ := {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
    have hdir : ∀ z : ℂ, z ≠ 0 → ‖‖z‖⁻¹ • z‖ = 1 := fun z hz => by simp [hz]
    have hne₂ : ∀ z ∈ a₂, z ≠ 0 := fun z hz h => by
      have := hz.1
      rw [h, norm_zero] at this
      norm_num at this
    have htime : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 → (m - τ) * (2 - 2 * ‖z‖) ∈ Icc (0 : ℝ) ε :=
      fun z h1 h2 => ⟨mul_nonneg hmτ.1 (by linarith),
        (mul_le_of_le_one_right hmτ.1 (by linarith)).trans hmτ.2⟩
    let d : ℂ → E3 := fun z =>
      if h : 1 / 2 < ‖z‖ ∧ ‖z‖ ≤ 1 then
        G (γ (‖z‖⁻¹ • z) (hdir z (fun h0 => by rw [h0, norm_zero] at h; linarith [h.1])),
          ⟨(m - τ) * (2 - 2 * ‖z‖), htime z h.1.le h.2⟩)
      else capMap e τ (-1) ((2 : ℝ) • z)
    have hd₁ : ∀ z ∈ a₁, d z = capMap e τ (-1) ((2 : ℝ) • z) := fun z hz =>
      dif_neg fun h => (lt_irrefl (1 / 2 : ℝ)) (h.1.trans_le hz)
    have hd₂ : ∀ z (hz : z ∈ a₂), d z = G (γ (‖z‖⁻¹ • z) (hdir z (hne₂ z hz)),
        ⟨(m - τ) * (2 - 2 * ‖z‖), htime z hz.1 hz.2⟩) := fun z hz => by
      by_cases h : 1 / 2 < ‖z‖
      · exact dif_pos ⟨h, hz.2⟩
      have hh : ‖z‖ = 1 / 2 := le_antisymm (not_lt.1 h) hz.1
      rw [hd₁ z hh.le]
      have h2 : ‖z‖⁻¹ • z = (2 : ℝ) • z := by rw [hh]; norm_num
      have ht : (⟨(m - τ) * (2 - 2 * ‖z‖), htime z hz.1 hz.2⟩ : Icc (0 : ℝ) ε) = ⟨m - τ, hmτ⟩ :=
        Subtype.ext (show (m - τ) * (2 - 2 * ‖z‖) = m - τ by rw [hh]; ring)
      rw [ht, hγe, h2, capMap,
        handleHeight_of_norm_eq (show ‖(2 : ℝ) • z‖ = 1 from h2 ▸ hdir z (hne₂ z hz)), neg_one_mul]
    have hcov : closedBall (0 : ℂ) 1 = a₁ ∪ a₂ := by
      ext z
      simp only [mem_closedBall_zero_iff, a₁, a₂, mem_union, mem_ofPred_eq]
      constructor
      · exact fun h => (le_total ‖z‖ (1 / 2)).imp_right fun h' => ⟨h', h⟩
      · rintro (h | h) <;> [linarith; exact h.2]
    have h₁ : MapsTo (fun z : ℂ => (2 : ℝ) • z) a₁ (closedBall 0 1) :=
      fun z (hz : ‖z‖ ≤ 1 / 2) => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hdc : ContinuousOn d (closedBall 0 1) := by
      rw [hcov]
      refine ((hcap.continuousOn.comp (by fun_prop) h₁).congr hd₁).union_of_isClosed ?_
        (isClosed_le continuous_norm continuous_const)
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
      rw [continuousOn_iff_continuous_domRestrict]
      have hγc' : Continuous fun u : sphere (0 : ℂ) 1 => γ u (mem_sphere_zero_iff_norm.1 u.2) := by
        have : Continuous fun u : sphere (0 : ℂ) 1 =>
            ((γ u (mem_sphere_zero_iff_norm.1 u.2), ⟨m - τ, hmτ⟩) : X × Icc (0 : ℝ) ε) :=
          hG.continuous_iff.2 <| by
            simp only [comp_def, hγe]
            exact e.continuousOn.comp_continuous (by fun_prop) fun u =>
              hsrc' (mem_sphere_zero_iff_norm.1 u.2) (by rw [abs_neg, abs_of_pos hτ]; linarith)
        exact continuous_fst.comp this
      have hdirc : Continuous fun z : a₂ =>
          (⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), mem_sphere_zero_iff_norm.2 (hdir _ (hne₂ _ z.2))⟩ :
            sphere (0 : ℂ) 1) :=
        Continuous.subtype_mk ((continuous_subtype_val.norm.inv₀ fun z =>
          norm_ne_zero_iff.2 (hne₂ _ z.2)).smul continuous_subtype_val) _
      refine (hG.continuous.comp ((hγc'.comp hdirc).prodMk (Continuous.subtype_mk
        (f := fun z : a₂ => (m - τ) * (2 - 2 * ‖(z : ℂ)‖)) (by fun_prop)
          fun z => htime _ z.2.1 z.2.2))).congr fun z => ?_
      exact (hd₂ z z.2).symm
    have hkey : ∀ z ∈ a₁, ∀ z' ∈ a₂, d z = d z' → z = z' := by
      intro z hz z' hz' h
      rw [hd₁ z hz, hd₂ z' hz'] at h
      have hw := mem_closedBall_zero_iff.1 (h₁ hz)
      have h1 := (hcapH _ (h₁ hz)).2
      rw [h, hht, one_mul] at h1
      have h1' : (m - τ) * (2 - 2 * ‖z'‖) = m - handleHeight τ ((2 : ℝ) • z) := h1
      have hH := handleHeight_mem hτ hw
      have hz'' : ‖z'‖ = 1 / 2 := by nlinarith [hz'.1, hH.2, hmτ.1, hm₁]
      have ht : (⟨(m - τ) * (2 - 2 * ‖z'‖), htime z' hz'.1 hz'.2⟩ : Icc (0 : ℝ) ε) = ⟨m - τ, hmτ⟩ :=
        Subtype.ext (show (m - τ) * (2 - 2 * ‖z'‖) = m - τ by rw [hz'']; ring)
      rw [ht, hγe, hz''] at h
      have h' := Prod.ext_iff.1 (e.injOn (hsub (mem_slab_of_height hτ hw (by simp)))
        (hsrc' (by
          rw [← hz'']
          exact hdir z' (hne₂ z' hz')) (by rw [abs_neg, abs_of_pos hτ]; linarith)) h)
      have h3 : (2 : ℝ) • z = ((1 / 2 : ℝ))⁻¹ • z' := h'.1
      rw [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h3
      exact smul_right_injective ℂ (two_ne_zero (α := ℝ)) h3
    have hdi : InjOn d (closedBall 0 1) := by
      rw [hcov]
      rintro z (hz | hz) z' (hz' | hz') h
      · rw [hd₁ z hz, hd₁ z' hz'] at h
        exact smul_right_injective ℂ (two_ne_zero (α := ℝ)) (hcap.injOn (h₁ hz) (h₁ hz') h)
      · exact hkey z hz z' hz' h
      · exact (hkey z' hz' z hz h.symm).symm
      · rw [hd₂ z hz, hd₂ z' hz'] at h
        obtain ⟨hx, ht⟩ := Prod.ext_iff.1 (hG.injective h)
        have ht' : (m - τ) * (2 - 2 * ‖z‖) = (m - τ) * (2 - 2 * ‖z'‖) := congrArg Subtype.val ht
        have hn : ‖z‖ = ‖z'‖ := by
          have := mul_left_cancel₀ (show m - τ ≠ 0 by linarith) ht'
          linarith
        have hu : e (‖z‖⁻¹ • z, -τ) = e (‖z'‖⁻¹ • z', -τ) := by
          rw [← hγe _ (hdir z (hne₂ z hz)), ← hγe _ (hdir z' (hne₂ z' hz'))]
          exact congrArg (fun x => G (x, ⟨m - τ, hmτ⟩)) hx
        have habs : |(-τ : ℝ)| ≤ 2 * τ := by rw [abs_neg, abs_of_pos hτ]; linarith
        have h3 : ‖z‖⁻¹ • z = ‖z'‖⁻¹ • z' := congrArg Prod.fst
          (e.injOn (hsrc' (hdir z (hne₂ z hz)) habs) (hsrc' (hdir z' (hne₂ z' hz')) habs) hu)
        rw [hn] at h3
        exact smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 (hne₂ z' hz'))) h3
    have hP : d '' closedBall 0 1 =
        tube G {c} (m - τ) ∪ capMap e τ (-1) '' closedBall 0 1 := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz', rfl⟩
        rcases hcov.subset hz' with hz | hz
        · exact .inr ⟨_, h₁ hz, (hd₁ z hz).symm⟩
        · refine .inl ⟨_, ⟨mem_singleton_iff.2 (hγc _ _), ?_⟩, (hd₂ z hz).symm⟩
          show (m - τ) * (2 - 2 * ‖z‖) ≤ m - τ
          exact mul_le_of_le_one_right hmτ.1 (by linarith [hz.1])
      · rintro _ (⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩ | ⟨w, hw, rfl⟩)
        · have hr' : (r : ℝ) ≤ m - τ := hr
          obtain ⟨u, hu, hue⟩ := hline x hx ⟨m - τ, hmτ⟩
            (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hτ]; linarith)
          have hxu : γ u hu = x := (congrArg Prod.fst (hG.injective ((hγe u hu).trans
            (by rw [hue, sub_sub_cancel_left]))) :)
          set ρ := 1 - (r : ℝ) / (2 * (m - τ))
          have hmτ0 : 0 < m - τ := by linarith
          have hρ : 1 / 2 ≤ ρ ∧ ρ ≤ 1 := by
            have h1 : (r : ℝ) / (2 * (m - τ)) ≤ 1 / 2 :=
              (div_le_div_iff₀ (by positivity) two_pos).2 (by linarith)
            have h2 : 0 ≤ (r : ℝ) / (2 * (m - τ)) := div_nonneg r.2.1 (by positivity)
            constructor <;> simp only [ρ] <;> linarith
          have hn : ‖ρ • u‖ = ρ := by
            rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
          have hz : ρ • u ∈ a₂ := ⟨hn.symm ▸ hρ.1, hn.symm ▸ hρ.2⟩
          refine ⟨ρ • u, mem_closedBall_zero_iff.2 (hn.trans_le hρ.2), ?_⟩
          rw [hd₂ _ hz]
          have hdir' : ‖ρ • u‖⁻¹ • ρ • u = u := by rw [hn, inv_smul_smul₀ (by linarith)]
          refine congrArg G (Prod.ext ?_ (Subtype.ext ?_))
          · have : ∀ v (hv : ‖v‖ = 1), v = u → γ v hv = x := fun v hv h => by subst h; exact hxu
            exact this _ _ hdir'
          · show (m - τ) * (2 - 2 * ‖ρ • u‖) = r
            rw [hn]
            simp only [ρ]
            field_simp
            ring
        · have hw' := mem_closedBall_zero_iff.1 hw
          have hn : ‖(1 / 2 : ℝ) • w‖ ≤ 1 / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            linarith
          refine ⟨(1 / 2 : ℝ) • w, mem_closedBall_zero_iff.2 (by linarith), ?_⟩
          rw [hd₁ _ hn, smul_smul]
          norm_num
    have hΓ : ∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ frontier Δ ↔ ‖z‖ = 1 := fun z hz => by
      rcases hcov.subset hz with h | h
      · rw [hd₁ z h]
        refine iff_of_false (fun hf => hf.2 (hcapH _ (h₁ h)).1) fun h' => ?_
        linarith [show ‖z‖ ≤ 1 / 2 from h]
      · rw [hd₂ z h, hfrontier _ (hmem _ (by rw [hγc]; exact hcA) (by
          show (m - τ) * (2 - 2 * ‖z‖) ≤ hi
          linarith [mul_le_of_le_one_right hmτ.1 (show 2 - 2 * ‖z‖ ≤ 1 by linarith [h.1])])).2]
        show (m - τ) * (2 - 2 * ‖z‖) = 0 ↔ _
        rw [mul_eq_zero, or_iff_right (by linarith)]
        constructor <;> intro h' <;> linarith
    have hPc : IsClosed (d '' closedBall 0 1) :=
      ((isCompact_closedBall 0 1).image_of_continuousOn hdc).isClosed
    have hcapR : ∀ x ∈ capMap e τ (-1) '' closedBall 0 1, x ∈ R := fun x hx =>
      (hRcap.symm.subset hx).1
    have hPsub : ∀ x ∈ d '' closedBall 0 1,
        x ∈ tube G {c} hi ∨ x ∈ capMap e τ (-1) '' closedBall 0 1 := fun x hx =>
      (hP.subset hx).imp_left fun ⟨q, hq, h⟩ =>
        ⟨q, ⟨hq.1, (show (q.2 : ℝ) ≤ m - τ from hq.2).trans (by linarith)⟩, h⟩
    have hdis : Disjoint D₁ (d '' closedBall 0 1) := disjoint_left.2 fun x hx hxP => by
      rcases hPsub x hxP with ⟨q, hq, rfl⟩ | h
      · exact disjoint_left.1 hdisj hx.1 ⟨q, ⟨(show _ = c from hq.1).symm ▸ hcA, hq.2⟩, rfl⟩
      · exact hx.2 (hcapR x h)
    refine ⟨m, hi, A', by linarith, by linarith, le_rfl, by linarith, hA',
      ⟨D₁ ∪ d '' closedBall 0 1, hD₁.isClosed.union hPc, ?_,
        hD₁d.union (areDiscs_image hdc hdi hΓ) hD₁.isClosed hPc hdis, ?_, ?_⟩, fun x hx hl =>
      hsign hi le_rfl x hx (by linarith)⟩
    · rintro x (hx | hx)
      · exact hD₁lo x hx
      · rcases hP.subset hx with ⟨q, hq, rfl⟩ | ⟨w, hw, rfl⟩
        · rw [hht]
          linarith [show (q.2 : ℝ) ≤ m - τ from hq.2]
        · rw [(hcapH w hw).2, one_mul]
          linarith [(handleHeight_mem hτ (mem_closedBall_zero_iff.1 hw)).1]
    · refine disjoint_left.2 ?_
      rintro x (hx | hx) ⟨q, hq, rfl⟩
      · exact disjoint_left.1 hdisj hx.1 ⟨q, ⟨hq.1.1, hq.2⟩, rfl⟩
      · rcases hPsub _ hx with ⟨q', hq', h⟩ | h
        · obtain rfl := hG.injective h
          exact hq.1.2.1 hq'.1
        · exact hq.1.2.2 q rfl hq.2 (hcapR _ h)
    · refine Subset.antisymm ?_ ?_
      · rintro x ⟨⟨hx0, hxΔ⟩, hxh⟩
        rcases (hnew x).1 ⟨hx0, hxΔ⟩ with ⟨hf0, -, hxR⟩ | hx
        · rcases heq.subset ⟨⟨hf0, hxΔ⟩, hxh⟩ with h | ⟨q, hq, rfl⟩
          · exact .inl (.inl ⟨h, hxR⟩)
          by_cases hqc : ConnectedComponents.mk q.1 = c
          · refine .inl (.inr (hP.symm.subset (.inl ⟨q, ⟨hqc, not_lt.1 fun h => hxR ?_⟩, rfl⟩)))
            rcases le_or_gt (q.2 : ℝ) (m + τ) with h' | h'
            · exact hbandR q hqc (abs_le.2 ⟨by linarith, by linarith⟩)
            -- above the slab
            refine hRsub _ (by
                rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
                exact (hmem p (by rw [ConnectedComponents.coe_eq_coe'.2 hp1]; exact hq.1) hp2.2).2)
              (hconn q.1
              {r | m + τ < (r : ℝ) ∧ (r : ℝ) ≤ hi}
              (hIcc (fun t => m + τ < t ∧ t ≤ hi)
                (ordConnected_Ioc : (Ioc (m + τ) hi).OrdConnected)))
              ?_ ?_ ?_ ⟨q, ⟨mem_connectedComponent, h', hq.2⟩, rfl⟩
            · rw [hzero]
              rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
              exact (hmem p (by rw [ConnectedComponents.coe_eq_coe'.2 hp1]; exact hq.1) hp2.2).1
            · refine disjoint_left.2 ?_
              rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ hps
              have := abs_le.1 (hslab p
                (by rw [ConnectedComponents.coe_eq_coe'.2 hp1]; exact hq.1) hp2.2 hps).2
              linarith [hp2.1]
            · have hr2 : m + 2 * τ ∈ Icc (0 : ℝ) ε := ⟨by linarith, by linarith⟩
              obtain ⟨u, hu, hue⟩ := hline q.1 hqc ⟨m + 2 * τ, hr2⟩
                (by rw [add_sub_cancel_left, abs_of_pos (by linarith)])
              refine ⟨G (q.1, ⟨m + 2 * τ, hr2⟩),
                ⟨(q.1, ⟨m + 2 * τ, hr2⟩), ⟨mem_connectedComponent,
                  show m + τ < m + 2 * τ by linarith, hm₂.le⟩, rfl⟩, ?_⟩
              rw [hue]
              refine (hRband u _ hu ?_).2 ?_
              · show |m + 2 * τ - m| ≤ 2 * τ
                rw [add_sub_cancel_left, abs_of_pos (by linarith)]
              · show -τ ≤ 1 * (m + 2 * τ - m)
                linarith
          · by_cases hqA : ConnectedComponents.mk q.1 ∈ A'
            · exact .inr ⟨q, ⟨hqA, hq.2⟩, rfl⟩
            · exact absurd (hout q hq.1 hqc hqA hq.2) hxR
        · exact .inl (.inr (hP.symm.subset (.inr hx)))
      · rintro x ((hx | hx) | ⟨q, hq, rfl⟩)
        · obtain ⟨⟨h0, hΔ'⟩, hh⟩ := heq.symm.subset (.inl hx.1)
          exact ⟨(hnew x).2 (.inl ⟨h0, hΔ', hx.2⟩), hh⟩
        · rcases hP.subset hx with ⟨q, hq, rfl⟩ | h
          · have hqc : ConnectedComponents.mk q.1 = c := hq.1
            have hq2 : (q.2 : ℝ) ≤ m - τ := hq.2
            refine ⟨(hnew _).2 ?_, show baryHeight b (G q) ≤ hi by rw [hht]; linarith⟩
            rcases hq2.lt_or_eq with hlt | heq'
            · obtain ⟨h0, hΔ'⟩ := hmem q (hqc ▸ hcA) (by linarith)
              refine .inl ⟨h0, hΔ', fun h => ?_⟩
              have := (hlow q hqc hlt).1 h
              norm_num at this
            · obtain ⟨u, hu, hue⟩ := hline q.1 hqc q.2
                (by rw [heq', sub_sub_cancel_left, abs_neg, abs_of_pos hτ]; linarith)
              refine .inr ⟨u, mem_closedBall_zero_iff.2 hu.le, ?_⟩
              rw [show G q = G (q.1, q.2) from rfl, hue, capMap, handleHeight_of_norm_eq hu, heq']
              congr 2
              ring
          · obtain ⟨w, hw, rfl⟩ := h
            refine ⟨(hnew _).2 (.inr ⟨w, hw, rfl⟩), ?_⟩
            show baryHeight b (capMap e τ (-1) w) ≤ hi
            rw [(hcapH w hw).2, one_mul]
            linarith [(handleHeight_mem hτ (mem_closedBall_zero_iff.1 hw)).1]
        · obtain ⟨h0, hΔ'⟩ := hmem q hq.1.1 hq.2
          exact ⟨(hnew _).2 (.inl ⟨h0, hΔ', hq.1.2.2 q rfl hq.2⟩),
            show baryHeight b (G q) ≤ hi by rw [hht]; exact hq.2⟩
  · -- the lower part is in the region: the tube is dropped
    refine ⟨lo, m, A', le_rfl, by linarith, by linarith, by linarith, hA',
      ⟨D₁, hD₁.isClosed, fun x hx => hDlo x hx.1, hD₁d, ?_, ?_⟩, fun x hx hl =>
      hsign m (by linarith) x hx hl⟩
    · refine hdisj.mono sdiff_subset ?_
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, ⟨hq.1.1, hq.2.trans (by linarith)⟩, rfl⟩
    · refine Subset.antisymm ?_ ?_
      · rintro x ⟨⟨hx0, hxΔ⟩, hxh⟩
        rcases (hnew x).1 ⟨hx0, hxΔ⟩ with ⟨hf0, -, hxR⟩ | hx
        · rcases heq.subset ⟨⟨hf0, hxΔ⟩, le_trans (show baryHeight b x ≤ m from hxh)
            (by linarith)⟩ with h | ⟨q, hq, rfl⟩
          · exact .inl ⟨h, hxR⟩
          have hqm : (q.2 : ℝ) ≤ m := hht q ▸ hxh
          by_cases hqc : ConnectedComponents.mk q.1 = c
          · rcases lt_or_ge (q.2 : ℝ) (m - τ) with h | h
            · exact absurd ((hlow q hqc h).2 rfl) hxR
            · exact absurd (hbandR q hqc (abs_le.2 ⟨by linarith, by linarith⟩)) hxR
          · by_cases hqA : ConnectedComponents.mk q.1 ∈ A'
            · exact .inr ⟨q, ⟨hqA, hqm⟩, rfl⟩
            · exact absurd (hout q hq.1 hqc hqA hq.2) hxR
        · obtain ⟨w, hw, rfl⟩ := hx
          have h1 : baryHeight b (capMap e τ (- -1) w) ≤ m := hxh
          rw [(hcapH w hw).2] at h1
          linarith [(handleHeight_mem hτ (mem_closedBall_zero_iff.1 hw)).1]
      · rintro x (hx | ⟨q, hq, rfl⟩)
        · obtain ⟨⟨h0, hΔ'⟩, -⟩ := heq.symm.subset (.inl hx.1)
          exact ⟨(hnew x).2 (.inl ⟨h0, hΔ', hx.2⟩), (hD₁lo x hx).le⟩
        · have hqh : (q.2 : ℝ) ≤ hi := hq.2.trans (by linarith)
          obtain ⟨h0, hΔ'⟩ := hmem q hq.1.1 hqh
          exact ⟨(hnew _).2 (.inl ⟨h0, hΔ', hq.1.2.2 q rfl hqh⟩),
            show baryHeight b (G q) ≤ m by rw [hht]; exact hq.2⟩

end Canon.Chartwise
