import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelPlane
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.LoopClass
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit

/-!
# Surfaces crossed coherently by a loop do not separate

Near a regular zero each side of a function is connected. So each side of a connected regular zero
set lies in one part of a splitting of the complement, and a loop that crosses the set only
upwards could not come back.

## Main results

* `Canon.Chartwise.isConnected_compl_of_loop`
* `Canon.Chartwise.isEmpty_homeomorph_sphere_of_loop`
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Near a regular zero the positive side is not empty and lies in one of two disjoint open sets
that cover it. -/
private theorem side_subset_or {f : M → ℝ} {x : M} (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x)
    (hf0 : f x = 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) {A B : Set M} (hA : IsOpen A)
    (hB : IsOpen B) (hd : Disjoint A B) (hAB : ∀ᶠ y in 𝓝 x, 0 < f y → y ∈ A ∪ B) :
    ((∀ᶠ y in 𝓝 x, 0 < f y → y ∈ A) ∨ ∀ᶠ y in 𝓝 x, 0 < f y → y ∈ B) ∧
      ∃ᶠ y in 𝓝 x, 0 < f y := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hg : ContDiffAt ℝ ∞ (f ∘ e.symm) (e x) :=
    (hf.comp_of_eq ((contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hxe))) (e.left_inv hxe)).contDiffAt
  set D := fderiv ℝ (f ∘ e.symm) (e x)
  have hD : D.range = ⊤ := LinearMap.range_eq_top.2 (LinearMap.surjective_iff_ne_zero.2 fun h =>
    hreg (ContinuousLinearMap.ext fun v => (mfderiv_eq_fderiv_chartAt
      (hf.mdifferentiableAt (by simp)) v).trans (LinearMap.congr_fun h v)))
  have hs : HasStrictFDerivAt (f ∘ e.symm) D (e x) := hg.hasStrictFDerivAt (by simp)
  set Φ := e.trans (hs.implicitToOpenPartialHomeomorph _ D hD)
  have hxΦ : x ∈ Φ.source := ⟨hxe, hs.mem_implicitToOpenPartialHomeomorph_source hD⟩
  have hfst : ∀ y ∈ Φ.source, (Φ y).1 = f y := fun y hy =>
    (hs.implicitToOpenPartialHomeomorph_fst hD _).trans (congrArg f (e.left_inv hy.1))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (Φ.open_target.mem_nhds (Φ.map_source hxΦ))
    ((Φ.continuousAt_symm (Φ.map_source hxΦ)).preimage_mem_nhds
      ((Φ.left_inv hxΦ).symm ▸ hAB)))
  set H := ball (Φ x) r ∩ {q | 0 < q.1}
  have hH : IsPreconnected (Φ.symm '' H) :=
    ((convex_ball _ r).inter (convex_halfSpace_gt (LinearMap.fst ℝ ℝ D.ker).isLinear 0))
      |>.isPreconnected.image _ (Φ.continuousOn_symm.mono fun q hq => (hball hq.1).1)
  have hHAB : Φ.symm '' H ⊆ A ∪ B := by
    rintro _ ⟨q, hq, rfl⟩
    refine (hball hq.1).2 ?_
    rw [← hfst _ (Φ.map_target (hball hq.1).1), Φ.right_inv (hball hq.1).1]
    exact hq.2
  have hnhds : ∀ᶠ y in 𝓝 x, 0 < f y → y ∈ Φ.symm '' H := by
    filter_upwards [Φ.open_source.mem_nhds hxΦ,
      (Φ.continuousAt hxΦ).preimage_mem_nhds (ball_mem_nhds _ hr)] with y hy hyb hpos
    exact ⟨Φ y, ⟨hyb, show 0 < (Φ y).1 from (hfst y hy).symm ▸ hpos⟩, Φ.left_inv hy⟩
  refine ⟨(hH.subset_or_subset hA hB hd hHAB).imp (fun h => hnhds.mono fun y hy hp => h (hy hp))
    fun h => hnhds.mono fun y hy hp => h (hy hp), ?_⟩
  have hlim : Tendsto (fun t : ℝ => Φ.symm (Φ x + (t, 0))) (𝓝[>] 0) (𝓝 x) := by
    have h1 : Tendsto (fun t : ℝ => Φ x + (t, 0)) (𝓝[>] 0) (𝓝 (Φ x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
    have h2 := (Φ.continuousAt_symm (Φ.map_source hxΦ)).tendsto.comp h1
    rwa [Φ.left_inv hxΦ] at h2
  refine hlim.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have hb : Φ x + (t, 0) ∈ ball (Φ x) r := by
    simp [dist_eq_norm, Prod.norm_def, abs_of_pos ht.1, ht.2, hr]
  rw [← hfst _ (Φ.map_target (hball hb).1), Φ.right_inv (hball hb).1, Prod.fst_add, hfst x hxΦ,
    hf0, zero_add]
  exact ht.1

/-- In a connected manifold a connected closed set that near itself is a regular zero set does not
separate when a loop, not contained in it, meets it and crosses it upwards wherever it meets it. -/
theorem isConnected_compl_of_loop [ConnectedSpace M] {C W : Set M} (hC : IsPreconnected C)
    (hCc : IsClosed C) (hW : IsOpen W) (hCW : C ⊆ W) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f W) (hreg : ∀ x ∈ C, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hfC : ∀ x ∈ W, f x = 0 ↔ x ∈ C) {γ : ℝ → M} (hγ : Continuous γ) (hper : Periodic γ 1)
    (hmono : ∀ t, γ t ∈ C → ∃ V ∈ 𝓝 t, MonotoneOn (f ∘ γ) V) {s t : ℝ} (ht : γ t ∈ C)
    (hs : γ s ∉ C) : IsConnected Cᶜ := by
  classical
  refine ⟨⟨γ s, hs⟩, fun u v hu hv hcover huC hvC => not_not.1 fun huv => ?_⟩
  set A := u \ C
  set B := v \ C
  have hA : IsOpen A := hu.sdiff hCc
  have hB : IsOpen B := hv.sdiff hCc
  have hd : Disjoint A B :=
    disjoint_left.2 fun y hyA hyB => huv ⟨y, hyA.2, hyA.1, hyB.1⟩
  have hAB : ∀ y ∉ C, y ∈ A ∪ B := fun y hy => (hcover hy).imp (⟨·, hy⟩) (⟨·, hy⟩)
  have hcont : ∀ x ∈ C, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x :=
    fun x hx => hf.contMDiffAt (hW.mem_nhds (hCW hx))
  have hf0 : ∀ x ∈ C, f x = 0 := fun x hx => (hfC x (hCW hx)).2 hx
  -- each side lies in one of the two parts
  have split : ∀ g : M → ℝ, (∀ x ∈ C, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g x ∧ g x = 0 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, 0 < g y → y ∉ C) →
      (∀ x ∈ C, ∀ᶠ y in 𝓝 x, 0 < g y → y ∈ A) ∨ ∀ x ∈ C, ∀ᶠ y in 𝓝 x, 0 < g y → y ∈ B := by
    intro g hg
    have key := fun x hx => side_subset_or (hg x hx).1 (hg x hx).2.1 (hg x hx).2.2.1 hA hB hd
      ((hg x hx).2.2.2.mono fun y hy hp => hAB y (hy hp))
    by_contra hne
    simp only [not_or, not_forall] at hne
    obtain ⟨⟨x, hx, hxA⟩, z, hz, hzB⟩ := hne
    obtain ⟨w, hw, hwA, hwB⟩ := hC {x | ∀ᶠ y in 𝓝 x, 0 < g y → y ∈ A}
      {x | ∀ᶠ y in 𝓝 x, 0 < g y → y ∈ B}
      isOpen_setOfPred_eventually_nhds isOpen_setOfPred_eventually_nhds
      (fun x hx => (key x hx).1) ⟨z, hz, (key z hz).1.resolve_right hzB⟩
      ⟨x, hx, (key x hx).1.resolve_left hxA⟩
    obtain ⟨y, hy, hyA, hyB⟩ := ((key w hw).2.and_eventually (hwA.and hwB)).exists
    exact disjoint_left.1 hd (hyA hy) (hyB hy)
  have hpos := split f fun x hx => ⟨hcont x hx, hf0 x hx, hreg x hx,
    (hW.eventually_mem (hCW hx)).mono fun y hy hp hyC => hp.ne' ((hfC y hy).2 hyC)⟩
  have hneg := split (fun y => -f y) fun x hx => ⟨(hcont x hx).neg, by simp [hf0 x hx], fun h0 =>
    hreg x hx (by
      rw [show (fun y => -f y) = -f from rfl, mfderiv_neg] at h0
      exact (neg_eq_zero (α := EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).1 h0),
    (hW.eventually_mem (hCW hx)).mono fun y hy hp hyC => by simp [(hfC y hy).2 hyC] at hp⟩
  -- both sides in one part cut that part off
  have same : ∀ P Q : Set M, IsOpen P → IsOpen Q → Disjoint P Q → Disjoint C Q →
      (∀ y ∉ C, y ∈ P ∪ Q) → Q.Nonempty → (∀ x ∈ C, ∀ᶠ y in 𝓝 x, 0 < f y → y ∈ P) →
      (∀ x ∈ C, ∀ᶠ y in 𝓝 x, f y < 0 → y ∈ P) → False := by
    intro P Q hP hQ hPQ hCQ hPQc hQne hp hn
    have hopen : IsOpen (P ∪ C) := isOpen_iff_mem_nhds.2 fun y hy => hy.elim
      (fun hy => mem_of_superset (hP.mem_nhds hy) subset_union_left) fun hy => by
        filter_upwards [hp y hy, hn y hy, hW.mem_nhds (hCW hy)] with z hz hz' hzW
        rcases lt_trichotomy (f z) 0 with h | h | h
        · exact .inl (hz' h)
        · exact .inr ((hfC z hzW).1 h)
        · exact .inl (hz h)
    obtain ⟨y, -, hy, hyQ⟩ := isPreconnected_univ (P ∪ C) Q hopen hQ
      (fun y _ => (em (y ∈ C)).elim (fun h => .inl (.inr h))
        fun h => (hPQc y h).imp_left .inl)
      ⟨γ t, mem_univ _, .inr ht⟩ (hQne.mono fun y hy => ⟨mem_univ y, hy⟩)
    exact hy.elim (fun h => disjoint_left.1 hPQ h hyQ) fun h => disjoint_left.1 hCQ h hyQ
  -- different sides in the two parts let the loop pass once only
  have diff : ∀ P Q : Set M, IsOpen P → IsOpen Q → Disjoint P Q → Disjoint C (P ∪ Q) →
      (∀ y ∉ C, y ∈ P ∪ Q) → (∀ x ∈ C, ∀ᶠ y in 𝓝 x, 0 < f y → y ∈ P) →
      (∀ x ∈ C, ∀ᶠ y in 𝓝 x, f y < 0 → y ∈ Q) → False := by
    intro P Q hP hQ hPQ hCPQ hPQc hp hn
    set m : M → ℝ := fun y => if y ∈ P then 1 else if y ∈ Q then 0 else 1 / 2
    have hmC : ∀ y ∈ C, m y = 1 / 2 := fun y hy => by
      have h : y ∉ P ∧ y ∉ Q := not_or.1 (disjoint_left.1 hCPQ hy)
      simp [m, h]
    have hmP : ∀ y ∈ P, m y = 1 := fun y hy => if_pos hy
    have hmQ : ∀ y ∈ Q, m y = 0 := fun y hy => by simp [m, hy, disjoint_right.1 hPQ hy]
    have hloc : ∀ r, ∃ V ∈ 𝓝 r, MonotoneOn (m ∘ γ) V := fun r => by
      by_cases hr : γ r ∈ C
      · obtain ⟨V, hV, hVm⟩ := hmono r hr
        refine ⟨_, inter_mem hV (hγ.continuousAt.preimage_mem_nhds
          (inter_mem (hW.mem_nhds (hCW hr)) ((hp _ hr).and (hn _ hr)))), fun a ha b hb hab => ?_⟩
        have hv : ∀ c ∈ γ ⁻¹' (W ∩ {y | (0 < f y → y ∈ P) ∧ (f y < 0 → y ∈ Q)}),
            (0 < f (γ c) ∧ m (γ c) = 1) ∨ (f (γ c) = 0 ∧ m (γ c) = 1 / 2) ∨
              (f (γ c) < 0 ∧ m (γ c) = 0) := fun c hc => by
          rcases lt_trichotomy (f (γ c)) 0 with h | h | h
          · exact .inr (.inr ⟨h, hmQ _ (hc.2.2 h)⟩)
          · exact .inr (.inl ⟨h, hmC _ ((hfC _ hc.1).1 h)⟩)
          · exact .inl ⟨h, hmP _ (hc.2.1 h)⟩
        have hle : f (γ a) ≤ f (γ b) := hVm ha.1 hb.1 hab
        show m (γ a) ≤ m (γ b)
        rcases hv a ha.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hv b hb.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
      · rcases hPQc _ hr with h | h
        · exact ⟨_, hγ.continuousAt.preimage_mem_nhds (hP.mem_nhds h),
            fun a ha b hb _ => le_of_eq ((hmP _ ha).trans (hmP _ hb).symm)⟩
        · exact ⟨_, hγ.continuousAt.preimage_mem_nhds (hQ.mem_nhds h),
            fun a ha b hb _ => le_of_eq ((hmQ _ ha).trans (hmQ _ hb).symm)⟩
    have h : m (γ s) = m (γ t) := eq_of_monotone_of_periodic
      (monotone_of_forall_monotoneOn_nhds hloc) (fun r => congrArg m (hper r)) s t
    rw [hmC _ ht] at h
    rcases hPQc _ hs with h' | h'
    · rw [hmP _ h'] at h; norm_num at h
    · rw [hmQ _ h'] at h; norm_num at h
  simp only [neg_pos] at hneg
  have hAne : A.Nonempty := huC.mono fun y hy => ⟨hy.2, hy.1⟩
  have hBne : B.Nonempty := hvC.mono fun y hy => ⟨hy.2, hy.1⟩
  have hCA : Disjoint C A := disjoint_sdiff_right
  have hCB : Disjoint C B := disjoint_sdiff_right
  have hBA : ∀ y ∉ C, y ∈ B ∪ A := fun y hy => (hAB y hy).symm
  rcases hpos with hp | hp <;> rcases hneg with hn | hn
  · exact same A B hA hB hd hCB hAB hBne hp hn
  · exact diff A B hA hB hd (hCA.union_right hCB) hAB hp hn
  · exact diff B A hB hA hd.symm (hCB.union_right hCA) hBA hp hn
  · exact same B A hB hA hd.symm hCA hBA hAne hp hn

omit [IsManifold (𝓡 3) ∞ M] in
/-- Where spheres bound balls, a compact regular zero set that a loop, not contained in it, crosses
only upwards is no sphere. -/
theorem isEmpty_homeomorph_sphere_of_loop [T2Space M] [LocallyCompactSpace M]
    (hb : SpheresBoundBalls (univ : Set M)) {C W : Set M} (hC : IsCompact C) (hW : IsOpen W)
    (hCW : C ⊆ W) {f : M → ℝ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f W)
    (hreg : ∀ x ∈ C, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hfC : ∀ x ∈ W, f x = 0 ↔ x ∈ C) {γ : ℝ → M}
    (hγ : Continuous γ) (hper : Periodic γ 1)
    (hmono : ∀ t, γ t ∈ C → ∃ V ∈ 𝓝 t, MonotoneOn (f ∘ γ) V)
    (hmeet : ∃ t, γ t ∈ C ∧ ∃ᶠ s in 𝓝 t, γ s ∉ C) :
    IsEmpty (C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have heq : C = {x | x ∈ W ∧ f x = 0} :=
    Set.ext fun x => ⟨fun h => ⟨hCW h, (hfC x (hCW h)).2 h⟩, fun h => (hfC x h.1).1 h.2⟩
  have hclass := carriesClass_of_loop hC hW hCW hf.continuousOn hfC hγ hper hmono hmeet
  rw [heq] at hclass ⊢
  exact hb.isEmpty_homeomorph_sphere_of_carriesClass hW hf
    (fun x hx h0 => hreg x ((hfC x hx).1 h0)) (subset_univ _) hclass

end Canon.Chartwise

end
