import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SourcePairs
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Node
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.SplittingNode
import Canon.Other.Proofs.Lemmas.Manifold.SplittingImage
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Node

/-!
# A Heegaard splitting crossed by a given level

A function without critical points on a closed set extends to a Morse function with a flow whose
cut bounds two handlebodies; apart from finitely many points, the part of a level in the closed
set consists of points crossed by the cut.

## Main results

* `exists_heegaardSplitting_of_height`: the flow and the cut.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- The closure of the part of a manifold below a cut is the part not above it. -/
theorem IsFlowCut.closure_setOf_neg {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {X : N → EuclideanSpace ℝ (Fin n)} {h : N → ℝ} {φ : ℝ → N → N} (hh : IsFlowCut X h)
    (hφ : IsFlowOf φ X) : closure {x | h x < 0} = {x | h x ≤ 0} := by
  refine (closure_lt_subset_le hh.contMDiff.continuous continuous_const).antisymm fun x hx => ?_
  have hc : Tendsto (fun t => φ t x) (𝓝[<] (0 : ℝ)) (𝓝 x) := by
    have := (hφ.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))).tendsto (0 : ℝ)
    simpa [hφ.map_zero, comp_def] using this.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  refine mem_closure_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht => ?_)
  by_contra hge
  have := hh.pos_of_lt hφ (not_lt.1 hge) ht
  rw [hφ.map_zero] at this
  exact (this.trans_le hx).false

/-- A smooth function without critical points on a closed set gives a flow and a cut of it into
two handlebodies, such that the points of each of its levels in the set are crossed by the cut,
finitely many excepted, and along orbits the function increases on the set. -/
theorem exists_heegaardSplitting_of_height {M : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {g : M.carrier → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hint : ∀ x, g x ∈ Ioo (0 : ℝ) 1) {C : Set M.carrier} (hC : IsClosed C)
    (hCc : ∀ x ∈ C, ¬IsCriticalPoint (𝓡 3) g x) (c : ℝ) :
    ∃ (k : ℕ) (X : M.carrier → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → M.carrier → M.carrier)
      (h : M.carrier → ℝ) (B : Set M.carrier), B.Finite ∧
      IsFlowOf φ X ∧ IsFlowCut X h ∧
      IsHeegaardSplitting k {x | h x ≤ 0} {x | 0 ≤ h x} ∧
      (∀ x ∈ C, g x = c → x ∉ B → x ∈ IsFlowCut.crossed φ h) ∧
      ∀ x ∈ C, StrictMonoOn (fun s => g (φ s x)) {s | φ s x ∈ C} := by
  classical
  obtain ⟨f₁, hf₁, -, hf₁g⟩ := exists_isMorseFunction_eq_near hg hC
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
    (fun x hx => by
      obtain ⟨W, hW, V, -, hpos⟩ := exists_local_field_pos hg (hCc x hx)
      filter_upwards [hW] with y hy hcr
      have := hpos y hy
      rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) g y = 0 from hcr.2] at this
      exact absurd this (lt_irrefl _))
    fun x _ => hint x
  have hC₁ : ∀ x ∈ C, ¬IsCriticalPoint (𝓡 3) f₁ x := fun x hx hcr => hCc x hx
    ⟨hg.mdifferentiableAt (by simp), (hf₁g x hx).mfderiv_eq.symm.trans hcr.2⟩
  obtain ⟨f, hf, hfC, -, hiff, hcharts⟩ := exists_isMorseFunction_forall_isMorseChart hf₁ hC
  have hfg : ∀ x ∈ C, f x = g x := fun x hx => (hfC hx).trans (hf₁g x hx).eq_of_nhds
  have hnc : ∀ x ∈ C, ¬IsCriticalPoint (𝓡 3) f x := fun x hx hcr => hC₁ x hx ((hiff x).1 hcr)
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hf fun p hp =>
    hcharts p ((hiff p).1 hp) fun hpC => hnc p hpC hp
  obtain ⟨X, φ, hX, hφ, -, -, hB⟩ :=
    hX₀.exists_branches_to_extrema hf isClosed_empty fun _ hx => hx.elim
  set H := hX.linearZeroFlow hf hφ
  have hidx : ∀ p, X p = 0 → ∃ j, p ∈ H.zeros j ∧ (IsLowCritical f p ↔ j ≤ 1) := by
    intro p hp
    obtain ⟨i, ψ, hψ, hlin⟩ := hX.2.2 p (hX.isCriticalPoint_of_field_eq_zero hp)
    have hz : IsLinearZero X p (min i 3) :=
      ⟨min_le_right _ _, ψ, hψ.1, hψ.2.1, hψ.2.2.1, fun x hx l => by
        rw [morseSign_min]; exact hlin x hx l⟩
    refine ⟨_, (hX.mem_linearZeroFlow_zeros hf hφ).2 hz, ?_⟩
    rw [hψ.isLowCritical_iff (hf.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
    omega
  have hfix : ∀ {x a : M.carrier} {l : Filter ℝ}, l.NeBot → X x = 0 →
      Tendsto (fun t => φ t x) l (𝓝 a) → a = x := fun {x a l} _ hx ht => by
    rw [show (fun t => φ t x) = fun _ => x from
      funext fun t => hφ.eq_self_of_field_eq_zero hX.1 hx t] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  have hend : ∀ {x b : M.carrier}, b ∈ H.zeros 0 →
      Tendsto (fun t => φ t x) atTop (𝓝 b) → x = b := fun hb ht =>
    ((hX.mem_linearZeroFlow_zeros hf hφ).1 hb).eq_of_tendsto_atTop hφ hX.1 ht
  have hstart : ∀ {x a : M.carrier}, a ∈ H.zeros 3 →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → x = a := fun {x a} ha ht => by
    have hn := ((hX.mem_linearZeroFlow_zeros hf hφ).1 ha).neg
    exact hn.eq_of_tendsto_atTop hφ.reverse hX.1.neg_section
      (by simpa [comp_def] using ht.comp tendsto_neg_atTop_atBot)
  -- nothing comes from above into a low critical point
  have hno : HasNoConnection X φ {p | IsLowCritical f p} := by
    intro x a b ha hb haL hbL hta htb
    obtain ⟨j, hj, hjl⟩ := hidx b hb
    have hx0 : X x ≠ 0 := fun hx => haL (by
      rw [hfix atBot_neBot hx hta, ← hfix atTop_neBot hx htb]; exact hbL)
    have hj1 := hjl.1 hbL
    interval_cases j
    · exact hx0 (hend hj htb ▸ hb)
    · obtain ⟨p, hp, hpl⟩ := hB.1 x b hj (fun e => hx0 (e ▸ hb)) htb
      obtain ⟨i, hi, hil⟩ := hidx a ha
      rw [tendsto_nhds_unique hta hpl] at hi
      exact haL (hil.2 (by
        by_contra hgt
        exact LinearZeroFlow.notMem_zeros_of_le_one zero_le_one (not_le.1 hgt) hp hi))
  have hPX : IsPseudoGradient f X := ⟨hX.1, fun p hp => hX.field_eq_zero hp, hX.2.1⟩
  obtain ⟨h, hs⟩ := hPX.exists_isSplitting hf hφ hno
  obtain ⟨H', m, hmove, -⟩ := IsSplittingSet.exists_middleSurface hf ⟨X, h, hs, rfl⟩
  obtain ⟨d, -, hd⟩ := hmove.exists_diffeomorph
  have hsplit := ((⟨H', m⟩ : SplittingNode M).isHeegaardSplitting_lowSide).image
    d.toHomeomorph.symm
  have hback : d.toHomeomorph.symm '' m.lowSide = {x | h x < 0} := by
    rw [← hd]
    exact d.toHomeomorph.symm_image_image _
  have hcl : d.toHomeomorph.symm '' closure m.lowSide = {x | h x ≤ 0} := by
    rw [d.toHomeomorph.symm.image_closure, hback, hs.cut.closure_setOf_neg hφ]
  have hco : d.toHomeomorph.symm '' m.lowSideᶜ = {x | 0 ≤ h x} := by
    rw [image_compl_eq d.toHomeomorph.symm.bijective, hback]
    ext x
    simp
  rw [hcl, hco] at hsplit
  -- the orbits which the cut misses
  obtain ⟨F, hF, hFo⟩ := LinearZeroFlow.exists_finite_branch_orbits (H := H)
  obtain ⟨F', hF', hFo'⟩ := LinearZeroFlow.exists_finite_branch_orbits (H := H.reverse)
  set B : Set M.carrier := {x | x ∈ C ∧ g x = c ∧ ∃ y ∈ F ∪ F', ∃ t, φ t y = x}
  have hmono : ∀ x ∈ C, StrictMonoOn (fun s => g (φ s x)) {s | φ s x ∈ C} :=
    fun x hx s hs t ht hst => by
      change g (φ s x) < g (φ t x)
      rw [← hfg _ hs, ← hfg _ ht]
      exact hX.strictMono_height hφ hf.1 (hnc x hx) hst
  have hBfin : B.Finite := by
    refine ((hF.union hF').biUnion fun y _ => Set.Subsingleton.finite
      (s := {x | x ∈ C ∧ g x = c ∧ ∃ t, φ t y = x}) ?_).subset ?_
    · rintro a ⟨haC, hga, t, rfl⟩ b ⟨hbC, hgb, u, rfl⟩
      have hu : φ u y = φ (u - t) (φ t y) := by rw [← hφ.map_add, sub_add_cancel]
      have h0 : u - t = 0 := (hmono _ haC).injOn
        (show φ (u - t) (φ t y) ∈ C by rwa [← hu]) (show φ 0 (φ t y) ∈ C by rwa [hφ.map_zero])
        (show g (φ (u - t) (φ t y)) = g (φ 0 (φ t y)) by rw [← hu, hgb, hφ.map_zero, hga])
      rw [sub_eq_zero.1 h0]
    · rintro x ⟨hxC, hgx, y, hy, hyx⟩
      exact mem_iUnion₂.2 ⟨y, hy, hxC, hgx, hyx⟩
  refine ⟨_, X, φ, h, B, hBfin, hφ, hs.cut, hsplit, fun x hx hgx hxB => ?_, hmono⟩
  by_contra hnot
  obtain ⟨a, ha, hta⟩ := H.exists_tendsto_atBot x
  obtain ⟨b, hb, htb⟩ := H.exists_tendsto_atTop x
  have hxne : X x ≠ 0 := fun h0 => hnc x hx (hX.isCriticalPoint_of_field_eq_zero h0)
  rw [hs.cut.mem_crossed_iff hφ ha hb hta htb, not_and_or,
    hs.neg_iff a (hX.isCriticalPoint_of_field_eq_zero ha)] at hnot
  obtain ⟨i, hi, hil⟩ := hidx a ha
  obtain ⟨j, hj, hjl⟩ := hidx b hb
  rcases hnot with haL | hbL
  · have h3 := H.le_three_of_mem_zeros hi
    have h2 : 2 ≤ i := by
      by_contra h1
      exact haL (hil.2 (by omega))
    interval_cases i
    · obtain ⟨y, hy, t, ht⟩ := hFo' x a (by simpa [LinearZeroFlow.reverse_zeros] using hi)
        ((H.tendsto_reverse_atTop_iff).2 hta)
      exact hxB ⟨hx, hgx, y, .inr hy, -t, ht⟩
    · exact hxne (hstart hi hta ▸ ha)
  · have hlow : IsLowCritical f b := (hs.neg_iff b (hX.isCriticalPoint_of_field_eq_zero hb)).1
      (lt_of_le_of_ne (not_lt.1 hbL) (hs.cut.ne_zero_of_field_eq_zero hb))
    have hj1 := hjl.1 hlow
    interval_cases j
    · exact hxne (hend hj htb ▸ hb)
    · obtain ⟨y, hy, t, ht⟩ := hFo x b hj htb
      exact hxB ⟨hx, hgx, y, .inl hy, t, ht⟩

end Canon

end
