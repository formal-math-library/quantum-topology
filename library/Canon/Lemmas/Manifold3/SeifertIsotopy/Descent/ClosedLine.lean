/-
A circle that bounds in the bottom side and misses the bottom circle, lifted to a line.
-/
import Canon.Lemmas.Jordan.SimpleLoopPeriod
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartTorus
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Returns
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Circles off the bottom circle

A circle of the level off the bottom circle lifts to a curve of the plane off the spots that moves
by a period in each turn. If the circle bounds a disc in the bottom side, the winding of the
period is zero, and as the circle is simple the period is zero or, after a reversal, the
meridian `β + α * I`.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_line_of_null`
-/

open Set Function Filter Topology Metric
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The spots are countable. -/
theorem countable_spots : spots.Countable := by
  refine (countable_range fun p : ℤ × ℤ => (⟨p.1 / 2, p.2⟩ : ℂ)).mono ?_
  rintro z ⟨m, n, hm, hn⟩
  exact ⟨(m, n), Complex.ext hm.symm hn.symm⟩

/-- The plane less the spots is path connected. -/
theorem isPathConnected_compl_spots : IsPathConnected (spotsᶜ : Set ℂ) :=
  countable_spots.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

/-- **The lift of a curve** of the level off the bottom circle. -/
theorem exists_lift_of_off {γ : C(ℝ, M)} (hL : ∀ t, γ t ∈ L \ D) :
    ∃ c : ℝ → ℂ, Continuous c ∧ ∀ t, c t ∉ spots ∧ F.chart (c t) = γ t := by
  have hΨ : Continuous fun t => F.torusPoint (γ t) :=
    F.continuousOn_torusPoint.comp_continuous γ.continuous hL
  obtain ⟨s₁, hs₁⟩ := QuotientAddGroup.mk_surjective (F.torusPoint (γ 0)).1
  obtain ⟨s₂, hs₂⟩ := QuotientAddGroup.mk_surjective (F.torusPoint (γ 0)).2
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨_, hΨ.fst⟩ 0 s₁ hs₁
  obtain ⟨η, ⟨-, hη⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨_, hΨ.snd⟩ 0 s₂ hs₂
  refine ⟨fun t => (θ t : ℂ) + η t * Complex.I, by fun_prop, fun t => ?_⟩
  have hcl : latticeClass ((θ t : ℂ) + η t * Complex.I) = F.torusPoint (γ t) :=
    Prod.ext (by simpa [latticeClass] using congrFun hθ t)
      (by simpa [latticeClass] using congrFun hη t)
  obtain ⟨z, hz, hzt⟩ := F.image_chart.ge (hL t)
  rw [← hzt, F.torusPoint_chart hz] at hcl
  have hns : (θ t : ℂ) + η t * Complex.I ∉ spots := fun h => hz (mem_spots_of_class h hcl)
  exact ⟨hns, ((F.chart_eq_iff _ hns z hz).2 (latticeClass_eq_iff.1 hcl)).trans hzt⟩

/-- **A circle that bounds in the bottom side, off the bottom circle, lifts to a line** with the
period zero or the meridian. -/
theorem exists_line_of_null (hD : IsClosed D) (g : C(ℝ, closedBall (0 : ℂ) 1))
    (k : C(closedBall (0 : ℂ) 1, M)) (hg : Periodic g 1) (hk : ∀ z, k z ∈ A)
    (hL : ∀ t, k (g t) ∈ L \ D) (hinj : InjOn (k ∘ g) (Ico 0 1))
    (hcop : IsCoprime (α 0) (β 0)) :
    ∃ (c : ℝ → ℂ) (v : ℂ), (v = 0 ∨ v = β 0 + α 0 * Complex.I) ∧ Continuous c ∧
      (∀ t, c (t + 1) = c t + v) ∧ (∀ t, c t ∉ spots) ∧
      (∀ s t, ∀ m n : ℤ, c t = c s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j) ∧
      range (F.chart ∘ c) = range (k ∘ g) := by
  classical
  obtain ⟨c, hc, hcl⟩ := F.exists_lift_of_off (γ := k.comp g) hL
  have hsp : ∀ t, c t ∉ spots := fun t => (hcl t).1
  have hch : ∀ t, F.chart (c t) = k (g t) := fun t => (hcl t).2
  -- the period
  have hper : ∀ t, ∃ m n : ℤ, c (t + 1) = c t + (m + n * Complex.I) := fun t =>
    (F.chart_eq_iff _ (hsp t) _ (hsp _)).1 (by rw [hch, hch, hg])
  obtain ⟨p, q, hpq⟩ := hper 0
  have hv : ∀ t, c (t + 1) = c t + (p + q * Complex.I) := by
    intro t
    have hre := eq_of_intValued (S := (univ : Set ℝ)) isPreconnected_univ
      (f := fun t => (c (t + 1)).re - (c t).re) (by fun_prop) (fun s _ => by
        obtain ⟨m, n, h⟩ := hper s; exact ⟨m, by simp [h]⟩) (mem_univ t) (mem_univ 0)
    have him := eq_of_intValued (S := (univ : Set ℝ)) isPreconnected_univ
      (f := fun t => (c (t + 1)).im - (c t).im) (by fun_prop) (fun s _ => by
        obtain ⟨m, n, h⟩ := hper s; exact ⟨n, by simp [h]⟩) (mem_univ t) (mem_univ 0)
    rw [hpq] at hre him
    simp at hre him
    exact Complex.ext (by simp; linarith) (by simp; linarith)
  have hsimple : ∀ s t, ∀ m n : ℤ, c t = c s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j := by
    intro s t m n h
    have hfr : ∀ r, (k ∘ g) (Int.fract r) = k (g r) := fun r => by
      have := hg.sub_int_mul_eq ⌊r⌋ (x := r)
      rw [mul_one, Int.self_sub_floor] at this
      rw [comp_apply, this]
    have he : k (g s) = k (g t) := by
      rw [← hch, ← hch]
      exact (F.chart_eq_iff _ (hsp s) _ (hsp t)).2 ⟨m, n, h⟩
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (hinj ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ (by rw [hfr, hfr, he]))
    exact ⟨z, by linarith⟩
  -- the winding of the period
  have hzero : α 0 * p - β 0 * q = 0 := by
    obtain ⟨W, ℓ, N, s, m, K, hW, hℓ, he, hN, hDN, hs, hs0, hm, hWm, hK, hKadd⟩ :=
      F.exists_spotWinding
    obtain ⟨Φ, hΦ, hoff, -⟩ := VanKampen.exists_isCocycleOn_cut (H := Multiplicative ℤ)
      (D := (Subtype.val : A → M) ⁻¹' D) (N := Subtype.val ⁻¹' N) (W := W ∘ Subtype.val)
      (s := s ∘ Subtype.val) (m := m ∘ Subtype.val)
      (hD.preimage continuous_subtype_val) (hN.preimage continuous_subtype_val)
      (preimage_mono hDN)
      (hW.comp continuous_subtype_val.continuousOn fun x hx => ⟨x.2, hx⟩)
      (hs.comp continuous_subtype_val.continuousOn fun x hx => ⟨x.2, hx⟩)
      (fun x hx => hs0 x ⟨x.2, hx⟩)
      (hm.comp continuous_subtype_val.continuousOn fun x hx => ⟨⟨x.2, hx.1⟩, hx.2⟩)
      (fun x hx => hWm x ⟨⟨x.2, hx.1⟩, hx.2⟩) (Multiplicative.ofAdd 1) 1
    set w : ℂ := p + q * Complex.I
    have hws : (0 : ℂ) + w ∈ spots :=
      mem_spots_of_class zero_mem_spots (latticeClass_eq_iff.2 ⟨p, q, rfl⟩)
    -- a point by a spot, with its translate
    have hnear : Tendsto (fun z => z + w) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 + w)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_add_const _).tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz h => hz (add_right_cancel h)⟩
    obtain ⟨z₀, ⟨hz₀, hz₀N, -, hK₀⟩, -, -, -, hK₁⟩ :=
      ((hK 0 zero_mem_spots).and (hnear.eventually (hK _ hws))).exists
    let ψ : C((spotsᶜ : Set ℂ), A) := ⟨fun z =>
        ⟨F.chart z, (F.level_subset (F.chart_mem z.2).1).1⟩,
      Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z =>
        (F.continuousAt_chart z.2).comp continuous_subtype_val.continuousAt) _⟩
    have hshift : ∀ {z : ℂ}, z ∉ spots → ∀ i j : ℤ, z + (i + j * Complex.I) ∉ spots :=
      fun hz i j h => hz (mem_spots_of_class h (latticeClass_eq_iff.2 ⟨-i, -j, by push_cast; ring⟩))
    have : PathConnectedSpace (spotsᶜ : Set ℂ) :=
      isPathConnected_iff_pathConnectedSpace.1 isPathConnected_compl_spots
    let a : (spotsᶜ : Set ℂ) := ⟨z₀, hz₀⟩
    let b : (spotsᶜ : Set ℂ) := ⟨z₀ + w, hshift hz₀ p q⟩
    let eC : C(ℝ, (spotsᶜ : Set ℂ)) := ⟨fun t => ⟨c t, hsp t⟩, hc.subtype_mk _⟩
    obtain ⟨P⟩ := PathConnectedSpace.joined a (eC 0)
    obtain ⟨Q⟩ := PathConnectedSpace.joined (eC 1) b
    -- the path back, moved by the period
    let τ : C((spotsᶜ : Set ℂ), (spotsᶜ : Set ℂ)) :=
      ⟨fun z => ⟨z + ((-p : ℤ) + (-q : ℤ) * Complex.I), hshift z.2 (-p) (-q)⟩, by fun_prop⟩
    have hτ : ∀ z : (spotsᶜ : Set ℂ), (τ z : ℂ) = z - w := fun z => by simp [τ, w]; ring
    let Q' : Path (eC 0) a := (Q.map τ.continuous).cast
      (Subtype.ext (by simp [eC, hτ, w, show c 1 = c 0 + w by simpa using hv 0]))
      (Subtype.ext (by simp [a, b, hτ]))
    have hψτ : ∀ z, ψ (τ z) = ψ z := fun z => Subtype.ext
      ((F.chart_eq_iff _ z.2 _ (hshift z.2 _ _)).2 ⟨-p, -q, rfl⟩).symm
    have hval : ∀ {u u' : (spotsᶜ : Set ℂ)} (r : Path u u') (n : ℤ),
        F.chart u ∈ N → F.chart u' ∈ N → ℓ u' - m (F.chart u') - (ℓ u - m (F.chart u)) = n →
        Φ _ _ (r.map ψ.continuous) = Multiplicative.ofAdd (1 : ℤ) ^ n := fun {u u'} r n hu hu' hn =>
      hoff _ (fun t => ℓ (r t)) n (fun t => (F.chart_mem (r t).2).2)
        (hℓ.comp_continuous (continuous_subtype_val.comp r.continuous) fun t => (r t).2)
        (fun t => he _ (r t).2) hu hu' (by simpa [ψ] using hn)
    have hcb : F.chart b = F.chart a :=
      ((F.chart_eq_iff _ a.2 _ b.2).2 ⟨p, q, rfl⟩).symm
    have h1 : Φ _ _ ((P.trans ((Path.segment (0 : ℝ) 1).map eC.continuous)).trans Q |>.map
        ψ.continuous) = Multiplicative.ofAdd (1 : ℤ) ^ (α 0 * p - β 0 * q) := by
      refine hval _ _ hz₀N.1.2 (by rw [hcb]; exact hz₀N.1.2) ?_
      have hadd := hKadd 0 zero_mem_spots p q
      simp only [b] at hcb ⊢
      simp only [a] at hcb ⊢
      rw [hK₀, hK₁, hadd]
      push_cast
      ring
    have h0 : Φ _ _ ((P.trans Q').map ψ.continuous) = Multiplicative.ofAdd (1 : ℤ) ^ (0 : ℤ) :=
      hval _ _ hz₀N.1.2 hz₀N.1.2 (by simp)
    have hmid : Φ _ _ (((Path.segment (0 : ℝ) 1).map eC.continuous).map ψ.continuous) = 1 := by
      have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
        (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
      let kA : C(closedBall (0 : ℂ) 1, A) := ⟨fun z => ⟨k z, hk z⟩, k.continuous.subtype_mk _⟩
      rw [VanKampen.congr_of_forall_eq Φ _ ((Path.segment (0 : ℝ) 1).map (kA.comp g).continuous)
        fun t => Subtype.ext (hch _)]
      exact hΦ.segment_of_factor g kA (by simpa using (hg 0).symm)
    have hQ : Φ _ _ (Q.map ψ.continuous) = Φ _ _ (Q'.map ψ.continuous) :=
      VanKampen.congr_of_forall_eq Φ _ _ fun t => (hψτ _).symm
    rw [hΦ.map_trans ψ fun _ => mem_univ _, hΦ.map_trans ψ fun _ => mem_univ _, hmid, mul_one,
      hQ, ← hΦ.map_trans ψ fun _ => mem_univ _, h0] at h1
    simpa using congrArg Multiplicative.toAdd h1.symm
  -- the period is primitive
  obtain ⟨u, v, huv⟩ := hcop
  set j : ℤ := v * p + u * q
  have hp : p = j * β 0 := by simp only [j]; linear_combination -p * huv + u * hzero
  have hq : q = j * α 0 := by simp only [j]; linear_combination -q * huv - v * hzero
  have hrange : range (F.chart ∘ c) = range (k ∘ g) := congrArg range (funext hch)
  rcases eq_or_ne j 0 with hj | hj
  · refine ⟨c, 0, .inl rfl, hc, fun t => ?_, hsp, hsimple, hrange⟩
    rw [hv, hp, hq, hj]
    simp
  set μ : ℂ := β 0 + α 0 * Complex.I
  have hμ : ∀ t, c (t + 1) = c t + j * μ := fun t => by
    rw [hv, hp, hq]
    simp [μ]
    ring
  have hμ0 : μ ≠ 0 := fun e => by
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp [μ] at h1 h2
    simp [h1, h2] at huv
  rcases Jordan.eq_one_or_neg_one_of_simple_loop (j := j) hc.continuousOn (μ := μ) rfl hμ0 hj
    (by simpa using hμ 0) (fun s hs t ht m n h => by
      obtain ⟨i, hi⟩ := hsimple t s m n h
      have : |(i : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      have hi0 : i = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      simpa [hi0] using hi) with hj' | hj'
  · exact ⟨c, μ, .inr rfl, hc, fun t => by rw [hμ, hj']; simp, hsp, hsimple, hrange⟩
  · refine ⟨fun t => c (-t), μ, .inr rfl, hc.comp continuous_neg, fun t => ?_, fun t => hsp _,
      fun s t m n h => ?_, ?_⟩
    · have := hμ (-t - 1)
      rw [sub_add_cancel, hj'] at this
      show c (-(t + 1)) = c (-t) + μ
      rw [this, show -(t + 1) = -t - 1 by ring]
      push_cast
      ring
    · obtain ⟨i, hi⟩ := hsimple (-s) (-t) m n h
      exact ⟨-i, by push_cast; linarith⟩
    · rw [← hrange]
      refine Subset.antisymm (range_subset_iff.2 fun t => ⟨-t, rfl⟩)
        (range_subset_iff.2 fun t => ⟨-t, ?_⟩)
      simp

end LevelFrame

end Manifold3.SeifertIsotopy

end
