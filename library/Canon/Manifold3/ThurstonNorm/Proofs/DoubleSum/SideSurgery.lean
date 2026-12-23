/-
Surgery of a level along a piece of another, in a side.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.CapSurgery

/-!
# Surgery of a level along a piece of another, in a side

Let `P` be a piece of the part `L` of the level `F = 0` in a side, namely the points there in an
open set on which `H` is not negative, and let `H` be transversal to the level and to its edge
where it vanishes on `P`. In a band about `P` that keeps the edge, `H` is made constant along the
orbits and lowered in the middle. The new zeros in the side miss the level in the open set: the
collar about the zeros on `P` is replaced by two copies of `P`.

## Main definitions

* `Manifold3.DoubleSum.SideSurgery`

## Main results

* `Manifold3.DoubleSum.nonempty_sideSurgery`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The result of the surgery of `H = 0` along the piece `P` of `F = 0` in the side `0 ≤ h`. -/
structure SideSurgery (h F H : N → ℝ) (U P : Set N) where
  /-- The new function. -/
  newFun : N → ℝ
  /-- A compact set off which nothing changes. -/
  support : Set N
  /-- An open set in which the collar and the caps lie. -/
  zone : Set N
  /-- The half height of the collar. -/
  width : ℝ
  width_pos : 0 < width
  isOpen_zone : IsOpen zone
  zone_subset : zone ⊆ U
  isCompact_support : IsCompact support
  support_subset : support ⊆ U
  eqOn : EqOn newFun H supportᶜ
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ newFun
  mem_Ioo : ∀ x ∈ U, newFun x ∈ Ioo (-1 : ℝ) 1
  ne_zero : ∀ x ∈ U, 0 ≤ h x → F x = 0 → newFun x ≠ 0
  eq_zero_iff : ∀ x, 0 ≤ h x → ¬ (x ∈ zone ∧ |F x| < width) → (newFun x = 0 ↔ H x = 0)
  regular : ∀ x ∈ U, 0 ≤ h x → newFun x = 0 →
    (H x = 0 ∧ ∀ v, mvfderiv (𝓡 3) newFun x v = mvfderiv (𝓡 3) H x v) ∨
      ∃ v, mvfderiv (𝓡 3) newFun x v ≠ 0 ∧ (h x = 0 → mvfderiv (𝓡 3) h x v = 0)
  transverse : ∀ x ∈ zone, 0 ≤ h x → |F x| = width → (H x = 0 ∨ newFun x = 0) →
    H x = 0 ∧ (∀ v, mvfderiv (𝓡 3) newFun x v = mvfderiv (𝓡 3) H x v) ∧
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, H y)) x) ∧
      (h x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((F y, H y), h y)) x))
  mem_zone : ∀ x ∈ P, H x = 0 → x ∈ zone
  collar : ∀ J ⊆ Icc (-width) width,
    ∃ e : {x | x ∈ zone ∧ 0 ≤ h x ∧ H x = 0 ∧ F x ∈ J} ≃ₜ ↥(P ∩ {x | H x = 0}) × J,
      ∀ x, h x.1 = 0 ↔ h (e x).1.1 = 0
  cap : ∀ σ : ℝ, |σ| = 1 →
    ∃ e : {x | x ∈ zone ∧ 0 ≤ h x ∧ newFun x = 0 ∧ |F x| ≤ width ∧ 0 < σ * F x} ≃ₜ P,
      ∀ x, h x.1 = 0 ↔ h (e x).1 = 0

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The surgery exists. -/
theorem nonempty_sideSurgery {L O U P : Set N} {h F H : N → ℝ} (hL : IsLevelPart L O h F)
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hU : IsOpen U) (hUO : U ⊆ O) (hPc : IsCompact P)
    (hP : P = L ∩ U ∩ {x | 0 ≤ H x}) (hUH : ∀ x ∈ U, H x ∈ Ioo (-1 : ℝ) 1)
    (hpair : ∀ x ∈ P, H x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, H y)) x))
    (htriple : ∀ x ∈ P, H x = 0 → h x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((F y, H y), h y)) x)) :
    Nonempty (SideSurgery h F H U P) := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hF := hL.contMDiff
  have hh := hL.isCompactSide.contMDiff
  have hmemL : ∀ {x}, x ∈ L ↔ x ∈ O ∧ 0 ≤ h x ∧ F x = 0 := fun {x} => by rw [hL.eq]; rfl
  set C : Set N := P ∩ {x | H x = 0}
  have hC : IsCompact C := hPc.inter_right (isClosed_eq hH.continuous continuous_const)
  -- where the crossing is transversal
  set Ω : Set N := interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, H y)) x)} ∩
    ({x | h x ≠ 0} ∪ interior
      {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((F y, H y), h y)) x)})
  have hΩ : IsOpen Ω := isOpen_interior.inter
    ((isOpen_ne_fun hh.continuous continuous_const).union isOpen_interior)
  have hCΩ : C ⊆ Ω := fun x hx => by
    refine ⟨mem_interior_iff_mem_nhds.2 (eventually_surjective_mfderiv (hF.prodMk_space hH)
      (hpair x hx.1 hx.2)), ?_⟩
    by_cases h0 : h x = 0
    · exact Or.inr (mem_interior_iff_mem_nhds.2 (eventually_surjective_mfderiv
        ((hF.prodMk_space hH).prodMk_space hh) (htriple x hx.1 hx.2 h0)))
    · exact Or.inl h0
  have hΩ₂ : ∀ x ∈ Ω, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, H y)) x) :=
    fun x hx =>
      interior_subset (s := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, H y)) x)})
        hx.1
  have hΩ₃ : ∀ x ∈ Ω, h x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((F y, H y), h y)) x) :=
    fun x hx h0 => interior_subset
      (s := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((F y, H y), h y)) x)})
      (hx.2.resolve_left fun hn => hn h0)
  obtain ⟨A, hAc, hCA, hAΩ⟩ := exists_compact_between hC hΩ hCΩ
  obtain ⟨A₀, hA₀c, hCA₀, hA₀A⟩ := exists_compact_between hC isOpen_interior hCA
  obtain ⟨b⟩ := nonempty_sideBand hL hH hAc.isClosed hA₀c.isClosed hA₀A
    (fun x _ hx => hΩ₂ x (hAΩ hx)) fun x _ hx h0 => hΩ₃ x (hAΩ hx) h0
  -- a neighbourhood of the piece in which all zeros are near the crossing
  set U' : Set N := U \ ((L ∩ {x | H x = 0}) \ interior A₀)
  have hU' : IsOpen U' := hU.sdiff
    ((hL.isCompact.isClosed.inter (isClosed_eq hH.continuous continuous_const)).sdiff
      isOpen_interior)
  have hPU' : P ⊆ U' := fun x hx =>
    ⟨(hP.subset hx).1.2, fun h1 => h1.2 (hCA₀ ⟨hx, h1.1.2⟩)⟩
  obtain ⟨L₂, hL₂c, hPL₂, hL₂U⟩ := exists_compact_between hPc hU' hPU'
  obtain ⟨L₁, hL₁c, hPL₁, hL₁L₂⟩ := exists_compact_between hPc isOpen_interior hPL₂
  set K : Set N := L₂ ∩ L
  have hKc : IsCompact K := hL₂c.inter_right hL.isCompact.isClosed
  obtain ⟨m, hm, hmK⟩ : ∃ m > (0 : ℝ), ∀ p ∈ K, p ∉ interior A₀ → m ≤ |H p| := by
    rcases (K \ interior A₀).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx hn => (he.subset ⟨hx, hn⟩).elim⟩
    obtain ⟨y, hy, hmin⟩ :=
      (hKc.diff isOpen_interior).exists_isMinOn hne hH.continuous.abs.continuousOn
    exact ⟨|H y|, abs_pos.2 fun h0 => (hL₂U hy.1.1).2 ⟨⟨hy.1.2, h0⟩, hy.2⟩,
      fun x hx hn => isMinOn_iff.1 hmin x ⟨hx, hn⟩⟩
  have hKU : ∀ p ∈ K, p ∈ U := fun p hp => (hL₂U hp.1).1
  obtain ⟨ε₁, hε₁, hshort⟩ := exists_pos_forall_abs_le
    (((eventually_forall_abs_sub_lt b.isFlowOf hKc hH.continuous (half_pos hm)).and
      (eventually_forall_mem_flow b.isFlowOf hKc hU hKU)).and
      (eventually_forall_mem_flow b.isFlowOf hC hΩ hCΩ))
  set ε := min ε₁ b.radius
  have hε : 0 < ε := lt_min hε₁ b.radius_pos
  have hfc : ContMDiff (𝓡 3) (𝓡 3) ∞ b.foot := b.contMDiff_foot hF
  set r := b.foot
  set B : Set N := b.band ∩ {z | |F z| < ε} ∩ r ⁻¹' interior L₂ ∩ U
  have hB : IsOpen B := ((b.isOpen_band.inter (isOpen_lt hF.continuous.abs continuous_const)).inter
    (isOpen_interior.preimage hfc.continuous)).inter hU
  have hBU : ∀ z ∈ B, r z ∈ U := fun z hz => (hL₂U (interior_subset hz.1.2)).1
  have hBside : ∀ z ∈ B, 0 ≤ h z → r z ∈ K ∧ b.flow (F z) (r z) = z ∧ |F z| ≤ ε := fun z hz hzh =>
    ⟨⟨interior_subset hz.1.2, b.foot_mem z hz.1.1.1 hzh⟩, b.flow_foot z, hz.1.1.2.le⟩
  -- along the orbits the function keeps its sign
  have hsign : ∀ z ∈ B, 0 ≤ h z → (r z ∈ interior A₀ ∧ H z = H (r z)) ∨
      (0 < H z ∧ 0 < H (r z)) ∨ (H z < 0 ∧ H (r z) < 0) := fun z hz hzh => by
    obtain ⟨hrK, hrz, hzε⟩ := hBside z hz hzh
    by_cases hA : r z ∈ interior A₀
    · exact Or.inl ⟨hA, b.eq_on z hz.1.1.1 (interior_subset hA)⟩
    · have h1 := (hshort (F z) (hzε.trans (min_le_left _ _))).1.1 _ hrK
      rw [hrz] at h1
      obtain ⟨h2, h3⟩ := abs_lt.1 h1
      rcases le_abs'.1 (hmK _ hrK hA) with h4 | h4
      · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  have hflow := b.isFlowOf.contMDiff.continuous
  set Kb : Set N := (fun q : ℝ × N => b.flow q.1 q.2) '' (Icc (-(ε / 2)) (ε / 2) ×ˢ (L₁ ∩ L))
  have hKbc : IsCompact Kb :=
    (isCompact_Icc.prod (hL₁c.inter_right hL.isCompact.isClosed)).image hflow
  have hmk : ∀ p ∈ L₁ ∩ L, ∀ t, |t| ≤ ε / 2 →
      b.flow t p ∈ B ∧ 0 ≤ h (b.flow t p) ∧ F (b.flow t p) = t ∧ r (b.flow t p) = p := by
    intro p hp t ht
    have htr : |t| < b.radius := ht.trans_lt ((half_lt_self hε).trans_le (min_le_right _ _))
    obtain ⟨h1, h2⟩ := b.mem_band p hp.2 t htr
    have h3 := b.foot_flow hp.2 htr
    refine ⟨⟨⟨⟨h1, show |F _| < ε by rw [h2]; linarith⟩,
      show b.foot _ ∈ interior L₂ by rw [h3]; exact hL₁L₂ hp.1⟩, ?_⟩,
      b.height_nonneg_flow hp.2 htr (hmemL.1 hp.2).2.1, h2, h3⟩
    exact (hshort t (ht.trans ((half_le_self hε.le).trans (min_le_left _ _)))).1.2 p
      ⟨interior_subset (hL₁L₂ hp.1), hp.2⟩
  have hKbB : Kb ⊆ B := by
    rintro _ ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩
    exact (hmk p hp t (abs_le.2 ht)).1
  have hKb_mem : ∀ z ∈ B, 0 ≤ h z → r z ∈ L₁ → |F z| ≤ ε / 2 → z ∈ Kb := fun z hz hzh h1 h2 =>
    ⟨(F z, r z), ⟨abs_le.1 h2, h1, (hBside z hz hzh).1.2⟩, b.flow_foot z⟩
  obtain ⟨Sμ, hSμc, hKbS, hSμB⟩ := exists_compact_between hKbc hB hKbB
  obtain ⟨μ, hμ1, hμ0, hμI⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤) hKbc.isClosed hKbS
  obtain ⟨ρ, hρ1, hρ0, hρI⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤) hPc.isClosed hPL₁
  set w := ε / 4
  have hw : 0 < w := by positivity
  have hwε : w < ε / 2 := by show ε / 4 < ε / 2; linarith
  set Pf := Real.smoothTransition
  set ζ : ℝ → ℝ := fun t => Pf (1 - (t / w) ^ 2)
  have hζ0 : ∀ t, ζ t = 0 ↔ w ≤ |t| := fun t => by
    rw [Real.smoothTransition.zero_iff_nonpos, sub_nonpos, one_le_sq_iff_one_le_abs, abs_div,
      abs_of_pos hw, one_le_div hw]
  have hζI : ∀ t, ζ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hζc : ContDiff ℝ ∞ ζ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hζat : ζ 0 = 1 := by simp [ζ, Pf]
  -- the function made constant along the orbits
  set lam : N → ℝ := B.indicator fun z => μ z * (H (r z) - H z)
  have hlam : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ lam := contMDiff_indicator_of_subset hB hSμc.isClosed hSμB
    (μ.contMDiff.mul ((hH.comp hfc).sub hH)).contMDiffOn fun x _ hx => by simp [hμ0 x hx]
  set H₁ : N → ℝ := fun z => H z + lam z
  have hH₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H₁ := hH.add hlam
  set wt : N → ℝ := B.indicator fun z => μ z * ρ (r z) * ζ (F z)
  have hwt : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ wt := contMDiff_indicator_of_subset hB hSμc.isClosed hSμB
    ((μ.contMDiff.mul (ρ.contMDiff.comp hfc)).mul (hζc.contMDiff.comp hF)).contMDiffOn
    fun x _ hx => by simp [hμ0 x hx]
  have hwtI : ∀ z, wt z ∈ Icc (0 : ℝ) 1 := fun z => by
    by_cases hz : z ∈ B
    · rw [show wt z = _ from indicator_of_mem hz _]
      obtain ⟨a1, a2⟩ := hμI z
      obtain ⟨b1, b2⟩ := hρI (r z)
      obtain ⟨c1, c2⟩ := hζI (F z)
      exact ⟨mul_nonneg (mul_nonneg a1 b1) c1,
        mul_le_one₀ (mul_le_one₀ a2 b1 b2) c1 c2⟩
    · rw [show wt z = _ from indicator_of_notMem hz _]
      exact ⟨le_rfl, zero_le_one⟩
  set new : N → ℝ := fun z => H₁ z - wt z * (H₁ z + 1 / 2)
  have hnew : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ new :=
    hH₁.sub (hwt.mul (hH₁.add contMDiff_const))
  have hoff : ∀ z, z ∉ Sμ → H₁ z = H z ∧ wt z = 0 := fun z hz => by
    by_cases hzB : z ∈ B
    · simp [H₁, wt, lam, indicator_of_mem hzB, hμ0 z hz]
    · simp [H₁, wt, lam, indicator_of_notMem hzB]
  -- the zeros of the interpolation are those of the function
  have hH₁0 : ∀ z, 0 ≤ h z → (H₁ z = 0 ↔ H z = 0) ∧ (H₁ z = 0 → H₁ =ᶠ[𝓝 z] H) := fun z hzh => by
    by_cases hz : z ∈ Sμ
    · have hzB := hSμB hz
      have he : H₁ z = (1 - μ z) * H z + μ z * H (r z) := by
        simp only [H₁, lam, indicator_of_mem hzB]; ring
      obtain ⟨a1, a2⟩ := hμI z
      rcases hsign z hzB hzh with ⟨hA, heq⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨by rw [he, ← heq]; ring_nf, fun _ => ?_⟩
        filter_upwards [hB.mem_nhds hzB, hfc.continuous.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds hA)] with y hy hyA
        simp only [H₁, lam, indicator_of_mem hy,
          show H y = H (r y) from b.eq_on y hy.1.1.1 (interior_subset hyA)]
        ring
      · have : H₁ z ≠ 0 := by
          rw [he]
          rcases eq_or_lt_of_le a1 with e | e
          · rw [← e]; simpa using h1.ne'
          · exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1.le) (mul_pos e h2)).ne'
        exact ⟨⟨fun h' => absurd h' this, fun h' => absurd h' h1.ne'⟩, fun h' => absurd h' this⟩
      · have : H₁ z ≠ 0 := by
          rw [he]
          rcases eq_or_lt_of_le a1 with e | e
          · rw [← e]; simpa using h1.ne
          · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith) h1.le)
              (mul_neg_of_pos_of_neg e h2)).ne
        exact ⟨⟨fun h' => absurd h' this, fun h' => absurd h' h1.ne⟩, fun h' => absurd h' this⟩
    · refine ⟨by rw [(hoff z hz).1], fun _ => ?_⟩
      exact eventually_of_mem (hSμc.isClosed.isOpen_compl.mem_nhds hz) fun y hy => (hoff y hy).1
  -- the zone
  set zone : Set N := B ∩ {z | |F z| < ε / 2} ∩ r ⁻¹' {p | 0 < ρ p}
  have hzone : IsOpen zone := (hB.inter (isOpen_lt hF.continuous.abs continuous_const)).inter
    ((isOpen_lt continuous_const ρ.contMDiff.continuous).preimage hfc.continuous)
  have hzKb : ∀ z ∈ zone, 0 ≤ h z → z ∈ Kb := fun z hz hzh => hKb_mem z hz.1.1 hzh
    (by_contra fun hn => (show 0 < ρ (r z) from hz.2).ne' (hρ0 _ hn))
    (show |F z| < ε / 2 from hz.1.2).le
  have hzval : ∀ z ∈ zone, 0 ≤ h z → H₁ z = H (r z) ∧ wt z = ρ (r z) * ζ (F z) := fun z hz hzh => by
    have h1 : μ z = 1 := hμ1.self_of_nhdsSet _ (hzKb z hz hzh)
    simp [H₁, lam, wt, indicator_of_mem hz.1.1, h1]
  have hmkz : ∀ p ∈ P, ∀ t, |t| ≤ w →
      b.flow t p ∈ zone ∧ 0 ≤ h (b.flow t p) ∧ F (b.flow t p) = t ∧ r (b.flow t p) = p := by
    intro p hp t ht
    obtain ⟨h1, h2, h3, h4⟩ :=
      hmk p ⟨interior_subset (hPL₁ hp), (hP.subset hp).1.1⟩ t (ht.trans hwε.le)
    refine ⟨⟨⟨h1, show |F _| < ε / 2 by rw [h3]; linarith⟩, ?_⟩, h2, h3, h4⟩
    show 0 < ρ (r _)
    rw [h4, hρ1.self_of_nhdsSet _ hp]
    exact one_pos
  have hpos : ∀ z, 0 ≤ h z → wt z ≠ 0 →
      z ∈ zone ∧ |F z| < w ∧ (0 ≤ H (r z) → r z ∈ P) := fun z hzh hne => by
    by_cases hzB : z ∈ B
    · rw [show wt z = _ from indicator_of_mem hzB _] at hne
      obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 hne
      have hρpos : 0 < ρ (r z) := lt_of_le_of_ne (hρI _).1 (right_ne_zero_of_mul h12).symm
      have hzw : |F z| < w := not_le.1 fun h => h3 ((hζ0 _).2 h)
      exact ⟨⟨⟨hzB, hzw.trans hwε⟩, hρpos⟩, hzw, fun h0 =>
        hP.superset ⟨⟨(hBside z hzB hzh).1.2, hBU z hzB⟩, h0⟩⟩
    · exact absurd (indicator_of_notMem hzB _) hne
  have hnew0 : ∀ z, 0 ≤ h z → wt z ≠ 0 → new z = 0 →
      r z ∈ P ∧ H (r z) = ζ (F z) * (H (r z) + 1 / 2) := fun z hzh hne h0 => by
    obtain ⟨hz, -, hP'⟩ := hpos z hzh hne
    obtain ⟨e1, e2⟩ := hzval z hz hzh
    have h0' : H₁ z - wt z * (H₁ z + 1 / 2) = 0 := h0
    rw [e1] at h0'
    have hH0 : 0 ≤ H (r z) := not_lt.1 fun hneg => by
      nlinarith [lt_of_le_of_ne (hwtI z).1 hne.symm, (hwtI z).2]
    rw [e2, hρ1.self_of_nhdsSet _ (hP' hH0), one_mul] at h0'
    exact ⟨hP' hH0, by linarith⟩
  have hzero : ∀ z ∈ zone, 0 ≤ h z → (new z = 0 ↔
      r z ∈ P ∧ H (r z) = ζ (F z) * (H (r z) + 1 / 2)) := fun z hz hzh => by
    obtain ⟨e1, e2⟩ := hzval z hz hzh
    refine ⟨fun h0 => ?_, fun ⟨hp, he⟩ => ?_⟩
    · by_cases hne : wt z = 0
      · have hH0 : H (r z) = 0 := by
          have : H₁ z - wt z * (H₁ z + 1 / 2) = 0 := h0
          rwa [hne, zero_mul, sub_zero, e1] at this
        have hp : r z ∈ P := hP.superset ⟨⟨(hBside z hz.1.1 hzh).1.2, hBU z hz.1.1⟩, hH0.ge⟩
        rw [e2, hρ1.self_of_nhdsSet _ hp, one_mul] at hne
        exact ⟨hp, by rw [hH0, hne, zero_mul]⟩
      · exact hnew0 z hzh hne h0
    · show H₁ z - wt z * (H₁ z + 1 / 2) = 0
      rw [e1, e2, hρ1.self_of_nhdsSet _ hp, one_mul]
      linarith
  -- where the weight vanishes it is stationary
  have hdnew : ∀ z, wt z = 0 → H₁ =ᶠ[𝓝 z] H →
      ∀ v, mvfderiv (𝓡 3) new z v = mvfderiv (𝓡 3) H z v := fun z hz he v => by
    have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hdw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) wt z = 0 := IsLocalMin.mfderiv_eq_zero
      (Eventually.of_forall fun y => hz.trans_le (hwtI y).1)
    have h1 := ((hH₁ z).mdifferentiableAt hd0).hasMFDerivAt
    have h2 := ((hwt z).mdifferentiableAt hd0).hasMFDerivAt
    rw [hdw] at h2
    have h3 := h1.sub (h2.mul (h1.add (hasMFDerivAt_const (1 / 2 : ℝ) z)))
    refine (DFunLike.congr_fun h3.mfderiv v :).trans ?_
    have he' : mvfderiv (𝓡 3) H₁ z v = mvfderiv (𝓡 3) H z v := DFunLike.congr_fun he.mfderiv_eq v
    show mvfderiv (𝓡 3) H₁ z v - (wt z * (mvfderiv (𝓡 3) H₁ z v + 0) + (H₁ z + 1 / 2) * 0) = _
    rw [hz, zero_mul, mul_zero, add_zero, sub_zero, he']
  have hwzero : ∀ z, 0 ≤ h z → ¬ (z ∈ zone ∧ |F z| < w) → wt z = 0 := fun z hzh hz => by
    by_contra hne
    obtain ⟨h1, h2, -⟩ := hpos z hzh hne
    exact hz ⟨h1, h2⟩
  refine ⟨⟨new, Sμ, zone, w, hw, hzone, fun z hz => hz.1.1.2, hSμc,
    hSμB.trans fun z hz => hz.2, fun z hz => ?_, hnew, fun z hz => ?_, fun z hz hzh hF0 h0 => ?_,
    fun z hzh hz => ?_, fun z hz hzh h0 => ?_, fun z hz hzh ht hor => ?_,
    fun p hp h0 => ?_, ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hoff z hz
    simp [new, h1, h2]
  · -- the values are convex combinations
    have hc : Convex ℝ (Ioo (-1 : ℝ) 1) := convex_Ioo _ _
    have h1 : H₁ z ∈ Ioo (-1 : ℝ) 1 := by
      by_cases hzB : z ∈ B
      · convert hc.add_smul_sub_mem (hUH z hz) (hUH _ (hBU z hzB)) (hμI z) using 1
        simp [H₁, lam, indicator_of_mem hzB]
      · simpa [H₁, lam, indicator_of_notMem hzB] using hUH z hz
    convert hc.add_smul_sub_mem h1 (show (-(1 / 2) : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num) (hwtI z)
      using 1
    simp [new]
    ring
  · by_cases hne : wt z = 0
    · have hH0 : H z = 0 := (hH₁0 z hzh).1.1 (by simpa [new, hne] using h0)
      have hzP : z ∈ P := hP.superset ⟨⟨hmemL.2 ⟨hUO hz, hzh, hF0⟩, hz⟩, hH0.ge⟩
      obtain ⟨h1, -, h3, h4⟩ := hmkz z hzP 0 (by rw [abs_zero]; exact hw.le)
      rw [b.isFlowOf.map_zero] at h1 h3 h4
      rw [(hzval z h1 hzh).2, h4, h3, hρ1.self_of_nhdsSet _ hzP, hζat] at hne
      norm_num at hne
    · obtain ⟨-, he⟩ := hnew0 z hzh hne h0
      rw [hF0, hζat] at he
      linarith
  · simp only [new, hwzero z hzh hz, zero_mul, sub_zero]
    exact (hH₁0 z hzh).1
  · by_cases hne : wt z = 0
    · have h1 : H₁ z = 0 := by simpa [new, hne] using h0
      exact Or.inl ⟨(hH₁0 z hzh).1.1 h1, hdnew z hne ((hH₁0 z hzh).2 h1)⟩
    · refine Or.inr ⟨b.field z, ?_, fun he =>
        b.mvfderiv_height_field hF hh (hpos z hzh hne).1.1.1.1.1.1 he⟩
      obtain ⟨hzz, hzw, -⟩ := hpos z hzh hne
      obtain ⟨hrP, he⟩ := hnew0 z hzh hne h0
      have hzb : z ∈ b.band := hzz.1.1.1.1.1
      have hne1 : ζ (F z) ≠ 1 := fun e => by rw [e] at he; linarith
      have ht0 : 0 < |F z| := abs_pos.2 fun e => hne1 (by rw [e, hζat])
      -- near the point the new function is a function of the foot and the height
      have hev : new =ᶠ[𝓝 z] fun y => H (r y) - ζ (F y) * (H (r y) + 1 / 2) := by
        filter_upwards [hB.mem_nhds hzz.1.1,
          hμ1.filter_mono (nhds_le_nhdsSet (hzKb z hzz hzh)),
          (hfc.continuous.tendsto z).eventually (hρ1.filter_mono (nhds_le_nhdsSet hrP))]
          with y hy hμy hρy
        simp only [new, H₁, lam, wt, indicator_of_mem hy, hμy, hρy]
        ring
      have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
      obtain ⟨d, hd, hζ'⟩ : ∃ d, d ≠ 0 ∧ HasDerivAt ζ d (F z) := by
        have hin :
            HasDerivAt (fun t : ℝ => 1 - (t / w) ^ 2) (-(2 * (F z / w) * (1 / w))) (F z) := by
          simpa using (((hasDerivAt_id (F z)).div_const w).pow 2).const_sub 1
        refine ⟨_, mul_ne_zero (deriv_smoothTransition_pos ?_ ?_).ne' ?_,
          (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt).comp
            (F z) hin⟩
        · rw [sub_pos, sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hw, div_lt_one hw]; exact hzw
        · have : 0 < (F z / w) ^ 2 := by
            have := abs_pos.1 ht0
            positivity
          linarith
        · rw [neg_ne_zero]
          exact mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero (abs_pos.1 ht0) hw.ne'))
            (div_ne_zero one_ne_zero hw.ne')
      have hrf := (hfc z).mdifferentiableAt hd0
      have h1 := ((hH (r z)).mdifferentiableAt hd0).hasMFDerivAt.comp z hrf.hasMFDerivAt
      have h2 := hζ'.hasFDerivAt.hasMFDerivAt.comp z ((hF z).mdifferentiableAt hd0).hasMFDerivAt
      have h3 := (h1.sub (h2.mul (h1.add (hasMFDerivAt_const (1 / 2 : ℝ) z)))).congr_of_eventuallyEq
        hev
      have e1 : mvfderiv (𝓡 3) (fun y => H (r y)) z (b.field z) = 0 :=
        b.mvfderiv_comp_foot_field hF hzb ((hH _).mdifferentiableAt hd0)
      have e1' := (DFunLike.congr_fun h1.mfderiv (b.field z) :).symm.trans e1
      intro h4
      have h5 := (DFunLike.congr_fun h3.mfderiv (b.field z) :).symm.trans h4
      change _ - (ζ (F z) * (_ + 0) + (H (r z) + 1 / 2) *
        (mvfderiv (𝓡 3) F z (b.field z) * d)) = 0 at h5
      rw [show mvfderiv (𝓡 3) F z (b.field z) = 1 from b.field_fst z hzb] at h5
      have hpos' : 0 < H (r z) + 1 / 2 := by linarith [(hP.subset hrP).2.out]
      erw [e1'] at h5
      exact mul_ne_zero hpos'.ne' hd (by linarith)
  · have hw0 : wt z = 0 := hwzero z hzh fun h' => h'.2.ne ht
    have hH0 : H z = 0 :=
      hor.elim id fun h' => (hH₁0 z hzh).1.1 (by simpa [new, hw0] using h')
    have h1 := ((hH₁0 z hzh).1.2 hH0)
    refine ⟨hH0, hdnew z hw0 ((hH₁0 z hzh).2 h1), ?_⟩
    have hr0 : H (r z) = 0 := (hzval z hz hzh).1.symm.trans h1
    have hrC : r z ∈ C := ⟨hP.superset ⟨⟨(hBside z hz.1.1 hzh).1.2, hBU z hz.1.1⟩, hr0.ge⟩, hr0⟩
    have hmem := (hshort (F z) ((hBside z hz.1.1 hzh).2.2.trans (min_le_left _ _))).2 _ hrC
    rw [show b.flow (F z) (r z) = z from b.flow_foot z] at hmem
    exact ⟨hΩ₂ z hmem, hΩ₃ z hmem⟩
  · have := (hmkz p hp 0 (by rw [abs_zero]; exact hw.le)).1
    rwa [b.isFlowOf.map_zero] at this
  · intro J hJ
    set X := {x | x ∈ zone ∧ 0 ≤ h x ∧ H x = 0 ∧ F x ∈ J}
    have hfoot : ∀ x : X, r x.1 ∈ C := fun x => by
      have h1 := ((hH₁0 x.1 x.2.2.1).1.2 x.2.2.2.1)
      have h0 : H (r x.1) = 0 := (hzval x.1 x.2.1 x.2.2.1).1.symm.trans h1
      exact ⟨hP.superset ⟨⟨(hBside x.1 x.2.1.1.1 x.2.2.1).1.2, hBU _ x.2.1.1.1⟩, h0.ge⟩, h0⟩
    have hin : ∀ q : C × J, b.flow q.2 q.1 ∈ X := fun q => by
      obtain ⟨h1, h2, h3, h4⟩ := hmkz q.1 q.1.2.1 q.2 (abs_le.2 (hJ q.2.2))
      refine ⟨h1, h2, (hH₁0 _ h2).1.1 ?_, h3.symm ▸ q.2.2⟩
      rw [(hzval _ h1 h2).1, h4]
      exact q.1.2.2
    refine ⟨{ toFun := fun x => (⟨_, hfoot x⟩, ⟨F x.1, x.2.2.2.2⟩)
              invFun := fun q => ⟨_, hin q⟩
              left_inv := fun x => Subtype.ext (b.flow_foot x.1)
              right_inv := fun q => by
                obtain ⟨-, -, h3, h4⟩ := hmkz q.1 q.1.2.1 q.2 (abs_le.2 (hJ q.2.2))
                exact Prod.ext (Subtype.ext h4) (Subtype.ext h3)
              continuous_toFun := ((hfc.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
                ((hF.continuous.comp continuous_subtype_val).subtype_mk _)
              continuous_invFun := (hflow.comp ((continuous_subtype_val.comp continuous_snd).prodMk
                (continuous_subtype_val.comp continuous_fst))).subtype_mk _ },
      fun x => (b.sign_iff x.1 x.2.1.1.1.1.1.1).1⟩
  · intro σ hσ
    have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, one_mul]
    have habs : ∀ t : ℝ, 0 < σ * t → |t| = σ * t := fun t ht => by
      rw [← abs_of_pos ht, abs_mul, hσ, one_mul]
    have hζσ : ∀ t, 0 < σ * t → ζ t = ζ (σ * t) := fun t ht => by
      rw [← habs t ht]
      simp only [ζ, div_pow, sq_abs]
    have hζanti : StrictAntiOn ζ (Icc 0 w) := fun x hx y hy hxy => by
      refine smoothTransition_strictMonoOn ⟨?_, ?_⟩ ⟨?_, ?_⟩
        (sub_lt_sub_left (pow_lt_pow_left₀ (div_lt_div_of_pos_right hxy hw)
          (div_nonneg hx.1 hw.le) two_ne_zero) 1)
      · rw [sub_nonneg, sq_le_one_iff₀ (div_nonneg hy.1 hw.le), div_le_one hw]; exact hy.2
      · linarith [sq_nonneg (y / w)]
      · rw [sub_nonneg, sq_le_one_iff₀ (div_nonneg hx.1 hw.le), div_le_one hw]; exact hx.2
      · linarith [sq_nonneg (x / w)]
    set E := {x | x ∈ zone ∧ 0 ≤ h x ∧ new x = 0 ∧ |F x| ≤ w ∧ 0 < σ * F x}
    have hEeq : E = ((fun q : ℝ × N => b.flow q.1 q.2) '' (Icc (-w) w ×ˢ P)) ∩
        {x | new x = 0} ∩ {x | 0 ≤ σ * F x} := by
      ext x
      refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨(F x, r x),
        ⟨abs_le.1 h4, ((hzero x h1 h2).1 h3).1⟩, b.flow_foot x⟩, h3⟩, h5.le⟩, ?_⟩
      rintro ⟨⟨⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩, h0⟩, hσt⟩
      obtain ⟨h1, h2, h3, h4⟩ := hmkz p hp t (abs_le.2 ht)
      refine ⟨h1, h2, h0, h3.symm ▸ abs_le.2 ht, lt_of_le_of_ne hσt fun e => ?_⟩
      have h6 := ((hzero _ h1 h2).1 h0).2
      rw [(mul_eq_zero.1 e.symm).resolve_left (fun h => by simp [h] at hσ), hζat] at h6
      linarith
    have hEc : IsCompact E := by
      rw [hEeq]
      exact ((((isCompact_Icc.prod hPc).image hflow)).inter_right
        (isClosed_eq hnew.continuous continuous_const)).inter_right
        (isClosed_le continuous_const (continuous_const.mul hF.continuous))
    have := isCompact_iff_compactSpace.1 hEc
    let f : E → P := fun x => ⟨r x, ((hzero x x.2.1 x.2.2.1).1 x.2.2.2.1).1⟩
    have hf : Continuous f := (hfc.continuous.comp continuous_subtype_val).subtype_mk _
    refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fun x y hxy => ?_,
      fun ⟨p, hp⟩ => ?_⟩), fun x => (b.sign_iff x.1 x.2.1.1.1.1.1.1).1⟩
    · have hrxy : r x = r y := congrArg Subtype.val hxy
      obtain ⟨hpx, hx⟩ := (hzero x x.2.1 x.2.2.1).1 x.2.2.2.1
      have hy := ((hzero y y.2.1 y.2.2.1).1 y.2.2.2.1).2
      have hh' : 0 < H (r x) + 1 / 2 := by linarith [(hP.subset hpx).2.out]
      rw [hrxy] at hx hh'
      have hz : ζ (σ * F x) = ζ (σ * F y) := by
        rw [← hζσ _ x.2.2.2.2.2, ← hζσ _ y.2.2.2.2.2]
        exact mul_right_cancel₀ hh'.ne' (hx.symm.trans hy)
      have ht := hζanti.injOn ⟨x.2.2.2.2.2.le, (habs _ x.2.2.2.2.2).symm.trans_le x.2.2.2.2.1⟩
        ⟨y.2.2.2.2.2.le, (habs _ y.2.2.2.2.2).symm.trans_le y.2.2.2.2.1⟩ hz
      refine Subtype.ext ?_
      rw [← b.flow_foot x.1, ← b.flow_foot y.1, show b.foot x.1 = b.foot y.1 from hrxy]
      exact congrArg (b.flow · _) (mul_left_cancel₀ (fun h => by simp [h] at hσ) ht)
    · have hh' : 0 ≤ H p := (hP.subset hp).2
      obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' hw.le hζc.continuous.continuousOn
        (show H p / (H p + 1 / 2) ∈ Icc (ζ w) (ζ 0) by
          rw [(hζ0 w).2 (le_abs_self w), hζat]
          exact ⟨div_nonneg hh' (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩)
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun e => by
        rw [← e, hζat, eq_div_iff (by linarith : H p + 1 / 2 ≠ 0)] at hte
        linarith
      have hσt : σ * (σ * t) = t := by rw [← mul_assoc, hσ2, one_mul]
      have hσtw : |σ * t| ≤ w := by rw [abs_mul, hσ, one_mul, abs_of_pos ht0]; exact ht.2
      obtain ⟨hz, hzh, hFt, hrp⟩ := hmkz p hp (σ * t) hσtw
      refine ⟨⟨b.flow (σ * t) p, hz, hzh, (hzero _ hz hzh).2 ⟨by rw [hrp]; exact hp, ?_⟩,
        by rwa [hFt], by rw [hFt, hσt]; exact ht0⟩, Subtype.ext hrp⟩
      rw [hrp, hFt, hζσ _ (by rw [hσt]; exact ht0), hσt, hte, div_mul_cancel₀ _ (by linarith)]

end Manifold3.DoubleSum

end
