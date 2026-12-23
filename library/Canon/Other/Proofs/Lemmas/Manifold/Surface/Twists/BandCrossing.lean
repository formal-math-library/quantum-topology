import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FibredBands
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange

/-!
# A curve crossing the core of a band, in its coordinates

A curve crossing the core of a band runs, near the crossing, along a path in the coordinates whose
height increases; away from the crossing it misses thin bands.

## Main results

* `Canon.exists_crossing_lift`
* `Canon.IsBandOn.exists_strip_avoid`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- The images of two vectors of the plane under a bijection span exactly when their determinant is
nonzero. -/
theorem span_image_pair_eq_top_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : ℝ × ℝ →L[ℝ] V} (hD : Bijective D) (v u : ℝ × ℝ) :
    Submodule.span ℝ {D v, D u} = ⊤ ↔ v.1 * u.2 - v.2 * u.1 ≠ 0 := by
  rw [← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image]
  have hmap : Submodule.map (D : ℝ × ℝ →ₗ[ℝ] V) (Submodule.span ℝ {v, u}) = ⊤ ↔
      Submodule.span ℝ {v, u} = ⊤ := by
    constructor
    · exact fun h => Submodule.map_injective_of_injective hD.1 (h.trans
        ((Submodule.map_top _).trans (LinearMap.range_eq_top.2 hD.2)).symm)
    · intro h
      rw [h, Submodule.map_top]
      exact LinearMap.range_eq_top.2 hD.2
  rw [hmap]
  constructor
  · intro h h0
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1
      (h.symm ▸ Submodule.mem_top (x := ((1 : ℝ), (0 : ℝ))))
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1
      (h.symm ▸ Submodule.mem_top (x := ((0 : ℝ), (1 : ℝ))))
    simp only [Prod.ext_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hab hcd
    have : (a * d - b * c) * (v.1 * u.2 - v.2 * u.1) = 1 := by
      linear_combination (c * v.2 + d * u.2) * hab.1 - (c * v.1 + d * u.1) * hab.2 + hcd.2
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  · intro h
    refine Submodule.eq_top_iff'.2 fun p => Submodule.mem_span_pair.2
      ⟨(p.1 * u.2 - p.2 * u.1) / (v.1 * u.2 - v.2 * u.1),
        (v.1 * p.2 - v.2 * p.1) / (v.1 * u.2 - v.2 * u.1), ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;> ring

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A curve meeting another only at its point at parameter zero meets it only at integer
parameters. -/
theorem SimpleClosedCurve.exists_int_of_inter_subset {a b : SimpleClosedCurve (𝓡 2) F}
    (h : a.range ∩ b.range ⊆ {a 0}) (s t : ℝ) (hst : a s = b t) : ∃ m : ℤ, s = m := by
  obtain ⟨m, hm⟩ := a.injective_mod 0 s (h ⟨⟨s, rfl⟩, t, hst.symm⟩).symm
  exact ⟨m, by rw [hm, zero_add]⟩

variable {e : ℝ × ℝ → F} {w : ℝ}

/-- The velocity of a curve, through a path in the coordinates of a band. -/
theorem IsBandOn.velocity_eq (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    {γ : SimpleClosedCurve (𝓡 2) F} {L : ℝ → ℝ × ℝ} {t : ℝ} (hL : DifferentiableAt ℝ L t)
    (hmem : L t ∈ strip w) (hev : ∀ᶠ u in 𝓝 t, e (L u) = γ u) :
    γ.velocity t = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (L t) (deriv L t) := by
  have hev' : γ.toFun =ᶠ[𝓝 t] e ∘ L := hev.mono fun u hu => hu.symm
  rw [SimpleClosedCurve.velocity, hev'.mfderiv_eq, mfderiv_comp t
    ((he.contMDiffAt _ hmem).mdifferentiableAt (by simp)) hL.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- The velocity of the core of a band. -/
theorem IsBandOn.velocity_core (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    {g : SimpleClosedCurve (𝓡 2) F} (hcore : ∀ x, e (x, 0) = g x) (x : ℝ) :
    g.velocity x = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (x, 0) (1, 0) := by
  have hd : HasDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ)) (1, 0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const _ _)
  exact (he.velocity_eq hd.differentiableAt (mk_zero_mem_strip he.pos x) (.of_forall hcore)).trans
    (congrArg (fun v : ℝ × ℝ => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (x, 0) v) hd.deriv)

variable [T2Space F]

/-- Away from its crossing with the core a curve misses a thin strip. -/
theorem IsBandOn.exists_strip_avoid (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    {g y : SimpleClosedCurve (𝓡 2) F} (hcore : ∀ x, e (x, 0) = g x)
    (h1 : ∀ s t, y s = g t → ∃ m : ℤ, s = m) {η : ℝ} (hη : 0 < η) :
    ∃ w' : ℝ, 0 < w' ∧ w' ≤ w ∧ ∀ t, y t ∈ e '' strip w' → ∃ m : ℤ, |t - m| < η := by
  obtain ⟨η', hη', hη'η, hη'1⟩ : ∃ η', 0 < η' ∧ η' ≤ η ∧ η' < 1 / 2 :=
    ⟨min η (1 / 4), lt_min hη (by norm_num), min_le_left _ _,
      by linarith [min_le_right η (1 / 4)]⟩
  set K := y.toFun '' Icc η' (1 - η') with hK
  have hKc : IsClosed K := (isCompact_Icc.image y.contMDiff_toFun.continuous).isClosed
  obtain ⟨w', hw', hw'w, hsub⟩ := he.exists_image_subset hKc.isOpen_compl fun x => by
    rintro ⟨s, ⟨hs₁, hs₂⟩, hs⟩
    rw [hcore] at hs
    obtain ⟨m, rfl⟩ := h1 s x hs
    have h0 : ((0 : ℤ) : ℝ) < m ∧ (m : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      constructor <;> linarith
    have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
    omega
  refine ⟨w', hw', hw'w, fun t ht => ?_⟩
  by_contra! hcon
  refine hsub ht ⟨Int.fract t, ⟨?_, ?_⟩, ?_⟩
  · have := hcon ⌊t⌋
    rw [show t - (⌊t⌋ : ℝ) = Int.fract t from rfl, abs_of_nonneg (Int.fract_nonneg t)] at this
    linarith
  · have := hcon (⌊t⌋ + 1)
    rw [show t - ((⌊t⌋ + 1 : ℤ) : ℝ) = Int.fract t - 1 by rw [Int.fract]; push_cast; ring,
      abs_of_neg (by linarith [Int.fract_lt_one t])] at this
    linarith
  · conv_rhs => rw [← Int.fract_add_floor t]
    simpa using (y.periodic.int_mul ⌊t⌋ (Int.fract t)).symm

variable [IsManifold (𝓡 2) ∞ F]

/-- A curve crossing the core of a band at a point is, after a change of parameter, a path in the
coordinates there whose height increases. -/
theorem exists_crossing_lift (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    {g y : SimpleClosedCurve (𝓡 2) F} (hcore : ∀ x, e (x, 0) = g x) (ht : y.IsTransverse g)
    {x₀ : ℝ} (hy : g x₀ ∈ y.range) :
    ∃ (y' : SimpleClosedCurve (𝓡 2) F) (L : ℝ → ℝ × ℝ), y'.range = y.range ∧ y' 0 = g x₀ ∧
      L 0 = (x₀, 0) ∧ 0 < (deriv L 0).2 ∧
      ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ L t ∧ L t ∈ strip w ∧ e (L t) = y' t := by
  -- a lift for any parameter which starts at the crossing
  have hlift : ∀ y' : SimpleClosedCurve (𝓡 2) F, y'.range = y.range → y' 0 = g x₀ →
      ∃ L : ℝ → ℝ × ℝ, L 0 = (x₀, 0) ∧ (deriv L 0).2 ≠ 0 ∧
        ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ L t ∧ L t ∈ strip w ∧ e (L t) = y' t := by
    intro y' hr h0
    obtain ⟨L, hL, hL0, hev⟩ := he.exists_lift (z := (0 : ℝ)) (mk_zero_mem_strip he.pos x₀)
      y'.contMDiff_toFun (by rw [hcore]; exact h0.symm)
    have hmem : ∀ᶠ t in 𝓝 0, L t ∈ strip w := hL.continuousAt.eventually
      ((isOpen_strip w).mem_nhds (hL0 ▸ mk_zero_mem_strip he.pos x₀))
    refine ⟨L, hL0, fun hz => ?_, (hev.and hmem).mono fun t h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have hspan := (ht.of_range_eq hr rfl) 0 x₀ h0
    rw [he.velocity_eq (hL.differentiableAt (by simp)) hmem.self_of_nhds (hev.mono fun t h => h.2),
      he.velocity_core hcore, hL0] at hspan
    exact (span_image_pair_eq_top_iff (he.bijective_mfderiv _ (mk_zero_mem_strip he.pos x₀)) _ _).1
      hspan (show (deriv L 0).1 * 0 - (deriv L 0).2 * 1 = 0 by linarith)
  obtain ⟨s₀, hs₀⟩ := hy
  obtain ⟨y₁, hy₁, hr₁, -⟩ := y.exists_shift s₀
  have h₁ : y₁ 0 = g x₀ := by rw [hy₁, zero_add, hs₀]
  obtain ⟨L, hL0, hne, hev⟩ := hlift y₁ hr₁ h₁
  rcases hne.lt_or_gt with hneg | hpos
  · refine ⟨y₁.reparam _ SimpleClosedCurve.isParameterChange_neg, fun t => L (-t),
      (y₁.range_reparam _).trans hr₁, by rw [← h₁]; exact congrArg y₁.toFun neg_zero,
      by simp [hL0], ?_, ?_⟩
    · rw [deriv_comp_neg, neg_zero, Prod.snd_neg]
      linarith
    · filter_upwards [(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hev] with t h
      exact ⟨h.1.comp t (f := fun t : ℝ => -t) contDiffAt_id.neg, h.2.1, h.2.2⟩
  · exact ⟨y₁, L, hr₁, h₁, hL0, hpos, hev⟩

end Canon
