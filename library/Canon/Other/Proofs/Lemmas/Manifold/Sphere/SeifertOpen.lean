import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.SeifertFibration
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface

/-!
# Invariant open subsets of the three-sphere are Seifert fibred

An open subset of the sphere that contains the orbit of each of its points under the circle
action of coprime non-zero weights inherits a Seifert fibration by those orbits: about a regular
orbit the model is the trivially fibred solid torus, about the two coordinate circles a thin
standard tube.
-/

noncomputable section

open Set Topology Filter

namespace Canon

namespace SphereThree

variable {p : ℤ} {q : ℕ} {x : SphereThree} {U : Set SphereThree}

/-- The circle action of weights `(q, p)` in the coordinates of the standard tube. -/
def tubeRotation (p : ℤ) (q : ℕ) (u : Circle) : Circle × ℂ ≃ₜ Circle × ℂ :=
  (Homeomorph.mulLeft (u ^ q)).prodCongr
    (Homeomorph.mulLeft₀ ((u ^ p : Circle) : ℂ) (Circle.coe_ne_zero _))

lemma standardTubeMap_tubeRotation (p : ℤ) (q : ℕ) (u : Circle) (s : Circle × ℂ) :
    standardTubeMap (tubeRotation p q u s) = weightedRotation p q u (standardTubeMap s) := by
  refine ext_coord ?_ ?_ <;>
    simp [tubeRotation, weightedRotation, firstCoord_standardTubeMap, secondCoord_standardTubeMap,
      Complex.normSq_mul] <;> ring

lemma standardTubeMap_image_orbit (p : ℤ) (q : ℕ) (s : Circle × ℂ) :
    standardTubeMap '' range (fun u => tubeRotation p q u s) =
      weightedOrbit p q (standardTubeMap s) := by
  rw [← range_comp]
  exact congrArg range (funext fun u => standardTubeMap_tubeRotation p q u s)

lemma exists_standardTubeMap_eq (h : firstCoord x ≠ 0) : ∃ s, standardTubeMap s = x := by
  set a := firstCoord x
  set b := secondCoord x
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 h
  refine ⟨(⟨a / (‖a‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hpos.ne'])⟩, b / (‖a‖ : ℂ)), ?_⟩
  have hc : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hN : Real.sqrt (1 + Complex.normSq (b / (‖a‖ : ℂ))) = ‖a‖⁻¹ := by
    rw [Real.sqrt_eq_iff_eq_sq (by linarith [Complex.normSq_nonneg (b / (‖a‖ : ℂ))])
      (inv_nonneg.2 (norm_nonneg _))]
    have h1 := normSq_firstCoord_add x
    rw [Complex.normSq_eq_norm_sq a] at h1
    rw [Complex.normSq_div, Complex.normSq_ofReal]
    field_simp
    linear_combination h1
  refine ext_coord ?_ ?_
  · rw [firstCoord_standardTubeMap]
    dsimp only
    rw [hN]
    push_cast
    field_simp
    rfl
  · rw [secondCoord_standardTubeMap]
    dsimp only
    rw [hN]
    push_cast
    field_simp
    rfl

/-- The first coordinate of the chart about a regular orbit: a transversal disc of radius `ε`
carried round by the action. -/
def regularChart (p : ℤ) (q : ℕ) (s : Circle × ℂ) (ε : ℝ) (v : SolidTorus) : Circle × ℂ :=
  tubeRotation p q v.1 (s.1, s.2 + ε * (v.2 : ℂ))

lemma continuous_regularChart (p : ℤ) (q : ℕ) (s : Circle × ℂ) (ε : ℝ) :
    Continuous (regularChart p q s ε) := by
  unfold regularChart
  simp [tubeRotation]
  exact ⟨by fun_prop, Continuous.mul
    (Continuous.zpow₀ (by fun_prop) p fun _ => Or.inl (Circle.coe_ne_zero _)) (by fun_prop)⟩

lemma regularChart_injective (p : ℤ) (q : ℕ) (s : Circle × ℂ) {ε : ℝ}
    (hε : 0 < ε)
    (hsmall : ∀ ζ : Circle, ζ ^ q = 1 → ζ ≠ 1 → 2 * ε < ‖(((ζ ^ p : Circle) : ℂ) - 1) * s.2‖) :
    Function.Injective (regularChart p q s ε) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  simp only [regularChart, tubeRotation, Homeomorph.coe_prodCongr, Prod.map_apply,
    Homeomorph.coe_mulLeft, Homeomorph.coe_mulLeft₀, Prod.mk.injEq, mul_left_inj] at h
  obtain ⟨h1, h2⟩ := h
  have hζ : (u * u'⁻¹) ^ q = 1 := by rw [mul_pow, inv_pow, h1, mul_inv_cancel]
  have hmain : ((((u * u'⁻¹) ^ p : Circle) : ℂ)) * (s.2 + ε * (v : ℂ)) =
      s.2 + ε * (v' : ℂ) := by
    rw [mul_zpow, Circle.coe_mul, mul_comm ((u ^ p : Circle) : ℂ), mul_assoc, h2, ← mul_assoc,
      ← Circle.coe_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Circle.coe_one, one_mul]
  rcases eq_or_ne (u * u'⁻¹) 1 with h0 | h0
  · rw [h0, one_zpow, Circle.coe_one, one_mul, add_right_inj] at hmain
    rw [mul_inv_eq_one.1 h0,
      Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') hmain)]
  · exfalso
    set c : ℂ := (((u * u'⁻¹) ^ p : Circle) : ℂ)
    have hb := hsmall _ hζ h0
    have : (c - 1) * s.2 = (ε : ℂ) * ((v' : ℂ) - c * (v : ℂ)) := by linear_combination hmain
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] at hb
    have hv : ‖(v : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
    have hv' : ‖(v' : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 v'.2
    have : ‖(v' : ℂ) - c * (v : ℂ)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Circle.norm_coe, one_mul]
      linarith
    nlinarith

lemma range_regularChart_mem_nhds (p : ℤ) (hq : 0 < q) (s : Circle × ℂ) {ε : ℝ} (hε : 0 < ε) :
    range (regularChart p q s ε) ∈ 𝓝 s := by
  let root : Circle × ℂ → Circle := fun t =>
    Circle.exp (Complex.arg ((t.1 / s.1 : Circle) : ℂ) / q)
  let disc : Circle × ℂ → ℂ := fun t =>
    (((((root t) ^ p)⁻¹ : Circle) : ℂ) * t.2 - s.2) / (ε : ℂ)
  have hroot : ∀ t, root t ^ q = t.1 / s.1 := fun t => by
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hq.ne'),
      Circle.exp_arg]
  have hrc : ContinuousAt root s := by
    refine (by fun_prop : Continuous Circle.exp).continuousAt.comp (ContinuousAt.div_const ?_ _)
    refine ContinuousAt.comp (x := s) (g := Complex.arg) ?_ (by fun_prop)
    exact Complex.continuousAt_arg (by simp)
  have hroot1 : root s = 1 := by simp [root]
  have hdisc : ContinuousAt disc s := by
    refine ContinuousAt.div_const (ContinuousAt.sub (ContinuousAt.mul ?_ continuousAt_snd)
      continuousAt_const) _
    exact continuous_subtype_val.continuousAt.comp ((hrc.zpow p).inv)
  have hd : disc ⁻¹' Metric.closedBall 0 1 ∈ 𝓝 s :=
    hdisc.preimage_mem_nhds (by
      simpa [disc, hroot1] using Metric.closedBall_mem_nhds (0 : ℂ) one_pos)
  refine Filter.mem_of_superset hd fun t ht => ⟨(root t, ⟨disc t, ht⟩), ?_⟩
  simp only [regularChart, tubeRotation, Homeomorph.coe_prodCongr, Prod.map_apply,
    Homeomorph.coe_mulLeft, Homeomorph.coe_mulLeft₀, hroot, div_mul_cancel]
  refine Prod.ext rfl ?_
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  simp only [disc, mul_div_cancel₀ _ hε', add_sub_cancel, ← mul_assoc, ← Circle.coe_mul,
    mul_inv_cancel, Circle.coe_one, one_mul]

/-- A chart about a regular orbit in an invariant open subset of the tube. -/
lemma exists_regular_chart {V : Set (Circle × ℂ)} (hV : IsOpen V)
    (hinv : ∀ u, ∀ t ∈ V, tubeRotation p q u t ∈ V) (hq : 0 < q) (hpq : IsCoprime p (q : ℤ))
    {s : Circle × ℂ} (hs : s ∈ V) (hne : s.2 ≠ 0) :
    ∃ ψ : SolidTorus → Circle × ℂ, IsEmbedding ψ ∧ range ψ ⊆ V ∧
      range ψ ∈ 𝓝ˢ (range fun u => tubeRotation p q u s) ∧
      ∀ v, ∃ t, ψ '' fibredSolidTorusFiber 0 1 v = range fun u => tubeRotation p q u t := by
  have hqne : q ≠ 0 := hq.ne'
  have hfin : {ζ : Circle | ζ ^ q = 1}.Finite := by
    refine Set.Finite.subset ((Polynomial.nthRoots q (1 : ℂ)).toFinset.finite_toSet.preimage
      Subtype.val_injective.injOn) fun ζ (hζ : ζ ^ q = 1) => ?_
    have h' : (ζ : ℂ) ^ q = 1 :=
      (Circle.coe_pow ζ q).symm.trans ((congrArg Subtype.val hζ).trans Circle.coe_one)
    simpa [Polynomial.mem_nthRoots hq] using h'
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ ζ ∈ {ζ : Circle | ζ ^ q = 1},
      ζ ≠ 1 → 2 * ε < ‖(((ζ ^ p : Circle) : ℂ) - 1) * s.2‖ := by
    rw [hfin.eventually_all]
    intro ζ hζ
    by_cases h : ζ = 1
    · simp [h]
    have hne' : ((ζ ^ p : Circle) : ℂ) - 1 ≠ 0 := by
      intro h'
      have hp : ζ ^ p = 1 := Circle.ext ((sub_eq_zero.1 h').trans Circle.coe_one.symm)
      obtain ⟨a, b, hab⟩ := hpq
      apply h
      calc ζ = ζ ^ (a * p + b * (q : ℤ)) := by rw [hab, zpow_one]
        _ = (ζ ^ p) ^ a * (ζ ^ q) ^ b := by
          rw [zpow_add, ← zpow_mul, mul_comm p, ← zpow_natCast, ← zpow_mul, mul_comm (q : ℤ)]
        _ = 1 := by rw [hp, hζ, one_zpow, one_zpow, mul_one]
    have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul (2 : ℝ)).tendsto 0
    exact (this.eventually_lt_const (norm_pos_iff.2 (mul_ne_zero hne' hne))).mono fun ε hε _ => hε
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV s hs
  obtain ⟨ε, ⟨hε1, hε2⟩, hε⟩ :=
    (((h1.and (eventually_lt_nhds hδ)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨regularChart p q s ε, ((continuous_regularChart p q s ε).isClosedEmbedding
    (regularChart_injective p q s hε fun ζ h => hε1 ζ h)).isEmbedding, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨u, v⟩, rfl⟩
    refine hinv u _ (hball ?_)
    have hv : ‖(v : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
    have hb : ε * ‖(v : ℂ)‖ < δ := lt_of_le_of_lt (mul_le_of_le_one_right hε.le hv) hε2
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hδ, by simpa [dist_eq_norm, abs_of_pos hε] using hb⟩
  · refine mem_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨u, rfl⟩
    refine Filter.mem_of_superset ((tubeRotation p q u).isOpenMap.image_mem_nhds
      (range_regularChart_mem_nhds p hq s hε)) ?_
    rintro _ ⟨_, ⟨⟨w, v⟩, rfl⟩, rfl⟩
    refine ⟨(u * w, v), ?_⟩
    simp [regularChart, tubeRotation, mul_pow, mul_zpow, mul_assoc]
  · intro v
    refine ⟨regularChart p q s ε v, ?_⟩
    rw [fibredSolidTorusFiber, ← range_comp]
    refine congrArg range (funext fun u => ?_)
    simp only [Function.comp_apply, regularChart, tubeRotation, Homeomorph.coe_prodCongr,
      Prod.map_apply, Homeomorph.coe_mulLeft, Homeomorph.coe_mulLeft₀, pow_one, neg_zero,
      zpow_zero, coe_rotateDisc, Circle.coe_one, one_mul]
    simp [mul_pow, mul_zpow, mul_assoc]

/-- A thin standard tube about the first coordinate circle inside an open subset of the tube. -/
lemma exists_core_chart {V : Set (Circle × ℂ)} (hV : IsOpen V) (p : ℤ) (q : ℕ)
    (hs : ∀ z : Circle, (z, (0 : ℂ)) ∈ V) :
    ∃ ψ : SolidTorus → Circle × ℂ, IsEmbedding ψ ∧ range ψ ⊆ V ∧
      (∀ z : Circle, range ψ ∈ 𝓝 (z, (0 : ℂ))) ∧
      ∀ v, ∃ t, ψ '' fibredSolidTorusFiber (-p) q v = range fun u => tubeRotation p q u t := by
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, Metric.thickening δ (range fun z : Circle => (z, (0 : ℂ))) ⊆ V :=
    (isCompact_range (by fun_prop)).exists_thickening_subset_open hV (range_subset_iff.2 hs)
  set ε : ℝ := δ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  let ψ : SolidTorus → Circle × ℂ := fun v => (v.1, ε * (v.2 : ℂ))
  refine ⟨ψ, ((by fun_prop : Continuous ψ).isClosedEmbedding fun a b h => ?_).isEmbedding,
    ?_, fun z => ?_, fun v => ⟨ψ v, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    exact Prod.ext h1 (Subtype.ext (mul_left_cancel₀ hε' h2))
  · rintro _ ⟨⟨z, v⟩, rfl⟩
    refine hball (Metric.mem_thickening_iff.2 ⟨(z, 0), mem_range_self z, ?_⟩)
    have hv : ‖(v : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa [ψ] using hδ, ?_⟩
    simpa [ψ, abs_of_pos hε] using
      lt_of_le_of_lt (mul_le_of_le_one_right hε.le hv) (half_lt_self hδ)
  · refine Filter.mem_of_superset ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
      (⟨trivial, Metric.mem_ball_self hε⟩ : (z, (0 : ℂ)) ∈ univ ×ˢ Metric.ball (0 : ℂ) ε)) ?_
    rintro ⟨t, w⟩ ⟨-, hw⟩
    refine ⟨(t, ⟨w / ε, ?_⟩), by simp [ψ, mul_div_cancel₀ _ hε']⟩
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
      div_le_one hε]
    exact (mem_ball_zero_iff.1 hw).le
  · rw [fibredSolidTorusFiber, ← range_comp]
    refine congrArg range (funext fun u => ?_)
    simp [ψ, tubeRotation, coe_rotateDisc]
    ring

lemma weightedRotation_mul (p : ℤ) (q : ℕ) (u v : Circle) (y : SphereThree) :
    weightedRotation p q (u * v) y = weightedRotation p q u (weightedRotation p q v y) := by
  refine ext_coord ?_ ?_ <;> simp [weightedRotation, mul_pow, mul_zpow, mul_assoc]

/-- About an orbit in an invariant open set that meets the domain of the standard tube there is a
fibred solid torus inside the set. -/
lemma exists_chart_of_firstCoord_ne_zero (hU : IsOpen U)
    (hinv : ∀ y ∈ U, weightedOrbit p q y ⊆ U) (hq : 0 < q) (hpq : IsCoprime p (q : ℤ))
    (hx : x ∈ U) (h0 : firstCoord x ≠ 0) :
    ∃ (a : ℤ) (b : ℕ) (φ : SolidTorus → SphereThree), 0 < b ∧ IsCoprime a (b : ℤ) ∧
      IsEmbedding φ ∧ range φ ⊆ U ∧ range φ ∈ 𝓝ˢ (weightedOrbit p q x) ∧
      ∀ v, ∃ y, φ '' fibredSolidTorusFiber a b v = weightedOrbit p q y := by
  obtain ⟨s, rfl⟩ := exists_standardTubeMap_eq h0
  have hV : IsOpen (standardTubeMap ⁻¹' U) := hU.preimage continuous_standardTubeMap
  have hinv' : ∀ u, ∀ t ∈ standardTubeMap ⁻¹' U, tubeRotation p q u t ∈ standardTubeMap ⁻¹' U :=
    fun u t ht => by
      show standardTubeMap _ ∈ U
      rw [standardTubeMap_tubeRotation]
      exact hinv _ ht (mem_range_self u)
  suffices h : ∃ (a : ℤ) (b : ℕ) (ψ : SolidTorus → Circle × ℂ), 0 < b ∧ IsCoprime a (b : ℤ) ∧
      IsEmbedding ψ ∧ range ψ ⊆ standardTubeMap ⁻¹' U ∧
      range ψ ∈ 𝓝ˢ (range fun u => tubeRotation p q u s) ∧
      ∀ v, ∃ t, ψ '' fibredSolidTorusFiber a b v = range fun u => tubeRotation p q u t by
    obtain ⟨a, b, ψ, hb, hab, hψ, hsub, hn, hfib⟩ := h
    refine ⟨a, b, standardTubeMap ∘ ψ, hb, hab,
      isOpenEmbedding_standardTubeMap.isEmbedding.comp hψ, ?_, ?_, fun v => ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact hsub (mem_range_self v)
    · rw [← standardTubeMap_image_orbit, range_comp, mem_nhdsSet_iff_forall]
      rintro _ ⟨t, ht, rfl⟩
      exact isOpenEmbedding_standardTubeMap.isOpenMap.image_mem_nhds
        (mem_nhdsSet_iff_forall.1 hn t ht)
    · obtain ⟨t, ht⟩ := hfib v
      exact ⟨standardTubeMap t, by rw [image_comp, ht, standardTubeMap_image_orbit]⟩
  obtain ⟨z, w⟩ := s
  rcases eq_or_ne w 0 with rfl | hw
  · have hcore : ∀ t : Circle, ∃ u, tubeRotation p q u (z, (0 : ℂ)) = (t, 0) := fun t => by
      obtain ⟨r, hr⟩ := Circle.exp_surjective (t / z)
      refine ⟨Circle.exp (r / q), ?_⟩
      simp [tubeRotation, ← Circle.exp_nsmul, mul_div_cancel₀ r
        (show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne'), hr]
    obtain ⟨ψ, hψ, hsub, hn, hfib⟩ := exists_core_chart hV p q fun t => by
      obtain ⟨u, hu⟩ := hcore t
      exact hu ▸ hinv' u _ hx
    refine ⟨-p, q, ψ, hq, hpq.neg_left, hψ, hsub, mem_nhdsSet_iff_forall.2 ?_, hfib⟩
    rintro _ ⟨u, rfl⟩
    simpa [tubeRotation] using hn (u ^ q * z)
  · obtain ⟨ψ, hψ, hsub, hn, hfib⟩ := exists_regular_chart hV hinv' hq hpq
      (s := (z, w)) hx hw
    exact ⟨0, 1, ψ, one_pos, by simpa using isCoprime_one_right, hψ, hsub, hn, hfib⟩

/-- An invariant open subset of the sphere is Seifert fibred by the orbits of the circle action
of coprime positive weights. -/
theorem isSeifertFibred_of_isOpen_invariant {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : IsCoprime (m : ℤ) (n : ℤ)) (hU : IsOpen U) [Nonempty U]
    (hinv : ∀ y ∈ U, weightedOrbit (m : ℤ) n y ⊆ U) : IsSeifertFibred U := by
  refine ⟨IsOrientableManifold.of_isOpenEmbedding isOrientableManifold_sphere
    hU.isOpenEmbedding_subtypeVal,
    range (fun y : U => Subtype.val ⁻¹' weightedOrbit (m : ℤ) n y.1),
    isSeifertFibration_of_charts ⟨?_, fun y => ?_⟩ ?_⟩
  · rintro ⟨y, hy⟩
    exact (show y ∈ (∅ : Set U) from hy ▸ self_mem_weightedOrbit (m : ℤ) n y.1)
  · refine ⟨_, ⟨mem_range_self y, self_mem_weightedOrbit _ _ _⟩, ?_⟩
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    show _ = Subtype.val ⁻¹' _
    rw [weightedOrbit_eq_of_mem (show y.1 ∈ weightedOrbit (m : ℤ) n z.1 from hz)]
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨a, b, φ, hb, hab, hφ, hsub, hnb, hfib⟩ : ∃ (a : ℤ) (b : ℕ)
      (φ : SolidTorus → SphereThree), 0 < b ∧ IsCoprime a (b : ℤ) ∧
      IsEmbedding φ ∧ range φ ⊆ U ∧ range φ ∈ 𝓝ˢ (weightedOrbit (m : ℤ) n x) ∧
      ∀ v, ∃ y, φ '' fibredSolidTorusFiber a b v = weightedOrbit (m : ℤ) n y := by
    by_cases h0 : firstCoord x ≠ 0
    · exact exists_chart_of_firstCoord_ne_zero hU hinv hn hmn hx h0
    let e : SphereThree ≃ₜ SphereThree :=
      { toFun := swapCoords
        invFun := swapCoords
        left_inv := swapCoords_swapCoords
        right_inv := swapCoords_swapCoords
        continuous_toFun := continuous_swapCoords
        continuous_invFun := continuous_swapCoords }
    have h1 : firstCoord (swapCoords x) ≠ 0 := by
      intro h
      have := normSq_firstCoord_add x
      simp only [swapCoords, firstCoord_ofCoords] at h
      rw [not_not.1 h0, h] at this
      simp at this
    have hinv' : ∀ y ∈ swapCoords ⁻¹' U, weightedOrbit (n : ℤ) m y ⊆ swapCoords ⁻¹' U := by
      intro y hy
      rw [← swapCoords_swapCoords y, ← swapCoords_image_weightedOrbit m n]
      rintro _ ⟨t, ht, rfl⟩
      show swapCoords (swapCoords t) ∈ U
      rw [swapCoords_swapCoords]
      exact hinv _ hy ht
    obtain ⟨a, b, φ, hb, hab, hφ, hsub, hnb, hfib⟩ := exists_chart_of_firstCoord_ne_zero
      (hU.preimage continuous_swapCoords) hinv' hm hmn.symm
      (x := swapCoords x) (show swapCoords (swapCoords x) ∈ U by rwa [swapCoords_swapCoords]) h1
    refine ⟨a, b, swapCoords ∘ φ, hb, hab, e.isEmbedding.comp hφ, ?_, ?_, fun v => ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact hsub (mem_range_self v)
    · rw [range_comp, mem_nhdsSet_iff_forall]
      intro t ht
      have : swapCoords t ∈ weightedOrbit (n : ℤ) m (swapCoords x) := by
        rw [← swapCoords_image_weightedOrbit]
        exact mem_image_of_mem _ ht
      simpa [e, swapCoords_swapCoords] using
        e.isOpenMap.image_mem_nhds (mem_nhdsSet_iff_forall.1 hnb _ this)
    · obtain ⟨y, hy⟩ := hfib v
      exact ⟨swapCoords y, by rw [image_comp, hy, swapCoords_image_weightedOrbit]⟩
  refine ⟨a, b, fun v => ⟨φ v, hsub (mem_range_self v)⟩, hb, hab, hφ.codRestrict U _, ?_,
    fun v => ?_⟩
  · rw [show range (fun v => (⟨φ v, hsub (mem_range_self v)⟩ : U)) = Subtype.val ⁻¹' range φ by
      ext t; simp [Subtype.ext_iff], mem_nhdsSet_iff_forall]
    intro t ht
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds
      (mem_nhdsSet_iff_forall.1 hnb t.1 ht)
  · obtain ⟨y, hy⟩ := hfib v
    have hyU : y ∈ U := by
      obtain ⟨w, -, hw⟩ := hy.ge (self_mem_weightedOrbit _ _ y)
      exact hw ▸ hsub (mem_range_self w)
    refine ⟨⟨y, hyU⟩, ?_⟩
    ext t
    simp [← hy, Subtype.ext_iff]

end SphereThree

end Canon
