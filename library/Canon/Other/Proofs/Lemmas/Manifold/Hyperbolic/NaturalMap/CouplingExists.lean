import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.BoundaryCoupling
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.ConeBall
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.RadialMass
import Canon.Other.Proofs.Lemmas.MeasureTheory.MapDensity
import Canon.Other.Proofs.Lemmas.MeasureTheory.WeakLimit

/-!
# Existence of boundary couplings

A homomorphism of a uniformizing group to the isometries is followed by a measurable equivariant
map of hyperbolic space. Coupling the weights `exp (-s d(x₀, y))` with the Poisson kernels of the
images of `y`, in the ball times the sphere, and letting `s` come down to two gives a coupling.

## Main results

* `Canon.UpperHalfSpace3.exists_isBoundaryCoupling`
-/

noncomputable section

open MeasureTheory Filter Topology Real
open scoped ENNReal NNReal

namespace Canon.UpperHalfSpace3

/-- A uniformizing group has a measurable map of hyperbolic space following a homomorphism to the
isometries. -/
theorem exists_measurable_equivariant {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {X : Type*} [TopologicalSpace X] (hΓ : IsUniformizingGroup Γ X)
    (φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) :
    ∃ f : UpperHalfSpace3 → UpperHalfSpace3, Measurable f ∧
      ∀ (γ : Γ) y, f (γ.1 y) = φ γ (f y) := by
  have := hΓ.countable
  obtain ⟨s, hs, huniq⟩ := hΓ.exists_measurableSet_existsUnique
  choose c hc hcu using huniq
  refine ⟨fun y => (φ (c y))⁻¹ default, fun t _ => ?_, fun γ y => ?_⟩
  · have h : (fun y => (φ (c y))⁻¹ default) ⁻¹' t =
        ⋃ γ : Γ, ⋃ _ : (φ γ)⁻¹ default ∈ t, (fun y => γ • y) ⁻¹' s := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨c y, h, hc y⟩, fun ⟨γ, ht, hγ⟩ => hcu y γ hγ ▸ ht⟩
    rw [h]
    exact .iUnion fun γ => .iUnion fun _ => measurable_const_smul γ hs
  · have h : c (γ.1 y) * γ = c y := hcu y _ (show _ • y ∈ s by rw [mul_smul]; exact hc (γ.1 y))
    show (φ (c (γ.1 y)))⁻¹ default = φ γ ((φ (c y))⁻¹ default)
    rw [show c (γ.1 y) = c y * γ⁻¹ by rw [← h, mul_inv_cancel_right], map_mul, map_inv,
      mul_inv_rev, inv_inv, IsometryEquiv.mul_apply]

/-- The weight at a preimage is the weight times a power of the extended distance ratio. -/
theorem radialWeight_inv_apply (s : ℝ) (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    (y : UpperHalfSpace3) :
    radialWeight s (e⁻¹ y) =
      radialWeight s y * ENNReal.ofReal (growth e (coneDirection y) ^ (-s)) := by
  rw [radialWeight, radialWeight, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← e.dist_eq default (e⁻¹ y), IsometryEquiv.apply_inv_self, mul_comm (-s), exp_mul,
    exp_dist_eq_mul_growth, mul_rpow (exp_pos _).le (growth_pos _ _).le, ← exp_mul,
    mul_comm (dist default y)]

/-- Change of variables against the weight. -/
theorem lintegral_radialWeight_comp (s : ℝ) (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    {H : UpperHalfSpace3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, radialWeight s y * H (e y) ∂hyperbolicMeasure =
      ∫⁻ y, radialWeight s y * (ENNReal.ofReal (growth e (coneDirection y) ^ (-s)) * H y)
        ∂hyperbolicMeasure := by
  have h := (measurePreserving_isometryEquiv e).lintegral_comp
    (f := fun y => radialWeight s (e⁻¹ y) * H y)
    (((continuous_radialWeight s).comp e⁻¹.continuous).measurable.mul hH)
  simp only [IsometryEquiv.inv_apply_self] at h
  rw [h]
  exact lintegral_congr fun y => by rw [radialWeight_inv_apply, mul_assoc]

/-- The weight at exponent `s` on the ball. -/
def radialBallMeasure (s : ℝ) : Measure ConeBall :=
  (hyperbolicMeasure.withDensity (radialWeight s)).map coneDirection

/-- Integrals against the weight on the ball. -/
theorem lintegral_radialBallMeasure (s : ℝ) {F : ConeBall → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ b, F b ∂radialBallMeasure s =
      ∫⁻ y, radialWeight s y * F (coneDirection y) ∂hyperbolicMeasure := by
  rw [radialBallMeasure, lintegral_map hF continuous_coneDirection.measurable,
    lintegral_withDensity_eq_lintegral_mul _ (continuous_radialWeight s).measurable
      (g := fun y => F (coneDirection y)) (hF.comp continuous_coneDirection.measurable)]
  rfl

/-- An isometry moves the weight on the ball by a power of the distance ratio. -/
theorem map_smul_radialBallMeasure (s : ℝ) (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    (radialBallMeasure s).map (e • ·) =
      (radialBallMeasure s).withDensity fun b => ENNReal.ofReal (growth e b ^ (-s)) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hd : Measurable fun b => ENNReal.ofReal (growth e b ^ (-s)) :=
    ((continuous_growth e).measurable.pow_const _).ennreal_ofReal
  rw [lintegral_map hF (measurable_const_smul e),
    lintegral_withDensity_eq_lintegral_mul _ hd hF,
    lintegral_radialBallMeasure s (F := fun b => F (e • b)) (hF.comp (measurable_const_smul e)),
    lintegral_radialBallMeasure s (hd.mul hF)]
  simp only [smul_coneDirection, Pi.mul_apply]
  exact lintegral_radialWeight_comp s e (hF.comp continuous_coneDirection.measurable)

/-- The weight at exponent `s` on the ball, coupled to the sphere by the Poisson kernels of the
values of `f`. -/
def pairMeasure (s : ℝ) (f : UpperHalfSpace3 → UpperHalfSpace3) :
    Measure (ConeBall × IdealSphere) :=
  (((hyperbolicMeasure.withDensity (radialWeight s)).prod visualMeasure).withDensity
    fun z => ENNReal.ofReal (poisson (f z.1) z.2)).map (Prod.map coneDirection id)

variable {f : UpperHalfSpace3 → UpperHalfSpace3}

/-- Integrals against the coupled weight. -/
theorem lintegral_pairMeasure (s : ℝ) (hf : Measurable f) {F : ConeBall × IdealSphere → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F z ∂pairMeasure s f =
      ∫⁻ y, radialWeight s y *
        ∫⁻ θ, ENNReal.ofReal (poisson (f y) θ) * F (coneDirection y, θ) ∂visualMeasure
        ∂hyperbolicMeasure := by
  have hp : Measurable fun z : UpperHalfSpace3 × IdealSphere =>
      ENNReal.ofReal (poisson (f z.1) z.2) :=
    (continuous_poisson.measurable.comp
      ((hf.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have hm : Measurable (Prod.map coneDirection (id : IdealSphere → IdealSphere)) :=
    continuous_coneDirection.measurable.prodMap measurable_id
  have hG : Measurable fun z : UpperHalfSpace3 × IdealSphere =>
      ENNReal.ofReal (poisson (f z.1) z.2) * F (coneDirection z.1, z.2) := hp.mul (hF.comp hm)
  rw [pairMeasure, lintegral_map hF hm, lintegral_withDensity_eq_lintegral_mul _ hp
    (g := fun z => F (Prod.map coneDirection id z)) (hF.comp hm)]
  simp only [Pi.mul_apply, Prod.map, id]
  rw [lintegral_prod _ hG.aemeasurable, lintegral_withDensity_eq_lintegral_mul _
    (continuous_radialWeight s).measurable hG.lintegral_prod_right']
  rfl

/-- A pair of isometries intertwined by `f` moves the coupled weight by a power of the distance
ratio. -/
theorem map_smul_pairMeasure (s : ℝ) (hf : Measurable f)
    {e e' : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (he : ∀ y, f (e y) = e' (f y)) :
    (pairMeasure s f).map (fun z => (e • z.1, e' • z.2)) =
      (pairMeasure s f).withDensity fun z => ENNReal.ofReal (growth e z.1 ^ (-s)) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hT : Measurable fun z : ConeBall × IdealSphere => (e • z.1, e' • z.2) :=
    (measurable_fst.const_smul e).prodMk (measurable_snd.const_smul e')
  have hd : Measurable fun z : ConeBall × IdealSphere =>
      ENNReal.ofReal (growth e z.1 ^ (-s)) :=
    (((continuous_growth e).measurable.comp measurable_fst).pow_const _).ennreal_ofReal
  rw [lintegral_map hF hT, lintegral_withDensity_eq_lintegral_mul _ hd hF,
    lintegral_pairMeasure s hf (F := fun z => F (e • z.1, e' • z.2)) (hF.comp hT),
    lintegral_pairMeasure s hf (hd.mul hF)]
  simp only [Pi.mul_apply]
  set H : UpperHalfSpace3 → ℝ≥0∞ := fun y =>
    ∫⁻ θ, ENNReal.ofReal (poisson (f y) θ) * F (coneDirection y, θ) ∂visualMeasure with hH
  have hHm : Measurable H :=
    Measurable.lintegral_prod_right' (f := fun z : UpperHalfSpace3 × IdealSphere =>
      ENNReal.ofReal (poisson (f z.1) z.2) * F (coneDirection z.1, z.2))
      ((continuous_poisson.measurable.comp
        ((hf.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal.mul
        (hF.comp (continuous_coneDirection.measurable.prodMap measurable_id)))
  have key : ∀ y, ∫⁻ θ, ENNReal.ofReal (poisson (f y) θ) *
      F (e • coneDirection y, e' • θ) ∂visualMeasure = H (e y) := fun y => by
    have hcs := lintegral_smul_visualMeasure e'⁻¹
      (f := fun θ => ENNReal.ofReal (poisson (e' (f y)) (e' • θ)) *
        F (e • coneDirection y, e' • θ))
      (((continuous_poisson.comp (Continuous.prodMk continuous_const
          (continuous_const_smul e'))).measurable.ennreal_ofReal).mul
        (hF.comp (measurable_const.prodMk (measurable_const_smul e'))))
    simp only [smul_inv_smul] at hcs
    simp only [hH]
    rw [he y, ← smul_coneDirection, hcs]
    refine lintegral_congr fun θ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (poisson_pos _ _).le, poisson_smul_smul,
      mul_div_cancel₀ _ (poisson_pos _ _).ne']
  rw [show (fun y => radialWeight s y * ∫⁻ θ, ENNReal.ofReal (poisson (f y) θ) *
      F (e • coneDirection y, e' • θ) ∂visualMeasure) = fun y => radialWeight s y * H (e y) from
    funext fun y => by rw [key], lintegral_radialWeight_comp s e hHm]
  refine lintegral_congr fun y => ?_
  rw [hH, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact congrArg _ (lintegral_congr fun θ => mul_left_comm _ _ _)

/-- The first marginal of the coupled weight is the weight on the ball. -/
theorem map_fst_pairMeasure (s : ℝ) (hf : Measurable f) :
    (pairMeasure s f).map Prod.fst = radialBallMeasure s := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF measurable_fst, lintegral_radialBallMeasure s hF,
    lintegral_pairMeasure s hf (F := fun z => F z.1) (hF.comp measurable_fst)]
  refine lintegral_congr fun y => ?_
  dsimp only
  have hp : Measurable fun θ => ENNReal.ofReal (poisson (f y) θ) :=
    (continuous_poisson.comp (Continuous.prodMk continuous_const continuous_id)).measurable
      |>.ennreal_ofReal
  rw [lintegral_mul_const _ hp, lintegral_poisson, one_mul]

/-- The coupled weight has the mass of the weight. -/
theorem pairMeasure_univ (s : ℝ) (hf : Measurable f) :
    pairMeasure s f Set.univ = radialMass s := by
  rw [← lintegral_one, lintegral_pairMeasure s hf measurable_const, radialMass]
  simp [lintegral_poisson]

/-- The mass is positive. -/
theorem radialMass_ne_zero (s : ℝ) : radialMass s ≠ 0 := by
  intro h
  rw [radialMass, lintegral_eq_zero_iff (continuous_radialWeight s).measurable] at h
  have h0 : hyperbolicMeasure = 0 := by
    rw [← ae_eq_bot]
    refine eventually_false_iff_eq_bot.1 (h.mono fun y hy => ?_)
    exact (ENNReal.ofReal_pos.2 (exp_pos _)).ne' hy
  simpa [radialMass, h0] using radialMass_two

/-- A measurable map gives a measure on the ball times the sphere which lives over the sphere at
infinity and which every intertwined pair moves by the inverse square of the distance ratio; so
does every isometry its first marginal. -/
theorem exists_coneBall_limit (hf : Measurable f) :
    ∃ ν : ProbabilityMeasure (ConeBall × IdealSphere),
      (∀ᵐ z ∂(ν : Measure (ConeBall × IdealSphere)), z.1.normForm = 0) ∧
      (∀ e e' : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, (∀ y, f (e y) = e' (f y)) →
        (ν : Measure (ConeBall × IdealSphere)).map (fun z => (e • z.1, e' • z.2)) =
          (ν : Measure (ConeBall × IdealSphere)).withDensity
            fun z => ENNReal.ofReal (growth e z.1 ^ (-2 : ℝ))) ∧
      ∀ e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3,
        ((ν : Measure (ConeBall × IdealSphere)).map Prod.fst).map (e • ·) =
          ((ν : Measure (ConeBall × IdealSphere)).map Prod.fst).withDensity
            fun b => ENNReal.ofReal (growth e b ^ (-2 : ℝ)) := by
  set s : ℕ → ℝ := fun n => 2 + 1 / (n + 1) with hsdef
  have hs2 : ∀ n, 2 < s n := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [hsdef]
    linarith
  have hs : Tendsto s atTop (𝓝 2) := by
    simpa [hsdef] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (2 : ℝ)
  have hprob : ∀ n, IsProbabilityMeasure ((radialMass (s n))⁻¹ • pairMeasure (s n) f) :=
    fun n => ⟨by rw [Measure.smul_apply, smul_eq_mul, pairMeasure_univ _ hf,
      ENNReal.inv_mul_cancel (radialMass_ne_zero _) (radialMass_lt_top (hs2 n)).ne]⟩
  set ν : ℕ → ProbabilityMeasure (ConeBall × IdealSphere) := fun n => ⟨_, hprob n⟩ with hν
  have hνm : ∀ n, (ν n : Measure (ConeBall × IdealSphere)) =
      (radialMass (s n))⁻¹ • pairMeasure (s n) f := fun _ => rfl
  obtain ⟨ν₀, -, hν₀⟩ := isCompact_univ.ultrafilter_le_nhds
    (Ultrafilter.map ν (Ultrafilter.of atTop)) (by simp)
  have hlim : Tendsto ν ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) (𝓝 ν₀) := hν₀
  have hle : ((Ultrafilter.of (atTop : Filter ℕ) : Ultrafilter ℕ) : Filter ℕ) ≤ atTop :=
    Ultrafilter.of_le _
  refine ⟨ν₀, ?_, fun e e' he => ?_, fun e => ?_⟩
  · let g : BoundedContinuousFunction (ConeBall × IdealSphere) ℝ≥0 :=
      .mkOfCompact ⟨fun z => z.1.normForm.toNNReal,
        continuous_real_toNNReal.comp (ConeBall.continuous_normForm.comp continuous_fst)⟩
    have hg : ∀ z, (g z : ℝ≥0∞) = ENNReal.ofReal z.1.normForm := fun _ => rfl
    have h1 := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hlim g
    have h2 : Tendsto (fun n => ∫⁻ z, (g z : ℝ≥0∞) ∂(ν n : Measure (ConeBall × IdealSphere)))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun n => (radialMass (s n))⁻¹ * (4 * radialMass 4)) ?_ (fun n => zero_le)
        fun n => ?_
      · have h4 : 4 * radialMass 4 ≠ ∞ :=
          (ENNReal.mul_lt_top (by norm_num) (radialMass_lt_top (by norm_num))).ne
        have hinv : Tendsto (fun n => (radialMass (s n))⁻¹) atTop (𝓝 0) := by
          rw [← ENNReal.inv_top]
          exact tendsto_inv_iff.2 tendsto_radialMass
        simpa using ENNReal.Tendsto.mul_const hinv (Or.inr h4)
      · simp only [hg]
        rw [hνm, lintegral_smul_measure, smul_eq_mul,
          lintegral_pairMeasure _ hf (F := fun z => ENNReal.ofReal z.1.normForm)
            (ConeBall.continuous_normForm.measurable.comp measurable_fst).ennreal_ofReal]
        refine mul_le_mul_right (le_of_eq_of_le ?_ (lintegral_inv_cosh_sq_le (hs2 n).le)) _
        refine lintegral_congr fun y => ?_
        have hp : Measurable fun θ => ENNReal.ofReal (poisson (f y) θ) :=
          (continuous_poisson.comp (Continuous.prodMk continuous_const continuous_id)).measurable
            |>.ennreal_ofReal
        dsimp only
        rw [lintegral_mul_const _ hp, lintegral_poisson, one_mul, normForm_coneDirection,
          mul_comm]
    have h0 := tendsto_nhds_unique h1 (h2.mono_left hle)
    rw [lintegral_eq_zero_iff (f := fun z => (g z : ℝ≥0∞))
      (ENNReal.continuous_coe.comp g.continuous).measurable] at h0
    filter_upwards [h0] with z hz
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 hz) z.1.normForm_nonneg
  · let W : C(ℝ × (ConeBall × IdealSphere), ℝ) := ⟨fun p => growth e p.2.1 ^ (-p.1),
      ((continuous_growth e).comp (continuous_fst.comp continuous_snd)).rpow continuous_fst.neg
        fun p => Or.inl (growth_pos _ _).ne'⟩
    exact map_eq_withDensity_of_tendsto hlim (T := fun z => (e • z.1, e' • z.2))
      ((continuous_fst.const_smul e).prodMk (continuous_snd.const_smul e'))
      (w₀ := W.curry 2) ((W.curry.continuous.tendsto 2).comp (hs.mono_left hle))
      (fun n z => (rpow_pos_of_pos (growth_pos _ _) _).le)
      fun n => by
        rw [hνm, Measure.map_smul, map_smul_pairMeasure _ hf he, withDensity_smul_measure]
        rfl
  · let W : C(ℝ × ConeBall, ℝ) := ⟨fun p => growth e p.2 ^ (-p.1),
      ((continuous_growth e).comp continuous_snd).rpow continuous_fst.neg
        fun p => Or.inl (growth_pos _ _).ne'⟩
    exact map_eq_withDensity_of_tendsto
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst)
      (continuous_const_smul e) (w₀ := W.curry 2)
      ((W.curry.continuous.tendsto 2).comp (hs.mono_left hle))
      (fun n z => (rpow_pos_of_pos (growth_pos _ _) _).le)
      fun n => by
        rw [ProbabilityMeasure.toMeasure_map, hνm, Measure.map_smul, map_fst_pairMeasure _ hf,
          Measure.map_smul, map_smul_radialBallMeasure, withDensity_smul_measure]
        rfl

/-- The inverse square of the distance ratio on the sphere at infinity is the Poisson kernel. -/
theorem growth_ofIdeal_rpow (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (θ : IdealSphere) :
    growth e (ConeBall.ofIdeal θ) ^ (-2 : ℝ) = poisson (e default) θ := by
  rw [growth_ofIdeal, inv_rpow (sqrt_nonneg _), rpow_neg (sqrt_nonneg _), inv_inv, rpow_two,
    sq_sqrt (poisson_pos _ _).le]

/-- A homomorphism of a uniformizing group to the isometries is followed by a probability measure
on pairs of ideal points that moves by the Poisson kernel, as does its first marginal under every
isometry. -/
theorem exists_coupling_measure {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {X : Type*} [TopologicalSpace X] (hΓ : IsUniformizingGroup Γ X)
    (φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) :
    ∃ P : Measure (IdealSphere × IdealSphere), IsProbabilityMeasure P ∧
      (∀ e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, (P.map Prod.fst).map (e • ·) =
        (P.map Prod.fst).withDensity fun θ => ENNReal.ofReal (poisson (e default) θ)) ∧
      ∀ γ : Γ, P.map (fun z => (γ.1 • z.1, φ γ • z.2)) =
        P.withDensity fun z => ENNReal.ofReal (poisson (γ.1 default) z.1) := by
  obtain ⟨f, hf, hfe⟩ := exists_measurable_equivariant hΓ φ
  obtain ⟨ν, hν0, hνT, hνm⟩ := exists_coneBall_limit hf
  set ι : IdealSphere × IdealSphere → ConeBall × IdealSphere :=
    Prod.map ConeBall.ofIdeal id with hιdef
  have hι : MeasurableEmbedding ι :=
    (ConeBall.isClosedEmbedding_ofIdeal.prodMap .id).measurableEmbedding
  have hrange : Set.range ι = {z | z.1.normForm = 0} := by
    rw [hιdef, Set.range_prodMap, ConeBall.range_ofIdeal, Set.range_id]
    ext z
    simp
  set P := (ν : Measure (ConeBall × IdealSphere)).comap ι with hPdef
  have hP : P.map ι = (ν : Measure (ConeBall × IdealSphere)) := by
    rw [hPdef, hι.map_comap, Measure.restrict_eq_self_of_ae_mem]
    filter_upwards [hν0] with z hz
    rw [hrange]
    exact hz
  have hprob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hι.measurable.aemeasurable).1 (hP ▸ ν.2)
  have hd : ∀ e, Measurable fun b : ConeBall => ENNReal.ofReal (growth e b ^ (-2 : ℝ)) :=
    fun e => ((continuous_growth e).measurable.pow_const _).ennreal_ofReal
  have hfst : (P.map Prod.fst).map ConeBall.ofIdeal =
      (ν : Measure (ConeBall × IdealSphere)).map Prod.fst := by
    rw [← hP, Measure.map_map ConeBall.isClosedEmbedding_ofIdeal.continuous.measurable
      measurable_fst, Measure.map_map measurable_fst hι.measurable]
    rfl
  refine ⟨P, hprob, fun e => ?_, fun γ => ?_⟩
  · refine map_eq_withDensity_of_map ConeBall.isClosedEmbedding_ofIdeal.measurableEmbedding
      (measurable_const_smul e) (measurable_const_smul e) (ConeBall.smul_ofIdeal e) (hd e)
      (fun θ => by rw [growth_ofIdeal_rpow]) ?_
    rw [hfst]
    exact hνm e
  · refine map_eq_withDensity_of_map hι
      ((measurable_fst.const_smul γ.1).prodMk (measurable_snd.const_smul (φ γ)))
      ((measurable_fst.const_smul γ.1).prodMk (measurable_snd.const_smul (φ γ)))
      (fun z => rfl) ((hd γ.1).comp measurable_fst)
      (fun z => congrArg ENNReal.ofReal (growth_ofIdeal_rpow γ.1 z.1)) ?_
    rw [hP]
    exact hνT γ.1 (φ γ) (hfe γ)

/-- A homomorphism of a uniformizing group to the isometries has a boundary coupling. -/
theorem exists_isBoundaryCoupling {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {X : Type*} [TopologicalSpace X] (hΓ : IsUniformizingGroup Γ X)
    (φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) :
    ∃ P, IsBoundaryCoupling φ P := by
  obtain ⟨P, hP, hfst, hsmul⟩ := exists_coupling_measure hΓ φ
  have := Measure.isProbabilityMeasure_map (μ := P) measurable_fst.aemeasurable
  exact ⟨P, hP, eq_visualMeasure_of_map_smul _ hfst, hsmul⟩

end Canon.UpperHalfSpace3

end
