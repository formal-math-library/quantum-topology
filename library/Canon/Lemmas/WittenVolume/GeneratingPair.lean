/-
Pairs in a simply connected compact group with the commutant of the whole group.
-/
import Canon.Lemmas.Lie.GeneratingPair
import Canon.Lemmas.WittenVolume.Differential
import Canon.Lemmas.WittenVolume.InvariantNullSet
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Topology

/-!
# Pairs with the commutant of the whole group

In a simply connected compact group of matrices almost every pair `(a, b)` has the property that
a matrix commuting with `a` and `b` commutes with the whole group.  The exceptional pairs lie in
the zero set of a polynomial in the entries, which does not vanish at a pair near the identity
along two generators of the semisimple complexified Lie algebra.

## Main results

* `WittenVolume.measure_commutant_pair_eq_zero`: the other pairs are null.
-/

open Matrix NormedSpace Filter Topology MeasureTheory Module Set
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace WittenVolume

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SimplyConnectedSpace G] {n : Type*} [Fintype n] [DecidableEq n] {ι : G →* Matrix n n ℂ}
  (hι : Continuous ι) (hinj : Function.Injective ι)

include hι hinj in
/-- Two elements of the complexified Lie algebra of a unitary group whose common commutant is
that of the group. -/
theorem exists_pair_span_commutant (hu : ∀ g, ι g ∈ unitaryGroup n ℂ) :
    ∃ x ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)),
      ∃ y ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)), ∀ M : Matrix n n ℂ,
        M * x = x * M → M * y = y * M → ∀ g, M * ι g = ι g * M := by
  obtain ⟨L, hL, hK⟩ := exists_isKilling_span_lieAlgebra hι hinj hu
  obtain ⟨z, hz⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ L
  have : (LieSubalgebra.engel ℂ z).IsCartanSubalgebra := hz
  obtain ⟨x, y, hxy⟩ := LieAlgebra.IsKilling.exists_pair_forall_mem (LieSubalgebra.engel ℂ z)
  refine ⟨x, hL ▸ x.2, y, hL ▸ y.2, fun M hMx hMy g => ?_⟩
  let S : Submodule ℂ L :=
    { carrier := {a | M * (a : Matrix n n ℂ) = (a : Matrix n n ℂ) * M}
      add_mem' := fun {a b} ha hb => by
        show M * ((a : Matrix n n ℂ) + b) = ((a : Matrix n n ℂ) + b) * M
        rw [Matrix.mul_add, Matrix.add_mul, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        show M * (c • (a : Matrix n n ℂ)) = (c • (a : Matrix n n ℂ)) * M
        rw [mul_smul_comm, smul_mul_assoc, ha] }
  have hS := hxy S hMx hMy fun a ha b hb => by
    show M * ((⁅a, b⁆ : L) : Matrix n n ℂ) = ((⁅a, b⁆ : L) : Matrix n n ℂ) * M
    have ha' : Commute M (a : Matrix n n ℂ) := ha
    have hb' : Commute M (b : Matrix n n ℂ) := hb
    exact ((ha'.mul_right hb').sub_right (hb'.mul_right ha')).eq
  refine forall_of_forall_exp hι (P := fun g => M * ι g = ι g * M) (by simp)
    (fun a b ha hb => ?_) (fun a X hX ha => ?_) g
  · rw [map_mul, ← Matrix.mul_assoc, ha, Matrix.mul_assoc, hb, Matrix.mul_assoc]
  · rw [ha]
    exact (exp_mul_eq_mul_exp
      (hS ⟨X, show X ∈ L.toSubmodule from hL ▸ Submodule.subset_span hX⟩).symm).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SimplyConnectedSpace G] in
/-- The determinantal test of a pair of matrices for having a given commutant: it is analytic,
homogeneous, blind to scalars, nonzero at a given such pair, and a nonzero value at a pair in the
group certifies the commutant. -/
theorem exists_commutant_test (x y : Matrix n n ℂ)
    (h : ∀ M, M * x = x * M → M * y = y * M → ∀ g, M * ι g = ι g * M) :
    ∃ (r : ℕ) (f : Matrix n n ℂ × Matrix n n ℂ → ℂ), AnalyticOnNhd ℂ f univ ∧ f (x, y) ≠ 0 ∧
      (∀ (s : ℂ) p, f (s • p) = s ^ r * f p) ∧ (∀ p, f (p - (1, 1)) = f p) ∧
      ∀ a b, f (ι a, ι b) ≠ 0 →
        ∀ M, M * ι a = ι a * M → M * ι b = ι b * M → ∀ g, M * ι g = ι g * M := by
  let C : Submodule ℂ (Matrix n n ℂ) :=
    { carrier := {M | ∀ g, M * ι g = ι g * M}
      add_mem' := fun ha hb g => by rw [Matrix.add_mul, Matrix.mul_add, ha g, hb g]
      zero_mem' := fun g => by simp
      smul_mem' := fun c M hM g => by rw [mul_smul_comm, smul_mul_assoc, hM g] }
  obtain ⟨V, hV⟩ := C.exists_isCompl
  let T : Matrix n n ℂ × Matrix n n ℂ →ₗ[ℂ] V →ₗ[ℂ] Matrix n n ℂ × Matrix n n ℂ :=
    LinearMap.mk₂ ℂ (fun p v => (p.1 * (v : Matrix n n ℂ) - v * p.1, p.2 * v - v * p.2))
      (fun p q v => Prod.ext
        (by simp only [Prod.fst_add, add_mul, mul_add]; abel)
        (by simp only [Prod.snd_add, add_mul, mul_add]; abel))
      (fun c p v => Prod.ext
        (by simp only [Prod.smul_fst, smul_mul_assoc, mul_smul_comm, smul_sub])
        (by simp only [Prod.smul_snd, smul_mul_assoc, mul_smul_comm, smul_sub]))
      (fun p u v => Prod.ext
        (by simp only [Submodule.coe_add, add_mul, mul_add, Prod.fst_add]; abel)
        (by simp only [Submodule.coe_add, add_mul, mul_add, Prod.snd_add]; abel))
      (fun c p v => Prod.ext
        (by simp only [Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, smul_sub, Prod.smul_fst])
        (by simp only [Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, smul_sub,
          Prod.smul_snd]))
  have hxy : (T (x, y)).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hvC : (v : Matrix n n ℂ) ∈ C := h v (sub_eq_zero.1 (congrArg Prod.fst hv)).symm
      (sub_eq_zero.1 (congrArg Prod.snd hv)).symm
    exact Subtype.ext (Submodule.disjoint_def.1 hV.disjoint _ hvC v.2)
  obtain ⟨l, hl⟩ := (T (x, y)).exists_leftInverse_of_injective hxy
  let b := Module.finBasis ℂ V
  let Λ : Matrix n n ℂ × Matrix n n ℂ →ₗ[ℂ]
      Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
    (LinearMap.toMatrix b b).toLinearMap.comp ((LinearMap.llcomp ℂ V _ V l).comp T)
  have hΛ : ∀ p, Λ p = LinearMap.toMatrix b b (l.comp (T p)) := fun p => rfl
  refine ⟨finrank ℂ V, fun p => (Λ p).det, ?_, ?_, fun s p => ?_, fun p => ?_, ?_⟩
  · let e : ∀ i j, Matrix n n ℂ × Matrix n n ℂ →L[ℂ] ℂ := fun i j =>
      LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp Λ)
    have : (fun p => (Λ p).det) = fun p =>
        ∑ σ : Equiv.Perm (Fin (finrank ℂ V)), (σ.sign : ℂ) * ∏ i, e (σ i) i p := by
      funext p
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]; rfl
    rw [this]
    intro p _
    exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun i _ => (e (σ i) i).analyticAt p)
  · simp [hΛ, hl]
  · simp [map_smul]
  · have h1 : T (1, 1) = 0 := LinearMap.ext fun v => Prod.ext
      (by simp [T]) (by simp [T])
    simp [hΛ, map_sub, h1]
  · intro a b' hf M hMa hMb g
    obtain ⟨c, v, hc, -⟩ := Submodule.existsUnique_add_of_isCompl hV M
    have hca : ∀ g, (c : Matrix n n ℂ) * ι g = ι g * c := c.2
    have hv : T (ι a, ι b') v = 0 := by
      subst hc
      refine Prod.ext ?_ ?_
      · have : (v : Matrix n n ℂ) * ι a = ι a * v := by
          simpa [Matrix.add_mul, Matrix.mul_add, hca] using hMa
        simp [T, this]
      · have : (v : Matrix n n ℂ) * ι b' = ι b' * v := by
          simpa [Matrix.add_mul, Matrix.mul_add, hca] using hMb
        simp [T, this]
    have hv0 : v = 0 := by
      by_contra hne
      refine hf ?_
      show (Λ _).det = 0
      rw [hΛ, LinearMap.det_toMatrix]
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hbot =>
        hne (LinearMap.ker_eq_bot'.1 hbot v (by simp [hv]))
    rw [← hc, hv0]
    simpa using hca g

include hι hinj in
/-- An analytic function of pairs of matrices, not vanishing on all pairs of the group, whose
nonzero values certify the commutant of the group. -/
theorem exists_analytic_test :
    ∃ f : Matrix n n ℂ × Matrix n n ℂ → ℂ, AnalyticOnNhd ℂ f univ ∧
      (∃ a b, f (ι a, ι b) ≠ 0) ∧ ∀ a b, f (ι a, ι b) ≠ 0 →
        ∀ M, M * ι a = ι a * M → M * ι b = ι b * M → ∀ g, M * ι g = ι g * M := by
  obtain ⟨P, Q, ι', hPQ, hQP, hι', hu, hconj⟩ := exists_conj_unitary hι
  have hinj' : Function.Injective ι' := fun a b hab => hinj <| by
    rw [hconj, hconj] at hab
    simpa [Matrix.mul_assoc, ← Matrix.mul_assoc Q P, hQP, hPQ] using congrArg (Q * · * P) hab
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_pair_span_commutant hι' hinj' hu
  obtain ⟨r, f, hf, hfxy, hsmul, hone, hcert⟩ := exists_commutant_test x y hxy
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra (G := MonoidHom.mrange ι')
    (isCompact_range hι').isClosed
  have hdec : ∀ z ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι')),
      ∃ X ∈ 𝔤, ∃ Y ∈ 𝔤, z = X + Complex.I • Y := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem X hX => exact ⟨X, (h𝔤 X).2 hX, 0, zero_mem _, by simp⟩
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨X, hX, Y, hY, rfl⟩ := hu
      obtain ⟨X', hX', Y', hY', rfl⟩ := hv
      exact ⟨X + X', add_mem hX hX', Y + Y', add_mem hY hY', by rw [smul_add]; abel⟩
    | smul c u _ hu =>
      obtain ⟨X, hX, Y, hY, rfl⟩ := hu
      refine ⟨c.re • X - c.im • Y, sub_mem (𝔤.smul_mem _ hX) (𝔤.smul_mem _ hY),
        c.im • X + c.re • Y, add_mem (𝔤.smul_mem _ hX) (𝔤.smul_mem _ hY), ?_⟩
      ext i j
      apply Complex.ext <;> simp <;> ring
  obtain ⟨X₁, hX₁, X₂, hX₂, rfl⟩ := hdec x hx
  obtain ⟨Y₁, hY₁, Y₂, hY₂, rfl⟩ := hdec y hy
  let L₁ : ℂ → Matrix n n ℂ × Matrix n n ℂ := fun z => (X₁, Y₁) + z • (X₂, Y₂)
  have hF : AnalyticOnNhd ℂ (f ∘ L₁) univ := fun z _ =>
    (hf _ trivial).comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (f ∘ L₁) t ≠ 0 := by
    by_contra! hc
    have hlim : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    have h0 := hF.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0)
      (hlim.frequently (Frequently.of_forall hc)) (mem_univ Complex.I)
    refine hfxy ?_
    simpa [L₁] using h0
  set X := X₁ + t • X₂
  set Y := Y₁ + t • Y₂
  have hX : X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι') :=
    (h𝔤 X).1 (add_mem hX₁ (𝔤.smul_mem t hX₂))
  have hY : Y ∈ Gauge.lieAlgebra (MonoidHom.mrange ι') :=
    (h𝔤 Y).1 (add_mem hY₁ (𝔤.smul_mem t hY₂))
  have hXY : f (X, Y) ≠ 0 := by
    simpa [L₁, X, Y, Complex.coe_smul] using ht
  have hlim : Tendsto (fun s : ℝ => (s⁻¹ • (exp (s • X) - 1), s⁻¹ • (exp (s • Y) - 1)))
      (𝓝[≠] 0) (𝓝 (X, Y)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · simpa [zero_add] using (JonesRep.hasDerivAt_exp_smul_zero X).tendsto_slope_zero
    · simpa [zero_add] using (JonesRep.hasDerivAt_exp_smul_zero Y).tendsto_slope_zero
  obtain ⟨s, hs, hs0⟩ := ((hlim.eventually
    ((hf (X, Y) trivial).continuousAt.eventually_ne hXY)).and self_mem_nhdsWithin).exists
  obtain ⟨a, ha⟩ := hX s
  obtain ⟨b, hb⟩ := hY s
  let κ : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.mulRight ℂ Q).comp (LinearMap.mulLeft ℂ P))
  have hκ : ∀ g, κ (ι g) = ι' g := fun g => (hconj g).symm
  refine ⟨f ∘ κ.prodMap κ, fun p _ => (hf _ trivial).comp ((κ.prodMap κ).analyticAt p),
    ⟨a, b, ?_⟩, fun a b hab M hMa hMb g => ?_⟩
  · show f (κ (ι a), κ (ι b)) ≠ 0
    have h1 : (ι' a, ι' b) - (1, 1) =
        ((s : ℂ) • (s⁻¹ • (exp (s • X) - 1), s⁻¹ • (exp (s • Y) - 1))) := by
      rw [Complex.coe_smul, Prod.smul_mk, smul_smul, smul_smul, mul_inv_cancel₀ hs0, one_smul,
        one_smul, Prod.mk_sub_mk, ha, hb]
    rw [hκ, hκ, ← hone, h1, hsmul]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hs0)) hs
  · have hback : ∀ (M : Matrix n n ℂ) g, M * ι g = ι g * M ↔
        P * M * Q * ι' g = ι' g * (P * M * Q) := fun M g => by
      have hl : P * M * Q * ι' g = P * (M * ι g) * Q := by
        rw [hconj]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
      have hr : ι' g * (P * M * Q) = P * (ι g * M) * Q := by
        rw [hconj]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
      rw [hl, hr]
      refine ⟨fun h => by rw [h], fun h => ?_⟩
      simpa [Matrix.mul_assoc, ← Matrix.mul_assoc Q P, hQP, hPQ] using congrArg (Q * · * P) h
    refine (hback M g).2 (hcert a b ?_ _ ((hback M a).1 hMa) ((hback M b).1 hMb) g)
    simpa [hκ] using hab

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]

include hι hinj in
/-- **Almost every pair generates.** The pairs with a larger commutant than the whole group form
a null set. -/
theorem measure_commutant_pair_eq_zero :
    (μ.prod μ) {p : G × G | ∃ M : Matrix n n ℂ, M * ι p.1 = ι p.1 * M ∧
      M * ι p.2 = ι p.2 * M ∧ ∃ g, M * ι g ≠ ι g * M} = 0 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  obtain ⟨f, hf, ⟨a₀, b₀, h₀⟩, h⟩ := exists_analytic_test hι hinj
  set Z : Set (G × G) := {p | f (ι p.1, ι p.2) = 0}
  have hsub : {p : G × G | ∃ M : Matrix n n ℂ, M * ι p.1 = ι p.1 * M ∧
      M * ι p.2 = ι p.2 * M ∧ ∃ g, M * ι g ≠ ι g * M} ⊆ Z := by
    rintro p ⟨M, h1, h2, g, hg⟩
    by_contra hp
    exact hg (h p.1 p.2 hp M h1 h2 g)
  refine measure_mono_null hsub ?_
  choose e he using fun (X : Gauge.lieAlgebra (MonoidHom.mrange ι)) (t : ℝ) => X.2 t
  have hec : ∀ X, Continuous (e X) := fun X => by
    rw [(hι.isClosedEmbedding hinj).isEmbedding.continuous_iff,
      show ι ∘ e X = fun t : ℝ => exp (t • (X : Matrix n n ℂ)) from funext (he X)]
    exact exp_continuous.comp (continuous_id.smul continuous_const)
  have hem : ∀ X s t, e X (s + t) = e X s * e X t := fun X s t => hinj <| by
    rw [map_mul, he, he, he, add_smul,
      NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)]
  have he0 : ∀ X, e X 0 = 1 := fun X => hinj <| by
    rw [he, zero_smul, NormedSpace.exp_zero, map_one]
  refine measure_eq_zero_of_curves (μ.prod μ) (isClosed_eq ((continuousOn_univ.1
      hf.continuousOn).comp ((hι.comp continuous_fst).prodMk (hι.comp continuous_snd)))
      continuous_const) ((ne_univ_iff_exists_notMem Z).2 ⟨(a₀, b₀), h₀⟩)
    (range (fun X t => (e X t, (1 : G))) ∪ range (fun X t => ((1 : G), e X t))) ?_ ?_ ?_ ?_
  · rintro γ (⟨X, rfl⟩ | ⟨X, rfl⟩)
    exacts [(hec X).prodMk continuous_const, continuous_const.prodMk (hec X)]
  · rintro γ (⟨X, rfl⟩ | ⟨X, rfl⟩) s t <;> simp [hem]
  · rintro P h1 hmul hT ⟨a, b⟩
    rw [show (a, b) = (a, 1) * (1, b) by simp]
    refine hmul _ _ ?_ ?_
    · refine forall_of_forall_exp hι (P := fun a => P (a, 1)) h1
        (fun u v hu' hv => by simpa using hmul _ _ hu' hv) (fun u X hX hu' => ?_) a
      have : u = e ⟨X, hX⟩ 1 := hinj (by rw [hu', he, one_smul])
      exact this ▸ hT _ (Or.inl ⟨⟨X, hX⟩, rfl⟩) 1
    · refine forall_of_forall_exp hι (P := fun b => P (1, b)) h1
        (fun u v hu' hv => by simpa using hmul _ _ hu' hv) (fun u X hX hu' => ?_) b
      have : u = e ⟨X, hX⟩ 1 := hinj (by rw [hu', he, one_smul])
      exact this ▸ hT _ (Or.inr ⟨⟨X, hX⟩, rfl⟩) 1
  · rintro γ hγ ⟨c, d⟩
    have han : AnalyticOnNhd ℝ (fun t : ℝ => f (ι ((c, d) * γ t).1, ι ((c, d) * γ t).2)) univ := by
      have hexp : ∀ (u : G) X (s : ℝ),
          AnalyticAt ℝ (fun t : ℝ => ι (u * e X t)) s := fun u X s => by
        simp only [map_mul, he]
        exact analyticAt_const.mul ((exp_analytic _).comp (analyticAt_id.smul analyticAt_const))
      intro s _
      rcases hγ with ⟨X, rfl⟩ | ⟨X, rfl⟩
      · refine ((hf _ trivial).restrictScalars (𝕜 := ℝ)).comp (f := fun t => (ι (c * e X t),
          ι (d * 1))) ((hexp c X s).prod analyticAt_const)
      · refine ((hf _ trivial).restrictScalars (𝕜 := ℝ)).comp (f := fun t => (ι (c * 1),
          ι (d * e X t))) (analyticAt_const.prod (hexp d X s))
    rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h0 | h0
    · exact Or.inl fun t => h0 (mem_univ t)
    · refine Or.inr ?_
      have := ae_iff.1 (h0.filter_mono (ae_restrict_le_codiscreteWithin (μ := volume)
        MeasurableSet.univ))
      rw [Measure.restrict_univ] at this
      simpa [Z] using this

end WittenVolume

end
