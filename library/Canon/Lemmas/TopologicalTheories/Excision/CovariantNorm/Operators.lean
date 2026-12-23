/-
Norms with partial derivatives and norms with covariant derivatives.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevEnds
import Canon.Lemmas.TopologicalTheories.Excision.SobolevLimits
import Canon.Lemmas.InstantonFloer.SobolevComparison

/-!
# Norms with covariant derivatives in a chart

Over a part of a chart on which a connection and the Christoffel symbols of a metric are bounded
with all derivatives, the norm of `L²_k` with the partial derivatives of a tensor field is
equivalent to the one with its covariant derivatives.

## Main results

* `FarTopology.Excision.CovariantNorm.exists_normSq_iterCovDeriv_le`
* `FarTopology.Excision.CovariantNorm.exists_normSq_le_sum`
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb

noncomputable section

namespace FarTopology.Excision.CovariantNorm

section Operators

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {Ω C : Set (Coord 4)}

/-- The norm of order `k + 1` is that of order `k` of the derivative and the square mean. -/
theorem normSq_succ (k : ℕ) (C : Set (Coord 4)) (v : Coord 4 → F) :
    normSq 0 (k + 1) C v = normSq 0 k C (fderiv ℝ v) + normSq 0 0 C v := by
  rw [SobolevLimits.normSq_zero, SobolevLimits.normSq_zero, SobolevLimits.normSq_zero,
    Finset.sum_range_succ' _ (k + 1), Finset.range_one, Finset.sum_singleton]
  simp only [← ofReal_norm, norm_iteratedFDeriv_fderiv]

/-- The norm only depends on the function near the set. -/
theorem normSq_congr (hΩ : IsOpen Ω) (h : C ⊆ Ω) (hC : MeasurableSet C) {v w : Coord 4 → F}
    (hvw : EqOn v w Ω) (k : ℕ) : normSq 0 k C v = normSq 0 k C w := by
  rw [SobolevLimits.normSq_zero, SobolevLimits.normSq_zero]
  refine Finset.sum_congr rfl fun j _ => setLIntegral_congr_fun hC fun z hz => ?_
  have h1 : v =ᶠ[𝓝 z] w := hvw.eventuallyEq_of_mem (hΩ.mem_nhds (h hz))
  rw [(h1.iteratedFDeriv ℝ j).eq_of_nhds]

/-- The norm grows with the order. -/
theorem normSq_mono {k l : ℕ} (h : k ≤ l) (C : Set (Coord 4)) (v : Coord 4 → F) :
    normSq 0 k C v ≤ normSq 0 l C v :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.succ_le_succ h))

/-- A constant linear map. -/
theorem exists_normSq_comp_le (hΩ : IsOpen Ω) (h : C ⊆ Ω) (hC : MeasurableSet C) (L : F →L[ℝ] G)
    (k : ℕ) : ∃ c : NNReal, ∀ v : Coord 4 → F, ContDiffOn ℝ ∞ v Ω →
      normSq 0 k C (fun z => L (v z)) ≤ c * normSq 0 k C v :=
  exists_normSq_apply_le hΩ h hC 0 k contDiffOn_const fun j _ => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨_, fun z _ => (norm_iteratedFDeriv_zero ..).le⟩
    · exact ⟨0, fun z _ => by simp [iteratedFDeriv_const_of_ne hj.ne']⟩

variable (hΩ : IsOpen Ω) (h : C ⊆ Ω) (hC : MeasurableSet C) {Γ : Coord 4 → F →L[ℝ] G}
  (hΓ : ContDiffOn ℝ ∞ Γ Ω) (hb : ∀ j, ∃ c : ℝ, ∀ z ∈ C, ‖iteratedFDeriv ℝ j Γ z‖ ≤ c)
include hΩ h hC hΓ hb

/-- A first order operator with bounded coefficients. -/
theorem exists_normSq_operator_le (S : (Coord 4 →L[ℝ] F) →L[ℝ] G) (k : ℕ) :
    ∃ c : NNReal, ∀ v : Coord 4 → F, ContDiffOn ℝ ∞ v Ω →
      normSq 0 k C (fun z => S (fderiv ℝ v z) + Γ z (v z)) ≤ c * normSq 0 (k + 1) C v := by
  obtain ⟨c₁, h1⟩ := exists_normSq_comp_le hΩ h hC S k
  obtain ⟨c₂, h2⟩ := exists_normSq_apply_le hΩ h hC 0 k hΓ fun j _ => hb j
  refine ⟨4 * (c₁ + c₂), fun v hv => ?_⟩
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ v) Ω := hv.fderiv_of_isOpen hΩ (m := ∞) le_rfl
  refine (normSq_add_le hΩ h hC 0 k (S.contDiff.comp_contDiffOn hd) (hΓ.clm_apply hv)).trans ?_
  push_cast
  rw [mul_assoc, add_mul]
  gcongr
  · exact (h1 _ hd).trans (mul_le_mul_right ((normSq_succ k C v).ge.trans' le_self_add) _)
  · exact (h2 v hv).trans (mul_le_mul_right (normSq_mono k.le_succ C v) _)

/-- If the operator determines the derivative, its norm bounds that of the derivative. -/
theorem exists_normSq_fderiv_le {S : (Coord 4 →L[ℝ] F) →L[ℝ] G} {L : G →L[ℝ] Coord 4 →L[ℝ] F}
    (hL : ∀ T, L (S T) = T) (k : ℕ) :
    ∃ c : NNReal, ∀ v : Coord 4 → F, ContDiffOn ℝ ∞ v Ω → normSq 0 k C (fderiv ℝ v) ≤
      c * (normSq 0 k C (fun z => S (fderiv ℝ v z) + Γ z (v z)) + normSq 0 k C v) := by
  obtain ⟨c₁, h1⟩ := exists_normSq_comp_le hΩ h hC L k
  obtain ⟨c₂, h2⟩ := exists_normSq_comp_le hΩ h hC (-L) k
  obtain ⟨c₃, h3⟩ := exists_normSq_apply_le hΩ h hC 0 k hΓ fun j _ => hb j
  refine ⟨4 * (c₁ + c₂ * c₃), fun v hv => ?_⟩
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ v) Ω := hv.fderiv_of_isOpen hΩ (m := ∞) le_rfl
  have hg := hΓ.clm_apply hv
  have hs : ContDiffOn ℝ ∞ (fun z => S (fderiv ℝ v z) + Γ z (v z)) Ω :=
    (S.contDiff.comp_contDiffOn hd).add hg
  have e : fderiv ℝ v =
      (fun z => L (S (fderiv ℝ v z) + Γ z (v z))) + fun z => (-L) (Γ z (v z)) := by
    funext z
    simp [hL]
  set w := fun z => S (fderiv ℝ v z) + Γ z (v z)
  rw [e]
  refine (normSq_add_le hΩ h hC 0 k (L.contDiff.comp_contDiffOn hs)
    ((-L).contDiff.comp_contDiffOn hg)).trans ?_
  push_cast
  rw [mul_assoc, add_mul]
  gcongr
  · exact (h1 _ hs).trans (mul_le_mul_right le_self_add _)
  · refine (h2 _ hg).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_right ((h3 v hv).trans (mul_le_mul_right le_add_self _)) _

end Operators

open InstantonFloer (TensorField covDeriv iterCovDeriv christoffel partialDeriv)

variable {p : ℕ}

/-- The values of tensor fields of degree `p`. -/
abbrev Tensor (p : ℕ) : Type := (Fin p → Fin 4) → Fin 3 → ℝ

/-- The derivative of a tensor field as a tensor. -/
def symbol (p : ℕ) : (Coord 4 →L[ℝ] Tensor p) →L[ℝ] Tensor (p + 1) :=
  ContinuousLinearMap.pi fun idx => (ContinuousLinearMap.proj (Fin.tail idx)).comp
    (ContinuousLinearMap.apply ℝ (Tensor p) (EuclideanSpace.single (idx 0) 1))

/-- A tensor as a linear map. -/
def contraction (p : ℕ) : Tensor (p + 1) →L[ℝ] Coord 4 →L[ℝ] Tensor p :=
  ∑ μ : Fin 4, (ContinuousLinearMap.smulRightL ℝ (Coord 4) (Tensor p) (EuclideanSpace.proj μ)).comp
    (ContinuousLinearMap.pi fun J => ContinuousLinearMap.proj (Fin.cons μ J))

theorem contraction_symbol (T : Coord 4 →L[ℝ] Tensor p) : contraction p (symbol p T) = T := by
  ext x J s
  have hx : x = ∑ μ, x μ • EuclideanSpace.single μ (1 : ℝ) := by
    ext ν
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp [contraction, symbol, Fin.tail_cons, Finset.sum_apply]

/-- The terms of order zero of the covariant derivative. -/
def zeroOrder (p : ℕ) :
    ((Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ)) →ₗ[ℝ] Tensor p →ₗ[ℝ] Tensor (p + 1) :=
  LinearMap.mk₂ ℝ (fun c w idx => crossProduct (c.1 (idx 0)) (w (Fin.tail idx)) -
      ∑ s, ∑ ρ, c.2 (idx 0) (idx s.succ) ρ • w (Function.update (Fin.tail idx) s ρ))
    (fun c c' w => by
      funext idx
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, LinearMap.add_apply, add_smul,
        Finset.sum_add_distrib]
      abel)
    (fun r c w => by
      funext idx
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, LinearMap.smul_apply,
        smul_sub, Finset.smul_sum, smul_smul, smul_eq_mul])
    (fun c w w' => by
      funext idx
      simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      abel)
    (fun r c w => by
      funext idx
      simp only [Pi.smul_apply, map_smul, smul_sub, Finset.smul_sum, smul_comm _ r])

/-- The terms of order zero as continuous linear maps. -/
def zeroOrderCLM (p : ℕ) :
    ((Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ)) →L[ℝ] Tensor p →L[ℝ] Tensor (p + 1) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Tensor p)
      (F' := Tensor (p + 1))).toLinearMap ∘ₗ zeroOrder p)

/-- The covariant derivative in Euclidean coordinates. -/
theorem covDeriv_ofLp {G : InstantonFloer.Coord → Matrix (Fin 4) (Fin 4) ℝ}
    {A : InstantonFloer.Coord → Fin 4 → Fin 3 → ℝ} {a : TensorField p} {z : Coord 4}
    (ha : DifferentiableAt ℝ a z.ofLp) :
    covDeriv G A a z.ofLp = symbol p (fderiv ℝ (fun y : Coord 4 => a y.ofLp) z) +
      zeroOrderCLM p (A z.ofLp, fun μ ν ρ => christoffel G z.ofLp μ ν ρ) (a z.ofLp) := by
  have h1 : fderiv ℝ (fun y : Coord 4 => a y.ofLp) z =
      (fderiv ℝ a z.ofLp).comp (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ :
        Coord 4 →L[ℝ] Fin 4 → ℝ) :=
    (ha.hasFDerivAt.comp z
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).hasFDerivAt).fderiv
  funext idx
  have h2 : partialDeriv (idx 0) (fun y => a y (Fin.tail idx)) z.ofLp =
      fderiv ℝ a z.ofLp (Pi.single (idx 0) 1) (Fin.tail idx) := by
    rw [partialDeriv]
    exact congrArg (fun L : InstantonFloer.Coord →L[ℝ] Fin 3 → ℝ => L (Pi.single (idx 0) 1))
      ((hasFDerivAt_pi'.1 ha.hasFDerivAt) (Fin.tail idx)).fderiv
  rw [h1]
  show partialDeriv (idx 0) (fun y => a y (Fin.tail idx)) z.ofLp + _ - _ = _
  rw [h2, add_sub_assoc]
  rfl

/-! ### Iterated covariant derivatives -/

private theorem sum_shift_le (N : ℕ → ENNReal) (l k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), N (l + 1 + j) ≤ ∑ j ∈ Finset.range (k + 2), N (l + j) ∧
      ∑ j ∈ Finset.range (k + 1), N (l + j) ≤ ∑ j ∈ Finset.range (k + 2), N (l + j) ∧
        N l ≤ ∑ j ∈ Finset.range (k + 2), N (l + j) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_range_succ' (fun j => N (l + j)) (k + 1)]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) le_self_add
    rw [add_right_comm, add_assoc]
  · rw [Finset.sum_range_succ _ (k + 1)]
    exact le_self_add
  · rw [Finset.sum_range_succ' (fun j => N (l + j)) (k + 1)]
    exact le_add_self

section Iterated

variable {D : Set InstantonFloer.Coord} (hD : IsOpen D)
  {G : InstantonFloer.Coord → Matrix (Fin 4) (Fin 4) ℝ}
  (hG : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => G x μ ν) D) (hpos : ∀ x ∈ D, (G x).PosDef)
  {A : InstantonFloer.Coord → Fin 4 → Fin 3 → ℝ} (hA : ∀ μ s, ContDiffOn ℝ ∞ (fun x => A x μ s) D)
  {C : Set (Coord 4)} (hCD : ∀ z ∈ C, z.ofLp ∈ D) (hC : MeasurableSet C)
  (hb : ∀ j, ∃ c : ℝ, ∀ z ∈ C, ‖iteratedFDeriv ℝ j (fun z : Coord 4 => (A z.ofLp,
    fun μ ν ρ => christoffel G z.ofLp μ ν ρ)) z‖ ≤ c)

theorem isOpen_ofLp (hD : IsOpen D) : IsOpen {z : Coord 4 | z.ofLp ∈ D} :=
  hD.preimage (PiLp.continuous_ofLp 2 _)

theorem contDiff_ofLp : ContDiff ℝ ∞ fun z : Coord 4 => z.ofLp :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).contDiff

theorem contDiffOn_ofLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : InstantonFloer.Coord → F} (hf : ContDiffOn ℝ ∞ f D) :
    ContDiffOn ℝ ∞ (fun z : Coord 4 => f z.ofLp) {z : Coord 4 | z.ofLp ∈ D} :=
  hf.comp contDiff_ofLp.contDiffOn fun _ hz => hz

include hD hG hpos hA hCD hC hb

omit hC in
/-- The covariant derivative as an operator of order one. -/
theorem exists_covDeriv_operator (p : ℕ) : ∃ Γ : Coord 4 → Tensor p →L[ℝ] Tensor (p + 1),
    ContDiffOn ℝ ∞ Γ {z : Coord 4 | z.ofLp ∈ D} ∧
      (∀ j, ∃ c : ℝ, ∀ z ∈ C, ‖iteratedFDeriv ℝ j Γ z‖ ≤ c) ∧
        ∀ a : TensorField p, ContDiffOn ℝ ∞ a D → ∀ z : Coord 4, z.ofLp ∈ D →
          covDeriv G A a z.ofLp = symbol p (fderiv ℝ (fun y : Coord 4 => a y.ofLp) z) +
            Γ z (a z.ofLp) := by
  have hκ : ContDiffOn ℝ ∞ (fun z : Coord 4 => (A z.ofLp,
      fun μ ν ρ => christoffel G z.ofLp μ ν ρ)) {z : Coord 4 | z.ofLp ∈ D} :=
    (contDiffOn_pi.2 fun μ => contDiffOn_pi.2 fun s => contDiffOn_ofLp (hA μ s)).prodMk
      (contDiffOn_pi.2 fun μ => contDiffOn_pi.2 fun ν => contDiffOn_pi.2 fun ρ =>
        contDiffOn_ofLp (InstantonFloer.contDiffOn_christoffel hD hG hpos μ ν ρ))
  refine ⟨fun z => zeroOrderCLM p (A z.ofLp, fun μ ν ρ => christoffel G z.ofLp μ ν ρ),
    (zeroOrderCLM p).contDiff.comp_contDiffOn hκ, fun j => ?_, fun a ha z hz =>
      covDeriv_ofLp ((ha.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp))⟩
  obtain ⟨c, hc⟩ := hb j
  refine ⟨‖zeroOrderCLM p‖ * c, fun z hz => ?_⟩
  exact ((zeroOrderCLM p).norm_iteratedFDeriv_comp_left
    (hκ.contDiffAt ((isOpen_ofLp hD).mem_nhds (hCD z hz))) (mod_cast le_top)).trans
      (mul_le_mul_of_nonneg_left (hc z hz) (norm_nonneg _))

omit hC hCD hb in
/-- The covariant derivatives are smooth. -/
theorem contDiffOn_iterCovDeriv {p : ℕ} {a : TensorField p} (ha : ContDiffOn ℝ ∞ a D) (l : ℕ) :
    ContDiffOn ℝ ∞ (iterCovDeriv G A a l) D :=
  contDiffOn_pi.2 fun idx => InstantonFloer.contDiffOn_iterCovDeriv hD hG hpos hA
    (fun idx => contDiffOn_pi.1 ha idx) l idx

/-- **The norms of the covariant derivatives** are bounded by those of the partial derivatives. -/
theorem exists_normSq_iterCovDeriv_le (p l : ℕ) : ∀ k, ∃ c : NNReal, ∀ a : TensorField p,
    ContDiffOn ℝ ∞ a D → normSq 0 k C (fun z => iterCovDeriv G A a l z.ofLp) ≤
      c * normSq 0 (k + l) C fun z => a z.ofLp := by
  induction l with
  | zero => exact fun k => ⟨1, fun a _ => by simp [iterCovDeriv]⟩
  | succ l ih =>
    intro k
    obtain ⟨Γ, hΓ, hΓb, hΓe⟩ := exists_covDeriv_operator hD hG hpos hA hCD hb (p + l)
    obtain ⟨c₁, h1⟩ := exists_normSq_operator_le (isOpen_ofLp hD) hCD hC hΓ hΓb (symbol (p + l)) k
    obtain ⟨c₂, h2⟩ := ih (k + 1)
    refine ⟨c₁ * c₂, fun a ha => ?_⟩
    have hi := contDiffOn_iterCovDeriv hD hG hpos hA ha l
    have e := normSq_congr (isOpen_ofLp hD) hCD hC (fun z hz => hΓe _ hi z hz) k
    refine e.trans_le ((h1 _ (contDiffOn_ofLp hi)).trans ?_)
    rw [ENNReal.coe_mul, mul_assoc, ← add_assoc, add_right_comm]
    exact mul_le_mul_right (h2 a ha) _

/-- **The norms of the partial derivatives** are bounded by those of the covariant derivatives. -/
theorem exists_normSq_le_sum (p k : ℕ) : ∀ l, ∃ c : NNReal, ∀ a : TensorField p,
    ContDiffOn ℝ ∞ a D → normSq 0 k C (fun z => iterCovDeriv G A a l z.ofLp) ≤
      c * ∑ j ∈ Finset.range (k + 1), normSq 0 0 C fun z => iterCovDeriv G A a (l + j) z.ofLp := by
  induction k with
  | zero => exact fun l => ⟨1, fun a _ => by simp⟩
  | succ k ih =>
    intro l
    obtain ⟨Γ, hΓ, hΓb, hΓe⟩ := exists_covDeriv_operator hD hG hpos hA hCD hb (p + l)
    obtain ⟨c₁, h1⟩ := exists_normSq_fderiv_le (isOpen_ofLp hD) hCD hC hΓ hΓb
      (contraction_symbol (p := p + l)) k
    obtain ⟨c₂, h2⟩ := ih l
    obtain ⟨c₃, h3⟩ := ih (l + 1)
    refine ⟨c₁ * (c₃ + c₂) + 1, fun a ha => ?_⟩
    have hi := contDiffOn_iterCovDeriv hD hG hpos hA ha l
    have e := normSq_congr (isOpen_ofLp hD) hCD hC (fun z hz => hΓe _ hi z hz) k
    set N : ℕ → ENNReal := fun j => normSq 0 0 C fun z : Coord 4 => iterCovDeriv G A a j z.ofLp
    obtain ⟨h4, h5, h6⟩ := sum_shift_le N l k
    rw [normSq_succ]
    refine (add_le_add (h1 _ (contDiffOn_ofLp hi)) le_rfl).trans ?_
    rw [← e]
    refine (add_le_add (mul_le_mul_right (add_le_add ((h3 a ha).trans (mul_le_mul_right h4 _))
      ((h2 a ha).trans (mul_le_mul_right h5 _))) _) h6).trans_eq ?_
    push_cast
    ring

end Iterated

end FarTopology.Excision.CovariantNorm
