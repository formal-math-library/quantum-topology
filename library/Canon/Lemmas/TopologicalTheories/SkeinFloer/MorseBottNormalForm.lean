/-
The holomorphic Morse–Bott lemma.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.HolomorphicTools
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The holomorphic Morse–Bott lemma

Let `f` be a holomorphic function near a point `x₀` of a finite-dimensional complex space, and let
`γ` be a holomorphic germ of an immersion through `x₀` into the critical locus of `f`.  If the
kernel of the second derivative at `x₀` is only the tangent space of `γ`, then in suitable
holomorphic coordinates `(x, y)` at `x₀` the function is `f x₀ + ∑ i, (y i) ^ 2`, and its critical
locus is `y = 0`.

## Main results

* `FarTopology.SkeinFloer.MorseBott.exists_orthonormal_frame`: a frame for the second derivative
  transverse to the critical directions.
* `FarTopology.SkeinFloer.MorseBott.exists_quadratic_form`: Taylor's formula with a remainder
  which is a quadratic form depending analytically on the point.
* `FarTopology.SkeinFloer.MorseBott.exists_normalForm`: the lemma.
-/

open Set Filter Topology Metric
open scoped Matrix

noncomputable section

namespace FarTopology.SkeinFloer.MorseBott

universe u

/-- A symmetric complex form whose kernel is only a given subspace has an orthonormal frame, up
to the factor two, spanning a complement of that subspace. -/
theorem exists_orthonormal_frame {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (H : E →L[ℂ] E →L[ℂ] ℂ) (hs : ∀ a b, H a b = H b a)
    (V : Submodule ℂ E) (hV : ∀ v ∈ V, H v = 0) (hker : ∀ v, H v = 0 → v ∈ V) :
    ∃ (m : ℕ) (L : (Fin m → ℂ) →L[ℂ] E), Module.finrank ℂ V + m = Module.finrank ℂ E ∧
      (∀ u, L u ∈ V → u = 0) ∧
        ∀ i j, H (L (Pi.single i 1)) (L (Pi.single j 1)) = if i = j then 2 else 0 := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
  let B : LinearMap.BilinForm ℂ W := LinearMap.mk₂ ℂ (fun a b => H a b)
    (by simp) (by simp) (by simp) (by simp)
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    ⟨fun a b => hs a b⟩
  have hoff : ∀ i j, i ≠ j → H (v i) (v j) = 0 := fun i j h => hv h
  have hne : ∀ i, H (v i) (v i) ≠ 0 := fun i h0 => by
    have hzero : H (v i) = 0 := by
      ext x
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
        (hW.sup_eq_top ▸ Submodule.mem_top : x ∈ V ⊔ W)
      have hb' : B (v i) ⟨b, hb⟩ = 0 := by
        have hall : B (v i) = 0 := v.ext fun j => by
          rcases eq_or_ne i j with rfl | h
          · exact h0
          · exact hoff i j h
        rw [hall]
        rfl
      rw [map_add, hs _ a, hV a ha]
      simpa [B] using hb'
    have := Submodule.disjoint_def.1 hW.disjoint _ (hker _ hzero) (v i).2
    exact v.ne_zero i (Subtype.ext this)
  choose c hc using fun i =>
    IsAlgClosed.exists_pow_nat_eq (2 / H (v i) (v i)) (n := 2) two_pos
  have hc0 : ∀ i, c i ≠ 0 := fun i h => by
    have := hc i
    simp [h] at this
    exact hne i ((div_eq_zero_iff.1 this.symm).resolve_left two_ne_zero)
  let L : (Fin (Module.finrank ℂ W) → ℂ) →L[ℂ] E :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (c i • (v i : E))
  refine ⟨_, L, Submodule.finrank_add_eq_of_isCompl hW, fun u hu => ?_, fun i j => ?_⟩
  · have hsum : L u = ((∑ i, (u i * c i) • v i : W) : E) := by
      simp [L, smul_smul]
    rw [hsum] at hu
    have h0 : (∑ i, (u i * c i) • v i : W) = 0 :=
      Subtype.ext (Submodule.disjoint_def.1 hW.disjoint _ hu (SetLike.coe_mem _))
    funext i
    exact (mul_eq_zero.1
      (Fintype.linearIndependent_iff.1 v.linearIndependent _ h0 i)).resolve_right (hc0 i)
  · have hL : ∀ l, L (Pi.single l 1) = c l • (v l : E) := fun l => by
      simp [L, Pi.single_apply, ite_smul]
    rw [hL, hL]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rcases eq_or_ne i j with rfl | h
    · rw [if_pos rfl, ← mul_assoc, ← pow_two, hc, div_mul_cancel₀ _ (hne i)]
    · rw [if_neg h, hoff i j h, mul_zero, mul_zero]

variable {k m : ℕ}

/-- The integral of the second derivative along the fibre segment to a point is analytic in the
point. -/
theorem analyticAt_secondDerivIntegral {F : (Fin k → ℂ) × (Fin m → ℂ) → ℂ} {r : ℝ}
    (hF : ∀ p ∈ ball 0 r, AnalyticAt ℂ F p) (a b : (Fin k → ℂ) × (Fin m → ℂ))
    {p : (Fin k → ℂ) × (Fin m → ℂ)} (hp : p ∈ ball 0 r) :
    AnalyticAt ℂ (fun p : (Fin k → ℂ) × (Fin m → ℂ) => ∫ t in (0 : ℝ)..1,
      (1 - (t : ℂ)) * fderiv ℂ (fderiv ℂ F) (p.1, (t : ℂ) • p.2) a b) p := by
  let ψ : ((Fin k → ℂ) × (Fin m → ℂ)) × ℂ → ℂ := fun z =>
    (1 - z.2) * fderiv ℂ (fderiv ℂ F) (z.1.1, z.2 • z.1.2) a b
  have hψ : ∀ q ∈ ball (0 : (Fin k → ℂ) × (Fin m → ℂ)) r, ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ ψ (q, (t : ℂ)) := by
    intro q hq t ht
    have hmem : ((q.1, (t : ℂ) • q.2) : (Fin k → ℂ) × (Fin m → ℂ)) ∈ ball 0 r := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hq ⊢
      refine ⟨hq.1, lt_of_le_of_lt ?_ hq.2⟩
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hq' : AnalyticAt ℂ
        (fun z : ((Fin k → ℂ) × (Fin m → ℂ)) × ℂ => (z.1.1, z.2 • z.1.2)) (q, (t : ℂ)) :=
      (analyticAt_fst.comp analyticAt_fst).prod
        (analyticAt_snd.smul (analyticAt_snd.comp analyticAt_fst))
    have h2 := ((hF _ hmem).fderiv.fderiv).comp_of_eq hq' rfl
    have h3 := (((ContinuousLinearMap.apply ℂ ℂ b).comp
      (ContinuousLinearMap.apply ℂ (((Fin k → ℂ) × (Fin m → ℂ)) →L[ℂ] ℂ) a)).analyticAt _).comp
        h2
    exact (analyticAt_const.sub analyticAt_snd).mul h3
  exact analyticOnNhd_intervalIntegral isOpen_ball hψ p hp

/-- Taylor's formula along a segment for a holomorphic function critical at its start: the
increment is the integral of `1 - t` times the second derivative. -/
theorem eq_add_integral_secondDeriv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {F : P → ℂ} {a z : P} (hF : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ F (a + (t : ℂ) • z))
    (h0 : fderiv ℂ F a = 0) :
    ContinuousOn (fun t : ℝ => fderiv ℂ (fderiv ℂ F) (a + (t : ℂ) • z)) (Icc 0 1) ∧
      F (a + z) = F a +
        ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * fderiv ℂ (fderiv ℂ F) (a + (t : ℂ) • z) z z := by
  let q : ℂ → P := fun t => a + t • z
  let χ : ℝ → ℂ := fun t => F (q t) + (1 - (t : ℂ)) * fderiv ℂ F (q t) z
  let χ' : ℝ → ℂ := fun t => (1 - (t : ℂ)) * fderiv ℂ (fderiv ℂ F) (q t) z z
  have hq : ∀ t : ℂ, HasDerivAt q z t := fun t => by
    simpa [q] using ((hasDerivAt_id t).smul_const z).const_add a
  have hχ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt χ (χ' t) t := fun t ht => by
    have han : AnalyticAt ℂ F (q t) := hF t ht
    have h1 := han.differentiableAt.hasFDerivAt.comp_hasDerivAt (t : ℂ) (hq t)
    have h2 := (han.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt (t : ℂ) (hq t)).clm_apply
      (hasDerivAt_const (t : ℂ) z)
    have h3 := h1.add (((hasDerivAt_const (t : ℂ) (1 : ℂ)).sub (hasDerivAt_id _)).mul h2)
    refine (h3.comp_ofReal).congr_deriv ?_
    simp only [χ', map_zero, add_zero, id_eq, Function.comp_apply, Pi.sub_apply]
    ring
  have hD : ContinuousOn (fun t : ℝ => fderiv ℂ (fderiv ℂ F) (q t)) (Icc 0 1) := fun t ht =>
    ((hF t ht).fderiv.fderiv.continuousAt.comp_of_eq (f := fun s : ℝ => q s) (by fun_prop)
      rfl).continuousWithinAt
  have hcont : ContinuousOn χ' (Icc (0 : ℝ) 1) :=
    (continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul
      ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const)
  refine ⟨hD, ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hχ t (by rwa [uIcc_of_le zero_le_one] at ht))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [hftc]
  simp [χ, q, h0]

/-- A holomorphic function on a ball, constant and critical on the first coordinate space, is its
value plus a quadratic form in the second coordinates with coefficients depending analytically on
the point; at the origin these are half the second derivatives. -/
theorem exists_quadratic_form {F : (Fin k → ℂ) × (Fin m → ℂ) → ℂ} {r : ℝ} {c : ℂ}
    (hF : ∀ p ∈ ball 0 r, AnalyticAt ℂ F p)
    (hc : ∀ p : (Fin k → ℂ) × (Fin m → ℂ),
      p ∈ ball 0 r → p.2 = 0 → F p = c ∧ fderiv ℂ F p = 0) :
    ∃ M : Fin m → Fin m → (Fin k → ℂ) × (Fin m → ℂ) → ℂ,
      (∀ i j, ∀ p ∈ ball 0 r, AnalyticAt ℂ (M i j) p) ∧
      (∀ i j, ∀ p ∈ ball 0 r, M i j p = M j i p) ∧
      (∀ i j, M i j 0 = fderiv ℂ (fderiv ℂ F) 0 (0, Pi.single i 1) (0, Pi.single j 1) / 2) ∧
      ∀ p ∈ ball 0 r, F p = c + ∑ i, ∑ j, p.2 i * p.2 j * M i j p := by
  set ε : Fin m → (Fin k → ℂ) × (Fin m → ℂ) := fun i => (0, Pi.single i 1) with hε
  let M : Fin m → Fin m → (Fin k → ℂ) × (Fin m → ℂ) → ℂ := fun i j p =>
    ∫ t in (0 : ℝ)..1, (fun q : ((Fin k → ℂ) × (Fin m → ℂ)) × ℂ =>
      (1 - q.2) * fderiv ℂ (fderiv ℂ F) (q.1.1, q.2 • q.1.2) (ε i) (ε j)) (p, (t : ℂ))
  have hmem : ∀ p ∈ ball (0 : (Fin k → ℂ) × (Fin m → ℂ)) r, ∀ t ∈ Icc (0 : ℝ) 1,
      ((p.1, (t : ℂ) • p.2) : (Fin k → ℂ) × (Fin m → ℂ)) ∈ ball 0 r := fun p hp t ht => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp ⊢
    refine ⟨hp.1, lt_of_le_of_lt ?_ hp.2⟩
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hsym : ∀ p ∈ ball (0 : (Fin k → ℂ) × (Fin m → ℂ)) r, IsSymmSndFDerivAt ℂ F p :=
    fun p hp => ((hF p hp).contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  refine ⟨M, fun i j p hp => ?_, fun i j p hp => ?_, fun i j => ?_, fun p hp => ?_⟩
  · exact analyticAt_secondDerivIntegral hF (ε i) (ε j) hp
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact congrArg ((1 - (t : ℂ)) * ·) ((hsym _ (hmem p hp t ht)).eq _ _)
  · simp only [M, Prod.fst_zero, Prod.snd_zero, smul_zero, Prod.mk_zero_zero]
    rw [intervalIntegral.integral_mul_const]
    have hi : (∫ t in (0 : ℝ)..1, (1 - (t : ℂ))) = 1 / 2 := by
      have h : (∫ t in (0 : ℝ)..1, (1 - t : ℝ)) = 1 / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (intervalIntegral.intervalIntegrable_id), integral_id]
        norm_num
      rw [show (fun t : ℝ => 1 - (t : ℂ)) = fun t => ((1 - t : ℝ) : ℂ) from
        funext fun t => by push_cast; ring, intervalIntegral.integral_ofReal, h]
      norm_num
    rw [hi]
    ring
  · obtain ⟨hc1, hc2⟩ := hc (p.1, 0) (by simpa using hmem p hp 0 (by simp)) rfl
    have hline : ∀ t : ℂ,
        ((p.1, 0) : (Fin k → ℂ) × (Fin m → ℂ)) + t • (0, p.2) = (p.1, t • p.2) :=
      fun t => by simp
    obtain ⟨hD, hTaylor⟩ := eq_add_integral_secondDeriv (F := F) (a := (p.1, 0)) (z := (0, p.2))
      (fun t ht => by rw [hline]; exact hF _ (hmem p hp t ht)) hc2
    simp only [hline] at hD hTaylor
    rw [show ((p.1, 0) : (Fin k → ℂ) × (Fin m → ℂ)) + (0, p.2) = p by simp, hc1] at hTaylor
    have hexp : ∀ D : ((Fin k → ℂ) × (Fin m → ℂ)) →L[ℂ] ((Fin k → ℂ) × (Fin m → ℂ)) →L[ℂ] ℂ,
        D (0, p.2) (0, p.2) = ∑ i, ∑ j, p.2 i * p.2 j * D (ε i) (ε j) := fun D => by
      have hzsum : ((0, p.2) : (Fin k → ℂ) × (Fin m → ℂ)) = ∑ i, p.2 i • ε i := by
        ext l <;> simp [ε, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
      rw [hzsum]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hint' : ∀ i j, IntervalIntegrable (fun t : ℝ => p.2 i * p.2 j * ((1 - (t : ℂ)) *
        fderiv ℂ (fderiv ℂ F) (p.1, (t : ℂ) • p.2) (ε i) (ε j))) MeasureTheory.volume 0 1 :=
      fun i j => (continuousOn_const.mul
        ((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul
          ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const))
            ).intervalIntegrable_of_Icc zero_le_one
    rw [hTaylor]
    simp only [hexp, Finset.mul_sum, mul_left_comm (1 - ((_ : ℝ) : ℂ)) (p.2 _ * p.2 _)]
    have hint₂ : ∀ i, IntervalIntegrable (fun t : ℝ => ∑ j, p.2 i * p.2 j * ((1 - (t : ℂ)) *
        fderiv ℂ (fderiv ℂ F) (p.1, (t : ℂ) • p.2) (ε i) (ε j))) MeasureTheory.volume 0 1 :=
      fun i => by
        simpa [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun j _ => hint' i j
    rw [intervalIntegral.integral_finsetSum fun i _ => hint₂ i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => hint' i j]
    exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _

open scoped Matrix.Norms.Operator in
/-- Symmetric quadratic forms depending analytically on the point and equal to the identity at
the origin are a sum of squares in new fibre coordinates. -/
theorem exists_squares (Q : (Fin k → ℂ) × (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    (hQ : ∀ i j, AnalyticAt ℂ (fun p => Q p i j) 0) (hQ0 : Q 0 = 1)
    (hs : ∀ᶠ p in 𝓝 0, (Q p).IsSymm)
    {s : Set ((Fin k → ℂ) × (Fin m → ℂ))} (hs' : s ∈ 𝓝 0) :
    ∃ e : OpenPartialHomeomorph ((Fin k → ℂ) × (Fin m → ℂ)) ((Fin k → ℂ) × (Fin m → ℂ)),
      0 ∈ e.source ∧ e.source ⊆ s ∧ e 0 = 0 ∧ AnalyticOnNhd ℂ e e.source ∧
      AnalyticOnNhd ℂ e.symm e.target ∧
      (∀ p ∈ e.source, ∃ j : ((Fin k → ℂ) × (Fin m → ℂ)) ≃L[ℂ] ((Fin k → ℂ) × (Fin m → ℂ)),
        HasFDerivAt e (j : _ →L[ℂ] _) p) ∧
      ∀ p ∈ e.source, (e p).1 = p.1 ∧
        ∑ i, ∑ j, p.2 i * p.2 j * Q p i j = ∑ i, (e p).2 i ^ 2 := by
  obtain ⟨R, hR1, hRan, hR⟩ := exists_matrix_sqrt m
  have hQsum : Q = fun p => ∑ i, ∑ j, Q p i j • Matrix.single i j (1 : ℂ) := by
    funext p
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Q p)]
    simp [Matrix.smul_single]
  have hQan : AnalyticAt ℂ Q 0 := by
    rw [hQsum]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hQ i j).smul analyticAt_const
  have hA : AnalyticAt ℂ (fun p => R (Q p)) 0 := hRan.comp_of_eq hQan hQ0
  let ent : Fin m → Fin m → Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ := fun i j =>
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  let θ : (Fin k → ℂ) × (Fin m → ℂ) → (Fin k → ℂ) × (Fin m → ℂ) := fun p =>
    (p.1, fun i => ∑ j, ent i j (R (Q p)) * p.2 j)
  have hθ : AnalyticAt ℂ θ 0 := by
    refine analyticAt_fst.prod (analyticAt_pi_iff.2 fun i => ?_)
    exact Finset.analyticAt_fun_sum _ fun j _ => (((ent i j).analyticAt _).comp hA).mul
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).analyticAt _).comp
        analyticAt_snd)
  have hθ' : HasFDerivAt θ
      ((ContinuousLinearEquiv.refl ℂ ((Fin k → ℂ) × (Fin m → ℂ))) : _ →L[ℂ] _) 0 := by
    have hfst : HasFDerivAt (fun p : (Fin k → ℂ) × (Fin m → ℂ) => p.1)
        (ContinuousLinearMap.fst ℂ _ _) 0 := hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun p : (Fin k → ℂ) × (Fin m → ℂ) =>
        fun i => ∑ j, ent i j (R (Q p)) * p.2 j)
        (ContinuousLinearMap.snd ℂ (Fin k → ℂ) (Fin m → ℂ)) 0 := by
      refine hasFDerivAt_pi'' fun i => ?_
      have h := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (((ent i j).hasFDerivAt.comp (0 : (Fin k → ℂ) × (Fin m → ℂ))
          hA.differentiableAt.hasFDerivAt).mul
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).hasFDerivAt).comp
          (0 : (Fin k → ℂ) × (Fin m → ℂ)) hasFDerivAt_snd))
      refine h.congr_fderiv ?_
      ext x <;> simp [ent, hQ0, hR1, Matrix.one_apply, ite_smul, apply_ite, ite_apply]
    refine (hfst.prodMk hsnd).congr_fderiv ?_
    ext x <;> simp
  have hgood : s ∩ {p | R (Q p) * R (Q p) = Q p ∧ (R (Q p)).IsSymm} ∈ 𝓝 0 := by
    refine inter_mem hs' ?_
    filter_upwards [(hQ0 ▸ hQan.continuousAt.tendsto).eventually hR, hs] with p hp hsp
    exact ⟨hp.1, hp.2 hsp⟩
  obtain ⟨e, h0, hsub, he, han, hsymm, hder⟩ := exists_biholomorphism hθ hθ' hgood
  refine ⟨e, h0, fun p hp => (hsub hp).1, ?_, han, hsymm, hder, fun p hp => ?_⟩
  · simp [he, θ, Prod.ext_iff, funext_iff]
  obtain ⟨hsqr, hsy⟩ := (hsub hp).2
  rw [he]
  refine ⟨rfl, ?_⟩
  simp only [θ, ent, LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply]
  calc ∑ i, ∑ j, p.2 i * p.2 j * Q p i j = p.2 ⬝ᵥ Q p *ᵥ p.2 := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (R (Q p) *ᵥ p.2) ⬝ᵥ (R (Q p) *ᵥ p.2) := by
        conv_lhs => rw [← hsqr]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsy.eq]
    _ = _ := by simp only [dotProduct, Matrix.mulVec, pow_two]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **The holomorphic Morse–Bott lemma.**  If a germ of an immersion `γ` at `x₀` runs in the
critical locus of the holomorphic function `f` and every vector in the kernel of the second
derivative of `f` at `x₀` is tangent to it, then in holomorphic coordinates at `x₀` the function
is a constant plus a sum of squares of some of the coordinates, which vanish exactly on the
critical locus. -/
theorem exists_normalForm {f : E → ℂ} {x₀ : E} (hf : AnalyticAt ℂ f x₀)
    {γ : (Fin k → ℂ) → E} (hγ : AnalyticAt ℂ γ 0) (hγ0 : γ 0 = x₀)
    (hinj : Function.Injective (fderiv ℂ γ 0)) (hcrit : ∀ᶠ s in 𝓝 0, fderiv ℂ f (γ s) = 0)
    (hker : ∀ v, fderiv ℂ (fderiv ℂ f) x₀ v = 0 →
      v ∈ (fderiv ℂ γ 0 : (Fin k → ℂ) →ₗ[ℂ] E).range) :
    ∃ (m : ℕ) (e : OpenPartialHomeomorph ((Fin k → ℂ) × (Fin m → ℂ)) E),
      k + m = Module.finrank ℂ E ∧ 0 ∈ e.source ∧ e 0 = x₀ ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      ∀ p ∈ e.source, f (e p) = f x₀ + ∑ i, p.2 i ^ 2 ∧
        (fderiv ℂ f (e p) = 0 ↔ p.2 = 0) := by
  have := FiniteDimensional.complete ℂ E
  set H := fderiv ℂ (fderiv ℂ f) x₀ with hH
  set V := (fderiv ℂ γ 0 : (Fin k → ℂ) →ₗ[ℂ] E).range with hVdef
  have hsH : ∀ a b, H a b = H b a :=
    ((hf.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)).eq
  have hV : ∀ v ∈ V, H v = 0 := by
    rintro _ ⟨w, rfl⟩
    have h1 : HasFDerivAt (fun s => fderiv ℂ f (γ s))
        ((fderiv ℂ (fderiv ℂ f) (γ 0)).comp (fderiv ℂ γ 0)) 0 :=
      (hγ0 ▸ hf).fderiv.differentiableAt.hasFDerivAt.comp 0 hγ.differentiableAt.hasFDerivAt
    have h2 := h1.congr_of_eventuallyEq (f₁ := fun _ => (0 : E →L[ℂ] ℂ))
      (hcrit.mono fun s hs => hs.symm)
    have h3 := h2.unique (hasFDerivAt_const (0 : E →L[ℂ] ℂ) 0)
    rw [hγ0] at h3
    simpa using DFunLike.congr_fun h3 w
  obtain ⟨m, L, hdim, hL, hLH⟩ := exists_orthonormal_frame H hsH V hV hker
  have hVdim : Module.finrank ℂ V = k := by
    rw [hVdef, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  -- the coordinates in which the critical locus is the first coordinate space
  let Ψ : (Fin k → ℂ) × (Fin m → ℂ) → E := fun p => γ p.1 + L p.2
  have hΨ : AnalyticAt ℂ Ψ 0 :=
    (hγ.comp_of_eq analyticAt_fst rfl).add ((L.analyticAt _).comp analyticAt_snd)
  let D : (Fin k → ℂ) × (Fin m → ℂ) →L[ℂ] E := (fderiv ℂ γ 0).coprod L
  have hD : HasFDerivAt Ψ D 0 := by
    refine ((HasFDerivAt.comp (g := γ) (0 : (Fin k → ℂ) × (Fin m → ℂ))
      hγ.differentiableAt.hasFDerivAt hasFDerivAt_fst).add
        (L.hasFDerivAt.comp 0 hasFDerivAt_snd)).congr_fderiv ?_
    ext p <;> simp [D]
  have hDinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun p hp => ?_
    simp only [D, ContinuousLinearMap.coprod_apply] at hp
    have h2 : p.2 = 0 := hL _ ⟨-p.1, by
      rw [ContinuousLinearMap.coe_coe, map_neg]; exact neg_eq_of_add_eq_zero_right hp⟩
    rw [h2, map_zero, add_zero] at hp
    exact Prod.ext (hinj (by rw [Prod.fst_zero, map_zero]; exact hp)) h2
  let Deq : ((Fin k → ℂ) × (Fin m → ℂ)) ≃L[ℂ] E :=
    ((D : _ →ₗ[ℂ] E).linearEquivOfInjective hDinj (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, ← hVdim, hdim])
        ).toContinuousLinearEquiv
  have hΨ0 : Ψ 0 = x₀ := by simp [Ψ, hγ0]
  have hev : {p | AnalyticAt ℂ f (Ψ p) ∧ fderiv ℂ f (γ p.1) = 0} ∈
      𝓝 (0 : (Fin k → ℂ) × (Fin m → ℂ)) := by
    have h1 := (hΨ0 ▸ hΨ.continuousAt.tendsto).eventually hf.eventually_analyticAt
    have h2 := (continuous_fst.tendsto (0 : (Fin k → ℂ) × (Fin m → ℂ))).eventually
      (by simpa using hcrit)
    exact h1.and h2
  obtain ⟨e₀, h00, hsub₀, he₀, han₀, hsymm₀, hder₀⟩ :=
    exists_biholomorphism hΨ (i := Deq) (hD.congr_fderiv (by ext p <;> rfl)) hev
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (e₀.open_source.mem_nhds h00)
  -- the function in these coordinates
  let F : (Fin k → ℂ) × (Fin m → ℂ) → ℂ := fun p => f (Ψ p)
  have hFan : ∀ p ∈ ball 0 r, AnalyticAt ℂ F p := fun p hp =>
    (hsub₀ (hball hp)).1.comp (he₀ ▸ han₀ p (hball hp))
  have hF1 : ∀ p ∈ ball (0 : (Fin k → ℂ) × (Fin m → ℂ)) r, p.2 = 0 → fderiv ℂ F p = 0 := by
    intro p hp h2
    have hfd : HasFDerivAt f (0 : E →L[ℂ] ℂ) (Ψ p) := by
      have h : Ψ p = γ p.1 := by simp [Ψ, h2]
      have h' := (hsub₀ (hball hp)).1.differentiableAt.hasFDerivAt
      rwa [show fderiv ℂ f (Ψ p) = 0 from h ▸ (hsub₀ (hball hp)).2] at h'
    have h3 := hfd.comp p (he₀ ▸ han₀ p (hball hp)).differentiableAt.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h3
    exact h3.fderiv
  have hF0 : ∀ p ∈ ball (0 : (Fin k → ℂ) × (Fin m → ℂ)) r, p.2 = 0 → F p = f x₀ := by
    intro p hp h2
    let g : (Fin k → ℂ) → ℂ := fun s => F (s, 0)
    have hin : ∀ s ∈ ball (0 : Fin k → ℂ) r,
        ((s, (0 : Fin m → ℂ)) : (Fin k → ℂ) × (Fin m → ℂ)) ∈ ball 0 r := fun s hs => by
      simp only [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_lt_iff] at hs ⊢
      exact ⟨hs, hr⟩
    have hg : ∀ s ∈ ball (0 : Fin k → ℂ) r, HasFDerivAt g (0 : (Fin k → ℂ) →L[ℂ] ℂ) s := by
      intro s hs
      have h : HasFDerivAt F (0 : _ →L[ℂ] ℂ) (s, 0) :=
        hF1 _ (hin s hs) rfl ▸ (hFan _ (hin s hs)).differentiableAt.hasFDerivAt
      simpa [g, Function.comp_def] using
        h.comp s (hasFDerivAt_prodMk_left (𝕜 := ℂ) s (0 : Fin m → ℂ))
    have hp1 : p.1 ∈ ball (0 : Fin k → ℂ) r :=
      mem_ball_zero_iff.2 (lt_of_le_of_lt (norm_fst_le p) (mem_ball_zero_iff.1 hp))
    have hpre : IsPreconnected (ball (0 : Fin k → ℂ) r) := (convex_ball _ _).isPreconnected
    have h := isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) hpre
      (fun s hs => (hg s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hg s hs).fderiv) hp1 (mem_ball_self hr)
    have hp' : p = (p.1, 0) := Prod.ext rfl h2
    rw [hp']
    exact h.trans (by simp [g, F, Ψ, hγ0])
  obtain ⟨M, hMan, hMs, hM0, hMF⟩ :=
    exists_quadratic_form hFan fun p hp h2 => ⟨hF0 p hp h2, hF1 p hp h2⟩
  -- the second derivative at the origin
  have hF2 : ∀ a b, fderiv ℂ (fderiv ℂ F) 0 a b = H (D a) (D b) := by
    intro a b
    have heq : fderiv ℂ F =ᶠ[𝓝 0] fun p => (fderiv ℂ f (Ψ p)).comp (fderiv ℂ Ψ p) := by
      filter_upwards [ball_mem_nhds _ hr] with p hp
      exact fderiv_comp p (hsub₀ (hball hp)).1.differentiableAt
        (he₀ ▸ han₀ p (hball hp)).differentiableAt
    have h1 : HasFDerivAt (fun p => fderiv ℂ f (Ψ p)) (H.comp D) 0 :=
      (show HasFDerivAt (fderiv ℂ f) H (Ψ 0) by
        rw [hΨ0]; exact hf.fderiv.differentiableAt.hasFDerivAt).comp 0 hD
    have h2 := (h1.clm_comp hΨ.fderiv.differentiableAt.hasFDerivAt).congr_of_eventuallyEq heq
    have hzero : fderiv ℂ f (Ψ 0) = 0 := by simpa [hΨ0, hγ0] using hcrit.self_of_nhds
    rw [h2.fderiv]
    simp [hzero, hD.fderiv]
  obtain ⟨e₁, h10, hsub₁, he10, han₁, hsymm₁, hder₁, hsq⟩ :=
    exists_squares (fun p => Matrix.of fun i j => M i j p)
      (fun i j => hMan i j 0 (mem_ball_self hr))
      (by
        ext i j
        rw [Matrix.of_apply, hM0, hF2]
        simp only [D, ContinuousLinearMap.coprod_apply, map_zero, zero_add]
        rw [hLH]
        rcases eq_or_ne i j with rfl | h <;> simp [*])
      (by filter_upwards [ball_mem_nhds _ hr] with p hp
          exact Matrix.IsSymm.ext fun i j => hMs j i p hp)
      (ball_mem_nhds _ hr)
  set e := e₁.symm.trans e₀ with he
  have hsrc : ∀ q ∈ e.source, e₁.symm q ∈ e₁.source ∧ e₁.symm q ∈ ball 0 r := fun q hq =>
    ⟨e₁.map_target hq.1, hsub₁ (e₁.map_target hq.1)⟩
  have he0 : e₁.symm 0 = 0 := by
    conv_lhs => rw [← he10]
    exact e₁.left_inv h10
  refine ⟨m, e, by rw [← hVdim, hdim], ?_, ?_, fun q hq => ?_, fun y hy => ?_, fun q hq => ?_⟩
  · exact ⟨he10 ▸ e₁.map_source h10, by simpa [he0] using h00⟩
  · simp [e, he0, he₀, hΨ0]
  · exact (han₀ _ (hball (hsrc q hq).2)).comp (hsymm₁ q hq.1)
  · exact (han₁ _ hy.2).comp (hsymm₀ y hy.1)
  have hval : ∀ q' ∈ e.source, f (e q') = f x₀ + ∑ i, q'.2 i ^ 2 := by
    intro q' hq'
    obtain ⟨hmem₁, hmemr⟩ := hsrc q' hq'
    have h := (hsq _ hmem₁).2
    rw [e₁.right_inv hq'.1] at h
    rw [show f (e q') = F (e₁.symm q') by simp [e, F, he₀], hMF _ hmemr, ← h]
    rfl
  refine ⟨hval q hq, ?_⟩
  -- the derivative of `f` in the coordinates
  obtain ⟨hmem₁, hmemr⟩ := hsrc q hq
  obtain ⟨j₁, hj₁⟩ := hder₁ _ hmem₁
  obtain ⟨j₀, hj₀⟩ := hder₀ _ (hball hmemr)
  have hde : HasFDerivAt e ((j₁.symm.trans j₀ : ((Fin k → ℂ) × (Fin m → ℂ)) ≃L[ℂ] E) :
      _ →L[ℂ] E) q :=
    hj₀.comp q (e₁.hasFDerivAt_symm hq.1 hj₁)
  have hdf : HasFDerivAt f (fderiv ℂ f (e q)) (e q) :=
    (show AnalyticAt ℂ f (e q) by
      simpa [e, he₀] using (hsub₀ (hball hmemr)).1).differentiableAt.hasFDerivAt
  have hlhs := (hdf.comp q hde).congr_of_eventuallyEq
    (Filter.EventuallyEq.symm (show (f ∘ e) =ᶠ[𝓝 q] fun q' => f x₀ + ∑ i, q'.2 i ^ 2 from
      (e.open_source.eventually_mem hq).mono hval))
  have hrhs : HasFDerivAt (fun q' : (Fin k → ℂ) × (Fin m → ℂ) => f x₀ + ∑ i, q'.2 i ^ 2)
      (∑ i, (2 * q.2 i) • (ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℂ (Fin k → ℂ) (Fin m → ℂ))) q := by
    refine (HasFDerivAt.fun_sum fun i _ => ?_).const_add _
    simpa using ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).hasFDerivAt.comp
      q hasFDerivAt_snd).pow 2
  have heq := hlhs.unique hrhs
  constructor
  · intro h
    funext i
    have := DFunLike.congr_fun heq (0, Pi.single i 1)
    simp [h, Pi.single_apply] at this
    exact this
  · intro h
    ext v
    obtain ⟨w, rfl⟩ := (j₁.symm.trans j₀).surjective v
    simpa [h] using DFunLike.congr_fun heq w

end FarTopology.SkeinFloer.MorseBott
