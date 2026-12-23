/-
Limits of unitary elements that implement diffeomorphisms near the identity.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleFaithful
import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation
import Canon.Lemmas.VonNeumann.SpatialTensor.Hilbert
import Canon.Lemmas.VonNeumann.StandardForm.Existence

/-!
# Limits of implementers

Diffeomorphisms of an interval that tend to the identity are implemented by unitary elements, which
need not converge. But their limits along ultrafilters are central elements that kill nothing.

On the vacuum circle an intertwiner to the circle from the tensor product of a small arc and the
complement of a larger one carries the rank one operators of the first factor to operators of the
larger arc. There the implementers act nearly trivially, so a rank one operator that the limit of
the implementers kills is carried to zero. By the split property there are enough intertwiners.

## Main results

* `Supplements.ConformalNets.tendsto_adjoint_tensorCLM`: weak convergence in one factor.
* `Supplements.ConformalNets.exists_limit_implementers`: the limits.
-/

open Filter Topology VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet
open scoped InnerProductSpace

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- Contractions of a vector of a tensor product with a bounded weakly convergent family
converge. -/
theorem tendsto_adjoint_tensorCLM {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {α : Type*}
    {l : Filter α} {ξ : α → H} {ξ₀ : H} {C : ℝ} (hC : ∀ a, ‖ξ a‖ ≤ C)
    (h : ∀ x, Tendsto (fun a => ⟪ξ a, x⟫_ℂ) l (𝓝 ⟪ξ₀, x⟫_ℂ)) (t : HilbertTensor H K) :
    Tendsto (fun a => ContinuousLinearMap.adjoint (tensorCLM (K := K) (ξ a)) t) l
      (𝓝 (ContinuousLinearMap.adjoint (tensorCLM (K := K) ξ₀) t)) := by
  let F : α → HilbertTensor H K → K := fun a t =>
    ContinuousLinearMap.adjoint (tensorCLM (K := K) (ξ a)) t
  have hval : ∀ (ζ x : H) (y : K), ContinuousLinearMap.adjoint (tensorCLM (K := K) ζ)
      (tensorVector x y) = ⟪ζ, x⟫_ℂ • y := fun ζ x y => ext_inner_left ℂ fun z => by
    rw [ContinuousLinearMap.adjoint_inner_right, tensorCLM_apply, inner_tensorVector,
      inner_smul_right]
  have hF : Equicontinuous F := by
    refine (LipschitzWith.uniformEquicontinuous F C.toNNReal fun a => ?_).equicontinuous
    refine (ContinuousLinearMap.lipschitz _).weaken ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ ((norm_nonneg _).trans (hC a)),
      LinearIsometryEquiv.norm_map]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (ξ a)) fun y => ?_).trans (hC a)
    rw [tensorCLM_apply, norm_tensorVector]
  have hclosed := hF.isClosed_setOfPred_tendsto (l := l)
    (ContinuousLinearMap.adjoint (tensorCLM (K := K) ξ₀)).continuous
  refine dense_span.induction (fun s hs => ?_) hclosed t
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨p, rfl⟩ := hs
    show Tendsto (fun a => ContinuousLinearMap.adjoint (tensorCLM (K := K) (ξ a)) _) l _
    simp only [hval]
    exact (h p.1).smul_const _
  | zero => simpa using tendsto_const_nhds
  | add a b _ _ ha hb => simpa using ha.add hb
  | smul c a _ ha => simpa using ha.const_smul c

/-- A unitary element is a contraction. -/
theorem norm_coe_unitary_le {M : VonNeumannAlgCat.{0}} {u : M.Elements}
    (hu : u ∈ unitary M.Elements) : ‖u.1‖ ≤ 1 := by
  have h : u.1 ∈ unitary (M.space →L[ℂ] M.space) :=
    Unitary.map_mem M.alg.toStarSubalgebra.subtype hu
  rw [← mul_one u.1, CStarRing.norm_mem_unitary_mul _ h]
  exact ContinuousLinearMap.norm_id_le

variable {A : Net}

/-- **Limits of implementers.** If diffeomorphisms of an interval that elements of a smaller one
implement tend to the identity, each limit of these elements is central and kills nothing. -/
theorem exists_limit_implementers (hA : A.IsConformal) {P J : Interval} (hJ : J.hi - J.lo < 4)
    (h₁ : J.lo < P.lo) (h₂ : P.hi < J.hi) {f : ℕ → Interval.Emb J J}
    (hf : Interval.Emb.TendstoSmooth f (Interval.Emb.id J)) {i : Interval.Emb P J}
    (hi : ∀ t, (i t : ℝ) = t) {a : ℕ → (A.alg P).Elements}
    (ha : ∀ n, a n ∈ unitary (A.alg P).Elements)
    (hfa : ∀ n x, A.map (f n) x = A.map i (a n) * x * star (A.map i (a n)))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ z : (A.alg P).Elements, Tendsto (fun n => toWOT (a n)) U (𝓝 (toWOT z)) ∧
      (∀ x, A.map i z * x = x * A.map i z) ∧ ∀ x, star (A.map i z) * x = 0 → x = 0 := by
  have hi' : i.IsPreserving := Net.isPreserving_of_forall_eq hi
  have hP : P.hi - P.lo < 4 := by linarith
  have := hA.separable upperHalf
  obtain ⟨S⟩ := nonempty_standardForm (A.alg upperHalf).alg
  obtain ⟨C, hC⟩ := hA.exists_vacuum S
  have ha₁ : ∀ n, ‖(a n).1‖ ≤ 1 := fun n => norm_coe_unitary_le (ha n)
  obtain ⟨z, -, hz⟩ := exists_tendsto_ultrafilter U a (.of_forall ha₁)
  have hz' : ∀ v w, Tendsto (fun n => ⟪w, (a n).1 v⟫_ℂ) U (𝓝 ⟪w, z.1 v⟫_ℂ) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hz
  -- the diffeomorphisms act nearly trivially, uniformly on bounded sets
  have hcont : ∀ (y : ℕ → (A.alg J).Elements) (r : ℝ), (∀ n, ‖(y n).1‖ ≤ r) → ∀ ξ η,
      Tendsto (fun n => ⟪ξ, (A.map (f n) (y n)).1 η⟫_ℂ - ⟪ξ, (y n).1 η⟫_ℂ) U (𝓝 0) := by
    intro y r hr ξ η
    refine Tendsto.mono_left (Metric.tendsto_nhds.2 fun ε hε => ?_) hU
    have hr₀ : 0 < |r| + 1 := by positivity
    have hc : ((|r| + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr₀.ne'
    filter_upwards [hA.continuous f _ hf ξ η (ε / (2 * (|r| + 1))) (by positivity)] with n hn
    have h := hn (((|r| + 1 : ℝ) : ℂ)⁻¹ • y n) (by
      show ‖((|r| + 1 : ℝ) : ℂ)⁻¹ • (y n).1‖ ≤ 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr₀.le, inv_mul_le_one₀ hr₀]
      exact (hr n).trans ((le_abs_self r).trans (by linarith)))
    rw [map_smul, A.map_id] at h
    set d := ⟪ξ, (A.map (f n) (y n)).1 η⟫_ℂ - ⟪ξ, (y n).1 η⟫_ℂ with hd
    have e : ⟪ξ, (((|r| + 1 : ℝ) : ℂ)⁻¹ • A.map (f n) (y n)).1 η⟫_ℂ -
        ⟪ξ, (((|r| + 1 : ℝ) : ℂ)⁻¹ • y n).1 η⟫_ℂ = ((|r| + 1 : ℝ) : ℂ)⁻¹ * d := by
      show ⟪ξ, ((|r| + 1 : ℝ) : ℂ)⁻¹ • (A.map (f n) (y n)).1 η⟫_ℂ -
        ⟪ξ, ((|r| + 1 : ℝ) : ℂ)⁻¹ • (y n).1 η⟫_ℂ = _
      rw [inner_smul_right, inner_smul_right, ← mul_sub]
    rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr₀.le,
      inv_mul_le_iff₀ hr₀] at h
    rw [dist_zero_right]
    refine h.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hlim : ∀ ξ η, Tendsto (fun n => ⟪ξ, (A.map i (a n)).1 η⟫_ℂ) U (𝓝 ⟪ξ, (A.map i z).1 η⟫_ℂ) :=
    fun ξ η => IsNormalMap.tendsto (A.normalMapHom i hi').rep (A.normalMapHom i hi').isNormalMap_rep
      (.of_forall ha₁) hz η ξ
  have hb : ∀ n, A.map i (a n) ∈ unitary (A.alg J).Elements := fun n =>
    Unitary.map_mem (A.mapHom i hi') (ha n)
  refine ⟨z, hz, fun x => ?_, fun x hx => ?_⟩
  · refine Subtype.ext (ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => ?_)
    have h₁ := hlim ξ (x.1 η)
    have h₂ := hlim (ContinuousLinearMap.adjoint x.1 ξ) η
    have h₃ := hcont (fun n => x * A.map i (a n)) ‖x.1‖ (fun n => ?_) ξ η
    · simp only [ContinuousLinearMap.adjoint_inner_left] at h₂
      refine sub_eq_zero.1 (tendsto_nhds_unique (h₁.sub h₂) (h₃.congr fun n => ?_))
      rw [hfa, ← mul_assoc, mul_assoc _ (A.map i (a n)), Unitary.mul_star_self_of_mem (hb n),
        mul_one]
      rfl
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (((A.map_normal i).1 _).trans (ha₁ n)))
  · let Q : Interval := ⟨J.hi, J.lo + 4, by linarith⟩
    have hQ : Q.hi - Q.lo < 4 := show J.lo + 4 - J.hi < 4 by linarith [J.lt]
    obtain ⟨Φ, hΦ, hl, hr⟩ := C.exists_rep_spatialTensor hA hP hQ h₂
      (show J.lo + 4 < P.lo + 4 by linarith)
    have hduality := hC.commutant_algebra hA hJ hQ rfl rfl
    refine hC.act_injective hA J hJ (ContinuousLinearMap.ext fun v => ?_)
    rw [map_zero, zero_apply]
    by_contra hη
    obtain ⟨T, w, hT, hTw⟩ := IsNormalMap.exists_intertwiner_inner_ne_zero Φ hΦ hη
    set η := C.act J hJ x v with hηv
    have hzη : C.act P hP (star z) η = 0 := by
      rw [hηv, ← C.act_incl hP hJ i hi, ← mul_apply_eq_comp, ← map_mul, A.map_star, hx, map_zero,
        zero_apply]
    let R : (A.alg P).space → (A.alg Q).space →L[ℂ] C.space := fun ξ => T ∘L tensorCLM ξ
    have hleft : ∀ (p : (A.alg P).Elements) ξ, R (p.1 ξ) = C.act P hP p ∘L R ξ := fun p ξ =>
      ContinuousLinearMap.ext fun y => by
        have h := DFunLike.congr_fun (hT (leftFactor _ p)) (tensorVector ξ y)
        rw [hl] at h
        exact (congrArg T (leftAmp_tensorVector p.1 ξ y).symm).trans h
    have hright : ∀ (q : (A.alg Q).Elements) ξ, R ξ ∘L q.1 = C.act Q hQ q ∘L R ξ := fun q ξ =>
      ContinuousLinearMap.ext fun y => by
        have h := DFunLike.congr_fun (hT (rightFactor _ q)) (tensorVector ξ y)
        rw [hr] at h
        exact (congrArg T (rightAmp_tensorVector q.1 ξ y).symm).trans h
    -- the larger arc contains the images of the rank one operators
    have hmem : ∀ ξ, ∃ y, C.act J hJ y = R ξ ∘L ContinuousLinearMap.adjoint (R ξ) := fun ξ => by
      refine IsNormalMap.mem_range.1 (?_ : _ ∈ C.algebra J hJ)
      rw [← (C.algebra J hJ).commutant_commutant, hduality]
      refine mem_commutant_iff.2 fun g hg => ?_
      obtain ⟨q, rfl⟩ := IsNormalMap.mem_range.1 hg
      have h := adjoint_intertwine (R ξ) (star q).1 (C.act Q hQ q) (by
        rw [hright, map_star])
      show C.act Q hQ q ∘L (R ξ ∘L ContinuousLinearMap.adjoint (R ξ)) =
        R ξ ∘L (ContinuousLinearMap.adjoint (R ξ) ∘L C.act Q hQ q)
      rw [h, ← ContinuousLinearMap.comp_assoc, ← hright]
      exact (ContinuousLinearMap.comp_assoc _ _ _).trans (by rw [StarMemClass.coe_star, star_star])
    have hzero : ∀ ξ, ContinuousLinearMap.adjoint (R ξ) η = 0 := fun ξ => by
      obtain ⟨y, hy⟩ := hmem ξ
      have h₁ : Tendsto (fun n => ContinuousLinearMap.adjoint (R ((a n).1 ξ)) η) U (𝓝 0) := by
        have h := tendsto_adjoint_tensorCLM (K := (A.alg Q).space) (l := (U : Filter ℕ))
          (ξ := fun n => (a n).1 ξ) (ξ₀ := z.1 ξ) (C := ‖ξ‖) (fun n => ?_) (fun u => ?_)
          (ContinuousLinearMap.adjoint T η)
        · have e : ContinuousLinearMap.adjoint (R (z.1 ξ)) η = 0 := by
            rw [hleft, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
              ← ContinuousLinearMap.star_eq_adjoint, ← map_star, hzη, map_zero]
          have hR : ∀ ζ, ContinuousLinearMap.adjoint (R ζ) η =
              ContinuousLinearMap.adjoint (tensorCLM ζ) (ContinuousLinearMap.adjoint T η) :=
            fun ζ => DFunLike.congr_fun (ContinuousLinearMap.adjoint_comp T (tensorCLM ζ)) η
          rw [← hR, e] at h
          exact h.congr fun n => (hR _).symm
        · exact ((a n).1.le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg _) (ha₁ n))
        · have h := (Complex.continuous_conj.tendsto _).comp (hz' ξ u)
          simpa only [Function.comp_def, inner_conj_symm] using h
      have h₂ : Tendsto (fun n => ⟪η, C.act J hJ (A.map (f n) y) η⟫_ℂ) U
          (𝓝 ⟪η, C.act J hJ y η⟫_ℂ) := by
        refine IsNormalMap.tendsto (C.act J hJ) (C.act_normal J hJ) (r := ‖y.1‖)
          (.of_forall fun n => (A.map_normal (f n)).1 y)
          (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.2 fun v w => ?_) η η
        have h := (hcont (fun _ => y) ‖y.1‖ (fun _ => le_rfl) w v).add_const ⟪w, y.1 v⟫_ℂ
        simp only [sub_add_cancel, zero_add] at h
        exact h
      have h₃ : ∀ n, ⟪η, C.act J hJ (A.map (f n) y) η⟫_ℂ =
          ⟪ContinuousLinearMap.adjoint (R ((a n).1 ξ)) η,
            ContinuousLinearMap.adjoint (R ((a n).1 ξ)) η⟫_ℂ := fun n => by
        have e : ContinuousLinearMap.adjoint (R ((a n).1 ξ)) = ContinuousLinearMap.adjoint (R ξ) ∘L
            star (C.act P hP (a n)) := by
          rw [hleft, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.star_eq_adjoint]
        rw [ContinuousLinearMap.adjoint_inner_left, e, hleft, hfa, map_mul, map_mul, map_star,
          C.act_incl hP hJ i hi, hy]
        rfl
      have h₄ := tendsto_nhds_unique (h₂.congr h₃) (h₁.inner h₁)
      rw [inner_zero_left, hy, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_zero] at h₄
      exact h₄
    refine hTw ?_
    have h : innerSL ℂ η ∘L T = 0 := HilbertTensor.ext fun ξ y => by
      show ⟪η, R ξ y⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left, hzero, inner_zero_left]
    exact DFunLike.congr_fun h w

end Supplements.ConformalNets

end
