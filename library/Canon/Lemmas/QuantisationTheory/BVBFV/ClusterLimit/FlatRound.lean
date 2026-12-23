/-
The flat edge on motions equal to zero: a round form.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FactorKernel

/-!
# The flat edge on vertical velocities is round

Let the bump depend on the norm alone.  At a point `u` of the range of an immersion `A`, on
motions of the normal vectors equal to zero, the universal edge is a constant times the volume of
`u` and the velocities in the coordinates of `A`, divided by a power of the norm of `u`.  For an
edge whose flat image differs from the pair only along the axis orthogonal to the horizontal ones,
this is a round form in two horizontal axes and a function of the two heights: the image and the
charge propagators are of this shape.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_universalEdge_range`: the volume form over the norm.
* `QuantisationTheory.BVBFV.ClusterLimit.exists_normal_axis`: the axis orthogonal to the horizontal
  ones.
* `QuantisationTheory.BVBFV.ClusterLimit.isRoundKernel_flatFactor`: round kernels.
-/

open MeasureTheory Module Set Filter AngularForm
open scoped ContDiff RealInnerProductSpace
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Range

variable {n N : ℕ} {g : Coord N → ℝ} {ε : ℝ} {A : Coord (n + 1) →L[ℝ] Coord N}

/-- A point of the range and a normal vector have the norm of any point of the range of the same
size and that vector. -/
theorem norm_add_normal_eq (hA : A ∈ immersive) (x : Coord N) {v w : Coord (n + 1)}
    (h : ‖A v‖ = ‖A w‖) :
    ‖A v + (x - rangeProj A x)‖ = ‖A w + (x - rangeProj A x)‖ := by
  have horth : ∀ z, ‖A z + (x - rangeProj A x)‖ ^ 2 = ‖A z‖ ^ 2 + ‖x - rangeProj A x‖ ^ 2 :=
    fun z => by
      rw [norm_add_sq_real, real_inner_comm, inner_sub_rangeProj hA, mul_zero, add_zero]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), horth, horth, h]

/-- **The universal edge on vertical velocities at a point of the range** is a constant times the
volume of the point and the velocities over a power of its norm. -/
theorem exists_universalEdge_range (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hA : A ∈ immersive) (hgr : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) :
    ∃ κ : ℝ, ∀ (z : Coord (n + 1)) (β : Fin n → Coord N),
      universalEdge g A (A z) (fun i => ((0 : Coord N →L[ℝ] Coord (n + 1)), β i)) =
        κ * detForm (stdBasis (n + 1)) (Fin.cons z fun i => leftInv A (β i)) / ‖A z‖ ^ (n + 1) := by
  have hinj := injective_of_mem_immersive hA
  set d := (stdBasis (n + 1)) 0
  have hd : 0 < ‖A d‖ := norm_pos_iff.2 fun h => (stdBasis (n + 1)).ne_zero 0 (hinj (h.trans
    (map_zero A).symm))
  let I : ℝ → ℝ := fun s => ∫ x, fibreBump (n + 1) (leftInv A x) *
    g (A ((s / ‖A d‖) • d) + (x - rangeProj A x))
  refine ⟨∫ s in Ioi (0 : ℝ), s ^ n * I s, fun z β => ?_⟩
  by_cases hz : z = 0
  · subst hz
    have h0 : ∀ ρ : ℝ, radialKernel (universalThom g A) (A 0) ρ = 0 := fun ρ =>
      ContinuousAlternatingMap.ext fun v => by
        rw [radialKernel_apply]
        refine (universalThom g A (ρ • A 0)).map_coord_zero 0 ?_
        simp
    have hedge : universalEdge g A (A 0) = 0 := by
      rw [universalEdge, radialValue]
      exact setIntegral_eq_zero_of_forall_eq_zero fun ρ _ => h0 ρ
    rw [hedge, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, (detForm (stdBasis (n + 1))).map_coord_zero 0
      (by simp), mul_zero, zero_div]
  set D := detForm (stdBasis (n + 1)) (Fin.cons z fun i => leftInv A (β i))
  have hu : 0 < ‖A z‖ := norm_pos_iff.2 fun h => hz (hinj (h.trans (map_zero A).symm))
  rw [universalEdge_apply hg hε hA (by rwa [rangeProj_apply_self hA, ← norm_pos_iff])]
  have key : ∀ ρ ∈ Ioi (0 : ℝ), universalThom g A (ρ • A z)
      (Fin.cons ((0 : Coord N →L[ℝ] Coord (n + 1)), A z)
        fun i => ((0 : Coord N →L[ℝ] Coord (n + 1)), ρ • β i)) =
      D / ‖A z‖ ^ n * ((ρ * ‖A z‖) ^ n * I (ρ * ‖A z‖)) := by
    intro ρ hρ
    have hval : ∀ x, universalIntegrand g A (ρ • A z) x
        (Fin.cons ((0 : Coord N →L[ℝ] Coord (n + 1)), A z)
          fun i => ((0 : Coord N →L[ℝ] Coord (n + 1)), ρ • β i)) =
        D * ρ ^ n * (fibreBump (n + 1) (leftInv A x) *
          g (A (((ρ * ‖A z‖) / ‖A d‖) • d) + (x - rangeProj A x))) := fun x => by
      have hnorm : ‖A (ρ • z)‖ = ‖A (((ρ * ‖A z‖) / ‖A d‖) • d)‖ := by
        rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hρ),
          Real.norm_of_nonneg (div_nonneg (mul_nonneg (le_of_lt hρ) hu.le) hd.le),
          div_mul_cancel₀ _ hd.ne']
      simp only [universalIntegrand, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
      rw [← map_smul A, hgr _ _ (norm_add_normal_eq hA x hnorm)]
      have hslot : (fun i : Fin (n + 1) => universalSlot A x
          ((Fin.cons ((0 : Coord N →L[ℝ] Coord (n + 1)), A z) fun i =>
            ((0 : Coord N →L[ℝ] Coord (n + 1)), ρ • β i) :
              Fin (n + 1) → (Coord N →L[ℝ] Coord (n + 1)) × Coord N) i)) =
          fun i => (Fin.cons 1 (fun _ => ρ) : Fin (n + 1) → ℝ) i •
            (Fin.cons z fun i => leftInv A (β i) : Fin (n + 1) → Coord (n + 1)) i := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;>
          simp [universalSlot_apply, leftInv_apply_self hA]
      rw [Function.comp_def, hslot, show (detForm (stdBasis (n + 1))) (fun i =>
          (Fin.cons 1 (fun _ => ρ) : Fin (n + 1) → ℝ) i •
            (Fin.cons z fun i => leftInv A (β i) : Fin (n + 1) → Coord (n + 1)) i) =
          (∏ i, (Fin.cons 1 (fun _ => ρ) : Fin (n + 1) → ℝ) i) * D from
        (detForm (stdBasis (n + 1))).toMultilinearMap.map_smul_univ _ _, Fin.prod_univ_succ]
      simp
      ring
    rw [universalThom, apply_integral (integrable_universalIntegrand hg hε _)]
    simp only [hval]
    rw [integral_const_mul, mul_pow]
    show D * ρ ^ n * I (ρ * ‖A z‖) = _
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_const_mul,
    integral_comp_mul_right_Ioi (fun s => s ^ n * I s) 0 hu, zero_mul, smul_eq_mul, pow_succ]
  field_simp

end Range

section Round

variable {n N : ℕ} {g : Coord N → ℝ} {ε : ℝ} {A : Coord (n + 2) →L[ℝ] Coord N}
  {l : Coord (n + 2) →L[ℝ] ℝ}

/-- **The normal axis**: a vector of height one orthogonal to the horizontal ones in the metric
of an immersion. -/
theorem exists_normal_axis (hA : A ∈ immersive) {e : Coord (n + 2)} (he : l e = 1) :
    ∃ e₀, l e₀ = 1 ∧ ∀ x, l x = 0 → ⟪A x, A e₀⟫ = 0 := by
  obtain ⟨a, ha, hon⟩ := exists_horizontal_axes hA (ℓ := l) fun h => by simp [h] at he
  set e₀ : Coord (n + 2) := e - ∑ i, ⟪A (a i), A e⟫ • a i
  refine ⟨e₀, by simp [e₀, map_sub, map_sum, ha, he], fun x hx => ?_⟩
  have hperp : ∀ i, ⟪A (a i), A e₀⟫ = 0 := fun i => by
    simp only [e₀, map_sub, map_sum, map_smul, inner_sub_right]
    rw [hon.inner_right_fintype (fun j => ⟪A (a j), A e⟫) i, sub_self]
  have hker : x ∈ Submodule.span ℝ (Set.range a) := by
    set K := LinearMap.ker (l : Coord (n + 2) →ₗ[ℝ] ℝ)
    have hli : LinearIndependent ℝ a :=
      LinearIndependent.of_comp (A : Coord (n + 2) →ₗ[ℝ] Coord N) hon.linearIndependent
    have hK : finrank ℝ K = n + 1 := by
      have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := (l : Coord (n + 2) →ₗ[ℝ] ℝ))
        fun h => by simpa [he] using DFunLike.congr_fun h e
      rw [finrank_euclideanSpace_fin] at h1
      exact Nat.succ_injective h1
    have hspan : Submodule.span ℝ (Set.range a) = K :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 ha))
        (by rw [finrank_span_eq_card hli, hK, Fintype.card_fin])
    rw [hspan]
    exact hx
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hker
  simp [map_sum, sum_inner, real_inner_smul_left, hperp]

/-- **The kernel of a flat factor is round**: the normal is tangent, the height `lf` of the factor
is the product with it and vanishes on the horizontal vectors. -/
theorem isRoundKernel_flatFactor (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε)
    (hrad : ∀ u v, ‖u‖ = ‖v‖ → g u = g v) (hA : A ∈ immersive) {ν : Coord N}
    (hν : rangeProj A ν = ν) {G' : Coord (n + 2) →L[ℝ] Coord N} {lf : Coord (n + 2) →L[ℝ] ℝ}
    (hsplit : ∀ x, A x = G' x + lf x • ν) (hνA : ∀ x, ⟪ν, A x⟫ = lf x)
    (hker : ∀ x, l x = 0 → lf x = 0) {e : Coord (n + 2)} (he : l e = 1) (c : ℝ) :
    IsRoundKernel A l (flatFactor g A lf G' ν c (pairFst e) (pairSnd e)) := by
  obtain ⟨e₀, he₀, horth⟩ := exists_normal_axis hA he
  set r := lf e₀
  have hlf : ∀ x, lf x = r * l x := fun x => by
    have h := hker (x - l x • e₀) (by simp [he₀])
    rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h
    rw [h, mul_comm]
  set b := l (leftInv A ν)
  have hνb : ν = b • A e₀ := by
    set y := leftInv A ν - b • e₀
    have hy : l y = 0 := by simp [y, b, he₀]
    have h1 : ⟪A y, ν⟫ = 0 := by rw [real_inner_comm, hνA, hker y hy]
    have h0 : A y = 0 := by
      have hAy : A y = ν - b • A e₀ := by simp [y, ← rangeProj_apply, hν]
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      nth_rewrite 2 [hAy]
      rw [inner_sub_right, inner_smul_right, h1, horth y hy, mul_zero, sub_zero]
    calc ν = A (leftInv A ν) := by rw [← rangeProj_apply, hν]
      _ = A (y + b • e₀) := by simp [y]
      _ = b • A e₀ := by rw [map_add, h0, zero_add, map_smul]
  set a := 1 - r * b with ha
  have hG : ∀ x, G' x = A (x + (l x * (a - 1)) • e₀) := fun x => by
    rw [map_add, map_smul, hsplit x, hlf, hνb, ha]
    module
  have hpa : ∀ p, pairFst e p = p.1 + p.2 • e := fun p => rfl
  have hpb : ∀ p, pairSnd e p = p.2 • e := fun p => rfl
  rintro rfl a₀ a₁ h₀ h₁ hn₀ hn₁ h₀₁
  obtain ⟨κ, hκ⟩ := exists_universalEdge_range hg hε hA hrad
  have hm : 0 < ‖A e₀‖ := norm_pos_iff.2 fun h => by
    have h0 : e₀ = 0 := injective_of_mem_immersive hA (h.trans (map_zero A).symm)
    simp [h0] at he₀
  set m := ‖A e₀‖
  -- the orthonormal frame of the range
  set f : Fin 3 → Coord 3 := ![a₀, a₁, m⁻¹ • e₀] with hf
  have hon : Orthonormal ℝ fun k => A (f k) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hf, hn₀, hn₁, h₀₁, real_inner_comm (A a₀) (A a₁),
        inner_smul_right, real_inner_smul_left, horth _ h₀, horth _ h₁,
        real_inner_comm (A a₀) (A e₀), real_inner_comm (A a₁) (A e₀), norm_smul, m, hm.ne']
  let B : Basis (Fin 3) ℝ (Coord 3) :=
    basisOfLinearIndependentOfCardEqFinrank
      (LinearIndependent.of_comp (A : Coord 3 →ₗ[ℝ] Coord N) hon.linearIndependent) (by simp)
  have hB : ∀ k, B k = f k := fun k => congrFun
    (coe_basisOfLinearIndependentOfCardEqFinrank _ _) k
  have hcoord : ∀ x k, B.repr x k = ⟪A (f k), A x⟫ := fun x k => by
    conv_rhs => rw [← B.sum_repr x]
    simp only [map_sum, map_smul, hB]
    exact (hon.inner_right_fintype (fun j => B.repr x j) k).symm
  set K := detForm (stdBasis 3) fun k => B k
  have hdet : ∀ v : Fin 3 → Coord 3, detForm (stdBasis 3) v =
      K * Matrix.det (Matrix.of fun i k => ⟪A (f k), A (v i)⟫) := fun v => by
    have h := congrArg (fun φ => φ v)
      ((detForm (stdBasis 3)).toAlternatingMap.eq_smul_basis_det B)
    refine h.trans ?_
    show K * B.det v = _
    rw [B.det_apply, ← Matrix.det_transpose]
    congr 2
    ext i k
    simp [Module.Basis.toMatrix_apply, hcoord]
  refine ⟨c * κ * K, fun s => m * (a * (s.1 - s.2) + b * (profile 1 (r * s.1) + profile 1 (r * s.2))),
    fun s => (m * (a + b * (r * deriv unitProfile (r * s.1)))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (m * (b * (r * deriv unitProfile (r * s.2)) - a)) • ContinuousLinearMap.snd ℝ ℝ ℝ,
    ?_, fun p β i j hi hj => ?_⟩
  · have hp := (contDiff_profile 1).continuous
    exact Continuous.measurable (by fun_prop)
  obtain rfl : i = 0 := Fin.ext hi
  obtain rfl : j = 1 := Fin.ext hj
  have hla : ∀ q : PairSpace 1, lf (pairFst e q) = r * (l q.1 + q.2) := fun q => by
    rw [hlf]
    simp [hpa, he]
  have hlb : ∀ q : PairSpace 1, lf (pairSnd e q) = r * q.2 := fun q => by
    rw [hlf]
    simp [hpb, he]
  have hsub : ∀ q : PairSpace 1, pairFst e q - pairSnd e q = q.1 := pairFst_sub_pairSnd e
  -- the point and the velocities are images
  set z : Coord 3 := p.1 + (l p.1 * (a - 1) +
    b * (profile 1 (r * (l p.1 + p.2)) + profile 1 (r * p.2))) • e₀
  set ζ : Fin 2 → Coord 3 := fun k => (β k).1 + (l (β k).1 * (a - 1) +
    b * (deriv unitProfile (r * (l p.1 + p.2)) * (r * (l (β k).1 + (β k).2)) +
      deriv unitProfile (r * p.2) * (r * (β k).2))) • e₀
  have hu : G' (pairFst e p - pairSnd e p) + edgeHeight lf (pairFst e p) (pairSnd e p) 1 • ν = A z := by
    rw [hsub, hG, edgeHeight, hla, hlb, hνb]
    simp only [z, map_add, map_smul, smul_smul]
    module
  have hvel : ∀ k, flatVelocity lf G' ν (pairFst e) (pairSnd e) p (β k) = A (ζ k) := fun k => by
    rw [flatVelocity_apply, hsub, hG, hla, hla, hlb, hlb, hνb]
    simp only [profileVelocity, mul_zero, zero_add, div_one, ζ, map_add, map_smul, smul_smul]
    module
  have hfac : flatFactor g A lf G' ν c (pairFst e) (pairSnd e) p (fun k => (0, β k)) =
      c * (κ * detForm (stdBasis 3) (Fin.cons z ζ) / ‖A z‖ ^ 3) := by
    simp only [flatFactor, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, hu]
    congr 1
    rw [Function.comp_def, show (fun k => ((ContinuousLinearMap.id ℝ (Coord N →L[ℝ] Coord 3)).prodMap
        (flatVelocity lf G' ν (pairFst e) (pairSnd e) p)) ((0 : Coord N →L[ℝ] Coord 3), β k)) =
        fun k => ((0 : Coord N →L[ℝ] Coord 3), A (ζ k)) from
      funext fun k => Prod.ext rfl (hvel k), hκ]
    simp [leftInv_apply_self hA]
  -- their coordinates in the frame
  have hc : ∀ (x : Coord 3) (t : ℝ), (fun k => ⟪A (f k), A (x + t • e₀)⟫) =
      ![⟪A a₀, A x⟫, ⟪A a₁, A x⟫, m * (l x + t)] := fun x t => by
    have h3 : ⟪A e₀, A x⟫ = m ^ 2 * l x := by
      have h := horth (x - l x • e₀) (by simp [he₀])
      rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        sub_eq_zero, real_inner_comm] at h
      rw [h]
      ring
    funext k
    fin_cases k <;>
      simp [hf, inner_add_right, inner_smul_right, real_inner_smul_left, horth _ h₀, horth _ h₁, h3]
    field_simp
    ring
  have hnorm : ‖A z‖ = √(∑ k, ⟪A (f k), A z⟫ ^ 2) := by
    refine (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt ?_)
    have hz : A z = ∑ k, B.repr z k • A (f k) := by
      conv_lhs => rw [← B.sum_repr z]
      simp only [map_sum, map_smul, hB]
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [hz]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left, hcoord]
    ring
  rw [hfac, hdet, hnorm]
  have hround : roundVector A l a₀ a₁
      (fun s => m * (a * (s.1 - s.2) + b * (profile 1 (r * s.1) + profile 1 (r * s.2)))) p =
      fun k => ⟪A (f k), A z⟫ := by
    rw [hc, roundVector]
    refine congrArg (fun t => ![_, _, t]) ?_
    ring
  have hrows : (Matrix.of fun i k => ⟪A (f k), A ((Fin.cons z ζ : Fin 3 → Coord 3) i)⟫) =
      Matrix.of ![fun k => ⟪A (f k), A z⟫, fun k => ⟪A (f k), A (ζ 0)⟫,
        fun k => ⟪A (f k), A (ζ 1)⟫] := by
    ext i k
    fin_cases i <;> rfl
  simp only [hround, hrows]
  rw [hc (β 0).1, hc (β 1).1]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring_nf

end Round

end QuantisationTheory.BVBFV.ClusterLimit

end
