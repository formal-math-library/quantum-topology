/-
The strong minimum principle for the sectional curvature in dimension three.
-/
import Canon.Lemmas.Riemannian.HamiltonIvey.Comparison
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Basic
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.KernelConstant

/-!
# A plane of zero curvature gives a null vector of the Ricci tensor

In dimension three `(R / 2) g - Ric` on a unit vector is the curvature of the orthogonal plane.
With eigenvalues `a`, `b`, `c` of this tensor, its reaction on the first eigenvector is
`2 a² + 2 b c`, so where it is nonnegative the strong minimum principle for tensors applies to it.
A plane of zero curvature at some time gives such planes at every point at every earlier time, and
at an interior time the reaction there makes a second eigenvalue vanish: the Ricci tensor has a
null vector.

## Main definitions and results

* `Riemannian.Coord.planeTensor`: the tensor `(R / 2) g - Ric`.
* `Riemannian.Coord.det_ricMatrix_eq_zero_of_null`: the step at an interior time.
* `Riemannian.IsRicciFlowOn.exists_ricciTensor_null_of_sectional`: null Ricci vectors at every
  point at every time up to that of a plane of zero curvature.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Function Matrix
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace ThreeDim

/-- **The reaction of the curvature of planes.**  If `(R / 2) G - S ≥ 0` and `S v = r G v` with
`v ≠ 0`, then `R² - N - 3 R r + 4 r² ≥ 0`; if moreover `r = R / 2` and this is not positive, then
`S` is degenerate. -/
theorem plane_eigen_reaction {G S : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) (hS : S.IsSymm)
    (hK : (((G⁻¹ * S).trace / 2) • G - S).PosSemidef) {r : ℝ} {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hev : S *ᵥ v = r • G *ᵥ v) :
    let R := (G⁻¹ * S).trace
    let N := ((G⁻¹ * S) ^ 2).trace
    0 ≤ R ^ 2 - N - 3 * R * r + 4 * r ^ 2 ∧
      (r = R / 2 → R ^ 2 - N - 3 * R * r + 4 * r ^ 2 ≤ 0 → S.det = 0) := by
  intro R N
  obtain ⟨P, d, hP, hd⟩ := exists_congr_one_diagonal hG hS
  have hR : R = d 0 + d 1 + d 2 := by
    simpa [R, Fin.sum_univ_three] using trace_pow_inv_mul hP hd 1
  have hN : N = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    simpa [N, Fin.sum_univ_three] using trace_pow_inv_mul hP hd 2
  have hd' : Pᵀ * ((R / 2) • G - S) * P = diagonal fun i => R / 2 - d i := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hP, hd,
      smul_one_eq_diagonal, diagonal_sub]
  have h0 : ∀ i, 0 ≤ R / 2 - d i := fun i =>
    le_of_posSemidef_sub hP hd' (c := 0) (by simpa using hK) i
  obtain ⟨i, hi⟩ := exists_eq_of_eigen hP hd hv hev
  have hdet : P.det ^ 2 * S.det = d 0 * d 1 * d 2 := by
    have := congrArg Matrix.det hd
    rw [det_mul, det_mul, det_transpose, det_diagonal, Fin.prod_univ_three] at this
    rw [← this]
    ring
  have hP0 : P.det ≠ 0 := fun h => by simpa [h] using congrArg Matrix.det hP
  rw [hR, hN, ← hi]
  simp only [hR] at h0
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals
    refine ⟨?_, fun hr hle => (mul_eq_zero.1 (hdet.trans ?_)).resolve_left (pow_ne_zero 2 hP0)⟩
  · nlinarith [mul_nonneg (h0 1) (h0 2), sq_nonneg (d 1 + d 2 - d 0)]
  · have h12 : d 1 * d 2 ≤ 0 := by rw [show d 0 = d 1 + d 2 by linarith] at hle; nlinarith
    have : d 1 * d 2 = 0 := le_antisymm h12 (mul_nonneg (by linarith [h0 2]) (by linarith [h0 1]))
    rw [mul_assoc, this, mul_zero]
  · nlinarith [mul_nonneg (h0 0) (h0 2), sq_nonneg (d 0 + d 2 - d 1)]
  · have h02 : d 0 * d 2 ≤ 0 := by rw [show d 1 = d 0 + d 2 by linarith] at hle; nlinarith
    have : d 0 * d 2 = 0 := le_antisymm h02 (mul_nonneg (by linarith [h0 2]) (by linarith [h0 0]))
    rw [mul_right_comm, this, zero_mul]
  · nlinarith [mul_nonneg (h0 0) (h0 1), sq_nonneg (d 0 + d 1 - d 2)]
  · have h01 : d 0 * d 1 ≤ 0 := by rw [show d 2 = d 0 + d 1 by linarith] at hle; nlinarith
    have : d 0 * d 1 = 0 := le_antisymm h01 (mul_nonneg (by linarith [h0 1]) (by linarith [h0 0]))
    rw [this, zero_mul]

end ThreeDim

namespace Coord

/-- The tensor `(R / 2) g - Ric`, whose value on a unit vector in dimension three is the curvature
of the orthogonal plane. -/
noncomputable def planeTensor {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (i j : Fin n)
    (y : Space n) : ℝ :=
  scal g y / 2 * gram g y i j - ric g i j y

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3}

/-- The matrix of the tensor of planes. -/
theorem of_planeTensor : (Matrix.of fun i j => planeTensor g i j y) =
    (scal g y / 2) • gram g y - ricMatrix g y := rfl

/-- The tensor of planes is smooth. -/
theorem contDiffOn_planeTensor (hg : IsMetricOn g U) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (planeTensor g i j) U :=
  (((contDiffOn_scal hg).div_const 2).mul (contDiffOn_gram hg i j)).sub (contDiffOn_ric hg i j)

/-- The value of the tensor of planes on a vector. -/
theorem dotProduct_planeTensor (hg : IsMetricOn g U) (hy : y ∈ U) (x : Space 3) :
    x.ofLp ⬝ᵥ ((Matrix.of fun i j => planeTensor g i j y) *ᵥ x.ofLp) =
      scal g y / 2 * g y x x - ricci g y x x := by
  rw [of_planeTensor, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_eq_sum, dotProduct_mulVec_eq_sum, apply_eq_sum_gram, ricci_eq_sum_ric hg hy]
  rfl

/-- **Nonnegative curvature of planes** is nonnegativity of the tensor of planes. -/
theorem posSemidef_planeTensor (hg : IsMetricOn g U) (hy : y ∈ U)
    (h : ∀ u v, LinearIndependent ℝ ![u, v] → 0 ≤ sectionalCurvature g y u v) :
    (Matrix.of fun i j => planeTensor g i j y).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact Matrix.IsHermitian.ext fun i j => by
      simp [planeTensor, gram_symm hg y j i, ric_symm hg hy j i]
  · rw [star_trivial]
    change 0 ≤ (WithLp.toLp 2 x : Space 3).ofLp ⬝ᵥ _
    rw [dotProduct_planeTensor hg hy]
    rcases eq_or_ne x 0 with rfl | hx
    · simp [ricci_eq_sum_ric hg hy]
    have hd := (HamiltonIvey.forall_le_sectionalCurvature_iff hg hy).1 h x hx
    change HamiltonIvey.defect g y (fun i => (WithLp.toLp 2 x : Space 3) i) ≤ _ at hd
    rw [HamiltonIvey.defect_eq_ricci hg hy] at hd
    have hpos := hg.pos y hy (WithLp.toLp 2 x) fun h => hx (congrArg WithLp.ofLp h)
    rw [sub_le_iff_le_add, div_le_iff₀ hpos] at hd
    linarith

/-- A plane of curvature at most zero excludes definiteness of the tensor of planes. -/
theorem not_posDef_planeTensor (hg : IsMetricOn g U) (hy : y ∈ U) {u v : Space 3}
    (huv : LinearIndependent ℝ ![u, v]) (h : sectionalCurvature g y u v ≤ 0) :
    ¬(Matrix.of fun i j => planeTensor g i j y).PosDef := fun hpos => by
  obtain ⟨w, hw, hmax⟩ := HamiltonIvey.exists_forall_defect_le hg hy
  have h1 := HamiltonIvey.le_sectionalCurvature_of_defect_le hg hy hmax huv
  have h2 := hpos.dotProduct_mulVec_pos hw
  rw [star_trivial] at h2
  change 0 < (WithLp.toLp 2 w : Space 3).ofLp ⬝ᵥ _ at h2
  rw [dotProduct_planeTensor hg hy] at h2
  have hgw := hg.pos y hy (WithLp.toLp 2 w) fun h => hw (congrArg WithLp.ofLp h)
  change -HamiltonIvey.defect g y (fun i => (WithLp.toLp 2 w : Space 3) i) / 2 ≤ _ at h1
  rw [HamiltonIvey.defect_eq_ricci hg hy] at h1
  have : 2 * ricci g y (WithLp.toLp 2 w) (WithLp.toLp 2 w) /
      g y (WithLp.toLp 2 w) (WithLp.toLp 2 w) < scal g y := by
    rw [div_lt_iff₀ hgw]
    linarith
  linarith

/-- A form that is nonnegative and not definite kills a vector. -/
theorem exists_null_of_not_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef)
    (hn : ¬A.PosDef) : ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = 0 := by
  by_contra! hnone
  exact hn (PosDef.of_dotProduct_mulVec_pos h.isHermitian fun v hv =>
    (h.dotProduct_mulVec_nonneg v).lt_of_ne fun h' =>
      hnone v hv ((h.dotProduct_mulVec_zero_iff v).1 h'.symm))

/-- The Laplacian of a two-tensor is odd. -/
theorem lap2_neg {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (T : Fin n → Fin n → Space n → ℝ) (j k : Fin n) (y : Space n) :
    lap2 g (fun a b z => -T a b z) j k y = -lap2 g T j k y := by
  have h1 : cov2 g (fun a b z => -T a b z) = fun i a b z => -cov2 g T i a b z :=
    funext fun i => funext fun a => funext fun b => funext fun z => by
      simp only [cov2, pd_neg, mul_neg, Finset.sum_neg_distrib]
      ring
  simp only [lap2, h1, cov3, pd_neg, mul_neg, Finset.sum_neg_distrib, mul_sub]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
    simp only [Finset.mul_sum]
    ring

/-- The time derivative of the tensor of planes along the Ricci flow. -/
noncomputable def planeRate (g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (i j : Fin 3)
    (y : Space 3) : ℝ :=
  (lap g (scal g) y + 2 * tensorInner g (ric g) (ric g) y) / 2 * gram g y i j -
    scal g y * ric g i j y - ricRate g i j y

/-- **The evolution of the tensor of planes on an eigenvector** `Ric u = r g u`: the Laplacian and
`(R² - N - 4 R r + 6 r²) g(u, u)`. -/
theorem dotProduct_planeRate (hg : IsMetricOn g U) (hy : y ∈ U) {u : Fin 3 → ℝ} {r : ℝ}
    (hev : ricMatrix g y *ᵥ u = r • gram g y *ᵥ u) :
    let R := ((gram g y)⁻¹ * ricMatrix g y).trace
    let N := (((gram g y)⁻¹ * ricMatrix g y) ^ 2).trace
    u ⬝ᵥ ((Matrix.of fun i j => planeRate g i j y) *ᵥ u) =
      u ⬝ᵥ ((Matrix.of fun i j => lap2 g (planeTensor g) i j y) *ᵥ u) +
      (R ^ 2 - N - 4 * R * r + 6 * r ^ 2) * (u ⬝ᵥ (gram g y *ᵥ u)) := by
  intro R N
  have hN : tensorInner g (ric g) (ric g) y = N := by
    rw [← compInner_two]
    exact compSq_ricComp_eq_trace hg hy
  have hlap : ∀ i j, lap2 g (planeTensor g) i j y =
      lap g (scal g) y / 2 * gram g y i j - lap2 g (ric g) i j y := fun i j => by
    rw [show planeTensor g = fun a b z => -(ric g a b z - scal g z / 2 * gram g z a b) from
      funext fun a => funext fun b => funext fun z => (neg_sub _ _).symm,
      lap2_neg, lap2_sub_mul_gram hg hy (contDiffOn_ric hg) ((contDiffOn_scal hg).div_const 2)]
    rw [show (fun z => scal g z / 2) = (2⁻¹ : ℝ) • scal g from
      funext fun z => by simp [div_eq_inv_mul], lap_const_smul hg.isOpen (contDiffOn_scal hg) hy]
    ring
  have hA : (Matrix.of fun i j => planeRate g i j y) =
      ((lap g (scal g) y + 2 * N) / 2) • gram g y - R • ricMatrix g y -
        (Matrix.of fun i j => ricRate g i j y) := by
    ext i j
    simp only [planeRate, hN, scal_eq_trace hg hy, R, ricMatrix, Matrix.of_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hL : (Matrix.of fun i j => lap2 g (planeTensor g) i j y) =
      (lap g (scal g) y / 2) • gram g y - Matrix.of fun i j => lap2 g (ric g) i j y := by
    ext i j
    simp only [hlap, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h2 : u ⬝ᵥ ((ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y) *ᵥ u) =
      r ^ 2 * (u ⬝ᵥ (gram g y *ᵥ u)) := by
    rw [← mulVec_mulVec u (ricMatrix g y * _) (ricMatrix g y), hev, mulVec_smul,
      mulVec_mulVec, Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_gram_pos hg hy).ne'), mul_one, dotProduct_smul,
      smul_eq_mul, hev, dotProduct_smul, smul_eq_mul]
    ring
  have h1 : u ⬝ᵥ (ricMatrix g y *ᵥ u) = r * (u ⬝ᵥ (gram g y *ᵥ u)) := by
    rw [hev, dotProduct_smul, smul_eq_mul]
  have hr := dotProduct_ricRate hg hy u
  rw [hA, hL]
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul, h1, h2] at hr ⊢
  rw [hr]
  ring

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {I : Set ℝ} {t : ℝ}

/-- The tensor of planes evolves by `planeRate`. -/
theorem IsFlowOn.hasDerivWithinAt_planeTensor (hG : IsFlowOn G I U) (hIc : I.OrdConnected)
    (hIn : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U) (i j : Fin 3) :
    HasDerivWithinAt (fun s => planeTensor (G s) i j y) (planeRate (G t) i j y) I t := by
  refine ((((hG.hasDerivWithinAt_scal hIc hIn ht hy).div_const 2).mul
    (hG.hasDerivWithinAt t ht y hy i j)).sub
      (hG.hasDerivWithinAt_ric hIc hIn ht hy i j)).congr_deriv ?_
  rw [planeRate]
  ring

/-- The data of the strong minimum principle at an eigenvector of the tensor of planes: the
Laplacian is at most the rate and twice the eigenvalue times the Ricci tensor, and with equality
and eigenvalue zero the Ricci tensor is degenerate. -/
theorem planeTensor_reaction (hg : IsMetricOn g U) (hy : y ∈ U)
    (h0 : (Matrix.of fun i j => planeTensor g i j y).PosSemidef) {u : Fin 3 → ℝ} (hu : u ≠ 0)
    {c : ℝ} (hev : (Matrix.of fun i j => planeTensor g i j y) *ᵥ u = c • gram g y *ᵥ u) :
    u ⬝ᵥ ((Matrix.of fun i j => lap2 g (planeTensor g) i j y) *ᵥ u) ≤
        u ⬝ᵥ ((Matrix.of fun i j => planeRate g i j y) *ᵥ u) +
          2 * c * (u ⬝ᵥ (ricMatrix g y *ᵥ u)) ∧
      (c = 0 → u ⬝ᵥ ((Matrix.of fun i j => planeRate g i j y) *ᵥ u) ≤
          u ⬝ᵥ ((Matrix.of fun i j => lap2 g (planeTensor g) i j y) *ᵥ u) →
        (ricMatrix g y).det = 0) := by
  set r := scal g y / 2 - c
  have hev' : ricMatrix g y *ᵥ u = r • gram g y *ᵥ u := by
    rw [of_planeTensor, sub_mulVec, smul_mulVec, sub_eq_iff_eq_add] at hev
    rw [sub_smul, hev, add_sub_cancel_left]
  rw [of_planeTensor, scal_eq_trace hg hy] at h0
  obtain ⟨hnn, hdeg⟩ :=
    ThreeDim.plane_eigen_reaction (posDef_gram hg hy) (isSymm_ricMatrix hg hy) h0 hu hev'
  have hq : 0 < u ⬝ᵥ (gram g y *ᵥ u) := by
    simpa using (posDef_gram hg hy).dotProduct_mulVec_pos hu
  rw [dotProduct_planeRate hg hy hev', hev', dotProduct_smul, smul_eq_mul]
  simp only [r, scal_eq_trace hg hy] at hnn hdeg ⊢
  refine ⟨?_, fun hc hle => hdeg (by rw [hc, sub_zero]) ?_⟩
  · linarith [mul_nonneg hnn hq.le]
  · subst hc
    rw [sub_zero] at hle ⊢
    nlinarith

/-- **A null vector of the tensor of planes at an interior time** makes the Ricci tensor
degenerate. -/
theorem det_ricMatrix_eq_zero_of_null (hG : IsFlowOn G I U) (hIc : I.OrdConnected)
    (hIn : I.Nontrivial)
    (h0 : ∀ s ∈ I, ∀ z ∈ U, (Matrix.of fun i j => planeTensor (G s) i j z).PosSemidef)
    (ht : I ∈ 𝓝 t) (hy : y ∈ U) {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hnull : (Matrix.of fun i j => planeTensor (G t) i j y) *ᵥ v = 0) :
    (ricMatrix (G t) y).det = 0 := by
  have htI : t ∈ I := mem_of_mem_nhds ht
  have hm := hG.isMetricOn t
  refine (planeTensor_reaction hm hy (h0 t htI y hy) hv (c := 0)
    (by rw [hnull, zero_smul])).2 rfl ?_
  have hder : HasDerivAt (fun s => v ⬝ᵥ ((Matrix.of fun i j => planeTensor (G s) i j y) *ᵥ v))
      (v ⬝ᵥ ((Matrix.of fun i j => planeRate (G t) i j y) *ᵥ v)) t := by
    refine HasDerivWithinAt.hasDerivAt ?_ ht
    simp only [dotProduct_mulVec_eq_sum, Matrix.of_apply]
    exact HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.fun_sum fun k _ =>
      (hG.hasDerivWithinAt_planeTensor hIc hIn htI hy j k).const_mul _
  have hzero : v ⬝ᵥ ((Matrix.of fun i j => planeRate (G t) i j y) *ᵥ v) = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ hder
    filter_upwards [ht] with s hs
    rw [hnull, dotProduct_zero]
    simpa using (h0 s hs y hy).dotProduct_mulVec_nonneg v
  rw [hzero, dotProduct_mulVec_eq_sum]
  refine sum_lap2_nonneg_of_null hm hy (contDiffOn_planeTensor hm)
    (fun z hz a b => by simpa using (h0 t htI z hz).isHermitian.apply b a) ?_ ?_
    (fun a => congrFun hnull a)
  · filter_upwards [hm.isOpen.mem_nhds hy] with z hz w
    simpa [dotProduct_mulVec_eq_sum] using (h0 t htI z hz).dotProduct_mulVec_nonneg w
  · rw [← show v ⬝ᵥ ((Matrix.of fun i j => planeTensor (G t) i j y) *ᵥ v) =
      ∑ a, ∑ b, v a * v b * planeTensor (G t) a b y from dotProduct_mulVec_eq_sum _ v,
      hnull, dotProduct_zero]

end Coord

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {I : Set ℝ}

/-- Definiteness of `(R / 2) g - Ric` at a point, read in a chart around it. -/
theorem planeTensor_pos_iff_posDef (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) {y : M} (hy : y ∈ e.source) :
    (∀ v : TangentSpace (𝓡 3) y, v ≠ 0 →
        ricciTensor g y v v < Global.scal g y / 2 * g.inner y v v) ↔
      (Matrix.of fun i j => Coord.planeTensor (chartMetric g.inner e) i j (e y)).PosDef := by
  have hm := isMetricOn_chartMetric g he
  have hb := (mdifferentiable_of_mem_atlas (I := 𝓡 3) he).mfderiv_bijective hy
  have hform : ∀ v : TangentSpace (𝓡 3) y,
      Global.scal g y / 2 * g.inner y v v - ricciTensor g y v v =
        (mfderiv (𝓡 3) (𝓡 3) e y v : EuclideanSpace ℝ (Fin 3)).ofLp ⬝ᵥ
          ((Matrix.of fun i j => Coord.planeTensor (chartMetric g.inner e) i j (e y)) *ᵥ
            (mfderiv (𝓡 3) (𝓡 3) e y v : EuclideanSpace ℝ (Fin 3)).ofLp) := fun v => by
    refine Eq.trans ?_ (Coord.dotProduct_planeTensor hm (e.map_source hy) _).symm
    rw [Global.scal_eq g he hy, ricciTensor_eq_ricci g he hy]
    congr 2
    exact (chartMetric_apply_mfderiv g he hy v v).symm
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_) fun x hx => ?_
    · simp [Coord.planeTensor, Coord.gram_symm hm (e y) j i,
        Coord.ric_symm hm (e.map_source hy) j i]
    · obtain ⟨v, hv⟩ := hb.surjective (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))
      have hv0 : v ≠ 0 := fun h0 => hx (by
        rw [h0, map_zero] at hv
        exact (congrArg WithLp.ofLp hv).symm)
      have := sub_pos.2 (h v hv0)
      rw [hform, hv] at this
      simpa using this
  · intro h v hv
    refine sub_pos.1 ((h.dotProduct_mulVec_pos
      (x := (mfderiv (𝓡 3) (𝓡 3) e y v : EuclideanSpace ℝ (Fin 3)).ofLp) ?_).trans_eq
      (by rw [star_trivial, hform]))
    exact fun h0 => hv (hb.injective ((WithLp.ofLp_injective 2 h0).trans (map_zero _).symm))

/-- The tensor of planes of a metric of nonnegative sectional curvature is nonnegative in charts. -/
theorem KappaSolutions.HasNonnegSectionalCurvature.posSemidef_planeTensor
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    (h : KappaSolutions.HasNonnegSectionalCurvature g)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) {y : Coord.Space 3} (hy : y ∈ e.target) :
    (Matrix.of fun i j => Coord.planeTensor (chartMetric g.inner e) i j y).PosSemidef :=
  Coord.posSemidef_planeTensor (isMetricOn_chartMetric _ he) hy
    (h.sectionalCurvature_nonneg he hy)

/-- **The strong minimum principle for the sectional curvature.**  On a connected three-manifold a
flow of nonnegative sectional curvature has all planes of positive curvature after any time at
which all planes at some point have positive curvature. -/
theorem IsRicciFlowOn.planeTensor_pos_of_pos [PreconnectedSpace M] (h : IsRicciFlowOn g I)
    (h0 : ∀ t ∈ I, KappaSolutions.HasNonnegSectionalCurvature (g t)) {r : ℝ} {y : M} (hr : r ∈ I)
    (hP : ∀ v : TangentSpace (𝓡 3) y, v ≠ 0 →
      ricciTensor (g r) y v v < Global.scal (g r) y / 2 * (g r).inner y v v)
    {T : ℝ} (hT : T ∈ I) (hrT : r < T) (z : M) :
    ∀ v : TangentSpace (𝓡 3) z, v ≠ 0 →
      ricciTensor (g T) z v v < Global.scal (g T) z / 2 * (g T).inner z v v := by
  refine forall_of_local_propagation h.ordConnected
    (P := fun t x => ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 →
  ricciTensor (g t) x v v < Global.scal (g t) x / 2 * (g t).inner x v v)
    (fun x₀ => ?_) hr hP hT hrT z
  obtain ⟨W, hW, V, hVo, hVc, hVsub, hWsub, hmaps⟩ := exists_convex_chart_nhds (n := 3) x₀
  refine ⟨W, hW, fun y hy z hz a ha b hb hab hpos => ?_⟩
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x₀
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M := chart_mem_atlas _ _
  have hflow := h.isFlowOn_chart he
  have hflow' : Coord.IsFlowOn (fun t => chartMetric (g t).inner e) I V :=
    ⟨fun t => ⟨hVo, (hflow.isMetricOn t).contDiffOn.mono hVsub, (hflow.isMetricOn t).symm,
        fun z hz => (hflow.isMetricOn t).pos z (hVsub hz)⟩,
      hflow.contDiffOn.mono (prod_mono subset_rfl hVsub),
      fun t ht y hy => hflow.hasDerivWithinAt t ht y (hVsub hy)⟩
  have hF := hflow'.isMetricFamilyOn h.ordConnected h.nontrivial
  refine (planeTensor_pos_iff_posDef _ he (hWsub hz)).2 (Coord.posDef_of_reaction hflow'
    h.ordConnected h.nontrivial hVo hVc
    (S₀ := fun t => Coord.planeTensor (chartMetric (g t).inner e))
    (A₀ := fun t => Coord.planeRate (chartMetric (g t).inner e))
    (fun t _ => Coord.contDiffOn_planeTensor (hflow'.isMetricOn t))
    (fun i j => (((hF.contDiffOn_scal.div_const 2).mul (hF.contDiffOn_gram i j)).sub
      (hF.contDiffOn_ric i j)).continuousOn)
    (fun t ht y hy => hflow'.hasDerivWithinAt_planeTensor h.ordConnected h.nontrivial ht hy)
    (fun t ht y hy q c hq hev => (Coord.planeTensor_reaction (hflow'.isMetricOn t) hy
      ((h0 _ ht).posSemidef_planeTensor he (hVsub hy)) hq hev).1)
    (fun t ht y hy => (h0 _ ht).posSemidef_planeTensor he (hVsub hy)) ha hb hab (hmaps hy)
    (hmaps hz)
    ((planeTensor_pos_iff_posDef _ he (hWsub hy)).1 hpos))

/-- **A plane of zero curvature gives null vectors of the Ricci tensor.**  If a flow of nonnegative
sectional curvature on a connected three-manifold has a plane of curvature zero at the time `T`,
and `T` is not the first time, then at every point and every time up to `T` the Ricci tensor has a
null vector. -/
theorem IsRicciFlowOn.exists_ricciTensor_null_of_sectional [PreconnectedSpace M]
    (h : IsRicciFlowOn g I)
    (h0 : ∀ t ∈ I, KappaSolutions.HasNonnegSectionalCurvature (g t)) {T s : ℝ} (hT : T ∈ I)
    (hs : s ∈ I) (hsT : s < T) {z : M} {u v : EuclideanSpace ℝ (Fin 3)}
    (huv : LinearIndependent ℝ ![u, v])
    (hzero : sectionalCurvature (Global.chartG (g T) z) (Global.chartPt z) u v ≤ 0) {t : ℝ}
    (ht : t ∈ I) (htT : t ≤ T) (x : M) :
    ∃ w : TangentSpace (𝓡 3) x, w ≠ 0 ∧ ricciTensor (g t) x w w = 0 := by
  -- degeneracy at the interior times, and in the limit
  -- the plane of zero curvature excludes definiteness at all earlier times
  have hzT : ¬∀ v : TangentSpace (𝓡 3) z, v ≠ 0 →
      ricciTensor (g T) z v v < Global.scal (g T) z / 2 * (g T).inner z v v := fun hP =>
    Coord.not_posDef_planeTensor (Global.isMetricOn_chartG (g T) z) (Global.chartPt_mem z) huv
      hzero ((planeTensor_pos_iff_posDef (g T) (chart_mem_atlas _ z) (mem_chart_source _ z)).1 hP)
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M := chart_mem_atlas _ _
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
  have hG := h.isFlowOn_chart he
  have hy := e.map_source hx
  obtain ⟨m, hsm, hmT⟩ := exists_between hsT
  have hm : I ∈ 𝓝 m :=
    mem_of_superset (Ioo_mem_nhds hsm hmT) fun r hr =>
      h.ordConnected.out hs hT (Ioo_subset_Icc_self hr)
  have hdet : (Coord.ricMatrix (chartMetric (g t).inner e) (e x)).det = 0 := by
    refine h.eq_of_continuousWithinAt hm hmT
      (f := fun r => (Coord.ricMatrix (chartMetric (g r).inner e) (e x)).det) (fun r hr => ?_)
      ht htT ?_
    · have hrI := interior_subset hr.1
      have hp := (h0 _ hrI).posSemidef_planeTensor he hy
      obtain ⟨q, hq0, hq⟩ := Coord.exists_null_of_not_posDef hp fun hpd => by
        have hiff := planeTensor_pos_iff_posDef (g r) he hx
        exact hzT (h.planeTensor_pos_of_pos (y := x) h0 hrI (hiff.2 hpd) hT hr.2 z)
      have hfull : ∀ s ∈ I, ∀ w ∈ e.target,
          (Matrix.of fun i j => Coord.planeTensor (chartMetric (g s).inner e) i j w).PosSemidef :=
        fun s hs w hw => (h0 _ hs).posSemidef_planeTensor he hw
      exact Coord.det_ricMatrix_eq_zero_of_null (G := fun s => chartMetric (g s).inner e)
        (U := e.target) (t := r) (y := e x) hG h.ordConnected h.nontrivial hfull
        (mem_interior_iff_mem_nhds.1 hr.1) hy hq0 hq
    · simp only [Matrix.det_fin_three, Coord.ricMatrix, Matrix.of_apply]
      have hc : ∀ i j, ContinuousWithinAt
          (fun r => Coord.ric (chartMetric (g r).inner e) i j (e x)) I t := fun i j =>
        (hG.hasDerivWithinAt_ric h.ordConnected h.nontrivial ht hy i j).continuousWithinAt
      exact ((((((hc 0 0).mul (hc 1 1)).mul (hc 2 2)).sub
        (((hc 0 0).mul (hc 1 2)).mul (hc 2 1))).sub
        (((hc 0 1).mul (hc 1 0)).mul (hc 2 2))).add (((hc 0 1).mul (hc 1 2)).mul (hc 2 0))).add
        (((hc 0 2).mul (hc 1 0)).mul (hc 2 1)) |>.sub (((hc 0 2).mul (hc 1 1)).mul (hc 2 0))
  obtain ⟨q, hq0, hq⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨w, hw⟩ := ((mdifferentiable_of_mem_atlas (I := 𝓡 3) he).mfderiv_bijective hx).surjective
    (WithLp.toLp 2 q : EuclideanSpace ℝ (Fin 3))
  refine ⟨w, fun h0 => hq0 ?_, ?_⟩
  · rw [h0, map_zero] at hw
    exact (congrArg WithLp.ofLp hw).symm
  · rw [ricciTensor_eq_dotProduct _ he hx, hw]
    simp [hq]

end Riemannian
