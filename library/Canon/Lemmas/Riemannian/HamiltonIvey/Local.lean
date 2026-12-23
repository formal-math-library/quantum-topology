/-
A point where Hamilton-Ivey pinching is about to fail.
-/
import Canon.Lemmas.Riemannian.Coordinate.Evolution
import Canon.Lemmas.Riemannian.Coordinate.RicciEvolution
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.HamiltonIvey.Algebra
import Canon.Lemmas.Riemannian.HamiltonIvey.TestFunction
import Canon.Lemmas.Riemannian.ThreeDim.Components

/-!
# Hamilton-Ivey pinching at a first touching point, in coordinates

For a metric on a domain of `ℝ³` and a vector `w` let `X(w) = 2 Ric(w, w) / g(w, w) - R`; the
largest `X` is minus the least eigenvalue of the curvature operator.

* `Riemannian.HamiltonIvey.defect`: the number `X(w)`.
* `Riemannian.HamiltonIvey.scal_ge_of_defect_le`: if every `X(w)` is at most `K`, then
  `-3 K ≤ R`.
* `Riemannian.HamiltonIvey.exists_pos_hasDerivWithinAt`: where `R` touches the bound of pinching
  from above, the difference has positive time derivative along the flow.
-/

open scoped ContDiff Topology
open Filter Set Matrix

namespace Riemannian.HamiltonIvey

open Coord

variable {n : ℕ}

/-- The number `2 Ric(w, w) / g(w, w) - R` at `y`. -/
noncomputable def defect (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n)
    (w : Fin n → ℝ) : ℝ :=
  2 * form (fun i j => ric g i j y) w w / form (fun i j => gram g y i j) w w - scal g y

variable {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The form of a matrix as a product. -/
theorem form_eq_dotProduct (A : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) :
    form (fun i j => A i j) u w = u ⬝ᵥ A *ᵥ w := by
  simp only [form, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The form of the metric is positive on nonzero vectors. -/
theorem form_gram_pos (hg : IsMetricOn g U) (hy : y ∈ U) {w : Fin n → ℝ} (hw : w ≠ 0) :
    0 < form (fun i j => gram g y i j) w w := by
  rw [form_eq_dotProduct (gram g y)]
  simpa using (Matrix.posDef_iff_dotProduct_mulVec.1 (posDef_gram hg hy)).2 hw

/-- The inner product of the Ricci tensor with itself is the trace of `(G⁻¹ S)²`. -/
theorem tensorInner_ric_eq_trace (hg : IsMetricOn g U) (hy : y ∈ U) :
    tensorInner g (ric g) (ric g) y = (((gram g y)⁻¹ * ricMatrix g y) ^ 2).trace := by
  rw [← compSq_ricComp_eq_trace hg hy]
  simp only [compSq, compInner, tensorInner, sum_two, ricComp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.prod_univ_two]

/-- A symmetric matrix nonnegative as a quadratic form kills the vectors where the form
vanishes. -/
theorem mulVec_eq_zero_of_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {v : Fin n → ℝ}
    (h : ∀ w, 0 ≤ w ⬝ᵥ A *ᵥ w) (hv : v ⬝ᵥ A *ᵥ v = 0) : A *ᵥ v = 0 := by
  have hs : A.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg
      (by simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA.eq)
      (by simpa using h)
  exact (hs.dotProduct_mulVec_zero_iff v).1 (by simpa using hv)

section Three

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3}

/-- The eigenvalues `d` of the Ricci tensor give `R`, `|Ric|²` and values `2 d p - R` of `X`. -/
theorem exists_ricci_eigenvalues (hg : IsMetricOn g U) (hy : y ∈ U) :
    ∃ d : Fin 3 → ℝ, scal g y = ∑ p, d p ∧
      tensorInner g (ric g) (ric g) y = ∑ p, d p ^ 2 ∧
      ∀ p, ∃ w, w ≠ 0 ∧ defect g y w = 2 * d p - scal g y := by
  obtain ⟨P, d, hP, hd⟩ := ThreeDim.exists_ricci_frame hg hy
  have h1 := ThreeDim.trace_pow_inv_mul hP hd 1
  rw [pow_one, ← scal_eq_trace hg hy] at h1
  have h2 := ThreeDim.trace_pow_inv_mul hP hd 2
  rw [← tensorInner_ric_eq_trace hg hy] at h2
  refine ⟨d, by simpa using h1, h2, fun p => ?_⟩
  set w := P *ᵥ Pi.single p 1 with hw
  have e : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, form (fun i j => A i j) w w = (Pᵀ * A * P) p p := by
    intro A
    rw [form_eq_dotProduct, hw, Matrix.mul_assoc, mulVec_mulVec, dotProduct_comm,
      dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
    simp
  have e2 : form (fun i j => gram g y i j) w w = 1 := by rw [e (gram g y), hP]; simp
  have e3 : form (fun i j => ric g i j y) w w = d p := by
    refine (e (ricMatrix g y)).trans ?_
    rw [hd]
    simp
  refine ⟨w, fun hz => ?_, by rw [defect, e2, e3, div_one]⟩
  rw [hz] at e2
  simp [form] at e2

/-- If `2 Ric - R g ≤ K g` at a point, then `-3 K ≤ R` there. -/
theorem scal_ge_of_defect_le (hg : IsMetricOn g U) (hy : y ∈ U) {K : ℝ}
    (h : ∀ w, w ≠ 0 → defect g y w ≤ K) : -3 * K ≤ scal g y := by
  obtain ⟨d, hR, -, hd⟩ := exists_ricci_eigenvalues hg hy
  have hp : ∀ p, 2 * d p - scal g y ≤ K := fun p => by
    obtain ⟨w, hw, hw'⟩ := hd p
    exact hw' ▸ h w hw
  rw [Fin.sum_univ_three] at hR
  linarith [hp 0, hp 1, hp 2]

/-- At a largest eigenvalue `c` the Ricci eigenvalues are `a`, `b`, `c` with `a, b ≤ c`. -/
theorem exists_eigenvalues (hg : IsMetricOn g U) (hy : y ∈ U) {v : Fin 3 → ℝ} (hv : v ≠ 0) {c : ℝ}
    (heig : ricMatrix g y *ᵥ v = c • (gram g y *ᵥ v))
    (hmax : ∀ w, form (fun i j => ric g i j y) w w ≤ c * form (fun i j => gram g y i j) w w) :
    ∃ a b, a ≤ c ∧ b ≤ c ∧ scal g y = a + b + c ∧
      tensorInner g (ric g) (ric g) y = a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨P, d, hP, hd⟩ := ThreeDim.exists_ricci_frame hg hy
  have h1 := ThreeDim.trace_pow_inv_mul hP hd 1
  rw [pow_one, ← scal_eq_trace hg hy] at h1
  have h2 := ThreeDim.trace_pow_inv_mul hP hd 2
  rw [← tensorInner_ric_eq_trace hg hy] at h2
  simp only [Fin.sum_univ_three, pow_one] at h1 h2
  have hle : ∀ p, d p ≤ c := fun p => by
    have e : ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
        form (fun i j => A i j) (P *ᵥ Pi.single p 1) (P *ᵥ Pi.single p 1) = (Pᵀ * A * P) p p := by
      intro A
      rw [form_eq_dotProduct, Matrix.mul_assoc, mulVec_mulVec, dotProduct_comm, dotProduct_mulVec,
        ← mulVec_transpose, mulVec_mulVec]
      simp
    have := hmax (P *ᵥ Pi.single p 1)
    rw [e (gram g y), hP] at this
    have e3 := e (ricMatrix g y)
    rw [hd] at e3
    rw [show form (fun i j => ric g i j y) (P *ᵥ Pi.single p 1) (P *ᵥ Pi.single p 1) = d p from
      e3.trans (by simp)] at this
    simpa using this
  obtain ⟨p, hp⟩ : ∃ p, d p = c := by
    by_contra! hne
    have hinv : P * (Pᵀ * gram g y) = 1 := mul_eq_one_comm.1 hP
    set u := (Pᵀ * gram g y) *ᵥ v with hu
    have hvu : v = P *ᵥ u := by rw [hu, mulVec_mulVec, hinv, one_mulVec]
    have h0 : diagonal d *ᵥ u = c • u := by
      rw [← hd, ← mulVec_mulVec, ← hvu, ← mulVec_mulVec, heig, mulVec_smul, hu, ← mulVec_mulVec]
    refine hv ?_
    rw [hvu]
    have : u = 0 := funext fun i => by
      have := congrFun h0 i
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
      have h3 : (d i - c) * u i = 0 := by rw [sub_mul, this, sub_self]
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (hne i))
    rw [this, mulVec_zero]
  subst hp
  match p with
  | 0 => exact ⟨d 1, d 2, hle 1, hle 2, by linarith, by linarith⟩
  | 1 => exact ⟨d 0, d 2, hle 0, hle 2, by linarith, by linarith⟩
  | 2 => exact ⟨d 0, d 1, hle 0, hle 1, by linarith, by linarith⟩

/-- The reaction of the Ricci tensor on an eigenvector. -/
theorem form_ricRate (hg : IsMetricOn g U) (hy : y ∈ U) {v : Fin 3 → ℝ} {c : ℝ}
    (heig : ricMatrix g y *ᵥ v = c • (gram g y *ᵥ v)) :
    form (fun i j => ricRate g i j y) v v = form (fun i j => lap2 g (ric g) i j y) v v +
      (2 * tensorInner g (ric g) (ric g) y - scal g y ^ 2 + 3 * scal g y * c - 6 * c ^ 2) *
        form (fun i j => gram g y i j) v v := by
  have hS : form (fun i j => ricMatrix g y i j) v v =
      c * form (fun i j => gram g y i j) v v := by
    rw [form_eq_dotProduct, heig, dotProduct_smul, form_eq_dotProduct, smul_eq_mul]
  have hQ : form (fun i j => (ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y) i j) v v =
      c ^ 2 * form (fun i j => gram g y i j) v v := by
    rw [form_eq_dotProduct, ← mulVec_mulVec, heig, mulVec_smul, ← mulVec_mulVec, mulVec_mulVec v
      (gram g y)⁻¹, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_gram_pos hg hy).ne'),
      one_mulVec, heig, smul_smul, dotProduct_smul, form_eq_dotProduct, smul_eq_mul, sq]
  have e : ∀ i j, ricRate g i j y = lap2 g (ric g) i j y
      + (2 * tensorInner g (ric g) (ric g) y - scal g y ^ 2) * gram g y i j
      + 3 / 2 * scal g y * (ricMatrix g y i j + ricMatrix g y j i)
      - 2 * ((ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y) i j
        + (ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y) j i
        + (ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y) i j) := fun i j => by
    rw [ricRate, ThreeDim.riemRic_eq hg hy, ThreeDim.riemRic_eq hg hy, ricSq_eq,
      tensorInner_ric_eq_trace hg hy, scal_eq_trace hg hy, gram_symm hg y j i]
    ring
  have hT : ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      form (fun i j => A j i) v v = form (fun i j => A i j) v v := fun A => by
    simp only [form]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h := hT (ricMatrix g y)
  have h' := hT (ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y)
  generalize ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y = M at hQ h' e
  simp only [form] at hS hQ h h' ⊢
  simp only [e, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [h, h', hS, hQ]
  ring

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {I : Set ℝ} {t k : ℝ}

/-- **At a first touching point of Hamilton-Ivey pinching the scalar curvature moves away from
the bound.**  If near `y` the scalar curvature is above `bound (1 + t) k` of every defect in the
range of the bound, with equality at the largest defect at `y`, then along the flow the difference
at the maximising vector has positive time derivative. -/
theorem exists_pos_hasDerivWithinAt (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U) (hτ : 0 < 1 + t) {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hX : (1 + t)⁻¹ < defect (G t) y v)
    (heq : scal (G t) y = bound (1 + t) k (defect (G t) y v))
    (hle : ∀ᶠ z in 𝓝 y, ∀ w, w ≠ 0 → (1 + t)⁻¹ ≤ defect (G t) z w →
      bound (1 + t) k (defect (G t) z w) ≤ scal (G t) z)
    (hmax : ∀ w, w ≠ 0 → defect (G t) y w ≤ defect (G t) y v) :
    ∃ d, 0 < d ∧ HasDerivWithinAt
      (fun s => scal (G s) y - bound (1 + s) k (defect (G s) y v)) d I t := by
  have hg := hG.isMetricOn t
  set D := form (fun i j => gram (G t) y i j) v v with hD
  have hD0 : 0 < D := form_gram_pos hg hy hv
  set c := form (fun i j => ric (G t) i j y) v v / D with hc
  set X := defect (G t) y v with hXdef
  have hXc : X = 2 * c - scal (G t) y := by rw [hXdef, defect, hc, mul_div_assoc]
  have hX0 : 0 < X := (inv_pos.2 hτ).trans hX
  -- the maximiser is an eigenvector
  have hbound : ∀ w, form (fun i j => ric (G t) i j y) w w ≤
      c * form (fun i j => gram (G t) y i j) w w := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [form]
    · have h := hmax w hw
      rw [hXc, defect, mul_div_assoc] at h
      rw [← div_le_iff₀ (form_gram_pos hg hy hw)]
      linarith
  have heig : ricMatrix (G t) y *ᵥ v = c • (gram (G t) y *ᵥ v) := by
    have hs : (c • gram (G t) y - ricMatrix (G t) y).IsSymm := Matrix.ext fun i j => by
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, ricMatrix,
        Matrix.of_apply, gram_symm hg y j i, ric_symm hg hy j i]
    have h0 := mulVec_eq_zero_of_nonneg hs (v := v) (fun w => by
      rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        ← form_eq_dotProduct, ← form_eq_dotProduct]
      exact sub_nonneg.2 (hbound w)) (by
      rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        ← form_eq_dotProduct, ← form_eq_dotProduct, hc]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ hD0.ne'))
    rw [sub_mulVec, smul_mulVec] at h0
    exact (sub_eq_zero.1 h0).symm
  have hrow : ∀ i, ∑ j, ric (G t) i j y * v j = c * ∑ j, gram (G t) y i j * v j := fun i => by
    simpa [mulVec, dotProduct, ricMatrix] using congrFun heig i
  have hcol : ∀ j, ∑ i, ric (G t) i j y * v i = c * ∑ i, gram (G t) y i j * v i := fun j => by
    simp only [fun i => ric_symm hg hy i j, fun i => gram_symm hg y i j]
    exact hrow j
  -- the second derivative test
  obtain ⟨U', hU'U, hU'o, hy', hpos, hFs, hFy, hlap⟩ :=
    lap_quotient_parallelExt hg (contDiffOn_ric hg) hy hrow hcol hD0
  set Q := fun z => form (fun i j => ric (G t) i j z) (parallelExt (G t) y v z)
    (parallelExt (G t) y v z) / form (fun i j => gram (G t) z i j) (parallelExt (G t) y v z)
    (parallelExt (G t) y v z) with hQ
  have hQy : Q y = c := by simp only [Q, parallelExt_self]; exact hFy
  have hsc : ContDiffOn ℝ ∞ (scal (G t)) U' := (contDiffOn_scal hg).mono hU'U
  set W := (2 : ℝ) • Q - scal (G t) with hW
  have hWs : ContDiffOn ℝ ∞ W U' := (hFs.const_smul (2 : ℝ)).sub hsc
  have hWy : W y = X := by simp [W, hQy, hXc]
  set V := U' ∩ W ⁻¹' Ioi (1 + t)⁻¹ with hV
  have hVo : IsOpen V := hWs.continuousOn.isOpen_inter_preimage hU'o isOpen_Ioi
  have hyV : y ∈ V := ⟨hy', by rw [mem_preimage, hWy]; exact hX⟩
  have hBs : ContDiffOn ℝ ∞ (bound (1 + t) k ∘ W) V := by
    refine (hWs.mono inter_subset_left).mul ((ContDiffOn.log
      (contDiffOn_const.mul (hWs.mono inter_subset_left)) fun z hz =>
      (mul_pos hτ ((inv_pos.2 hτ).trans hz.2)).ne').sub contDiffOn_const)
  have hmin : IsLocalMin (scal (G t) - bound (1 + t) k ∘ W) y := by
    filter_upwards [hVo.mem_nhds hyV, hle] with z hz hlez
    have hw0 : parallelExt (G t) y v z ≠ 0 := fun h => by
      have := hpos z hz.1
      rw [h] at this
      simp [form] at this
    have e : defect (G t) z (parallelExt (G t) y v z) = W z := by
      simp [W, Q, defect, mul_div_assoc]
    have := hlez _ hw0 (e ▸ le_of_lt hz.2)
    rw [e] at this
    simpa [Function.comp_apply, hWy, heq] using this
  have hsV : ContDiffOn ℝ ∞ (scal (G t)) V := hsc.mono inter_subset_left
  have hlap1 : boundDeriv (1 + t) k X * lap (G t) W y ≤ lap (G t) (scal (G t)) y := by
    have h0 := lap_nonneg_of_isLocalMin hg hy
      (((hsV.sub hBs).contDiffAt (hVo.mem_nhds hyV)).of_le (WithTop.coe_le_coe.2 le_top)) hmin
    rw [show lap (G t) (fun x => scal (G t) x - (bound (1 + t) k ∘ W) x) y =
      lap (G t) (scal (G t) - bound (1 + t) k ∘ W) y from rfl] at *
    rw [lap_sub hVo hsV hBs hyV, lap_comp hVo (hWs.mono inter_subset_left) hyV
      (φ' := boundDeriv (1 + t) k) (d := X⁻¹)
      (eventually_of_mem (isOpen_Ioi.mem_nhds (hWy ▸ hX0)) fun s hs => hasDerivAt_bound hτ hs)
      (by rw [hWy]; exact hasDerivAt_boundDeriv hτ hX0), hWy] at h0
    have hgrad : 0 ≤ gradInner (G t) W W y := by
      have := (posSemidef_ginv hg hy).dotProduct_mulVec_nonneg fun i => pd i W y
      simpa [gradInner, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm,
        mul_left_comm] using this
    nlinarith [mul_nonneg (inv_pos.2 hX0).le hgrad]
  have hlapW : lap (G t) W y =
      2 * (form (fun i j => lap2 (G t) (ric (G t)) i j y) v v / D) - lap (G t) (scal (G t)) y := by
    rw [hW, lap_sub (f := (2 : ℝ) • Q) hU'o (hFs.const_smul (2 : ℝ)) hsc hy',
      lap_const_smul hU'o hFs hy' 2, hlap]
  -- time derivatives
  have hd1 := hG.hasDerivWithinAt_scal hI hI' ht hy
  have hd2 : HasDerivWithinAt (fun s => form (fun i j => ric (G s) i j y) v v)
      (form (fun i j => ricRate (G t) i j y) v v) I t :=
    HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      (hG.hasDerivWithinAt_ric hI hI' ht hy i j).mul_const _
  have hd3 : HasDerivWithinAt (fun s => form (fun i j => gram (G s) y i j) v v)
      (-2 * form (fun i j => ric (G t) i j y) v v) I t := by
    refine (HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      (hG.hasDerivWithinAt t ht y hy i j).mul_const (v i * v j)).congr_deriv ?_
    simp only [form, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hd4 : HasDerivWithinAt (fun s => defect (G s) y v)
      (2 * (form (fun i j => ricRate (G t) i j y) v v / D + 2 * c ^ 2) -
        (lap (G t) (scal (G t)) y + 2 * tensorInner (G t) (ric (G t)) (ric (G t)) y)) I t := by
    refine (((hd2.const_mul 2).div hd3 hD0.ne').sub hd1).congr_deriv ?_
    rw [hc, hD]
    field_simp
    ring
  have hd5 := hd4.mul (((((hasDerivWithinAt_id t I).const_add 1).mul hd4).log
    (mul_pos hτ hX0).ne').sub_const k)
  refine ⟨_, ?_, hd1.sub hd5⟩
  obtain ⟨a, b, hac, hbc, hab, hN⟩ := exists_eigenvalues hg hy hv heig hbound
  have hXab : X = c - a - b := by rw [hXc, hab]; ring
  have hr := reaction_gt (k := k) hτ hac hbc (hXab ▸ hX) (by rw [← hab, ← hXab]; exact heq)
  rw [← hXab] at hr
  rw [form_ricRate hg hy heig, ← hD, add_div, mul_div_cancel_right₀ _ hD0.ne', hN, hab]
  simp only [id, Pi.mul_apply, ← hXdef]
  rw [hlapW] at hlap1
  have hlog : Real.log ((1 + t) * X) - k = boundDeriv (1 + t) k X - 1 := by
    rw [boundDeriv]; ring
  have hfrac : ∀ e, X * ((1 * X + (1 + t) * e) / ((1 + t) * X)) = X / (1 + t) + e := fun e => by
    field_simp
  rw [hlog, hfrac]
  linarith

end Three

end Riemannian.HamiltonIvey
