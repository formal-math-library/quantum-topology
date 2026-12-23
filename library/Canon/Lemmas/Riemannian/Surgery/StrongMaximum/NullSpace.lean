/-
The null space of the Ricci tensor of a three-dimensional flow.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Entropy.CoordinateIdentity
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.Ricci

/-!
# Rigidity of the null space of the Ricci tensor

Where a flow with `Ric ≥ 0` in dimension three has a null vector of the Ricci tensor at an
interior time, the reaction and the Laplacian vanish on it.  The reaction makes the other two
eigenvalues equal to `R / 2`, so `Ric g⁻¹ Ric = (R / 2) Ric`; differentiating this identity twice
and using that the Laplacian vanishes gives `(∇Ric) v = 0`.  So the null line is parallel and
carries a parallel unit field where `R ≠ 0`.  Where `R = 0` the metric is flat.

## Main results

* `Riemannian.ThreeDim.null_eigen_rigidity`: the algebra.
* `Riemannian.Coord.cov2_eq_zero_of_null`: `(∇S) v = 0` for tensors with `S g⁻¹ S = λ S`.
* `Riemannian.Coord.ric_null_rigidity`, `Riemannian.Coord.exists_parallel_unit_field`: flows in
  coordinates.
* `Riemannian.ThreeDim.riem_eq_zero_of_scal_eq_zero`: `Ric ≥ 0` and `R = 0` give flatness.
* `Riemannian.IsRicciFlowOn.exists_parallel_unit_field`: the manifold form.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Function Matrix
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace ThreeDim

/-- **The algebra of a null vector.**  If `S ≥ 0` kills `v ≠ 0` and the reaction on `v` is not
positive, then `2 N = R²`, `S G⁻¹ S = (R/2) S`, and for `R ≠ 0` the kernel is the line of `v`. -/
theorem null_eigen_rigidity {G S : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) (hS : S.PosSemidef)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) (hnull : S *ᵥ v = 0)
    (hreact : v ⬝ᵥ (((2 * ((G⁻¹ * S) ^ 2).trace - (G⁻¹ * S).trace ^ 2) • G
      + (3 * (G⁻¹ * S).trace) • S - (6 : ℝ) • (S * G⁻¹ * S)) *ᵥ v) ≤ 0) :
    S * G⁻¹ * S = ((G⁻¹ * S).trace / 2) • S ∧
      ((G⁻¹ * S).trace ≠ 0 → ∀ u, S *ᵥ u = 0 → ∃ c : ℝ, u = c • v) := by
  have hS' : S.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
      hS.isHermitian
  obtain ⟨P, d, hP, hd⟩ := exists_congr_one_diagonal hG hS'
  have hR : (G⁻¹ * S).trace = d 0 + d 1 + d 2 := by
    simpa [Fin.sum_univ_three] using trace_pow_inv_mul hP hd 1
  have hN : ((G⁻¹ * S) ^ 2).trace = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    simpa [Fin.sum_univ_three] using trace_pow_inv_mul hP hd 2
  have hPG : P * (Pᵀ * G) = 1 := mul_eq_one_comm.1 hP
  have hGv : 0 < v ⬝ᵥ (G *ᵥ v) := by simpa using hG.dotProduct_mulVec_pos hv
  have h2 : v ⬝ᵥ ((S * G⁻¹ * S) *ᵥ v) = 0 := by
    rw [← mulVec_mulVec v (S * G⁻¹) S, hnull, mulVec_zero, dotProduct_zero]
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hnull, h2, dotProduct_zero, mul_zero, sub_zero, add_zero] at hreact
  have hle : 2 * ((G⁻¹ * S) ^ 2).trace ≤ (G⁻¹ * S).trace ^ 2 := by nlinarith
  rw [hR, hN] at hle
  -- the coordinates of `v` and of the other null vectors in the diagonal frame
  have hker : ∀ u, S *ᵥ u = 0 → ∀ i, d i * ((Pᵀ * G) *ᵥ u) i = 0 := fun u hu i => by
    rw [← mulVec_diagonal, ← hd, mulVec_mulVec]
    rw [show Pᵀ * S * P * (Pᵀ * G) = Pᵀ * S by rw [Matrix.mul_assoc, hPG, Matrix.mul_one],
      ← mulVec_mulVec, hu, mulVec_zero, Pi.zero_apply]
  obtain ⟨i, hi⟩ : ∃ i, ((Pᵀ * G) *ᵥ v) i ≠ 0 := by
    by_contra! h
    refine hv ?_
    rw [← one_mulVec v, ← hPG, ← mulVec_mulVec, funext h]
    exact mulVec_zero P
  have hdi : d i = 0 := (mul_eq_zero.1 (hker v hnull i)).resolve_right hi
  have hsq : ∀ j, d j ^ 2 = (d 0 + d 1 + d 2) / 2 * d j ∧
      (j ≠ i → d j = (d 0 + d 1 + d 2) / 2) := by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · have e : d 1 = d 2 := by rw [hdi] at hle; nlinarith [sq_nonneg (d 1 - d 2)]
      intro j; fin_cases j <;> simp [hdi, e] <;> ring
    · have e : d 0 = d 2 := by rw [hdi] at hle; nlinarith [sq_nonneg (d 0 - d 2)]
      intro j; fin_cases j <;> simp [hdi, e] <;> ring
    · have e : d 0 = d 1 := by rw [hdi] at hle; nlinarith [sq_nonneg (d 0 - d 1)]
      intro j; fin_cases j <;> simp [hdi, e] <;> ring
  refine ⟨?_, fun hR0 u hu => ⟨((Pᵀ * G) *ᵥ u) i / ((Pᵀ * G) *ᵥ v) i, ?_⟩⟩
  · have hGP : G * (P * Pᵀ) = 1 := by
      rw [← inv_eq_mul_transpose hP]
      exact mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG.det_pos.ne')
    have hconj : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, X = (G * P) * (Pᵀ * X * P) * (Pᵀ * G) := fun X => by
      calc X = (G * (P * Pᵀ)) * X * (P * (Pᵀ * G)) := by rw [hGP, hPG, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hconj (S * G⁻¹ * S), hconj (((G⁻¹ * S).trace / 2) • S)]
    congr 2
    have e : Pᵀ * (S * G⁻¹ * S) * P = (Pᵀ * S * P) * (Pᵀ * S * P) := by
      rw [inv_eq_mul_transpose hP]
      simp only [Matrix.mul_assoc]
    rw [e, hd, Matrix.mul_smul, Matrix.smul_mul, hd, diagonal_mul_diagonal, hR, ← diagonal_smul]
    congr 1
    funext j
    rw [Pi.smul_apply, smul_eq_mul, ← (hsq j).1, sq]
  · rw [hR] at hR0
    have hz : ∀ w, S *ᵥ w = 0 → ∀ j, j ≠ i → ((Pᵀ * G) *ᵥ w) j = 0 := fun w hw j hj =>
      (mul_eq_zero.1 (hker w hw j)).resolve_left
        ((hsq j).2 hj ▸ div_ne_zero hR0 two_ne_zero)
    have hcoord : (Pᵀ * G) *ᵥ u =
        (((Pᵀ * G) *ᵥ u) i / ((Pᵀ * G) *ᵥ v) i) • ((Pᵀ * G) *ᵥ v) := by
      funext j
      rcases eq_or_ne j i with rfl | h
      · rw [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi]
      · rw [Pi.smul_apply, smul_eq_mul, hz u hu j h, hz v hnull j h, mul_zero]
    have := congrArg (P *ᵥ ·) hcoord
    simpa [mulVec_smul, mulVec_mulVec, hPG] using this

/-- **Flatness.**  In dimension three `Ric ≥ 0` and `R = 0` at a point give `Rm = 0` there. -/
theorem riem_eq_zero_of_scal_eq_zero {g : Coord.Space 3 → Coord.Space 3 →L[ℝ] Coord.Space 3 →L[ℝ] ℝ}
    {U : Set (Coord.Space 3)} {y : Coord.Space 3} (hg : IsMetricOn g U) (hy : y ∈ U)
    (hpos : (Coord.ricMatrix g y).PosSemidef) (hR : Coord.scal g y = 0) (i j k l : Fin 3) :
    Coord.riem g i j k l y = 0 := by
  obtain ⟨P, d, hP, hd⟩ := exists_ricci_frame hg hy
  have hd0 : ∀ i, 0 ≤ d i := fun i => le_of_posSemidef_sub hP hd (c := 0) (by simpa using hpos) i
  have hsum : d 0 + d 1 + d 2 = 0 := by
    rw [← hR, Coord.scal_eq_trace hg hy, ← pow_one ((Coord.gram g y)⁻¹ * Coord.ricMatrix g y),
      trace_pow_inv_mul hP hd 1, Fin.sum_univ_three]
    simp
  have hzero : d = 0 := funext fun i => le_antisymm (by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals simp only [Pi.zero_apply]; linarith [hd0 0, hd0 1, hd0 2]) (hd0 i)
  have hS : Coord.ricMatrix g y = 0 := by
    have hPG : P * (Pᵀ * Coord.gram g y) = 1 := mul_eq_one_comm.1 hP
    have hPG' : (P * (Pᵀ * Coord.gram g y))ᵀ = 1 := by rw [hPG, transpose_one]
    calc Coord.ricMatrix g y = (P * (Pᵀ * Coord.gram g y))ᵀ * Coord.ricMatrix g y *
          (P * (Pᵀ * Coord.gram g y)) := by rw [hPG', hPG, Matrix.one_mul, Matrix.mul_one]
      _ = (Pᵀ * Coord.gram g y)ᵀ * (Pᵀ * Coord.ricMatrix g y * P) * (Pᵀ * Coord.gram g y) := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hd, hzero]; simp
  have hric : ∀ a b, Coord.ric g a b y = 0 := fun a b => congrFun (congrFun hS a) b
  have hrm : ∀ a : Fin 4 → Fin 3, ∑ m, Coord.riem g (a 0) (a 1) (a 2) m y * Coord.gram g y m (a 3) = 0 := fun a => by
    have := rmComp_eq hg hy a
    simp only [Coord.rmComp] at this
    rw [this]
    simp [hric, hR]
  rw [Coord.riem_eq_sum_lowered hg hy]
  exact Finset.sum_eq_zero fun b _ => by simpa using Or.inl (hrm ![i, j, k, b])

end ThreeDim

namespace Coord

section Static

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- A two-tensor of length zero vanishes. -/
theorem eq_zero_of_tensorInner_self_eq_zero (hg : IsMetricOn g U) (hy : y ∈ U)
    {S : Fin n → Fin n → Space n → ℝ} (h : tensorInner g S S y = 0) (i j : Fin n) :
    S i j y = 0 := by
  have h1 := sq_apply_le hg hy (fun a => S (a 0) (a 1)) ![i, j]
  rw [compSq, compInner_two, h, zero_mul] at h1
  simpa using le_antisymm h1 (sq_nonneg _)

/-- The Laplacian of a finite sum. -/
theorem lap_finsetSum (hU : IsOpen U) {ι : Type*} (s : Finset ι) {F : ι → Space n → ℝ}
    (hF : ∀ a ∈ s, ContDiffOn ℝ ∞ (F a) U) (hy : y ∈ U) :
    lap g (∑ a ∈ s, F a) y = ∑ a ∈ s, lap g (F a) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (0 : Space n → ℝ) = fun _ => 0 from rfl]
  | insert a s ha ih =>
    have h2 := fun b hb => hF b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      lap_add hU (hF a (Finset.mem_insert_self a s))
        ((ContDiffOn.sum h2).congr fun x _ => Finset.sum_apply ..) hy, ih h2]

/-- **The derivative of a tensor on a null vector.**  Let `S ≥ 0` satisfy `S g⁻¹ S = λ S` near
`y`.  If the Laplacian of `S` vanishes on a null vector `v` at `y`, then `(∇S) v = 0` there. -/
theorem cov2_eq_zero_of_null (hg : IsMetricOn g U) (hy : y ∈ U)
    {S : Fin n → Fin n → Space n → ℝ} (hS : ∀ a b, ContDiffOn ℝ ∞ (S a b) U)
    (hsym : ∀ z ∈ U, ∀ a b, S a b z = S b a z)
    (hpos : ∀ᶠ z in 𝓝 y, ∀ w : Fin n → ℝ, 0 ≤ ∑ a, ∑ b, w a * w b * S a b z)
    {l : Space n → ℝ} (hl : ContDiffOn ℝ ∞ l U)
    (hid : ∀ᶠ z in 𝓝 y, ∀ a b, ∑ p, ∑ q, ginv g p q z * (S a p z * S q b z) = l z * S a b z)
    {v : Fin n → ℝ} (hnull : ∀ a, ∑ b, S a b y * v b = 0)
    (hlap : ∑ j, ∑ k, v j * v k * lap2 g S j k y = 0) (i p : Fin n) :
    ∑ j, cov2 g S i p j y * v j = 0 := by
  set w := flatExtension g y v with hw
  set X : Fin n → Space n → ℝ := fun p z => ∑ j, S p j z * w j z with hX
  set f : Space n → ℝ := fun z => ∑ a, ∑ b, w a z * w b z * S a b z with hf
  have hws : ∀ j, ContDiffOn ℝ ∞ (w j) U := fun j => (contDiff_flatExtension v j).contDiffOn
  have hXs : ∀ p, ContDiffOn ℝ ∞ (X p) U := fun p =>
    ContDiffOn.sum fun j _ => (hS p j).mul (hws j)
  have hfs : ContDiffOn ℝ ∞ f U :=
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hws a).mul (hws b)).mul (hS a b)
  have hX0 : ∀ p, X p y = 0 := fun p => by simpa [hX, hw, flatExtension_self] using hnull p
  have hf0 : f y = 0 := by
    simp only [hf, hw, flatExtension_self]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_congr rfl fun b _ => show v a * v b * S a b y = v a * (S a b y * v b) by ring,
      ← Finset.mul_sum, hnull, mul_zero]
  have hlapf : lap g f y = 0 := (lap_flatExtension_form hg hy hS hsym hnull).trans hlap
  have hdf : ∀ i, pd i f y = 0 := fun i => by
    have hmin : IsLocalMin f y := hpos.mono fun z hz => by
      rw [hf0]
      exact hz fun a => w a z
    rw [pd, hmin.fderiv_eq_zero]
    rfl
  -- the identity contracted with the extension of the null vector
  have hh : (∑ p, ∑ q, ginv g p q * (X p * X q)) =ᶠ[𝓝 y] l * f := by
    filter_upwards [hid, hg.isOpen.mem_nhds hy] with z hz hzU
    simp only [Finset.sum_apply, Pi.mul_apply, hX, hf, Finset.mul_sum, Finset.sum_mul]
    calc ∑ p, ∑ q, ∑ b, ∑ a, ginv g p q z * (S p a z * w a z * (S q b z * w b z))
        = ∑ a, ∑ b, w a z * w b z * ∑ p, ∑ q, ginv g p q z * (S a p z * S q b z) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm,
            Finset.sum_comm_cycle]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm_cycle]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun q _ => by rw [hsym z hzU p a]; ring
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hz a b]; ring
  have hgs : ∀ p q, ContDiffOn ℝ ∞ (ginv g p q) U := contDiffOn_ginv hg
  have hd : ∀ {h : Space n → ℝ}, ContDiffOn ℝ ∞ h U → DifferentiableAt ℝ h y := fun hh =>
    differentiableAt_of_contDiffOn hg.isOpen hh hy
  have hL : lap g (∑ p, ∑ q, ginv g p q * (X p * X q)) y =
      2 * tensorInner g (fun a b z => pd a (X b) z) (fun a b z => pd a (X b) z) y := by
    rw [lap_finsetSum hg.isOpen _ (fun p _ => (ContDiffOn.sum (s := Finset.univ) fun q _ =>
      (hgs p q).mul ((hXs p).mul (hXs q))).congr fun x _ => by simp [Finset.sum_apply]) hy]
    have e : ∀ p q, lap g (ginv g p q * (X p * X q)) y =
        ginv g p q y * (2 * gradInner g (X p) (X q) y) := fun p q => by
      have hprod : ∀ a, pd a (X p * X q) y = 0 := fun a => by
        rw [pd_pi_mul (hd (hXs p)) (hd (hXs q)), hX0, hX0]
        ring
      rw [lap_mul (h := X p * X q) hg (hgs p q) ((hXs p).mul (hXs q)) hy, lap_mul hg (hXs p) (hXs q) hy]
      simp [gradInner, hprod, hX0]
    rw [Finset.sum_congr rfl fun p _ =>
      (lap_finsetSum (F := fun q => ginv g p q * (X p * X q)) hg.isOpen _
        (fun q _ => (hgs p q).mul ((hXs p).mul (hXs q))) hy).trans
        (Finset.sum_congr rfl fun q _ => e p q)]
    simp only [tensorInner, gradInner, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => by ring
  rw [Entropy.lap_congr hh, lap_mul hg hl hfs hy, hlapf, hf0] at hL
  simp only [gradInner, hdf, mul_zero, add_zero, Finset.sum_const_zero] at hL
  have hD := eq_zero_of_tensorInner_self_eq_zero hg hy (S := fun a b z => pd a (X b) z)
    (by linarith) i p
  -- unfold the covariant derivative
  have hpd : pd i (X p) y =
      ∑ j, (pd i (S p j) y * v j + S p j y * -∑ b, gamma g j i b y * v b) := by
    rw [hX, pd_sum (F := fun j z => S p j z * w j z) _ fun j _ => (hd (hS p j)).mul (hd (hws j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd_mul (hd (hS p j)) (hd (hws j)), hw, pd_flatExtension, flatExtension_self]
  simp only [hpd, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib] at hD
  simp only [cov2, sub_mul, Finset.sum_sub_distrib]
  have e2 : ∑ j, (∑ k, gamma g k i p y * S k j y) * v j = 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_congr rfl fun j _ => show gamma g k i p y * S k j y * v j =
      gamma g k i p y * (S k j y * v j) by ring, ← Finset.mul_sum, hnull, mul_zero]
  have e3 : ∑ j, (∑ k, gamma g k i j y * S p k y) * v j =
      ∑ j, S p j y * ∑ b, gamma g j i b y * v b := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e2, e3]
  linarith

end Static

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {I : Set ℝ} {U : Set (Space 3)}
  {t : ℝ} {y : Space 3}

/-- **Null vectors of the Ricci tensor of a flow at an interior time.**  The reaction and the
Laplacian vanish on them. -/
theorem ric_null_rigidity (hG : IsFlowOn G I U) (hIc : I.OrdConnected) (hIn : I.Nontrivial)
    (h0 : ∀ s ∈ I, ∀ z ∈ U, (ricMatrix (G s) z).PosSemidef) (ht : I ∈ 𝓝 t) (hy : y ∈ U)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) (hnull : ricMatrix (G t) y *ᵥ v = 0) :
    (∑ j, ∑ k, v j * v k * lap2 (G t) (ric (G t)) j k y = 0) ∧
      ricMatrix (G t) y * (gram (G t) y)⁻¹ * ricMatrix (G t) y =
        (scal (G t) y / 2) • ricMatrix (G t) y ∧
      (scal (G t) y ≠ 0 → ∀ u, ricMatrix (G t) y *ᵥ u = 0 → ∃ c : ℝ, u = c • v) := by
  have htI : t ∈ I := mem_of_mem_nhds ht
  have hm := hG.isMetricOn t
  have hUo := hm.isOpen
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j k => ricRate (G t) j k y
  have hder : HasDerivAt (fun s => v ⬝ᵥ (ricMatrix (G s) y *ᵥ v)) (v ⬝ᵥ (A *ᵥ v)) t := by
    refine HasDerivWithinAt.hasDerivAt ?_ ht
    simp only [A, dotProduct_mulVec_eq_sum, ricMatrix, Matrix.of_apply]
    exact HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.fun_sum fun k _ =>
      (hG.hasDerivWithinAt_ric hIc hIn htI hy j k).const_mul _
  have hzero : v ⬝ᵥ (A *ᵥ v) = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (f := fun s => v ⬝ᵥ (ricMatrix (G s) y *ᵥ v)) ?_ hder
    filter_upwards [ht] with s hs
    rw [hnull, dotProduct_zero]
    simpa using (h0 s hs y hy).dotProduct_mulVec_nonneg v
  rw [dotProduct_ricRate hm hy, dotProduct_mulVec_eq_sum] at hzero
  simp only [Matrix.of_apply] at hzero
  have hlap : 0 ≤ ∑ j, ∑ k, v j * v k * lap2 (G t) (ric (G t)) j k y := by
    refine sum_lap2_nonneg_of_null hm hy (fun a b => contDiffOn_ric hm a b)
      (fun z hz a b => ric_symm hm hz a b) ?_ ?_ (fun a => congrFun hnull a)
    · filter_upwards [hUo.mem_nhds hy] with z hz w
      simpa [dotProduct_mulVec_eq_sum, ricMatrix] using (h0 t htI z hz).dotProduct_mulVec_nonneg w
    · rw [← show v ⬝ᵥ (ricMatrix (G t) y *ᵥ v) = ∑ a, ∑ b, v a * v b * ric (G t) a b y from
        dotProduct_mulVec_eq_sum _ v, hnull, dotProduct_zero]
  have hreact := ThreeDim.least_eigen_reaction (posDef_gram hm hy) (h0 t htI y hy) (a := 0) hv
    (by rw [hnull, zero_smul])
  have hsq : v ⬝ᵥ ((ricMatrix (G t) y * (gram (G t) y)⁻¹ * ricMatrix (G t) y) *ᵥ v) = 0 := by
    rw [← mulVec_mulVec v (ricMatrix (G t) y * _) (ricMatrix (G t) y), hnull, mulVec_zero,
      dotProduct_zero]
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hnull, hsq, dotProduct_zero, mul_zero, sub_zero, add_zero] at hreact hzero
  obtain ⟨h1, h2⟩ := ThreeDim.null_eigen_rigidity (posDef_gram hm hy) (h0 t htI y hy) hv hnull (by
    simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hnull, hsq, dotProduct_zero, mul_zero, sub_zero, add_zero]
    linarith)
  exact ⟨by linarith, by rwa [scal_eq_trace hm hy], by rwa [scal_eq_trace hm hy]⟩

/-- **The parallel unit field.**  If at an interior time every Ricci tensor near `y` has a null
vector and `R ≠ 0` at `y`, then near `y` a smooth unit field with vanishing covariant derivative
spans the null space. -/
theorem exists_parallel_unit_field (hG : IsFlowOn G I U) (hIc : I.OrdConnected)
    (hIn : I.Nontrivial) (h0 : ∀ s ∈ I, ∀ z ∈ U, (ricMatrix (G s) z).PosSemidef) (ht : I ∈ 𝓝 t)
    (hnull : ∀ z ∈ U, ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ricMatrix (G t) z *ᵥ v = 0) (hy : y ∈ U)
    (hR : scal (G t) y ≠ 0) :
    ∃ (V : Set (Space 3)) (ξ : Fin 3 → Space 3 → ℝ), IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧
      (∀ j, ContDiffOn ℝ ∞ (ξ j) V) ∧ ∀ z ∈ V,
        (∑ j, ∑ k, gram (G t) z j k * (ξ j z * ξ k z) = 1) ∧
        (∀ p, ∑ j, ric (G t) p j z * ξ j z = 0) ∧
        (∀ i k, pd i (ξ k) z + ∑ j, gamma (G t) k i j z * ξ j z = 0) := by
  have hm := hG.isMetricOn t
  have hUo := hm.isOpen
  have htI : t ∈ I := mem_of_mem_nhds ht
  have hid : ∀ z ∈ U, ∀ a b, ∑ p, ∑ q, ginv (G t) p q z * (ric (G t) a p z * ric (G t) q b z) =
      scal (G t) z / 2 * ric (G t) a b z := fun z hz a b => by
    obtain ⟨v, hv, hv0⟩ := hnull z hz
    have := congrFun (congrFun (ric_null_rigidity hG hIc hIn h0 ht hz hv hv0).2.1 a) b
    rwa [← ricSq_eq] at this
  obtain ⟨v₀, hv₀, hv₀null⟩ := hnull y hy
  -- the projection of `v₀` to the null space
  set W : Fin 3 → Space 3 → ℝ := fun j z => v₀ j -
    2 / scal (G t) z * ∑ a, ∑ b, ginv (G t) j a z * ric (G t) a b z * v₀ b with hW
  set N : Space 3 → ℝ := fun z => ∑ j, ∑ k, gram (G t) z j k * (W j z * W k z) with hN
  set U' : Set (Space 3) := U ∩ scal (G t) ⁻¹' {0}ᶜ with hU'
  have hU'o : IsOpen U' :=
    (contDiffOn_scal hm).continuousOn.isOpen_inter_preimage hUo isOpen_compl_singleton
  have hWs : ∀ j, ContDiffOn ℝ ∞ (W j) U' := fun j =>
    contDiffOn_const.sub ((contDiffOn_const.div ((contDiffOn_scal hm).mono inter_subset_left)
      fun z hz => hz.2).mul (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        (((contDiffOn_ginv hm j a).mul (contDiffOn_ric hm a b)).mono inter_subset_left).mul
          contDiffOn_const))
  have hNs : ContDiffOn ℝ ∞ N U' := ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    ((contDiffOn_gram hm j k).mono inter_subset_left).mul ((hWs j).mul (hWs k))
  have hWy : ∀ j, W j y = v₀ j := fun j => by
    have : ∑ a, ∑ b, ginv (G t) j a y * ric (G t) a b y * v₀ b = 0 :=
      Finset.sum_eq_zero fun a _ => by
        rw [Finset.sum_congr rfl fun b _ => show ginv (G t) j a y * ric (G t) a b y * v₀ b =
          ginv (G t) j a y * (ric (G t) a b y * v₀ b) by ring, ← Finset.mul_sum,
          show ∑ b, ric (G t) a b y * v₀ b = 0 from congrFun hv₀null a, mul_zero]
    simp [hW, this]
  have hNy : 0 < N y := by
    have := (posDef_gram hm hy).dotProduct_mulVec_pos hv₀
    simp only [star_trivial, dotProduct_mulVec_eq_sum] at this
    refine this.trans_eq (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
    rw [hWy, hWy]
    ring
  set V : Set (Space 3) := U' ∩ N ⁻¹' Ioi 0 with hV
  have hVo : IsOpen V := hNs.continuousOn.isOpen_inter_preimage hU'o isOpen_Ioi
  have hVU : V ⊆ U := fun z hz => hz.1.1
  set ξ : Fin 3 → Space 3 → ℝ := fun j z => W j z / √(N z) with hξ
  have hξs : ∀ j, ContDiffOn ℝ ∞ (ξ j) V := fun j =>
    ((hWs j).mono inter_subset_left).div (((hNs.mono inter_subset_left)).sqrt
      fun z hz => (ne_of_gt hz.2)) fun z hz => (Real.sqrt_pos.2 hz.2).ne'
  have hunit : ∀ z ∈ V, ∑ j, ∑ k, gram (G t) z j k * (ξ j z * ξ k z) = 1 := fun z hz => by
    calc ∑ j, ∑ k, gram (G t) z j k * (ξ j z * ξ k z) = N z / (√(N z) * √(N z)) := by
          simp only [hN, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
            simp only [hξ]; ring
      _ = 1 := by rw [Real.mul_self_sqrt (le_of_lt hz.2), div_self (ne_of_gt hz.2)]
  have hker : ∀ z ∈ V, ∀ p, ∑ j, ric (G t) p j z * ξ j z = 0 := fun z hz p => by
    have hzU := hVU hz
    have h1 : ∑ j, ric (G t) p j z * W j z = 0 := by
      simp only [hW, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      calc ∑ j, ric (G t) p j z * v₀ j
          = ∑ b, 2 / scal (G t) z * (scal (G t) z / 2 * ric (G t) p b z) * v₀ b :=
            Finset.sum_congr rfl fun b _ => by
              have : scal (G t) z ≠ 0 := hz.1.2
              field_simp
        _ = _ := by
            simp only [← hid z hzU, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [hξ, ← mul_div_assoc, ← Finset.sum_div, h1, zero_div]
  refine ⟨V, ξ, hVo, ⟨⟨hy, hR⟩, hNy⟩, hVU, hξs, fun z hz => ⟨hunit z hz, hker z hz, ?_⟩⟩
  intro i k
  have hzU := hVU hz
  have hd : ∀ {h : Space 3 → ℝ}, ContDiffOn ℝ ∞ h V → DifferentiableAt ℝ h z := fun hh =>
    differentiableAt_of_contDiffOn hVo hh hz
  have hrs : ∀ a b, ContDiffOn ℝ ∞ (ric (G t) a b) V := fun a b => (contDiffOn_ric hm a b).mono hVU
  set u : Fin 3 → ℝ := fun j => ξ j z
  have hu0 : u ≠ 0 := fun h => by
    have := hunit z hz
    simp [fun j => show ξ j z = 0 from congrFun h j] at this
  have hu : ricMatrix (G t) z *ᵥ u = 0 := funext fun p => hker z hz p
  obtain ⟨hlap, -, hline⟩ := ric_null_rigidity hG hIc hIn h0 ht hzU hu0 hu
  have hcov : ∀ p, ∑ j, cov2 (G t) (ric (G t)) i p j z * u j = 0 := fun p =>
    cov2_eq_zero_of_null hm hzU (fun a b => contDiffOn_ric hm a b)
      (fun x hx a b => ric_symm hm hx a b)
      (by filter_upwards [hUo.mem_nhds hzU] with x hx w
          simpa [dotProduct_mulVec_eq_sum, ricMatrix] using
            (h0 t htI x hx).dotProduct_mulVec_nonneg w)
      (l := fun x => scal (G t) x / 2) ((contDiffOn_scal hm).div_const 2)
      (by filter_upwards [hUo.mem_nhds hzU] with x hx a b using hid x hx a b)
      (fun a => hker z hz a) hlap i p
  set D : Fin 3 → ℝ := fun k => pd i (ξ k) z + ∑ j, gamma (G t) k i j z * ξ j z with hD
  -- the derivative of the field stays in the null space
  have hDnull : ricMatrix (G t) z *ᵥ D = 0 := funext fun p => by
    have h1 : pd i (fun x => ∑ j, ric (G t) p j x * ξ j x) z = 0 := by
      rw [pd_congr (eventually_of_mem (hVo.mem_nhds hz) fun x hx => hker x hx p), pd_const]
    rw [pd_sum (F := fun j x => ric (G t) p j x * ξ j x) _
      fun j _ => (hd (hrs p j)).mul (hd (hξs j))] at h1
    simp only [pd_mul (hd (hrs p _)) (hd (hξs _)), Finset.sum_add_distrib] at h1
    have h2 := hcov p
    have e2 : ∑ j, (∑ k, gamma (G t) k i p z * ric (G t) k j z) * u j = 0 := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_congr rfl fun j _ => show gamma (G t) k i p z * ric (G t) k j z * u j =
        gamma (G t) k i p z * (ric (G t) k j z * ξ j z) by simp only [u]; ring,
        ← Finset.mul_sum, hker z hz k, mul_zero]
    have e3 : ∑ j, (∑ k, gamma (G t) k i j z * ric (G t) p k z) * u j =
        ∑ k, ric (G t) p k z * ∑ j, gamma (G t) k i j z * ξ j z := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by simp only [u]; ring
    simp only [cov2, sub_mul, Finset.sum_sub_distrib, e2, e3] at h2
    simp only [u] at h2
    show ∑ k, ric (G t) p k z * D k = 0
    simp only [hD, mul_add, Finset.sum_add_distrib]
    linarith
  obtain ⟨c, hc⟩ := hline hz.1.2 D hDnull
  -- and is orthogonal to the field
  have h1 : pd i (fun x => ∑ j, ∑ l, gram (G t) x j l * (ξ j x * ξ l x)) z = 0 := by
    rw [pd_congr (eventually_of_mem (hVo.mem_nhds hz) hunit), pd_const]
  have hgs : ∀ a b, ContDiffOn ℝ ∞ (fun x => gram (G t) x a b) V := fun a b =>
    (contDiffOn_gram hm a b).mono hVU
  rw [pd_sum (F := fun j x => ∑ l, gram (G t) x j l * (ξ j x * ξ l x)) _ fun j _ =>
    DifferentiableAt.fun_sum fun l _ => (hd (hgs j l)).mul ((hd (hξs j)).mul (hd (hξs l)))] at h1
  have e1 : ∀ j, pd i (fun x => ∑ l, gram (G t) x j l * (ξ j x * ξ l x)) z =
      ∑ l, ((∑ m, gamma (G t) m i j z * gram (G t) z m l +
        ∑ m, gamma (G t) m i l z * gram (G t) z j m) * (ξ j z * ξ l z) +
        gram (G t) z j l * (pd i (ξ j) z * ξ l z + ξ j z * pd i (ξ l) z)) := fun j => by
    rw [pd_sum (F := fun l x => gram (G t) x j l * (ξ j x * ξ l x)) _ fun l _ =>
      (hd (hgs j l)).mul ((hd (hξs j)).mul (hd (hξs l)))]
    exact Finset.sum_congr rfl fun l _ => by
      rw [pd_mul (hd (hgs j l)) ((hd (hξs j)).fun_mul (hd (hξs l))), pd_mul (hd (hξs j)) (hd (hξs l)),
        pd_gram hm hzU]
  simp only [e1] at h1
  have h2 : ∑ j, ∑ l, gram (G t) z j l * (D j * u l) = c := by
    calc _ = c * ∑ j, ∑ l, gram (G t) z j l * (ξ j z * ξ l z) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
            rw [hc, Pi.smul_apply, smul_eq_mul]; simp only [u]; ring
      _ = c := by rw [hunit z hz, mul_one]
  have hc0 : c = 0 := by
    simp only [Fin.sum_univ_three, hD, u, gram_symm hm z 1 0, gram_symm hm z 2 0,
      gram_symm hm z 2 1] at h1 h2
    linarith
  show D k = 0
  rw [hc, hc0, zero_smul]
  rfl

end Coord

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {I : Set ℝ}

/-- `Ric ≥ 0` in a chart. -/
theorem IsRicciFlowOn.posSemidef_ricMatrix (h : IsRicciFlowOn g I)
    (h0 : ∀ t ∈ I, ∀ (x : M) (v : TangentSpace (𝓡 3) x), 0 ≤ ricciTensor (g t) x v v)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) {s : ℝ} (hs : s ∈ I) {y : Coord.Space 3}
    (hy : y ∈ e.target) : (Coord.ricMatrix (chartMetric (g s).inner e) y).PosSemidef := by
  have hflow := h.isFlowOn_chart he
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
  · simpa [Matrix.IsHermitian, Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
      Coord.isSymm_ricMatrix (hflow.isMetricOn s) hy
  · obtain ⟨v, hv⟩ := ((mdifferentiable_of_mem_atlas (I := 𝓡 3) he).mfderiv_bijective
      (e.map_target hy)).surjective (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))
    have := h0 s hs (e.symm y) v
    rw [ricciTensor_eq_dotProduct _ he (e.map_target hy), hv, e.right_inv hy] at this
    simpa using this

/-- A null vector somewhere at the time `T` gives null vectors everywhere at the earlier times. -/
theorem IsRicciFlowOn.exists_null_ricMatrix [PreconnectedSpace M] (h : IsRicciFlowOn g I)
    (h0 : ∀ t ∈ I, ∀ (x : M) (v : TangentSpace (𝓡 3) x), 0 ≤ ricciTensor (g t) x v v)
    {T : ℝ} {z : M} (hT : T ∈ I) {w : TangentSpace (𝓡 3) z} (hw : w ≠ 0)
    (hwnull : ricciTensor (g T) z w w = 0) {t : ℝ} (htI : t ∈ I) (htT : t < T)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) {y : Coord.Space 3} (hy : y ∈ e.target) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ Coord.ricMatrix (chartMetric (g t).inner e) y *ᵥ v = 0 := by
  have hpsd := h.posSemidef_ricMatrix h0 he htI hy
  by_contra! hnone
  have hpos : (Coord.ricMatrix (chartMetric (g t).inner e) (e (e.symm y))).PosDef := by
    rw [e.right_inv hy]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun u hu => ?_
    exact (hpsd.dotProduct_mulVec_nonneg u).lt_of_ne fun h' =>
      hnone u hu ((hpsd.dotProduct_mulVec_zero_iff u).1 h'.symm)
  exact (h.ricciTensor_pos_of_pos h0 htI
    ((ricciTensor_pos_iff_posDef _ he (e.map_target hy)).2 hpos) hT htT z w hw).ne' hwnull

/-- **The null line is parallel.**  If a flow with `Ric ≥ 0` on a connected three-manifold has a
null vector of `Ric` somewhere at the time `T`, then at every interior time `t < T` and near every
point with `R ≠ 0` a parallel unit field spans the null space, read in the chart at the point. -/
theorem IsRicciFlowOn.exists_parallel_unit_field [PreconnectedSpace M] (h : IsRicciFlowOn g I)
    (h0 : ∀ t ∈ I, ∀ (x : M) (v : TangentSpace (𝓡 3) x), 0 ≤ ricciTensor (g t) x v v)
    {T : ℝ} {z : M} (hT : T ∈ I) {w : TangentSpace (𝓡 3) z} (hw : w ≠ 0)
    (hwnull : ricciTensor (g T) z w w = 0) {t : ℝ} (ht : I ∈ 𝓝 t) (htT : t < T) (x : M)
    (hR : Global.scal (g t) x ≠ 0) :
    ∃ (V : Set (Coord.Space 3)) (ξ : Fin 3 → Coord.Space 3 → ℝ), IsOpen V ∧
      Global.chartPt x ∈ V ∧ V ⊆ (chartAt (EuclideanSpace ℝ (Fin 3)) x).target ∧
      (∀ j, ContDiffOn ℝ ∞ (ξ j) V) ∧ ∀ y ∈ V,
        (∑ j, ∑ k, Coord.gram (Global.chartG (g t) x) y j k * (ξ j y * ξ k y) = 1) ∧
        (∀ p, ∑ j, Coord.ric (Global.chartG (g t) x) p j y * ξ j y = 0) ∧
        (∀ i k, Coord.pd i (ξ k) y +
          ∑ j, Coord.gamma (Global.chartG (g t) x) k i j y * ξ j y = 0) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M := chart_mem_atlas _ _
  exact Coord.exists_parallel_unit_field (G := fun s => chartMetric (g s).inner e)
    (h.isFlowOn_chart he) h.ordConnected h.nontrivial
    (fun s hs y hy => h.posSemidef_ricMatrix h0 he hs hy) ht
    (fun y hy => h.exists_null_ricMatrix h0 hT hw hwnull (mem_of_mem_nhds ht) htT he hy)
    (e.map_source (mem_chart_source _ x)) hR

end Riemannian
