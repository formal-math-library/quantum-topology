import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.FormPairing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Isosceles
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Coordinates for an ideal tetrahedron

When the null forms of four vectors are independent they form a basis of the Hermitian forms. A
point lies in the closed ideal tetrahedron exactly when the coordinates of its matrix are
non-negative; the tetrahedron is then homeomorphic to the simplex of weights without its
vertices. Outside horoballs at the vertices it is compact.

## Main results

* `Canon.IdealTetrahedron.mem_closedCell_iff_exists`
* `Canon.IdealTetrahedron.isCompact_thickPart`
* `Canon.IdealTetrahedron.exists_pos_le_formPairing`
-/

noncomputable section

open Matrix Real Set Topology
open scoped MatrixGroups ComplexConjugate

namespace Canon.IdealTetrahedron

open UpperHalfSpace3

/-! ### The matrix of a point -/

theorem isHermitian_toHermitian (p : UpperHalfSpace3) : p.toHermitian.IsHermitian := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [toHermitian, Complex.conj_ofReal, mul_comm, ← Complex.ofReal_pow]

theorem det_toHermitian (p : UpperHalfSpace3) : p.toHermitian.det = 1 := by
  have ht : (p.height : ℂ) ≠ 0 := by exact_mod_cast p.height_pos.ne'
  simp [toHermitian, det_fin_two]
  field_simp
  ring

theorem continuous_toHermitian : Continuous toHermitian := by
  have hb : Continuous fun p : UpperHalfSpace3 => p.base :=
    Complex.equivRealProdCLM.symm.continuous.comp <|
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_toEuclidean).prodMk
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_toEuclidean)
  have ht : Continuous fun p : UpperHalfSpace3 => (p.height : ℂ) :=
    Complex.continuous_ofReal.comp continuous_height
  have hi : Continuous fun p : UpperHalfSpace3 => (p.height : ℂ)⁻¹ :=
    ht.inv₀ fun p => by exact_mod_cast p.height_pos.ne'
  refine continuous_matrix fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [toHermitian] <;> fun_prop

/-! ### Coordinates of Hermitian forms -/

/-- The four real coordinates of a Hermitian form. -/
def hermitianEntries : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Fin 4 → ℝ where
  toFun M := ![(M 0 0).re, (M 1 1).re, (M 0 1).re, (M 0 1).im]
  map_add' M N := by funext k; fin_cases k <;> simp
  map_smul' c M := by funext k; fin_cases k <;> simp

theorem eq_of_hermitianEntries_eq {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    (hN : N.IsHermitian) (h : hermitianEntries M = hermitianEntries N) : M = N := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [hermitianEntries] at h0 h1 h2 h3
  have h01 : M 0 1 = N 0 1 := Complex.ext h2 h3
  have diag : ∀ {A : Matrix (Fin 2) (Fin 2) ℂ}, A.IsHermitian → ∀ a, (A a a).im = 0 :=
    fun hA a => Complex.conj_eq_iff_im.1 (hA.apply a a)
  ext a b
  fin_cases a <;> fin_cases b
  · exact Complex.ext h0 ((diag hM 0).trans (diag hN 0).symm)
  · exact h01
  · show M 1 0 = N 1 0
    rw [← hM.apply 1 0, ← hN.apply 1 0, h01]
  · exact Complex.ext h1 ((diag hM 1).trans (diag hN 1).symm)

variable (v : Fin 4 → Fin 2 → ℂ)

/-- The combination of the null forms as a linear map of the weights. -/
def nullSumLinear : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  Fintype.linearCombination ℝ fun k => nullForm (v k)

theorem nullSumLinear_apply (c : Fin 4 → ℝ) : nullSumLinear v c = nullSum v c := by
  simp [nullSumLinear, Fintype.linearCombination_apply, nullSum_eq_sum]

/-- The coordinates of a Hermitian form on four independent null forms. For dependent null forms
this is zero. -/
def coord : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Fin 4 → ℝ :=
  (Ring.inverse (hermitianEntries ∘ₗ nullSumLinear v : Module.End ℝ (Fin 4 → ℝ))) ∘ₗ
    hermitianEntries

/-- The null forms of the vectors are independent. -/
abbrev IsIndependent : Prop := LinearIndependent ℝ fun k => nullForm (v k)

variable {v}

theorem IsIndependent.isUnit (hv : IsIndependent v) :
    IsUnit (hermitianEntries ∘ₗ nullSumLinear v : Module.End ℝ (Fin 4 → ℝ)) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  intro c c' h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, nullSumLinear_apply, nullSumLinear_apply] at h
  refine hv.fintypeLinearCombination_injective ?_
  show nullSumLinear v c = nullSumLinear v c'
  rw [nullSumLinear_apply, nullSumLinear_apply]
  exact eq_of_hermitianEntries_eq (isHermitian_nullSum v c) (isHermitian_nullSum v c') h

theorem coord_nullSum (hv : IsIndependent v) (c : Fin 4 → ℝ) : coord v (nullSum v c) = c := by
  rw [← nullSumLinear_apply]
  exact LinearMap.congr_fun (Ring.inverse_mul_cancel _ hv.isUnit) c

theorem nullSum_coord (hv : IsIndependent v) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) : nullSum v (coord v M) = M := by
  refine eq_of_hermitianEntries_eq (isHermitian_nullSum v _) hM ?_
  rw [← nullSumLinear_apply]
  exact LinearMap.congr_fun (Ring.mul_inverse_cancel _ hv.isUnit) (hermitianEntries M)

theorem coord_nullForm (hv : IsIndependent v) (k : Fin 4) :
    coord v (nullForm (v k)) = Pi.single k 1 := by
  have h := coord_nullSum hv (Pi.single k 1)
  rwa [nullSum_eq_sum, Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp),
    Pi.single_eq_same, one_smul] at h

/-- Vectors with independent null forms are pairwise independent. -/
theorem vecDet_ne_zero (hv : IsIndependent v) {k l : Fin 4} (hkl : k ≠ l) :
    vecDet (v k) (v l) ≠ 0 := by
  intro h
  have hne : ∀ a, v a ≠ 0 := fun a e => hv.ne_zero a (by simp [e, nullForm])
  obtain ⟨t, ht⟩ : ∃ t : ℂ, v l = t • v k := by
    simp only [vecDet, sub_eq_zero] at h
    by_cases h0 : v k 0 = 0
    · have h1 : v k 1 ≠ 0 := fun h1 => hne k (funext fun a => by fin_cases a <;> assumption)
      rw [h0, zero_mul, eq_comm, mul_eq_zero] at h
      refine ⟨v l 1 / v k 1, funext fun a => ?_⟩
      fin_cases a <;> simp [h0, h1, h.resolve_left h1]
    · refine ⟨v l 0 / v k 0, funext fun a => ?_⟩
      fin_cases a <;> simp [h0]
      field_simp
      linear_combination h
  have hn : nullForm (v l) = Complex.normSq t • nullForm (v k) := by
    ext a b
    simp [ht, nullForm_apply, Complex.normSq_eq_conj_mul_self]
    ring
  have hc := congrArg (fun M => coord v M l) hn
  simp [coord_nullForm hv, hkl.symm] at hc

/-! ### The closed tetrahedron -/

variable (v)

/-- The coordinates of the matrix of a point. -/
def pointCoord (p : UpperHalfSpace3) : Fin 4 → ℝ := coord v p.toHermitian

/-- The closed ideal tetrahedron: the points with non-negative coordinates. -/
def closedCell : Set UpperHalfSpace3 := {p | ∀ k, 0 ≤ pointCoord v p k}

/-- Weights with sum one, none equal to one: the simplex without its vertices. -/
def weightSimplex : Set (Fin 4 → ℝ) := {u | u ∈ stdSimplex ℝ (Fin 4) ∧ ∀ k, u k ≠ 1}

/-- The point with given weights. -/
def cellPoint (u : Fin 4 → ℝ) : UpperHalfSpace3 := formPoint (nullSum v u)

/-- The weights of a point: its coordinates, scaled to sum one. -/
def cellWeight (p : UpperHalfSpace3) : Fin 4 → ℝ :=
  (∑ k, pointCoord v p k)⁻¹ • pointCoord v p

theorem continuous_pointCoord : Continuous (pointCoord v) :=
  ((coord v).continuous_of_finiteDimensional).comp continuous_toHermitian

theorem isClosed_closedCell : IsClosed (closedCell v) := by
  simp only [closedCell, Set.ofPred_forall]
  exact isClosed_iInter fun k =>
    isClosed_le continuous_const ((continuous_apply k).comp (continuous_pointCoord v))

variable {v}

theorem lt_one_of_mem_weightSimplex {u : Fin 4 → ℝ} (hu : u ∈ weightSimplex) (k : Fin 4) :
    u k < 1 :=
  lt_of_le_of_ne (hu.1.2 ▸ Finset.single_le_sum (fun l _ => hu.1.1 l) (Finset.mem_univ k))
    (hu.2 k)

theorem convex_weightSimplex : Convex ℝ weightSimplex := by
  intro u hu w hw a b ha hb hab
  refine ⟨convex_stdSimplex ℝ _ hu.1 hw.1 ha hb hab, fun k hk => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [show b = 1 by linarith] at hk
    exact hw.2 k (by linarith)
  · nlinarith [mul_lt_mul_of_pos_left (lt_one_of_mem_weightSimplex hu k) ha',
      mul_le_mul_of_nonneg_left (lt_one_of_mem_weightSimplex hw k).le hb]

/-- Weights have two positive entries, so their form is positive definite. -/
theorem nullSum_pos_of_mem (hv : IsIndependent v) {u : Fin 4 → ℝ} (hu : u ∈ weightSimplex) :
    0 < (nullSum v u 1 1).re ∧ 0 < (nullSum v u).det.re := by
  obtain ⟨k, hk⟩ : ∃ k, 0 < u k := by
    by_contra h
    push Not at h
    linarith [hu.1.2, Finset.sum_nonpos (s := Finset.univ) fun k _ => h k]
  obtain ⟨l, hlk, hl⟩ : ∃ l, l ≠ k ∧ 0 < u l := by
    by_contra h
    push Not at h
    refine hu.2 k ?_
    rw [← hu.1.2, eq_comm]
    exact Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
      fun l _ hl => le_antisymm (h l hl) (hu.1.1 l)
  exact nullSum_pos hu.1.1 hk hl (sub_ne_zero.1 (vecDet_ne_zero hv hlk.symm))

theorem pointCoord_cellPoint (hv : IsIndependent v) {u : Fin 4 → ℝ} (hu : u ∈ weightSimplex) :
    pointCoord v (cellPoint v u) = (√(nullSum v u).det.re)⁻¹ • u := by
  rw [pointCoord, cellPoint, toHermitian_formPoint (isHermitian_nullSum v u)
    (nullSum_pos_of_mem hv hu).1 (nullSum_pos_of_mem hv hu).2, map_smul, coord_nullSum hv]

theorem cellPoint_mem (hv : IsIndependent v) {u : Fin 4 → ℝ} (hu : u ∈ weightSimplex) :
    cellPoint v u ∈ closedCell v := fun k => by
  rw [pointCoord_cellPoint hv hu]
  exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hu.1.1 k)

theorem cellWeight_cellPoint (hv : IsIndependent v) {u : Fin 4 → ℝ} (hu : u ∈ weightSimplex) :
    cellWeight v (cellPoint v u) = u := by
  have hs := (Real.sqrt_pos.2 (nullSum_pos_of_mem hv hu).2).ne'
  rw [cellWeight, pointCoord_cellPoint hv hu]
  simp [← Finset.mul_sum, hu.1.2, smul_smul, hs]

/-- Twice the sum of the products of coordinates and pairings is the determinant. -/
theorem sum_mul_formPairing (hv : IsIndependent v) (p : UpperHalfSpace3) :
    ∑ k, pointCoord v p k * formPairing p.toHermitian (nullForm (v k)) = 2 := by
  have h := two_mul_det_re_nullSum v (pointCoord v p)
  rw [pointCoord, nullSum_coord hv (isHermitian_toHermitian p), det_toHermitian] at h
  simpa [pointCoord] using h.symm

theorem sum_pointCoord_pos (hv : IsIndependent v) {p : UpperHalfSpace3}
    (hp : p ∈ closedCell v) : 0 < ∑ k, pointCoord v p k := by
  refine (Finset.sum_nonneg fun k _ => hp k).lt_of_ne fun h => ?_
  have h2 := sum_mul_formPairing hv p
  simp [(Finset.sum_eq_zero_iff_of_nonneg fun k _ => hp k).1 h.symm] at h2

theorem cellWeight_mem (hv : IsIndependent v) {p : UpperHalfSpace3} (hp : p ∈ closedCell v) :
    cellWeight v p ∈ weightSimplex := by
  have hs := sum_pointCoord_pos hv hp
  refine ⟨⟨fun k => mul_nonneg (inv_nonneg.2 hs.le) (hp k), ?_⟩, fun k hk => ?_⟩
  · simp [cellWeight, ← Finset.mul_sum, hs.ne']
  · have hk' : pointCoord v p k = ∑ l, pointCoord v p l := by
      simp only [cellWeight, Pi.smul_apply, smul_eq_mul] at hk
      field_simp at hk
      exact hk
    have hzero : ∀ l, l ≠ k → pointCoord v p l = 0 := fun l hl => by
      have h := Finset.add_sum_erase Finset.univ (pointCoord v p) (Finset.mem_univ k)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hp x).1 (by linarith) l
        (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
    have h2 := sum_mul_formPairing hv p
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [hzero l hl, zero_mul]) (by simp)] at h2
    have hform := nullSum_coord hv (isHermitian_toHermitian p)
    rw [nullSum_eq_sum, Finset.sum_eq_single k (fun l _ hl => by
      rw [show coord v p.toHermitian l = 0 from hzero l hl, zero_smul]) (by simp)] at hform
    rw [← hform, map_smul, LinearMap.smul_apply, formPairing_nullForm] at h2
    simp at h2

theorem cellPoint_cellWeight (hv : IsIndependent v) {p : UpperHalfSpace3}
    (hp : p ∈ closedCell v) : cellPoint v (cellWeight v p) = p := by
  refine formPoint_eq_of_eq_smul (inv_pos.2 (sum_pointCoord_pos hv hp)) ?_
  rw [show cellWeight v p = fun k => (∑ l, pointCoord v p l)⁻¹ * pointCoord v p k from rfl,
    nullSum_smul_weights]
  exact congrArg _ (nullSum_coord hv (isHermitian_toHermitian p))

/-- The closed tetrahedron consists of the points given by weights. -/
theorem mem_closedCell_iff_exists (hv : IsIndependent v) {p : UpperHalfSpace3} :
    p ∈ closedCell v ↔ ∃ u ∈ weightSimplex, cellPoint v u = p :=
  ⟨fun hp => ⟨_, cellWeight_mem hv hp, cellPoint_cellWeight hv hp⟩,
    fun ⟨_, hu, e⟩ => e ▸ cellPoint_mem hv hu⟩

theorem continuousOn_cellPoint (hv : IsIndependent v) :
    ContinuousOn (cellPoint v) weightSimplex :=
  continuousOn_formPoint.comp ((nullSumLinear v).continuous_of_finiteDimensional.congr
    (nullSumLinear_apply v)).continuousOn fun _ hu => nullSum_pos_of_mem hv hu

theorem continuousOn_cellWeight (hv : IsIndependent v) :
    ContinuousOn (cellWeight v) (closedCell v) :=
  ((continuous_finsetSum _ fun k _ => (continuous_apply k).comp
    (continuous_pointCoord v)).continuousOn.inv₀ fun _ hp => (sum_pointCoord_pos hv hp).ne').smul
      (continuous_pointCoord v).continuousOn

theorem isPreconnected_closedCell (hv : IsIndependent v) : IsPreconnected (closedCell v) := by
  have h : closedCell v = cellPoint v '' weightSimplex := Set.ext fun p => by
    simp [mem_closedCell_iff_exists hv, Set.mem_image]
  rw [h]
  exact convex_weightSimplex.isPreconnected.image _ (continuousOn_cellPoint hv)

/-- The open tetrahedron consists of the points with positive coordinates. -/
theorem cell_eq (hv : IsIndependent v) : cell v = {p | ∀ k, 0 < pointCoord v p k} := by
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩ k
    have h := nullSum_pos (fun k => (hw k).le) (hw 0) (hw 1)
      (sub_ne_zero.1 (vecDet_ne_zero hv (by decide)))
    rw [pointCoord, toHermitian_formPoint (isHermitian_nullSum v w) h.1 h.2, map_smul,
      coord_nullSum hv]
    exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 h.2)) (hw k)
  · intro hp
    refine ⟨pointCoord v p, hp, formPoint_eq_of_eq_smul one_pos ?_⟩
    rw [one_smul, pointCoord, nullSum_coord hv (isHermitian_toHermitian p)]

theorem isOpen_cell (hv : IsIndependent v) : IsOpen (cell v) := by
  rw [cell_eq hv, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const ((continuous_apply k).comp (continuous_pointCoord v))

/-! ### Horoballs -/

/-- Outside fixed horoballs at the vertices a closed tetrahedron is compact. -/
theorem isCompact_thickPart (hv : IsIndependent v) {c : ℝ} (hc : 0 < c) :
    IsCompact {p ∈ closedCell v | ∀ k, c ≤ formPairing p.toHermitian (nullForm (v k))} := by
  set K : Set (Fin 4 → ℝ) := {x | (∀ k, x k ∈ Icc 0 (2 / c)) ∧ (nullSum v x).det.re = 1}
  have hcont : Continuous (nullSum v) :=
    ((nullSumLinear v).continuous_of_finiteDimensional).congr (nullSumLinear_apply v)
  have hK : IsCompact K := by
    have : K = (univ.pi fun _ => Icc 0 (2 / c)) ∩ {x | (nullSum v x).det.re = 1} := by
      ext x; simp [K, Pi.le_def, forall_and]
    rw [this]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (Complex.continuous_re.comp hcont.matrix_det) continuous_const)
  have hpos : MapsTo (nullSum v) K {M | 0 < (M 1 1).re ∧ 0 < M.det.re} := by
    rintro x ⟨hx, hdet⟩
    refine ⟨?_, by rw [hdet]; exact one_pos⟩
    by_contra h11
    have hh : 0 ≤ (nullSum v x 1 1).re := by
      simp [nullSum_apply, Complex.mul_conj, Complex.re_sum]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hx k).1 (Complex.normSq_nonneg _)
    have hM := isHermitian_nullSum v x
    have him : (nullSum v x 1 1).im = 0 := Complex.conj_eq_iff_im.1 (hM.apply 1 1)
    have h0 : nullSum v x 1 1 = 0 := Complex.ext (by simp; linarith) (by simpa using him)
    rw [det_fin_two, h0, ← hM.apply 1 0, mul_zero, zero_sub, Complex.neg_re, Complex.star_def,
      Complex.mul_conj, Complex.ofReal_re] at hdet
    linarith [Complex.normSq_nonneg (nullSum v x 0 1)]
  refine (hK.image_of_continuousOn
    (continuousOn_formPoint.comp hcont.continuousOn hpos)).of_isClosed_subset ?_ ?_
  · simp only [Set.ofPred_and, Set.ofPred_mem_eq, Set.ofPred_forall]
    exact (isClosed_closedCell v).inter (isClosed_iInter fun k => isClosed_le continuous_const
      (((formPairing.flip (nullForm (v k))).continuous_of_finiteDimensional).comp
        continuous_toHermitian))
  · rintro p ⟨hp, hpc⟩
    refine ⟨pointCoord v p, ⟨fun k => ⟨hp k, ?_⟩, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hc, ← sum_mul_formPairing hv p]
      refine le_trans (mul_le_mul_of_nonneg_left (hpc k) (hp k)) ?_
      exact Finset.single_le_sum
        (f := fun l => pointCoord v p l * formPairing p.toHermitian (nullForm (v l)))
        (fun l _ => mul_nonneg (hp l) (hc.le.trans (hpc l))) (Finset.mem_univ k)
    · rw [pointCoord, nullSum_coord hv (isHermitian_toHermitian p), det_toHermitian]; simp
    · exact formPoint_eq_of_eq_smul one_pos
        (by rw [one_smul, pointCoord, nullSum_coord hv (isHermitian_toHermitian p)])

/-- The horoball at a vertex does not reach the opposite face, if it is small. -/
theorem exists_pos_le_formPairing (hv : IsIndependent v) :
    ∃ ε > 0, ∀ p ∈ closedCell v, ∀ a, pointCoord v p a = 0 →
      ε ≤ formPairing p.toHermitian (nullForm (v a)) := by
  set D : Fin 4 → Fin 4 → ℝ := fun k l => Complex.normSq (vecDet (v k) (v l))
  have hD : ∀ k l, k ≠ l → 0 < D k l := fun k l h => Complex.normSq_pos.2 (vecDet_ne_zero hv h)
  set S : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun q => q.1 ≠ q.2
  have hS : S.Nonempty := ⟨(0, 1), by simp [S]⟩
  set m := S.inf' hS fun q => D q.1 q.2
  set M := ∑ k, ∑ l, D k l
  have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun q hq => hD _ _ (Finset.mem_filter.1 hq).2
  have hDM : ∀ k l, D k l ≤ M := fun k l =>
    (Finset.single_le_sum (f := fun x => D k x) (fun x _ => Complex.normSq_nonneg _)
        (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, D k l)
        (fun x _ => Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ k))
  have hM : 0 < M := (hD 0 1 (by decide)).trans_le (hDM 0 1)
  refine ⟨m * √(2 / M), by positivity, fun p hp a ha => ?_⟩
  have hpair : ∀ l, formPairing p.toHermitian (nullForm (v l)) =
      ∑ k, pointCoord v p k * D k l := fun l => by
    rw [← formPairing_nullSum, pointCoord, nullSum_coord hv (isHermitian_toHermitian p)]
  set s := ∑ k, pointCoord v p k
  have hs : √(2 / M) ≤ s := by
    rw [Real.sqrt_le_left (sum_pointCoord_pos hv hp).le, div_le_iff₀ hM]
    calc (2 : ℝ) = ∑ k, pointCoord v p k * formPairing p.toHermitian (nullForm (v k)) :=
          (sum_mul_formPairing hv p).symm
      _ ≤ ∑ k, pointCoord v p k * (s * M) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp k)
          rw [hpair, Finset.sum_mul]
          exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hDM l k) (hp l)
      _ = s ^ 2 * M := by rw [← Finset.sum_mul]; ring
  refine (mul_le_mul_of_nonneg_left hs hm.le).trans ?_
  rw [hpair, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k = a
  · subst hk
    simp [ha]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun q : Fin 4 × Fin 4 => D q.1 q.2) (b := (k, a)) (by simp [S, hk])) (hp k)

end Canon.IdealTetrahedron

end
