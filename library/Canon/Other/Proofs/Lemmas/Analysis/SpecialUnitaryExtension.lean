import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Smooth extension of maps into the special unitary group over the disc

A smooth map of the punctured plane into `SU(n)` agrees outside the unit disc with a smooth map of
the plane into `SU(n)`. The first column avoids a point of the sphere, so a section of `SU(n)` over
the sphere less that point reduces the size by one.

## Main results

* `Canon.exists_extension_specialUnitary`
-/

noncomputable section

open Matrix Set Module
open scoped ContDiff Topology ComplexConjugate

namespace Canon.SpecialUnitaryExtension

variable {m : ℕ}

/-- The squared length of a vector of complex numbers. -/
def sqLength (v : Fin m → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

/-- The unitary matrix with first column `v`, for a unit vector `v` whose first entry is not
`-1`. -/
def frame (v : Fin (m + 1) → ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j => Fin.cases (v i)
    (fun j' => Fin.cases (-((1 + v 0) / (1 + conj (v 0))) * conj (v j'.succ))
      (fun i' => (if i' = j' then 1 else 0) - v i'.succ * conj (v j'.succ) / (1 + conj (v 0))) i) j

@[simp]
theorem frame_zero (v : Fin (m + 1) → ℂ) (i : Fin (m + 1)) : frame v i 0 = v i :=
  rfl

theorem one_add_conj_ne_zero {a : ℂ} (ha : a ≠ -1) : 1 + conj a ≠ 0 := fun h =>
  ha (by simpa [eq_neg_iff_add_eq_zero, add_comm] using congrArg conj h)

theorem frame_mem_unitaryGroup {v : Fin (m + 1) → ℂ} (hv : sqLength v = 1) (h0 : v 0 ≠ -1) :
    frame v ∈ unitaryGroup (Fin (m + 1)) ℂ := by
  have hsum : ∑ i : Fin m, conj (v i.succ) * v i.succ = 1 - conj (v 0) * v 0 := by
    have : ((sqLength v : ℝ) : ℂ) = 1 := by simp [hv]
    simp only [sqLength, Fin.sum_univ_succ, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.normSq_eq_conj_mul_self] at this
    exact eq_sub_of_add_eq' this
  have ha := one_add_conj_ne_zero h0
  have hb : 1 + v 0 ≠ 0 := fun h => h0 (by linear_combination h)
  refine mem_unitaryGroup_iff'.2 (Matrix.ext fun j k => ?_)
  rw [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [conjTranspose_apply, Complex.star_def]
  induction j using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero => simp [hsum]
    | succ k =>
      have e : ∑ i : Fin m, conj (v i.succ) *
          ((if i = k then 1 else 0) - v i.succ * conj (v k.succ) / (1 + conj (v 0))) =
          conj (v k.succ) - (1 - conj (v 0) * v 0) * (conj (v k.succ) / (1 + conj (v 0))) := by
        rw [← hsum, Finset.sum_mul]
        simp [mul_sub, Finset.sum_sub_distrib, mul_div_assoc, mul_assoc]
      simp only [frame, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, e,
        Matrix.one_apply_ne (Fin.succ_ne_zero k).symm]
      field_simp
      ring
  | succ j =>
    induction k using Fin.cases with
    | zero =>
      have e : ∑ i : Fin m,
          conj ((if i = j then 1 else 0) - v i.succ * conj (v j.succ) / (1 + conj (v 0))) *
            v i.succ =
          v j.succ - (1 - conj (v 0) * v 0) * (v j.succ / (1 + v 0)) := by
        rw [Finset.sum_congr rfl fun i _ => show
            conj ((if i = j then 1 else 0) - v i.succ * conj (v j.succ) / (1 + conj (v 0))) *
              v i.succ = (if i = j then v i.succ else 0) -
                conj (v i.succ) * v i.succ * (v j.succ / (1 + v 0)) by
          split_ifs <;> simp <;> ring, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          if_pos (Finset.mem_univ _), ← Finset.sum_mul, hsum]
      simp only [frame, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, e,
        Matrix.one_apply_ne (Fin.succ_ne_zero j)]
      simp only [map_neg, map_mul, map_div₀, map_add, map_one, Complex.conj_conj]
      field_simp
      ring
    | succ k =>
      have e : ∑ i : Fin m,
          conj ((if i = j then 1 else 0) - v i.succ * conj (v j.succ) / (1 + conj (v 0))) *
            ((if i = k then 1 else 0) - v i.succ * conj (v k.succ) / (1 + conj (v 0))) =
          (if j = k then 1 else 0) - v j.succ * conj (v k.succ) / (1 + conj (v 0)) -
            v j.succ * conj (v k.succ) / (1 + v 0) +
            (1 - conj (v 0) * v 0) *
              (v j.succ * conj (v k.succ) / (1 + v 0) / (1 + conj (v 0))) := by
        rw [Finset.sum_congr rfl fun i _ => show
            conj ((if i = j then 1 else 0) - v i.succ * conj (v j.succ) / (1 + conj (v 0))) *
              ((if i = k then 1 else 0) - v i.succ * conj (v k.succ) / (1 + conj (v 0))) =
              (if i = j then (if i = k then 1 else 0) else 0) -
                (if i = j then v i.succ * conj (v k.succ) / (1 + conj (v 0)) else 0) -
                (if i = k then v j.succ * conj (v i.succ) / (1 + v 0) else 0) +
                conj (v i.succ) * v i.succ *
                  (v j.succ * conj (v k.succ) / (1 + v 0) / (1 + conj (v 0))) by
          split_ifs <;> simp <;> ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq',
          ← Finset.sum_mul, hsum]
        simp
      simp only [frame, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, e, Matrix.one_apply,
        Fin.succ_inj]
      simp only [map_neg, map_mul, map_div₀, map_add, map_one, Complex.conj_conj]
      field_simp
      ring

/-- The frame with its second column turned so that the determinant is one. -/
def specialFrame (v : Fin (m + 2) → ℂ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  frame v * diagonal fun i => if i = 1 then conj (frame v).det else 1

theorem specialFrame_zero (v : Fin (m + 2) → ℂ) (i : Fin (m + 2)) : specialFrame v i 0 = v i := by
  simp [specialFrame, Matrix.mul_diagonal]

theorem specialFrame_mem {v : Fin (m + 2) → ℂ} (hv : sqLength v = 1) (h0 : v 0 ≠ -1) :
    specialFrame v ∈ specialUnitaryGroup (Fin (m + 2)) ℂ := by
  have hu := frame_mem_unitaryGroup hv h0
  have hd : conj (frame v).det * (frame v).det = 1 := by
    have := congrArg det (mem_unitaryGroup_iff'.1 hu)
    rwa [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one] at this
  refine mem_specialUnitaryGroup_iff.2 ⟨mul_mem hu ?_, ?_⟩
  · refine mem_unitaryGroup_iff'.2 ?_
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases h : i = 1 <;> simp [h, mul_comm (frame v).det, hd]
  · rw [specialFrame, det_mul, det_diagonal, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
      mul_comm, hd]

/-- The block matrix `diag (1, A)`. -/
def oneBlock (A : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun i' => Fin.cases 0 (fun j' => A i' j') j) i

theorem oneBlock_mul (A B : Matrix (Fin m) (Fin m) ℂ) :
    oneBlock A * oneBlock B = oneBlock (A * B) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [oneBlock, Matrix.mul_apply]

theorem det_oneBlock (A : Matrix (Fin m) (Fin m) ℂ) : (oneBlock A).det = A.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp [oneBlock, Matrix.submatrix]
  rfl

theorem oneBlock_mem {A : Matrix (Fin m) (Fin m) ℂ} (hA : A ∈ specialUnitaryGroup (Fin m) ℂ) :
    oneBlock A ∈ specialUnitaryGroup (Fin (m + 1)) ℂ := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.1 hA
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, (det_oneBlock A).trans hd⟩
  have e : star (oneBlock A) = oneBlock (star A) := by
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [oneBlock]
  rw [e, oneBlock_mul, mem_unitaryGroup_iff'.1 hu]
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [oneBlock, Matrix.one_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]

theorem conjTranspose_mul_self {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A ∈ specialUnitaryGroup (Fin m) ℂ) : Aᴴ * A = 1 :=
  mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hA).1

theorem sqLength_column {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A ∈ specialUnitaryGroup (Fin m) ℂ) (j : Fin m) : sqLength (fun i => A i j) = 1 := by
  have := congrFun (congrFun (conjTranspose_mul_self hA) j) j
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum, Matrix.one_apply_eq] at this
  exact_mod_cast this

theorem conjTranspose_mem {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A ∈ specialUnitaryGroup (Fin m) ℂ) : Aᴴ ∈ specialUnitaryGroup (Fin m) ℂ := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.1 hA
  exact mem_specialUnitaryGroup_iff.2 ⟨Unitary.star_mem hu, by simp [det_conjTranspose, hd]⟩

/-- A special unitary matrix with first column the first basis vector is `diag (1, A)`. -/
theorem exists_oneBlock {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hM : M ∈ specialUnitaryGroup (Fin (m + 1)) ℂ) (h0 : ∀ i, M i 0 = if i = 0 then 1 else 0) :
    M.submatrix Fin.succ Fin.succ ∈ specialUnitaryGroup (Fin m) ℂ ∧
      oneBlock (M.submatrix Fin.succ Fin.succ) = M := by
  have hrow : ∀ j : Fin m, M 0 j.succ = 0 := fun j => by
    have := congrFun (congrFun (conjTranspose_mul_self hM) 0) j.succ
    simpa [Matrix.mul_apply, h0, apply_ite conj, Matrix.one_apply, (Fin.succ_ne_zero j).symm]
      using this
  have e : oneBlock (M.submatrix Fin.succ Fin.succ) = M := by
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [oneBlock, h0, hrow, Fin.succ_ne_zero]
  refine ⟨mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩, e⟩
  · refine Matrix.ext fun j k => ?_
    have := congrFun (congrFun (conjTranspose_mul_self hM) j.succ) k.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at this
    simpa [star_eq_conjTranspose, Matrix.mul_apply, hrow, Matrix.one_apply, Fin.succ_inj] using this
  · rw [← det_oneBlock, e]
    exact (mem_specialUnitaryGroup_iff.1 hM).2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V}

theorem contDiffOn_entry_mul {A B : V → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) s)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun z => B z i j) s) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun z => (A z * B z) i j) s := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (hA i k).mul (hB k j)

theorem contDiffOn_entry_conjTranspose {A : V → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) s) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun z => (A z)ᴴ i j) s :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hA j i)

theorem contDiffOn_det {A : V → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) s) :
    ContDiffOn ℝ ∞ (fun z => (A z).det) s := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hA _ _)

theorem contDiffOn_frame {v : V → Fin (m + 1) → ℂ}
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun z => v z i) s) (h0 : ∀ z ∈ s, v z 0 ≠ -1)
    (i j : Fin (m + 1)) : ContDiffOn ℝ ∞ (fun z => frame (v z) i j) s := by
  have hc : ∀ k, ContDiffOn ℝ ∞ (fun z => conj (v z k)) s := fun k =>
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hv k)
  have hd : ContDiffOn ℝ ∞ (fun z => 1 + conj (v z 0)) s := contDiffOn_const.add (hc 0)
  have hne : ∀ z ∈ s, 1 + conj (v z 0) ≠ 0 := fun z hz => one_add_conj_ne_zero (h0 z hz)
  induction j using Fin.cases with
  | zero => simpa [frame] using hv i
  | succ j =>
    induction i using Fin.cases with
    | zero =>
      simp only [frame, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
      simp only [div_eq_mul_inv]
      exact (((contDiffOn_const.add (hv 0)).mul (hd.inv hne)).neg).mul (hc _)
    | succ i =>
      simp only [frame, Matrix.of_apply, Fin.cases_succ]
      simp only [div_eq_mul_inv]
      exact contDiffOn_const.sub (((hv _).mul (hc _)).mul (hd.inv hne))

theorem contDiffOn_specialFrame {v : V → Fin (m + 2) → ℂ}
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun z => v z i) s) (h0 : ∀ z ∈ s, v z 0 ≠ -1)
    (i j : Fin (m + 2)) : ContDiffOn ℝ ∞ (fun z => specialFrame (v z) i j) s := by
  simp only [specialFrame, Matrix.mul_diagonal]
  refine (contDiffOn_frame hv h0 i j).mul ?_
  by_cases h : j = 1
  · simp only [h, if_true]
    exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
      (contDiffOn_det (contDiffOn_frame hv h0))
  · simp only [h, if_false]
    exact contDiffOn_const

/-- A special unitary matrix sends the first columns of countably many smooth maps of open sets
of low dimension away from minus the first basis vector. -/
theorem exists_column_avoiding {ι : Type*} [Countable ι] [FiniteDimensional ℝ V]
    (hV : finrank ℝ V + 1 < (m + 2) * 2) {D : ι → Set V} (hD : ∀ k, IsOpen (D k))
    {g : ι → V → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hg : ∀ k i j, ContDiffOn ℝ ∞ (fun z => g k z i j) (D k))
    (hm : ∀ k, ∀ z ∈ D k, g k z ∈ specialUnitaryGroup (Fin (m + 2)) ℂ) :
    ∃ U ∈ specialUnitaryGroup (Fin (m + 2)) ℂ, ∀ k, ∀ z ∈ D k, (U * g k z) 0 0 ≠ -1 := by
  let f : ι → ℝ × V → Fin (m + 2) → ℂ := fun k p i => p.1 • g k p.2 i 0
  let e : ℝ → Fin (m + 2) → ℂ := fun r i => if i = 0 then (r : ℂ) else 0
  have hf : dimH (⋃ k, f k '' (univ ×ˢ D k)) ≤ finrank ℝ (ℝ × V) := by
    rw [dimH_iUnion]
    exact iSup_le fun k => dimH_image_le_of_contDiffAt fun p hp => contDiffAt_pi.2 fun i =>
      contDiffAt_fst.smul (((hg k i 0).of_le (by simp)).contDiffAt
        ((hD k).mem_nhds hp.2) |>.comp p contDiffAt_snd)
  have he : dimH (e '' univ) ≤ finrank ℝ ℝ :=
    dimH_image_le_of_contDiffAt fun r _ => contDiffAt_pi.2 fun i => by
      by_cases h : i = 0
      · simp only [e, h, if_true]
        exact Complex.ofRealCLM.contDiff.contDiffAt
      · simp only [e, h, if_false]
        exact contDiffAt_const
  have hdim : dimH ((⋃ k, f k '' (univ ×ˢ D k)) ∪ e '' univ) < finrank ℝ (Fin (m + 2) → ℂ) := by
    rw [dimH_union]
    refine lt_of_le_of_lt (max_le hf (he.trans ?_)) (?_ : ((finrank ℝ (ℝ × V) : ℕ) : ENNReal) < _)
    · simp [Module.finrank_prod]
    · simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
      exact_mod_cast (by omega : 1 + finrank ℝ V < (m + 2) * 2)
  obtain ⟨x, hx⟩ := (dense_compl_of_dimH_lt_finrank hdim).nonempty
  simp only [mem_compl_iff, mem_union, not_or] at hx
  have hx0 : 0 < sqLength x := by
    rcases (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)).lt_or_eq with h | h
    · exact h
    refine absurd ⟨0, mem_univ _, funext fun i => ?_⟩ hx.2
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).1 h.symm i
      (Finset.mem_univ i)
    simp [e, Complex.normSq_eq_zero.1 this]
  set r := Real.sqrt (sqLength x) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hx0
  have hxr : ∀ i, r • ((-(r : ℂ)⁻¹) * x i) = -x i := fun i => by
    rw [Complex.real_smul]
    field_simp [show (r : ℂ) ≠ 0 from Complex.ofReal_ne_zero.2 hr0.ne']
  set w : Fin (m + 2) → ℂ := fun i => -(r : ℂ)⁻¹ * x i with hw
  have hwl : sqLength w = 1 := by
    simp only [sqLength, hw, map_mul, ← Finset.mul_sum, Complex.normSq_neg,
      map_inv₀, Complex.normSq_ofReal]
    rw [← sqLength, hr, Real.mul_self_sqrt hx0.le, inv_mul_cancel₀ hx0.ne']
  have hw0 : w 0 ≠ -1 := fun h => hx.2 ⟨r, mem_univ _, funext fun i => by
    have h1 : ∑ j : Fin (m + 1), Complex.normSq (w j.succ) = 0 := by
      have := hwl
      rw [sqLength, Fin.sum_univ_succ, h] at this
      simpa using this
    induction i using Fin.cases with
    | zero =>
      have := hxr 0
      rw [show -(r : ℂ)⁻¹ * x 0 = -1 from h] at this
      simpa [e, eq_comm] using this
    | succ i =>
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1 h1 i
        (Finset.mem_univ i)
      have := Complex.normSq_eq_zero.1 this
      simpa [e, hw, Complex.ofReal_ne_zero.2 hr0.ne', (Complex.ofReal_ne_zero.2 hr0.ne').symm,
        Fin.succ_ne_zero, eq_comm] using this⟩
  have hu := specialFrame_mem hwl hw0
  refine ⟨_, conjTranspose_mem hu, fun k z hz h =>
    hx.1 (mem_iUnion.2 ⟨k, (r, z), ⟨mem_univ _, hz⟩, ?_⟩)⟩
  have hUu := mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 hu).1
  have hcol : ∀ i, ((specialFrame w)ᴴ * g k z) i 0 = if i = 0 then -1 else 0 := fun i => by
    have hl := sqLength_column (mul_mem (conjTranspose_mem hu) (hm k z hz)) 0
    induction i using Fin.cases with
    | zero => simpa using h
    | succ i =>
      rw [sqLength, Fin.sum_univ_succ, h] at hl
      simp only [Complex.normSq_neg, Complex.normSq_one, add_eq_left] at hl
      simpa [Fin.succ_ne_zero] using Complex.normSq_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1 hl i
          (Finset.mem_univ i))
  funext i
  have : g k z i 0 = (specialFrame w * ((specialFrame w)ᴴ * g k z)) i 0 := by
    rw [← mul_assoc, ← star_eq_conjTranspose, hUu, one_mul]
  show r • g k z i 0 = x i
  rw [this, Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [hcol, specialFrame_zero, Fin.succ_ne_zero, if_true, if_false, mul_zero,
    Finset.sum_const_zero, add_zero, mul_neg, mul_one, smul_neg]
  rw [hxr, neg_neg]

/-- The vectors joining a unit vector to the first basis vector along the sphere, the parameter
being a smooth function of the point which vanishes near the origin. -/
theorem exists_pushed_column {v : ℂ → Fin (m + 1) → ℂ}
    (hv : ∀ i, ContDiffOn ℝ ∞ (fun z => v z i) {0}ᶜ) (h1 : ∀ z ≠ 0, sqLength (v z) = 1)
    (h0 : ∀ z ≠ 0, v z 0 ≠ -1) :
    ∃ w : ℂ → Fin (m + 1) → ℂ, (∀ i, ContDiff ℝ ∞ fun z => w z i) ∧
      (∀ z, sqLength (w z) = 1 ∧ w z 0 ≠ -1) ∧ ∀ z, 1 ≤ ‖z‖ → w z = v z := by
  classical
  let σ : ℂ → ℝ := fun z => Real.smoothTransition (2 * ‖z‖ ^ 2 - 1)
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul
      (contDiff_norm_sq ℝ)).sub contDiff_const)
  let e : Fin (m + 1) → ℂ := fun i => if i = 0 then 1 else 0
  let u : ℂ → Fin (m + 1) → ℂ := fun z i =>
    if z = 0 then e i else (σ z : ℂ) * v z i + (1 - (σ z : ℂ)) * e i
  have hσ0 : ∀ᶠ z in 𝓝 (0 : ℂ), σ z = 0 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg z])
  have hu : ∀ i, ContDiff ℝ ∞ fun z => u z i := fun i => contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z = 0
    · subst hz
      refine (contDiffAt_const (c := e i)).congr_of_eventuallyEq ?_
      filter_upwards [hσ0] with y hy
      simp only [u, hy, Complex.ofReal_zero, zero_mul, sub_zero, one_mul, zero_add, ite_self]
    · have hn := isOpen_compl_singleton.mem_nhds hz
      have hs : ContDiffAt ℝ ∞ (fun y => (σ y : ℂ)) z :=
        (Complex.ofRealCLM.contDiff.comp hσ).contDiffAt
      refine ((hs.mul ((hv i).contDiffAt hn)).add
        (((contDiffAt_const (c := (1 : ℂ))).sub hs).mul
          (contDiffAt_const (c := e i)))).congr_of_eventuallyEq ?_
      filter_upwards [hn] with y hy
      simp only [u, if_neg (show y ≠ 0 from hy)]
  have hpos : ∀ z, 0 < sqLength (u z) ∧
      ∀ t : ℝ, 0 < t → (fun i => (t : ℂ) * u z i) 0 = -1 →
        sqLength (fun i => (t : ℂ) * u z i) ≠ 1 := fun z => by
    by_cases hz : z = 0
    · refine ⟨by simp [sqLength, u, e, hz, apply_ite Complex.normSq], fun t ht h => ?_⟩
      have := congrArg Complex.re h
      simp [u, e, hz] at this
      linarith
    refine ⟨?_, fun t ht h hl => ?_⟩
    · refine (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _).lt_of_ne fun h => h0 z hz ?_
      have hz0 : ∀ i, u z i = 0 := fun i => Complex.normSq_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).1 h.symm i
          (Finset.mem_univ i))
      simp only [u, if_neg hz] at hz0
      have hs : σ z ≠ 0 := fun hs => by simpa [hs, e] using hz0 0
      have hvi : ∀ i : Fin m, v z i.succ = 0 := fun i => by
        simpa [e, Fin.succ_ne_zero, hs] using hz0 i.succ
      have hn : Complex.normSq (v z 0) = 1 := by
        have := h1 z hz
        rw [sqLength, Fin.sum_univ_succ] at this
        simpa [hvi] using this
      have h00 := hz0 0
      simp only [e, if_true, mul_one] at h00
      have him : (v z 0).im = 0 := by
        have := congrArg Complex.im h00
        simpa [hs] using this
      rcases mul_self_eq_one_iff.1 (by simpa [Complex.normSq_apply, him] using hn :
        (v z 0).re * (v z 0).re = 1) with hr | hr
      · have := congrArg Complex.re h00
        simp [hr] at this
      · exact Complex.ext (by simpa using hr) (by simpa using him)
    · simp only [u, if_neg hz, e, if_true, mul_one] at h
      rw [sqLength, Fin.sum_univ_succ] at hl
      simp only [u, if_neg hz, e, if_true, mul_one, h, Fin.succ_ne_zero, if_false, mul_zero,
        add_zero, Complex.normSq_neg, Complex.normSq_one, add_eq_left] at hl
      have hvi : ∀ i : Fin m, (t : ℂ) * ((σ z : ℂ) * v z i.succ) = 0 := fun i =>
        Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
          fun i _ => Complex.normSq_nonneg _).1 hl i (Finset.mem_univ i))
      have hre := congrArg Complex.re h
      have hs : σ z ≠ 0 := fun hs => by simp [hs] at hre; linarith
      have hvi' : ∀ i : Fin m, v z i.succ = 0 := fun i => by simpa [hs, ht.ne'] using hvi i
      have hn : Complex.normSq (v z 0) = 1 := by
        have := h1 z hz
        rw [sqLength, Fin.sum_univ_succ] at this
        simpa [hvi'] using this
      have him : (v z 0).im = 0 := by
        have := congrArg Complex.im h
        simpa [hs, ht.ne'] using this
      rcases mul_self_eq_one_iff.1 (by simpa [Complex.normSq_apply, him] using hn :
        (v z 0).re * (v z 0).re = 1) with hr | hr
      · simp [hr] at hre
        linarith
      · exact h0 z hz (Complex.ext (by simpa using hr) (by simpa using him))
  let w : ℂ → Fin (m + 1) → ℂ := fun z i => ((Real.sqrt (sqLength (u z)))⁻¹ : ℝ) * u z i
  have hl : ∀ z, sqLength (w z) = 1 := fun z => by
    simp only [sqLength, w, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
    rw [← sqLength, ← mul_inv, Real.mul_self_sqrt (hpos z).1.le, inv_mul_cancel₀ (hpos z).1.ne']
  refine ⟨w, fun i => ?_, fun z => ⟨hl z, fun h =>
    (hpos z).2 _ (inv_pos.2 (Real.sqrt_pos.2 (hpos z).1)) h (hl z)⟩, fun z hz => funext fun i => ?_⟩
  · refine (Complex.ofRealCLM.contDiff.comp ((ContDiff.sqrt ?_ fun z => (hpos z).1.ne').inv
      fun z => (Real.sqrt_pos.2 (hpos z).1).ne')).mul (hu i)
    simp only [sqLength, Complex.normSq_eq_norm_sq]
    exact ContDiff.sum fun j _ => (contDiff_norm_sq ℝ).comp (hu j)
  · have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
    have hs : σ z = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
    have hu1 : u z = v z := funext fun j => by simp [u, hz0, hs]
    simp [w, hu1, h1 z hz0]

/-- The reduction of the extension problem from size `m + 2` to size `m + 1`. -/
theorem exists_extension_step {g : ℂ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun z => g z i j) {0}ᶜ)
    (hm : ∀ z ≠ 0, g z ∈ specialUnitaryGroup (Fin (m + 2)) ℂ)
    (ih : ∀ g' : ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      (∀ i j, ContDiffOn ℝ ∞ (fun z => g' z i j) {0}ᶜ) →
      (∀ z ≠ 0, g' z ∈ specialUnitaryGroup (Fin (m + 1)) ℂ) →
      ∃ K : ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, (∀ i j, ContDiff ℝ ∞ fun z => K z i j) ∧
        (∀ z, K z ∈ specialUnitaryGroup (Fin (m + 1)) ℂ) ∧ ∀ z, 1 ≤ ‖z‖ → K z = g' z) :
    ∃ K : ℂ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ, (∀ i j, ContDiff ℝ ∞ fun z => K z i j) ∧
      (∀ z, K z ∈ specialUnitaryGroup (Fin (m + 2)) ℂ) ∧ ∀ z, 1 ≤ ‖z‖ → K z = g z := by
  obtain ⟨U, hU, hU0'⟩ := exists_column_avoiding (ι := Unit) (V := ℂ) (g := fun _ => g)
    (by simp [Complex.finrank_real_complex]; omega) (fun _ => isOpen_compl_singleton)
    (fun _ => hg) fun _ z hz => hm z hz
  have hU0 : ∀ z ≠ 0, (U * g z) 0 0 ≠ -1 := hU0' ()
  have hUm : ∀ z ≠ 0, U * g z ∈ specialUnitaryGroup (Fin (m + 2)) ℂ :=
    fun z hz => mul_mem hU (hm z hz)
  have hUd : ∀ i j, ContDiffOn ℝ ∞ (fun z => (U * g z) i j) {0}ᶜ :=
    contDiffOn_entry_mul (fun _ _ => contDiffOn_const) hg
  obtain ⟨w, hw, hw1, hwv⟩ := exists_pushed_column (v := fun z i => (U * g z) i 0)
    (fun i => hUd i 0) (fun z hz => sqLength_column (hUm z hz) 0) hU0
  obtain ⟨R, hR⟩ : ∃ R : ℂ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ,
      ∀ z, R z = specialFrame fun i => (U * g z) i 0 := ⟨_, fun z => rfl⟩
  have hRm : ∀ z ≠ 0, R z ∈ specialUnitaryGroup (Fin (m + 2)) ℂ := fun z hz => by
    rw [hR]
    exact specialFrame_mem (sqLength_column (hUm z hz) 0) (hU0 z hz)
  have hRd : ∀ i j, ContDiffOn ℝ ∞ (fun z => R z i j) {0}ᶜ := by
    simp only [hR]
    exact contDiffOn_specialFrame (fun k => hUd k 0) fun z hz => hU0 z hz
  obtain ⟨M, hM⟩ : ∃ M : ℂ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ,
      ∀ z, M z = (R z)ᴴ * (U * g z) := ⟨_, fun z => rfl⟩
  have hMm : ∀ z ≠ 0, M z ∈ specialUnitaryGroup (Fin (m + 2)) ℂ := fun z hz => by
    rw [hM]
    exact mul_mem (conjTranspose_mem (hRm z hz)) (hUm z hz)
  have hMd : ∀ i j, ContDiffOn ℝ ∞ (fun z => M z i j) {0}ᶜ := by
    simp only [hM]
    exact contDiffOn_entry_mul (contDiffOn_entry_conjTranspose hRd) hUd
  have hMc : ∀ z ≠ 0, ∀ i, M z i 0 = if i = 0 then 1 else 0 := fun z hz i => by
    have hcol : ∀ k, R z k 0 = (U * g z) k 0 := fun k => by rw [hR, specialFrame_zero]
    rw [← Matrix.one_apply, ← conjTranspose_mul_self (hRm z hz), Matrix.mul_apply, hM,
      Matrix.mul_apply (M := (R z)ᴴ)]
    simp only [hcol]
  obtain ⟨K, hK, hKm, hKg⟩ := ih (fun z => (M z).submatrix Fin.succ Fin.succ)
    (fun i j => hMd _ _) fun z hz => (exists_oneBlock (hMm z hz) (hMc z hz)).1
  refine ⟨fun z => Uᴴ * (specialFrame (w z) * oneBlock (K z)), fun i j => ?_, fun z =>
    mul_mem (conjTranspose_mem hU) (mul_mem (specialFrame_mem (hw1 z).1 (hw1 z).2)
      (oneBlock_mem (hKm z))), fun z hz => ?_⟩
  · refine contDiffOn_univ.1 (contDiffOn_entry_mul (A := fun _ : ℂ => Uᴴ)
      (B := fun y => specialFrame (w y) * oneBlock (K y)) (fun _ _ => contDiffOn_const)
      (contDiffOn_entry_mul (A := fun y => specialFrame (w y)) (B := fun y => oneBlock (K y))
        (contDiffOn_specialFrame (fun k => (hw k).contDiffOn) fun y _ => (hw1 y).2)
        fun a b => ?_) i j)
    induction a using Fin.cases <;> induction b using Fin.cases <;>
      simp only [oneBlock, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] <;>
      first
        | exact contDiffOn_const
        | exact (hK _ _).contDiffOn
  · have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
    show Uᴴ * (specialFrame (w z) * oneBlock (K z)) = g z
    rw [hKg z hz, (exists_oneBlock (hMm z hz0) (hMc z hz0)).2, hwv z hz]
    rw [← hR, hM]
    rw [← mul_assoc (R z), mul_eq_one_comm.1 (conjTranspose_mul_self (hRm z hz0)), one_mul,
      ← mul_assoc, conjTranspose_mul_self hU, one_mul]

end Canon.SpecialUnitaryExtension

namespace Canon

open SpecialUnitaryExtension

/-- A smooth map of the punctured plane into `SU(n)` agrees outside the unit disc with a smooth map
of the whole plane into `SU(n)`. -/
theorem exists_extension_specialUnitary : ∀ {n : ℕ} {g : ℂ → Matrix (Fin n) (Fin n) ℂ},
    (∀ i j, ContDiffOn ℝ ∞ (fun z => g z i j) {0}ᶜ) →
    (∀ z ≠ 0, g z ∈ specialUnitaryGroup (Fin n) ℂ) →
    ∃ K : ℂ → Matrix (Fin n) (Fin n) ℂ, (∀ i j, ContDiff ℝ ∞ fun z => K z i j) ∧
      (∀ z, K z ∈ specialUnitaryGroup (Fin n) ℂ) ∧ ∀ z, 1 ≤ ‖z‖ → K z = g z := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨fun _ => 1, fun i => i.elim0, fun _ => one_mem _,
      fun _ _ => Subsingleton.elim _ _⟩
  | succ m ih =>
    intro g hg hm
    rcases m with _ | m
    · refine ⟨fun _ => 1, fun _ _ => contDiff_const, fun _ => one_mem _, fun z hz => ?_⟩
      have hd := (mem_specialUnitaryGroup_iff.1
        (hm z fun h => by simp [h] at hz; linarith)).2
      rw [det_fin_one] at hd
      ext i j
      fin_cases i; fin_cases j
      simpa using hd.symm
    exact exists_extension_step hg hm fun g' => ih

end Canon

end
