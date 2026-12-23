import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ModuleBaseChange
import Canon.Lemmas.MainEquivalence.Covectors.FiniteDirection
import Canon.Lemmas.MainEquivalence.Frame.PoissonBracket
import Canon.Lemmas.MainEquivalence.Vacuum.Clean
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Homogeneous fields and the characteristic variety

Let the functions on a chart with weighted coordinates be sums of homogeneous ones, and let the
symbols of some vector fields vanish on the characteristic variety of a module. Then those of their
homogeneous components do. If the fields vanish at the origin and their linear parts are dual to
some coordinates of weight at most zero, these coordinates vanish near the origin on the
characteristic variety where the symbols of the other operators do.

## Main definitions

* `WeightedCoordinates.eulerField`: the Euler field on functions.
* `WeightedCoordinates.homogeneous`: functions of a given weight.

## Main results

* `WeightedCoordinates.sum_component_mem`: homogeneous components.
* `WeightedCoordinates.symbol_mem_of_fields`: the coordinates that vanish.
-/

noncomputable section

open Module MvPolynomial

namespace DifferentialFrame.WeightedCoordinates

/-- A stable subspace that contains a sum of eigenvectors with different integral eigenvalues
contains them all. -/
theorem mem_of_sum_mem {ι V : Type*} [AddCommGroup V] [Module ℚ V] {U : Submodule ℚ V}
    {E : V →+ V} (hU : ∀ x ∈ U, E x ∈ U) {μ : ι → ℤ} (hμ : Function.Injective μ) {x : ι → V}
    (hx : ∀ i, E (x i) = μ i • x i) {s : Finset ι} (h : ∑ i ∈ s, x i ∈ U) : ∀ i ∈ s, x i ∈ U := by
  suffices ∀ c : ι → ℤ, (∀ i ∈ s, c i ≠ 0) → ∑ i ∈ s, c i • x i ∈ U → ∀ i ∈ s, x i ∈ U from
    this 1 (by simp) (by simpa using h)
  classical
  clear h
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    intro c hc h
    have hs : ∀ i ∈ s, x i ∈ U := by
      refine ih (fun i ↦ (μ i - μ i₀) * c i) (fun i hi ↦ mul_ne_zero (sub_ne_zero.2 fun h ↦ hi₀ ?_)
        (hc i (Finset.mem_insert_of_mem hi))) ?_
      · exact hμ h ▸ hi
      · have := sub_mem (hU _ h) (zsmul_mem h (μ i₀))
        rw [Finset.sum_insert hi₀] at this
        convert this using 1
        simp only [map_add, map_sum, map_zsmul, hx, smul_add, Finset.smul_sum, mul_smul, sub_smul,
          Finset.sum_sub_distrib]
        rw [smul_comm (μ i₀) (c i₀)]
        simp only [smul_comm (c _) (μ _)]
        abel
    intro i hi
    obtain rfl | hi := Finset.mem_insert.1 hi
    · rw [Finset.sum_insert hi₀] at h
      have := (U.add_mem_iff_left (sum_mem fun j hj ↦ zsmul_mem (hs j hj) _)).1 h
      rwa [← Int.cast_smul_eq_zsmul ℚ, Submodule.smul_mem_iff _
        (Int.cast_ne_zero.2 (hc i (Finset.mem_insert_self i s)))] at this
    · exact hs i hi

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates A)

/-- The Euler field on functions. -/
def eulerField : Derivation ℤ R R := ∑ i, W.weight i • W.coord i • Φ.der i

theorem eulerField_apply (r : R) :
    W.eulerField r = ∑ i, W.weight i • (W.coord i * Φ.der i r) := by
  rw [eulerField, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem eulerField_coord (i : Fin n) : W.eulerField (W.coord i) = W.weight i • W.coord i := by
  simp [eulerField_apply, W.der_coord]

include W in
/-- Constants have no derivatives. -/
theorem der_algebraMap (i : Fin n) (a : A) : Φ.der i (algebraMap A R a) = 0 := by
  refine Φ.coeff_injective ?_
  have := Φ.op_coeff i (algebraMap A R a)
  rwa [W.coeff_algebraMap, ← Algebra.commutes, left_eq_add, ← map_zero Φ.coeff] at this

theorem eulerField_algebraMap (a : A) : W.eulerField (algebraMap A R a) = 0 := by
  simp [eulerField_apply, W.der_algebraMap]

theorem eulerField_mul {x y : R} {l m : ℤ} (hx : W.eulerField x = l • x)
    (hy : W.eulerField y = m • y) : W.eulerField (x * y) = (l + m) • (x * y) := by
  rw [Derivation.leibniz, hx, hy, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm,
    mul_comm y, add_smul, add_comm]

theorem eulerField_der (l : Fin n) (r : R) :
    W.eulerField (Φ.der l r) = Φ.der l (W.eulerField r) - W.weight l • Φ.der l r := by
  rw [eulerField_apply, eulerField_apply, map_sum, eq_sub_iff_add_eq]
  simp only [map_zsmul, Derivation.leibniz, smul_eq_mul, W.der_coord, smul_add, Φ.der_comm l,
    Finset.sum_add_distrib]
  simp

/-- Functions that are homogeneous of a given weight. -/
def homogeneous (m : ℤ) : AddSubgroup R where
  carrier := {r | W.eulerField r = m • r}
  add_mem' {r r'} h h' := by rw [Set.mem_ofPred_eq, map_add, h, h', smul_add]
  zero_mem' := by simp
  neg_mem' {r} h := by rw [Set.mem_ofPred_eq, map_neg, h, smul_neg]

theorem exists_eq_sum_homogeneous {r : R} (h : r ∈ ⨆ m, W.homogeneous m) :
    ∃ c : ℤ →₀ R, (∀ m, W.eulerField (c m) = m • c m) ∧ c.sum (fun _ x ↦ x) = r := by
  induction h using AddSubgroup.iSup_induction' with
  | hp m r hr => exact ⟨.single m r, fun l ↦ by
      obtain rfl | hl := eq_or_ne m l
      · simpa using show W.eulerField r = m • r from hr
      · simp [hl], by simp⟩
  | h1 => exact ⟨0, by simp, by simp⟩
  | hadd x y _ _ hx hy =>
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    exact ⟨c + d, fun m ↦ by simp [hc, hd], Finsupp.sum_add_index' (by simp) (by simp)⟩

/-- **Functions of weight at most zero** that vanish at the origin lie in the ideal of the
coordinates of weight at most zero. -/
theorem mem_span_coord [Algebra ℚ R] {w : ℤ} (hw : w ≤ 0) {r : R} (hr : W.eulerField r = w • r)
    (h : r ∈ Ideal.span (Set.range W.coord)) :
    r ∈ Ideal.span (W.coord '' {i | W.weight i ≤ 0}) := by
  let I := Ideal.span (W.coord '' {i | W.weight i ≤ 0})
  let E : Module.End ℚ R := W.eulerField.toLinearMap.toAddMonoidHom.toRatLinearMap
  have hE : I.restrictScalars ℚ ≤ (I.restrictScalars ℚ).comap E := fun x hx ↦ by
    refine Submodule.span_induction (p := fun x _ ↦ W.eulerField x ∈ I) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy) (fun a x hx h ↦ ?_) hx
    · rintro _ ⟨i, hi, rfl⟩
      rw [eulerField_coord]
      exact zsmul_mem (show W.coord i ∈ I from Ideal.subset_span ⟨i, hi, rfl⟩) _
    · rw [smul_eq_mul, Derivation.leibniz]
      exact add_mem (I.mul_mem_left _ h) (I.mul_mem_right _ hx)
  let F : Module.End ℚ (R ⧸ I.restrictScalars ℚ) := Submodule.mapQ _ _ E hE
  let S := ⨆ μ : ℚ, ⨆ _ : 0 < μ, F.eigenspace μ
  let N : Submodule ℚ R := S.comap (I.restrictScalars ℚ).mkQ
  have hF {x : R} {m : ℤ} (hx : W.eulerField x = m • x) :
      (I.restrictScalars ℚ).mkQ x ∈ F.eigenspace (m : ℚ) := by
    rw [Module.End.mem_eigenspace_iff]
    refine (congrArg (I.restrictScalars ℚ).mkQ hx).trans ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  have hI {x : R} (hx : x ∈ I) : x ∈ N := by
    have h0 : (I.restrictScalars ℚ).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx
    show (I.restrictScalars ℚ).mkQ x ∈ S
    rw [h0]
    exact zero_mem _
  have hN {x : R} {m : ℤ} (hm : 0 < m) (hx : W.eulerField x = m • x) : x ∈ N :=
    Submodule.mem_iSup_of_mem (m : ℚ) (Submodule.mem_iSup_of_mem (by exact_mod_cast hm) (hF hx))
  have hrN : r ∈ N := by
    obtain ⟨b, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h
    refine sum_mem fun i _ ↦ ?_
    obtain hi | hi := le_or_gt (W.weight i) 0
    · exact hI (I.mul_mem_left _ (Ideal.subset_span ⟨i, hi, rfl⟩))
    obtain ⟨g, hg, hb⟩ := W.exists_sub_mem (b i)
    rw [← sub_add_cancel (b i) g, add_mul]
    refine add_mem (hI (I.mul_mem_right _ hb)) ?_
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hg
    suffices ∀ a : A, a • g * W.coord i ∈ N by simpa using this 1
    refine Submodule.span_induction (p := fun g _ ↦ ∀ a : A, a • g * W.coord i ∈ N)
      (fun y hy a ↦ ?_) (by simp)
      (fun x y _ _ hx hy a ↦ by rw [smul_add, add_mul]; exact add_mem (hx a) (hy a))
      (fun a x _ h a' ↦ by rw [smul_smul]; exact h _) hg
    obtain ⟨m, hm, hy⟩ : ∃ m : ℤ, 0 ≤ m ∧ W.eulerField y = m • y := by
      induction hy using Submonoid.closure_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        exact ⟨_, le_of_lt hi, W.eulerField_coord i⟩
      | one => exact ⟨0, le_rfl, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨l, hl, hx⟩ := hx
        obtain ⟨m, hm, hy⟩ := hy
        exact ⟨l + m, add_nonneg hl hm, W.eulerField_mul hx hy⟩
    refine hN (m := 0 + m + W.weight i) (by omega) ?_
    rw [Algebra.smul_def]
    exact W.eulerField_mul (W.eulerField_mul (by simp [W.eulerField_algebraMap]) hy)
      (W.eulerField_coord i)
  have hS : S ≤ ⨆ (μ) (_ : μ ≠ (w : ℚ)), F.eigenspace μ :=
    iSup_mono fun μ ↦ iSup_const_mono fun hμ ↦ by
      rintro rfl
      exact absurd (by exact_mod_cast hμ : 0 < w) (not_lt.2 hw)
  exact (Submodule.Quotient.mk_eq_zero (I.restrictScalars ℚ)).1 <|
    Submodule.disjoint_def.1 (F.eigenspaces_iSupIndep (w : ℚ)) _ (hF hr) (hS hrN)

/-- Functions in the ideal of the coordinates of weight at most zero. -/
theorem exists_eq_sum {r : R} (h : r ∈ Ideal.span (W.coord '' {i | W.weight i ≤ 0})) :
    ∃ b : Fin n → R, r = ∑ i with W.weight i ≤ 0, b i * W.coord i := by
  refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ h
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨Pi.single i 1, by
      simp [Pi.single_apply, Finset.sum_ite_eq', show W.weight i ≤ 0 from hi]⟩
  · rintro _ _ _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
    exact ⟨b + c, by simp [add_mul, Finset.sum_add_distrib]⟩
  · rintro a _ _ ⟨b, rfl⟩
    exact ⟨a • b, by simp [Finset.mul_sum, mul_assoc]⟩

/-- **Coordinates that vanish near the origin** where the symbols of homogeneous fields and of the
other operators do. -/
theorem symbol_mem_of_homogeneous [Algebra ℚ R] {J : Finset (Fin n)} (hJ : ∀ j ∈ J, W.weight j ≤ 0)
    {t : Fin n → Fin n → R}
    (hE : ∀ j ∈ J, ∀ i, W.eulerField (t j i) = (W.weight i + W.weight j - 1) • t j i)
    (h₀ : ∀ j ∈ J, ∀ i, t j i ∈ Ideal.span (Set.range W.coord))
    (h₁ : ∀ j ∈ J, ∀ l ∈ J, ∑ i, algebraMap A R (W.value i) * Φ.der l (t j i) -
      (if j = l then 1 else 0) ∈ Ideal.span (Set.range W.coord))
    {P : Ideal (MvPolynomial (Fin n) R)} [P.IsPrime] (hv : ∀ j ∈ J, ∑ i, C (t j i) * X i ∈ P)
    (hP : P ⊔ W.origin ≠ ⊤) (h : ∀ i ∉ J, W.symbol i ∈ P) : ∀ j ∈ J, W.symbol j ∈ P := by
  have h₂ (j) (hj : j ∈ J) : ∑ i, algebraMap A R (W.value i) * t j i ∈
      Ideal.span (W.coord '' {i | W.weight i ≤ 0}) := by
    refine W.mem_span_coord (hJ j hj) ?_ (sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (h₀ j hj i))
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : W.weight i = 1
    · rw [W.eulerField_mul (l := 0) (by simp [eulerField_algebraMap]) (hE j hj i), hi]
      simp
    · simp [W.value_eq_zero i hi]
  have h₃ (j) (hj : j ∈ J) (i) (hi : W.weight i ≤ 0) : t j i ∈
      Ideal.span (W.coord '' {i | W.weight i ≤ 0}) :=
    W.mem_span_coord (by have := hJ j hj; omega) (hE j hj i) (h₀ j hj i)
  choose! b hb using fun j hj ↦ W.exists_eq_sum (h₂ j hj)
  choose! c hc using fun j hj i hi ↦ W.exists_eq_sum (h₃ j hj i hi)
  let M : Matrix J J (MvPolynomial (Fin n) R) := fun j l ↦
    C (b j l) + ∑ i with W.weight i ≤ 0, C (c j i l) * X i
  let O := Ideal.span (Set.range W.symbol ∪ Set.range W.partnerSymbol)
  have hO {r : R} (hr : r ∈ Ideal.span (Set.range W.coord)) : C r ∈ O := by
    have : Ideal.span (Set.range W.coord) ≤ O.comap (C : R →+* MvPolynomial (Fin n) R) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : 0 < W.weight i
      · exact Ideal.subset_span (Or.inr ⟨i, if_pos hi⟩)
      · exact Ideal.subset_span (Or.inl ⟨i, if_neg hi⟩)
    exact this hr
  have hdet : M.det - 1 ∈ O := by
    have : (Ideal.Quotient.mk O).mapMatrix M = 1 := by
      ext ⟨j, hj⟩ ⟨l, hl⟩
      have h₄ : ∑ i, algebraMap A R (W.value i) * Φ.der l (t j i) =
          b j l + ∑ m with W.weight m ≤ 0, W.coord m * Φ.der l (b j m) := by
        have := congrArg (Φ.der l) (hb j hj)
        simpa [W.der_algebraMap, W.der_coord, Finset.sum_add_distrib, hJ l hl] using this
      have h₅ : b j l - (if j = l then 1 else 0) ∈ Ideal.span (Set.range W.coord) := by
        have := h₁ j hj l hl
        rw [h₄, add_sub_right_comm] at this
        exact (Ideal.add_mem_iff_left (Ideal.span (Set.range W.coord)) (sum_mem fun m _ ↦
          Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨m, rfl⟩))).1 this
      have h₆ (i) (hi : W.weight i ≤ 0) : X i ∈ O :=
        Ideal.subset_span (Or.inr ⟨i, if_neg (not_lt.2 hi)⟩)
      have h₇ : M ⟨j, hj⟩ ⟨l, hl⟩ - C (if j = l then 1 else 0) ∈ O := by
        rw [add_sub_right_comm, ← C_sub]
        exact add_mem (hO h₅) (sum_mem fun i hi ↦
          O.mul_mem_left _ (h₆ i (Finset.mem_filter.1 hi).2))
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
      refine (Ideal.Quotient.eq.2 h₇).trans ?_
      by_cases hjl : j = l <;> simp [hjl]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, RingHom.map_det, this, Matrix.det_one, map_one,
      sub_self]
  by_contra! hjP
  obtain ⟨l, hl, hlP⟩ := hjP
  have hdetP : M.det ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun j ↦ Ideal.Quotient.mk P (C (W.coord j)), fun h ↦ hlP ?_, funext fun ⟨j, hj⟩ ↦ ?_⟩
    · have := congrFun h ⟨l, hl⟩
      rw [symbol, if_neg (not_lt.2 (hJ l hl))]
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    · have hX (i) (hi : 0 < W.weight i) : Ideal.Quotient.mk P (X i) =
          Ideal.Quotient.mk P (C (algebraMap A R (W.value i))) := by
        have := h i fun hi' ↦ not_lt.2 (hJ i hi') hi
        rw [symbol, if_pos hi] at this
        exact Ideal.Quotient.eq.2 this
      have hx (i) (hi : W.weight i ≤ 0) (hi' : i ∉ J) :
          Ideal.Quotient.mk P (C (W.coord i)) = 0 := by
        have := h i hi'
        rw [symbol, if_neg (not_lt.2 hi)] at this
        exact Ideal.Quotient.eq_zero_iff_mem.2 this
      let m (l : Fin n) := C (b j l) + ∑ i with W.weight i ≤ 0, C (c j i l) * X i
      have h₄ : ∑ l : J, Ideal.Quotient.mk P (m l) * Ideal.Quotient.mk P (C (W.coord l)) =
          ∑ l with W.weight l ≤ 0,
            Ideal.Quotient.mk P (m l) * Ideal.Quotient.mk P (C (W.coord l)) := by
        rw [Finset.sum_coe_sort J fun l ↦
          Ideal.Quotient.mk P (m l) * Ideal.Quotient.mk P (C (W.coord l))]
        refine Finset.sum_subset (fun l hl ↦ by simpa using hJ l hl) fun l hl hl' ↦ ?_
        rw [hx l (Finset.mem_filter.1 hl).2 hl', mul_zero]
      have h₅ : ∑ l with W.weight l ≤ 0, m l * C (W.coord l) =
          C (∑ i, algebraMap A R (W.value i) * t j i) +
            ∑ i with W.weight i ≤ 0, C (t j i) * X i := by
        have h₆ : ∑ i with W.weight i ≤ 0, C (t j i) * X i = ∑ i with W.weight i ≤ 0,
            C (∑ l with W.weight l ≤ 0, c j i l * W.coord l) * (X i : MvPolynomial (Fin n) R) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hc j hj i (Finset.mem_filter.1 hi).2]
        rw [hb j hj, h₆]
        simp only [m, add_mul, Finset.sum_add_distrib, Finset.sum_mul, map_sum, map_mul]
        rw [Finset.sum_comm (s := Finset.univ.filter fun i ↦ W.weight i ≤ 0)]
        simp only [mul_right_comm]
      refine h₄.trans ?_
      simp only [← map_mul, ← map_sum]
      rw [h₅, map_add, Pi.zero_apply, ← Ideal.Quotient.eq_zero_iff_mem.2 (hv j hj),
        ← Finset.sum_filter_not_add_sum_filter Finset.univ (fun i ↦ W.weight i ≤ 0)
          fun i ↦ C (t j i) * X i, map_add, add_left_inj]
      simp only [map_sum, map_mul]
      rw [← Finset.sum_filter_of_ne (p := fun i ↦ ¬W.weight i ≤ 0) fun i _ hi ↦ ?_]
      · exact Finset.sum_congr rfl fun i hi ↦ by
          rw [hX i (not_le.1 (Finset.mem_filter.1 hi).2), mul_comm]
      · exact fun hi' ↦ hi (by simp [W.value_eq_zero i (by omega)])
  refine hP ((Ideal.eq_top_iff_one _).2 ?_)
  rw [← sub_sub_cancel M.det 1]
  exact sub_mem (Ideal.mem_sup_left hdetP) (Ideal.mem_sup_right hdet)

variable {W} {M : Type*} [AddCommGroup M] [Module D M] [Algebra ℚ R] [Module ℚ M]

/-- **The symbol of the Euler operator** vanishes on the characteristic variety of a module that its
eigenvectors span. -/
theorem sum_weight_mem (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤)
    {P : PrimeSpectrum (MvPolynomial (Fin n) R)} (hP : P ∈ Φ.characteristicPrimes M) :
    ∑ i, C (W.weight i • W.coord i) * X i ∈ P.asIdeal := by
  have h₁ : Φ.nf (∑ i, C (W.weight i • W.coord i) * X i) = W.euler := by
    simp only [map_sum, Φ.nf_C_mul, Φ.nf_X, map_zsmul, smul_mul_assoc]
    rfl
  have h₂ : (∑ i, C (W.weight i • W.coord i) * X i : MvPolynomial (Fin n) R).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X R i).C_mul _
  have h₃ : ∀ x : M, ∃ N : Submodule ℚ M, N.FG ∧ ∀ i : ℕ, W.euler ^ i • x ∈ N := fun x ↦ by
    have hx : x ∈ ⨆ μ, (W.eulerEnd M).eigenspace μ := hE ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem μ x hx =>
      refine ⟨ℚ ∙ x, Submodule.fg_span_singleton x, fun i ↦ Submodule.mem_span_singleton.2
        ⟨μ ^ i, ?_⟩⟩
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', pow_succ', mul_smul, mul_smul, ← ih]
        exact (W.mem_eigenspace.1 (Submodule.smul_mem _ _ hx)).symm
    | zero => exact ⟨⊥, Submodule.fg_bot, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, hN, hx⟩ := hx
      obtain ⟨N', hN', hy⟩ := hy
      exact ⟨N ⊔ N', hN.sup hN', fun i ↦ by
        rw [smul_add]
        exact Submodule.add_mem_sup (hx i) (hy i)⟩
  have h₄ : W.euler ∈ Φ.orderLT 2 := by
    have := Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT h₂)
    rwa [h₁] at this
  have h₅ (a : ℚ) (x : M) : a • x = Φ.coeff (algebraMap ℚ R a) • x := by
    have := map_rat_smul (((smulAddHom D M).flip x).comp
      (Φ.coeff.comp (algebraMap ℚ R)).toAddMonoidHom) a 1
    simpa using this.symm
  have := symbol_mem_of_mem_characteristicPrimes (algebraMap ℚ R) h₅ hP (d := 0) h₄ h₃
  rwa [← h₁, zero_add, Φ.symbol_nf h₂] at this

variable [IsNoetherianRing R]

/-- **Homogeneous components of a field** whose symbol vanishes on the characteristic variety. -/
theorem sum_component_mem (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) {t : ℤ → Fin n → R}
    (ht : ∀ m i, W.eulerField (t m i) = (m + W.weight i) • t m i) {s : Finset ℤ}
    (h : ∀ P ∈ Φ.characteristicPrimes M, ∑ i, C (∑ m ∈ s, t m i) * X i ∈ P.asIdeal) {m : ℤ}
    (hm : m ∈ s) : ∀ P ∈ Φ.characteristicPrimes M, ∑ i, C (t m i) * X i ∈ P.asIdeal := by
  rintro P ⟨N, G, hG, hP⟩
  obtain ⟨p, hp, hpP⟩ := Ideal.exists_minimalPrimes_le hP
  have hpM : (⟨p, hp.1.1⟩ : PrimeSpectrum _) ∈ Φ.characteristicPrimes M := ⟨N, G, hG, hp.1.2⟩
  let ε : MvPolynomial (Fin n) R := ∑ i, C (W.weight i • W.coord i) * X i
  have hb (t : Fin n → R) (m : ℤ) (ht : ∀ i, W.eulerField (t i) = (m + W.weight i) • t i) :
      poissonBracket Φ.der ε (∑ i, C (t i) * X i) = m • ∑ i, C (t i) * X i := by
    have hp (i) : pderiv i ε = C (W.weight i • W.coord i) := by
      simp [ε, Pi.single_apply]
    have hd (i) : coeffDerivation (Φ.der i) ε = W.weight i • X i := by
      simp [ε, W.der_coord, mul_comm]
    have hC (r : R) : poissonBracket Φ.der ε (C r) = C (W.eulerField r) := by
      rw [poissonBracket_C_right, eulerField_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hp, ← map_mul, mul_comm, smul_mul_assoc]
    refine (map_sum (AddMonoidHom.mk' (poissonBracket Φ.der ε) (poissonBracket_add_right _ _)) _
      _).trans ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    show poissonBracket Φ.der ε (C (t i) * X i) = _
    rw [poissonBracket_mul_right, hC, poissonBracket_X_right, hd, ht, map_zsmul, add_smul]
    simp only [smul_mul_assoc, mul_neg, mul_smul_comm, add_mul]
    abel
  refine hpP (mem_of_sum_mem (U := p.restrictScalars ℚ)
    (E := AddMonoidHom.mk' (poissonBracket Φ.der ε) (poissonBracket_add_right _ _))
    (fun x hx ↦ hG.poissonBracket_mem hp (sum_weight_mem hE hpM) hx) Function.injective_id
    (x := fun m ↦ ∑ i, C (t m i) * X i) (fun m ↦ hb _ m (ht m)) (s := s) ?_ m hm)
  have := h _ hpM
  simp only [map_sum, Finset.sum_mul] at this
  rwa [Finset.sum_comm] at this

/-- **Coordinates that vanish near the origin** on the characteristic variety, where the symbols of
the other operators do: those dual to the linear parts of fields whose symbols vanish there. -/
theorem symbol_mem_of_fields (hR : ⨆ m, W.homogeneous m = ⊤)
    (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤) {J : Finset (Fin n)}
    (hJ : ∀ j ∈ J, W.weight j ≤ 0) (t : Fin n → Fin n → R)
    (ht : ∀ j ∈ J, ∀ P ∈ Φ.characteristicPrimes M, ∑ i, C (t j i) * X i ∈ P.asIdeal)
    (h₀ : ∀ j ∈ J, ∀ i, t j i ∈ Ideal.span (Set.range W.coord))
    (h₁ : ∀ j ∈ J, ∀ l ∈ J, ∑ i, algebraMap A R (W.value i) * Φ.der l (t j i) -
      (if j = l then 1 else 0) ∈ Ideal.span (Set.range W.coord))
    {P : PrimeSpectrum (MvPolynomial (Fin n) R)} (hP : P ∈ Φ.characteristicPrimes M)
    (hP₀ : P.asIdeal ⊔ W.origin ≠ ⊤) (hu : ∀ i ∉ J, W.symbol i ∈ P.asIdeal) :
    ∀ j ∈ J, W.symbol j ∈ P.asIdeal := by
  let I := Ideal.span (Set.range W.coord)
  have hI : ∀ x ∈ I.restrictScalars ℚ, W.eulerField.toLinearMap.toAddMonoidHom x ∈
      I.restrictScalars ℚ := fun x hx ↦ by
    refine Submodule.span_induction (p := fun x _ ↦ W.eulerField x ∈ I) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy) (fun a x hx h ↦ ?_) hx
    · rintro _ ⟨i, rfl⟩
      rw [eulerField_coord]
      exact zsmul_mem (show W.coord i ∈ I from Ideal.subset_span ⟨i, rfl⟩) _
    · rw [smul_eq_mul, Derivation.leibniz]
      exact add_mem (I.mul_mem_left _ h) (I.mul_mem_right _ hx)
  choose c hc hct using fun j i ↦ W.exists_eq_sum_homogeneous
    (show t j i ∈ _ from hR ▸ AddSubgroup.mem_top _)
  let s : Finset ℤ := (Finset.univ.image fun j ↦ W.weight j - 1) ∪
    Finset.univ.biUnion fun p : Fin n × Fin n ↦ (c p.1 p.2).support.image (· - W.weight p.2)
  have hs (j i) : ∑ m ∈ s, c j i (m + W.weight i) = t j i := by
    have h₂ : (c j i).support ⊆ s.image (· + W.weight i) := fun m hm ↦
      Finset.mem_image.2 ⟨m - W.weight i, Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨(j, i), Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩), by simp⟩
    rw [← hct, Finsupp.sum_of_support_subset _ h₂ _ (by simp), Finset.sum_image (by simp)]
  have hj (j) : W.weight j - 1 ∈ s :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  intro j hj'
  refine W.symbol_mem_of_homogeneous hJ (t := fun j i ↦ c j i (W.weight j - 1 + W.weight i))
    (fun j _ i ↦ ?_) (fun j hj' i ↦ ?_) (fun j hj' l hl ↦ ?_) (fun j hj' ↦ ?_) hP₀ hu j hj'
  · rw [hc]
    congr 1
    ring
  · refine mem_of_sum_mem hI (μ := (· + W.weight i)) (add_left_injective _)
      (x := fun m ↦ c j i (m + W.weight i)) (fun m ↦ hc _ _ _) (s := s) ?_ _ (hj j)
    rw [hs]
    exact h₀ j hj' i
  · let y (m : ℤ) := ∑ i, algebraMap A R (W.value i) * Φ.der l (c j i (m + W.weight i)) -
      (if j = l ∧ m = W.weight j - 1 then 1 else 0)
    have hy (m : ℤ) : W.eulerField (y m) = (m + (1 - W.weight l)) • y m := by
      rw [map_sub, map_sum, smul_sub, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : W.weight i = 1
        · rw [W.eulerField_mul (l := 0) (m := m + (1 - W.weight l))
            (by simp [eulerField_algebraMap]), zero_add]
          rw [eulerField_der, hc, map_zsmul, hi, ← sub_smul]
          congr 1
          ring
        · simp [W.value_eq_zero i hi]
      · split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          simp
        · simp
    have := mem_of_sum_mem hI (μ := (· + (1 - W.weight l))) (add_left_injective _) hy (s := s) ?_ _
      (hj j)
    · simpa [y] using this
    · rw [Finset.sum_sub_distrib, Finset.sum_comm]
      simp only [← Finset.mul_sum, ← map_sum, hs]
      by_cases h : j = l
      · simpa [I, h, hj l] using h₁ j hj' l hl
      · simpa [I, h] using h₁ j hj' l hl
  · refine sum_component_mem hE (t := fun m i ↦ c j i (m + W.weight i)) (fun m i ↦ hc _ _ _)
      (s := s) ?_ (hj j) P hP
    simp only [hs]
    exact ht j hj'

end DifferentialFrame.WeightedCoordinates

end
