/-
The Hodge–de Rham operator on forms of all degrees.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.ExteriorDerivative
import Canon.Lemmas.Manifold.DifferentialForm.Linear

/-!
# The Hodge–de Rham operator

The codifferential of a form of degree `j + 1` in dimension `n` is `(-1) ^ (n * j + 1)` times the
star of the derivative of the star. In a positive orthonormal frame the sum of the derivative and
the codifferential of forms of all degrees is a first order system whose symbol is Clifford
multiplication by the frame, so it is of Dirac type.

## Main definitions

* `Manifold.codiff g o j`: the codifferential from degree `j + 1` to degree `j`.
* `Manifold.totalCodiff g o`: the codifferential of forms of all degrees.
* `Manifold.totalOperator g o`: the sum `d + δ` on smooth forms of all degrees.

## Main results

* `Manifold.IsSmoothForm.hodgeStar`: the star of a smooth form is smooth.
* `Manifold.IsPosOrthoFrame.pointCoeff_totalCodiff`: the codifferential in any positive frame.
* `Manifold.reading_totalCodiff`: the codifferential in a frame.
* `Manifold.reading_totalOperator`: the sum in a frame.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M)

/-- The star of forms of all degrees. -/
def totalStar (s : ∀ x : M, FormsAt n x) (x : M) : FormsAt n x := pointStar g o x (s x)

/-- The codifferential from forms of degree `j + 1` to forms of degree `j`. -/
def codiff (j : ℕ) (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ) :
    (x : M) → TangentSpace (𝓡 n) x [⋀^Fin j]→L[ℝ] ℝ :=
  (-1 : ℝ) ^ (n * j + 1) • hodgeStar g o j (extDeriv (𝓡 n) (hodgeStar g o (n - (j + 1)) η))

/-- The codifferential of forms of all degrees. -/
def totalCodiff (s : ∀ x : M, FormsAt n x) (x : M) : FormsAt n x :=
  fun q => codiff g o q (fun y => s y (q + 1)) x

variable {g o}

/-- The Hodge star vanishes unless the degrees add up to the dimension. -/
theorem hodgeStar_eq_zero_of_ne {k l : ℕ} (h : l + k ≠ n)
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) : hodgeStar g o l η = 0 := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace (𝓡 n) x) = finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  show (o.toFun x).hodgeStar l (η x) = 0
  simp [Orientation.hodgeStar, h]

/-- The codifferential vanishes from the degrees above the dimension. -/
theorem totalCodiff_of_le (s : ∀ x : M, FormsAt n x) (x : M) {q : ℕ} (h : n ≤ q) :
    totalCodiff g o s x q = 0 := by
  simp only [totalCodiff, codiff, Pi.smul_apply,
    hodgeStar_eq_zero_of_ne (g := g) (o := o) (show q + (n - (q + 1) + 1) ≠ n by omega)]
  exact smul_zero _

/-- The codifferential of all degrees is the signed conjugate of the derivative by the star. -/
theorem totalCodiff_eq_pointStar (s : ∀ x : M, FormsAt n x) (x : M) {q : ℕ} (h : q < n) :
    totalCodiff g o s x q =
      (-1 : ℝ) ^ (n * q + 1) • pointStar g o x (totalD (totalStar g o s) x) q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = q + 1 + m := ⟨n - (q + 1), by omega⟩
  have h1 : q + 1 + m - q = m + 1 := by omega
  have h2 : q + 1 + m - m = q + 1 := by omega
  have h3 : q + 1 + m - (q + 1) = m := by omega
  unfold totalCodiff codiff pointStar
  rw [h1, h3, totalD]
  unfold totalStar pointStar
  rw [h2]
  rfl

variable [NeZero n]

/-- The star of forms of all degrees in a frame. -/
theorem reading_totalStar (s : ∀ x : M, FormsAt n x) (c : M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    (formCharts g o).reading c (totalStar g o s) z =
      FormCoeff.star ((formCharts g o).reading c s z) :=
  (isPosOrthoFrame_positiveFrameMap ((extChartAt (𝓡 n) c).map_target hz)).formCoeff_pointStar _

/-- The star of smooth forms of all degrees is smooth. -/
theorem isSmoothForm_totalStar {s : ∀ x : M, FormsAt n x}
    (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q) :
    ∀ q, IsSmoothForm (𝓡 n) fun x => totalStar g o s x q :=
  (mem_sections_formCharts_iff g o _).1 ⟨fun _ => Submodule.mem_top, fun c =>
    (FormCoeff.star.contDiff.comp_contDiffOn (((mem_sections_formCharts_iff g o s).2 hs).2 c)).congr
      fun _ hz => reading_totalStar s c hz⟩

/-- **The Hodge star of a smooth form is smooth.** -/
theorem IsSmoothForm.hodgeStar {k : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η) (l : ℕ) :
    IsSmoothForm (𝓡 n) (Manifold.hodgeStar g o l η) := by
  by_cases hlk : l + k = n
  · subst hlk
    set s : ∀ x : M, FormsAt (l + k) x := fun x => Pi.single k (η x)
    have hs : ∀ q, IsSmoothForm (𝓡 (l + k)) fun x => s x q := fun q => by
      rcases eq_or_ne q k with rfl | hq
      · simpa [s] using hη
      · simp only [s, Pi.single_eq_of_ne hq]
        exact isSmoothForm_zero
    have h : (fun x => totalStar g o s x l) = Manifold.hodgeStar g o l η := by
      funext x
      unfold totalStar pointStar
      rw [show l + k - l = k by omega]
      simp only [s, Pi.single_eq_same]
      rfl
    exact h ▸ isSmoothForm_totalStar hs l
  · have h : Manifold.hodgeStar g o l η = 0 := hodgeStar_eq_zero_of_ne hlk η
    rw [h]
    exact isSmoothForm_zero

/-- The codifferential of a smooth form is smooth. -/
theorem IsSmoothForm.codiff {j : ℕ}
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η) :
    IsSmoothForm (𝓡 n) (Manifold.codiff g o j η) :=
  ((hη.hodgeStar (g := g) (o := o) _).extDeriv.hodgeStar _).const_smul _

/-- The derivative in a frame only depends on the function near the point. -/
theorem readingExtDeriv_congr {c : M}
    {u v : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n} {z : EuclideanSpace ℝ (Fin n)}
    (h : u =ᶠ[𝓝 z] v) : readingExtDeriv g o c u z = readingExtDeriv g o c v z := by
  simp only [readingExtDeriv, h.fderiv_eq, h.self_of_nhds]

variable (g o) in
/-- The codifferential on functions that read forms in a frame. -/
def frameCodiff (c : M) (u : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n)
    (z : EuclideanSpace ℝ (Fin n)) : FormCoeff.Coeff n :=
  -FormCoeff.parity (FormCoeff.starInv (readingExtDeriv g o c (fun y => FormCoeff.star (u y)) z))

omit [NeZero n] in
/-- **The codifferential at a point, read in any positive frame.** -/
theorem IsPosOrthoFrame.pointCoeff_totalCodiff {x : M}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x} (hL : IsPosOrthoFrame g o x L)
    (s : ∀ x : M, FormsAt n x) :
    pointCoeff L (totalCodiff g o s x) =
      -FormCoeff.parity (FormCoeff.starInv (pointCoeff L (totalD (totalStar g o s) x))) := by
  refine PiLp.ext fun S => ?_
  set w := totalD (totalStar g o s) x with hw
  rw [PiLp.neg_apply, FormCoeff.parity_apply, FormCoeff.starInv_apply, pointCoeff_apply,
    FormCoeff.formCoeff_apply (k := S.card) rfl]
  rcases (Finset.card_le_univ S).lt_or_eq with hq | hq
  · rw [Fintype.card_fin] at hq
    have h := congrArg (fun u : FormCoeff.Coeff n => u S) (hL.formCoeff_pointStar w)
    simp only [FormCoeff.star_apply] at h
    rw [FormCoeff.formCoeff_apply (k := S.card) rfl] at h
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h ⊢
    rw [totalCodiff_eq_pointStar s x hq, ← hw, ContinuousAlternatingMap.smul_apply, h,
      smul_eq_mul, ← pointCoeff_apply]
    have hsgn : FormCoeff.starSign S =
        (-1) ^ (S.card * (n - S.card)) * FormCoeff.starSign Sᶜ := by
      have h1 := FormCoeff.starSign_mul_starSign_compl S
      rw [Finset.card_compl, Fintype.card_fin] at h1
      rw [← h1, mul_assoc, FormCoeff.starSign_mul_self, mul_one]
    have hpar : ((-1 : ℝ)) ^ (n * S.card + 1) =
        -((-1) ^ S.card * (-1) ^ (S.card * (n - S.card))) := by
      rcases Nat.even_or_odd S.card with he | he
      · rw [pow_succ, (he.mul_left n).neg_one_pow, he.neg_one_pow,
          (he.mul_right _).neg_one_pow]
        ring
      · conv_rhs => rw [pow_mul, he.neg_one_pow]
        rw [pow_succ, mul_comm n, pow_mul, he.neg_one_pow]
        conv_lhs => rw [show n = (n - S.card) + S.card by omega]
        rw [pow_add, he.neg_one_pow]
        ring
    rw [hsgn, hpar]
    ring
  · rw [Fintype.card_fin] at hq
    have hS : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin, hq])
    have hz0 : pointCoeff L w Sᶜ = 0 := by
      rw [pointCoeff_apply, FormCoeff.formCoeff_apply (k := 0) (by rw [hS]; simp), hw, totalD]
      rfl
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, totalCodiff_of_le s x hq.ge, hz0,
      mul_zero, mul_zero, neg_zero]
    rfl

/-- **The codifferential in a frame.** -/
theorem reading_totalCodiff {s : ∀ x : M, FormsAt n x}
    (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q) (c : M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    (formCharts g o).reading c (totalCodiff g o s) z =
      frameCodiff g o c ((formCharts g o).reading c s) z := by
  have hev : (formCharts g o).reading c (totalStar g o s) =ᶠ[𝓝 z] fun y =>
      FormCoeff.star ((formCharts g o).reading c s y) :=
    ((isOpen_extChartAt_target c).eventually_mem hz).mono fun y hy => reading_totalStar s c hy
  rw [frameCodiff, ← readingExtDeriv_congr hev, ← reading_totalD (isSmoothForm_totalStar hs) c hz]
  exact (isPosOrthoFrame_positiveFrameMap
    ((extChartAt (𝓡 n) c).map_target hz)).pointCoeff_totalCodiff s

variable (g o) in
/-- The symbol of the sum of the derivative and the codifferential in a frame. -/
def operatorSymbol (c : M) (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    FormCoeff.Coeff n →L[ℝ] FormCoeff.Coeff n :=
  ∑ k, positiveFrameInChart g o c z (FormCoeff.stdBasis n k) i • FormCoeff.clifford k

variable (g o) in
/-- The term of order zero of the sum in a frame. -/
def operatorZero (c : M) (z : EuclideanSpace ℝ (Fin n)) :
    FormCoeff.Coeff n →L[ℝ] FormCoeff.Coeff n :=
  derivZero g o c z -
    FormCoeff.parity.comp (FormCoeff.starInv.comp ((derivZero g o c z).comp FormCoeff.star))

/-- The symbol is smooth. -/
theorem contDiffOn_operatorSymbol (c : M) (i : Fin n) :
    ContDiffOn ℝ ∞ (operatorSymbol g o c i) (extChartAt (𝓡 n) c).target :=
  ContDiffOn.sum fun k _ => ((contDiffOn_euclidean.1
    ((contDiffOn_positiveFrameInChart c).clm_apply (contDiffOn_const
      (c := FormCoeff.stdBasis n k)))) i).smul contDiffOn_const

/-- The term of order zero is smooth. -/
theorem contDiffOn_operatorZero (c : M) :
    ContDiffOn ℝ ∞ (operatorZero g o c) (extChartAt (𝓡 n) c).target :=
  (contDiffOn_derivZero c).sub (contDiffOn_const.clm_comp (contDiffOn_const.clm_comp
    ((contDiffOn_derivZero c).clm_comp contDiffOn_const)))

/-- The system is the sum of the derivative and the codifferential in the frame. -/
theorem operator_eq (c : M) {u : EuclideanSpace ℝ (Fin n) → FormCoeff.Coeff n}
    {z : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u z) :
    (∑ i, operatorSymbol g o c i z (fderiv ℝ u z (FormCoeff.stdBasis n i))) +
        operatorZero g o c z (u z) =
      readingExtDeriv g o c u z + frameCodiff g o c u z := by
  have hd : fderiv ℝ (fun y => FormCoeff.star (u y)) z = FormCoeff.star.comp (fderiv ℝ u z) :=
    (FormCoeff.star.hasFDerivAt.comp z hu.hasFDerivAt).fderiv
  have hi : ∀ i v, operatorSymbol g o c i z v = derivSymbol g o c i z v -
      FormCoeff.parity (FormCoeff.starInv (derivSymbol g o c i z (FormCoeff.star v))) :=
    fun i v => by
      simp only [operatorSymbol, derivSymbol, sum_apply, smul_apply,
        map_sum, map_smul, FormCoeff.clifford, sub_apply, FormCoeff.contraction_eq, smul_sub,
        Finset.sum_sub_distrib]
  simp only [readingExtDeriv, frameCodiff, hd, hi, operatorZero, sub_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sum, Finset.sum_sub_distrib]
  abel

omit [NeZero n] in
/-- The exterior derivative of all degrees is additive on smooth forms. -/
theorem totalD_add {s t : ∀ x : M, FormsAt n x} (hs : ∀ q, IsSmoothForm (𝓡 n) fun x => s x q)
    (ht : ∀ q, IsSmoothForm (𝓡 n) fun x => t x q) :
    totalD (s + t) = totalD s + totalD t := by
  funext x q
  match q with
  | 0 => exact (add_zero 0).symm
  | j + 1 => exact congrFun (extDeriv_add (hs j) (ht j)) x

omit [NeZero n] in
/-- The exterior derivative of all degrees commutes with scalars. -/
theorem totalD_smul (r : ℝ) (s : ∀ x : M, FormsAt n x) : totalD (r • s) = r • totalD s := by
  funext x q
  match q with
  | 0 => exact (smul_zero r).symm
  | j + 1 => exact congrFun (extDeriv_smul r fun y => s y j) x

/-- The codifferential is additive on smooth forms. -/
theorem codiff_add {j : ℕ} {η ζ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 n) η) (hζ : IsSmoothForm (𝓡 n) ζ) :
    codiff g o j (η + ζ) = codiff g o j η + codiff g o j ζ := by
  rw [codiff, map_add, extDeriv_add (hη.hodgeStar _) (hζ.hodgeStar _), map_add, smul_add]
  rfl

omit [NeZero n] in
/-- The codifferential commutes with scalars. -/
theorem codiff_smul {j : ℕ} (r : ℝ) (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (j + 1)]→L[ℝ] ℝ) :
    codiff g o j (r • η) = r • codiff g o j η := by
  rw [codiff, map_smul, extDeriv_smul, map_smul, smul_comm]
  rfl

variable (g o) in
/-- **The Hodge–de Rham operator** `d + δ` on smooth forms of all degrees. -/
def totalOperator : (formCharts g o).sections →ₗ[ℝ] (formCharts g o).sections where
  toFun s := ⟨totalD s.1 + totalCodiff g o s.1,
    (mem_sections_formCharts_iff g o _).2 fun q =>
      (isSmoothForm_totalD ((mem_sections_formCharts_iff g o _).1 s.2) q).add
        (((mem_sections_formCharts_iff g o _).1 s.2) (q + 1)).codiff⟩
  map_add' s t := Subtype.ext <| by
    have h : totalCodiff g o (s.1 + t.1) = totalCodiff g o s.1 + totalCodiff g o t.1 :=
      funext fun x => funext fun q => congrFun (codiff_add (g := g) (o := o)
        (((mem_sections_formCharts_iff g o _).1 s.2) (q + 1))
        (((mem_sections_formCharts_iff g o _).1 t.2) (q + 1))) x
    simp only [Submodule.coe_add, totalD_add ((mem_sections_formCharts_iff g o _).1 s.2)
      ((mem_sections_formCharts_iff g o _).1 t.2), h]
    abel
  map_smul' r s := Subtype.ext <| by
    have h : totalCodiff g o (r • s.1) = r • totalCodiff g o s.1 :=
      funext fun x => funext fun q => congrFun (codiff_smul (g := g) (o := o) r
        fun y => s.1 y (q + 1)) x
    simp only [SetLike.val_smul, RingHom.id_apply, totalD_smul, h, smul_add]

/-- **The operator in a frame.** -/
theorem reading_totalOperator (c : M) (s : (formCharts g o).sections)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    (formCharts g o).reading c (totalOperator g o s).1 z =
      (∑ i, operatorSymbol g o c i z
        (fderiv ℝ ((formCharts g o).reading c s.1) z (FormCoeff.stdBasis n i))) +
      operatorZero g o c z ((formCharts g o).reading c s.1 z) := by
  have hs := (mem_sections_formCharts_iff g o _).1 s.2
  rw [operator_eq c ((s.2.2 c).differentiableOn (by simp) |>.differentiableAt
    ((isOpen_extChartAt_target c).mem_nhds hz)), ← reading_totalD hs c hz,
    ← reading_totalCodiff hs c hz]
  exact map_add _ _ _

end Manifold

end
