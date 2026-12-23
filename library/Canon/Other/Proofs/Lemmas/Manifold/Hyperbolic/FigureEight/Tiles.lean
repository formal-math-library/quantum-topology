import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Group

/-!
# Two regular ideal tetrahedra for the figure-eight group

Two ideal tetrahedra with cusps in `ℤ[ω]` are given by barycentric weights: a point is the class
of a positive combination of the null Hermitian forms of the four cusps. On each tetrahedron a
positive definite quadratic form on `ℤ[ω]²` takes the value one exactly at the four cusps and is
larger elsewhere. Hence the weights of a point do not depend on the translate containing it, and
translates of the two tetrahedra by Riley's group cover hyperbolic space.
-/

noncomputable section

open Matrix
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- The cusps of the two tetrahedra as column vectors: `∞, 0, 1, 1 + ω` and `∞, 0, 1 + ω, ω`. -/
def vertex : Fin 2 → Fin 4 → Fin 2 → EisensteinInt :=
  ![![![1, 0], ![0, 1], ![1, 1], ![⟨1, 1⟩, 1]], ![![1, 0], ![0, 1], ![⟨1, 1⟩, 1], ![⟨0, 1⟩, 1]]]

/-- The null Hermitian form `v vᴴ` of a vector over the Eisenstein integers. -/
def nullForm (v : Fin 2 → EisensteinInt) : Matrix (Fin 2) (Fin 2) ℂ :=
  vecMulVec (toComplex ∘ v) (star (toComplex ∘ v))

/-- The entries of a null form. -/
theorem nullForm_apply (v : Fin 2 → EisensteinInt) (a b : Fin 2) :
    nullForm v a b = toComplex (v a) * conj (toComplex (v b)) := rfl

/-- Matrices act on null forms by congruence. -/
theorem nullForm_mulVec (g : SL(2, EisensteinInt)) (v : Fin 2 → EisensteinInt) :
    nullForm ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ v) =
      (toSL g : Matrix (Fin 2) (Fin 2) ℂ) * nullForm v * (toSL g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have h : toComplex ∘ ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ v) =
      (toSL g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (toComplex ∘ v) := by
    funext a
    fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, toSL_apply]
  rw [nullForm, nullForm, h, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-- Unit multiples have the same null form. -/
theorem nullForm_units_smul {u : EisensteinInt} (hu : u ∈ units) (v : Fin 2 → EisensteinInt) :
    nullForm (u • v) = nullForm v := by
  have hn : norm u = 1 := by
    have key : ∀ u ∈ units, norm u = 1 := by decide +kernel
    exact key u hu
  ext a b
  have hsq : toComplex u * conj (toComplex u) = 1 := by
    rw [Complex.mul_conj, normSq_toComplex, hn]; simp
  simp only [nullForm_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  linear_combination (toComplex (v a) * conj (toComplex (v b))) * hsq

/-- The linear function on Hermitian forms that is one on the four cusp forms of a tetrahedron. -/
def level (i : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (M 0 0).re + (M 1 1).re + ![-(M 0 1).re - (M 0 1).im / √3, -(2 * (M 0 1).im / √3)] i

/-- The level is additive. -/
theorem level_add (i : Fin 2) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    level i (M + N) = level i M + level i N := by
  fin_cases i <;> simp [level] <;> ring

/-- The level is homogeneous. -/
theorem level_smul (i : Fin 2) (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    level i (c • M) = c * level i M := by
  fin_cases i <;> simp [level] <;> ring

/-- The quadratic form on `ℤ[ω]²` whose minimal vectors are the cusps of a tetrahedron. -/
def tileNorm (i : Fin 2) (v : Fin 2 → EisensteinInt) : ℤ :=
  norm (v 0) + norm (v 1) +
    ![-(v 0).re * (v 1).re - (v 0).im * (v 1).im + (v 0).re * (v 1).im,
      -(v 0).im * (v 1).re + (v 0).re * (v 1).im] i

/-- The level of a null form is the quadratic form. -/
theorem level_nullForm (i : Fin 2) (v : Fin 2 → EisensteinInt) :
    level i (nullForm v) = tileNorm i v := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  have hn : ∀ a, (nullForm v a a).re = norm (v a) := fun a => by
    rw [nullForm_apply, Complex.mul_conj, normSq_toComplex, Complex.ofReal_re]
  rw [level, hn, hn, tileNorm]
  fin_cases i
  · simp [nullForm_apply, toComplex_re, toComplex_im]
    field_simp
    linear_combination ((v 0).im * (v 1).im : ℝ) * (-1) * h3
  · simp [nullForm_apply, toComplex_re, toComplex_im]
    field_simp
    ring

/-- The quadratic form bounds each coordinate. -/
theorem sq_coord_le_tileNorm (i : Fin 2) (v : Fin 2 → EisensteinInt) :
    (v 0).re ^ 2 ≤ 2 * tileNorm i v ∧ (v 0).im ^ 2 ≤ 2 * tileNorm i v ∧
      (v 1).re ^ 2 ≤ 2 * tileNorm i v ∧ (v 1).im ^ 2 ≤ 2 * tileNorm i v := by
  set p := (v 0).re with hp
  set q := (v 0).im with hq
  set r := (v 1).re with hr
  set s := (v 1).im with hs
  fin_cases i <;> simp [tileNorm, EisensteinInt.norm, ← hp, ← hq, ← hr, ← hs] <;>
    refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (-p + 2 * q - s), sq_nonneg (-p + 2 * r - s), sq_nonneg s]
  · nlinarith [sq_nonneg (2 * p - q - r + s), sq_nonneg (-q + 3 * r - s), sq_nonneg (-q + 2 * s)]
  · nlinarith [sq_nonneg (2 * p - q - r + s), sq_nonneg (3 * q - r - s), sq_nonneg (-r + 2 * s)]
  · nlinarith [sq_nonneg (2 * p - q - r + s), sq_nonneg (3 * q - r - s), sq_nonneg (2 * r - s)]
  · nlinarith [sq_nonneg (-p + 2 * q - r), sq_nonneg (-p + 3 * r - 2 * s), sq_nonneg (p + 2 * s)]
  · nlinarith [sq_nonneg (2 * p - q + s), sq_nonneg (-q + 2 * r - s), sq_nonneg s]
  · nlinarith [sq_nonneg (2 * p - q + s), sq_nonneg (3 * q - 2 * r + s), sq_nonneg (-r + 2 * s)]
  · nlinarith [sq_nonneg (2 * p - q + s), sq_nonneg (3 * q - 2 * r + s), sq_nonneg (2 * r - s)]

/-- The quadratic form is at least one away from zero. -/
theorem one_le_tileNorm (i : Fin 2) {v : Fin 2 → EisensteinInt} (hv : v ≠ 0) :
    1 ≤ tileNorm i v := by
  by_contra hlt
  obtain ⟨h1, h2, h3, h4⟩ := sq_coord_le_tileNorm i v
  refine hv (funext fun a => ?_)
  have hz : ∀ x : ℤ, x ^ 2 ≤ 2 * tileNorm i v → x = 0 := fun x hx =>
    (pow_eq_zero_iff (n := 2) two_ne_zero).1 (le_antisymm (by omega) (sq_nonneg x))
  fin_cases a
  · exact QuadraticAlgebra.ext (hz _ h1) (hz _ h2)
  · exact QuadraticAlgebra.ext (hz _ h3) (hz _ h4)

/-- The vectors where the quadratic form is one are the unit multiples of the four cusps. -/
theorem exists_vertex_of_tileNorm_eq_one (i : Fin 2) {v : Fin 2 → EisensteinInt}
    (hv : tileNorm i v = 1) : ∃ k, ∃ u ∈ units, v = u • vertex i k := by
  obtain ⟨h1, h2, h3, h4⟩ := sq_coord_le_tileNorm i v
  rw [hv] at h1 h2 h3 h4
  have hb : ∀ x : ℤ, x ^ 2 ≤ 2 * 1 → x ∈ ([-1, 0, 1] : List ℤ) := fun x hx => by
    have : -1 ≤ x := by nlinarith
    have : x ≤ 1 := by nlinarith
    interval_cases x <;> simp
  have key : ∀ i : Fin 2, ∀ p ∈ ([-1, 0, 1] : List ℤ), ∀ q ∈ ([-1, 0, 1] : List ℤ),
      ∀ r ∈ ([-1, 0, 1] : List ℤ), ∀ s ∈ ([-1, 0, 1] : List ℤ),
        tileNorm i ![⟨p, q⟩, ⟨r, s⟩] = 1 →
          ∃ k, ∃ u ∈ units, (⟨p, q⟩ : EisensteinInt) = u * vertex i k 0 ∧
            (⟨r, s⟩ : EisensteinInt) = u * vertex i k 1 := by
    decide +kernel
  have hv' : v = ![v 0, v 1] := by funext a; fin_cases a <;> rfl
  obtain ⟨k, u, hu, e0, e1⟩ := key i _ (hb _ h1) _ (hb _ h2) _ (hb _ h3) _ (hb _ h4)
    ((congrArg (tileNorm i) hv').symm.trans hv)
  exact ⟨k, u, hu, funext fun a => by fin_cases a <;> simp [← e0, ← e1]⟩

/-- The cusps are minimal vectors. -/
theorem tileNorm_vertex (i : Fin 2) (k : Fin 4) : tileNorm i (vertex i k) = 1 := by
  revert i k
  decide +kernel

/-- No cusp vector is zero. -/
theorem vertex_ne_zero : ∀ i k, vertex i k ≠ 0 := by
  decide +kernel

/-- The image of a cusp vector is not zero. -/
theorem mulVec_vertex_ne_zero (g : SL(2, EisensteinInt)) (i : Fin 2) (k : Fin 4) :
    (g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k ≠ 0 := fun h0 => by
  refine vertex_ne_zero i k ?_
  have := congrArg (fun w => (g⁻¹ : SL(2, EisensteinInt)).1 *ᵥ w) h0
  rwa [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this

/-! ### Weights -/

/-- The Hermitian form with given weights on the cusps of a tetrahedron. -/
def tileForm (i : Fin 2) (u : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k, u k • nullForm (vertex i k)

/-- The level of a combination of cusp forms. -/
theorem level_sum (i : Fin 2) (u : Fin 4 → ℝ) (M : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    level i (∑ k, u k • M k) = ∑ k, u k * level i (M k) := by
  simp only [Fin.sum_univ_four, level_add, level_smul]

/-- Congruence of a combination of cusp forms. -/
theorem smul_tileForm (g : SL(2, EisensteinInt)) (i : Fin 2) (u : Fin 4 → ℝ) :
    (toSL g : Matrix (Fin 2) (Fin 2) ℂ) * tileForm i u * (toSL g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      ∑ k, u k •
        nullForm ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k) := by
  simp [tileForm, Matrix.mul_sum, Matrix.sum_mul, nullForm_mulVec]

/-- The weights are determined by the form. -/
theorem tileForm_injective (i : Fin 2) : Function.Injective (tileForm i) := by
  intro u u' h
  have cancel : ∀ a b : ℝ, a * (√3 / 2) = b * (√3 / 2) → a = b := fun a b hab =>
    mul_right_cancel₀ (by positivity) hab
  have h33 : √3 / 2 * (√3 / 2) = 3 / 4 := by
    linear_combination (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)) / 4
  have e00 := congrArg Complex.re (congrFun₂ h 0 0)
  have e11 := congrArg Complex.re (congrFun₂ h 1 1)
  have er := congrArg Complex.re (congrFun₂ h 0 1)
  have ei := congrArg Complex.im (congrFun₂ h 0 1)
  funext k
  fin_cases i <;>
    simp [tileForm, Fin.sum_univ_four, nullForm_apply, vertex, toComplex_re, toComplex_im]
      at e00 e11 er ei ⊢ <;>
    simp only [h33, ← add_mul] at e00 ei <;>
    (try have := cancel _ _ ei) <;>
    fin_cases k <;>
    simp <;>
    linarith

/-- The sum of the products of pairs of weights. -/
def pairSum (u : Fin 4 → ℝ) : ℝ :=
  u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3

/-- The determinant of a form is the sum of the products of pairs of weights. -/
theorem det_tileForm (i : Fin 2) (u : Fin 4 → ℝ) : (tileForm i u).det = (pairSum u : ℂ) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> fin_cases i <;>
    simp [Matrix.det_fin_two, tileForm, Fin.sum_univ_four, nullForm_apply,
      vertex, pairSum, toComplex_re, toComplex_im] <;>
    grind

/-- Weights that give a point: non-negative, of sum one, none equal to one. -/
structure IsWeight (u : Fin 4 → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ u k
  sum_eq_one : ∑ k, u k = 1
  ne_one : ∀ k, u k ≠ 1

/-- Weights have positive sum of pair products and positive total weight at the finite cusps. -/
theorem IsWeight.pos {u : Fin 4 → ℝ} (hu : IsWeight u) :
    0 < pairSum u ∧ 0 < u 1 + u 2 + u 3 := by
  have hs := hu.sum_eq_one
  simp [Fin.sum_univ_four] at hs
  have hle : ∀ k, u k < 1 := fun k =>
    lt_of_le_of_ne (hu.sum_eq_one ▸ Finset.single_le_sum (fun l _ => hu.nonneg l)
      (Finset.mem_univ k)) (hu.ne_one k)
  refine ⟨?_, by linarith [hle 0]⟩
  have hk : ∀ k, u k ^ 2 ≤ u k := fun k => by nlinarith [hu.nonneg k, hle k]
  obtain ⟨k, hk0⟩ : ∃ k, 0 < u k := by
    by_contra h
    push Not at h
    linarith [h 0, h 1, h 2, h 3]
  have hstrict : u k ^ 2 < u k := by nlinarith [hle k]
  unfold pairSum
  fin_cases k <;> simp at hstrict <;> nlinarith [hk 0, hk 1, hk 2, hk 3]

/-- The point with given barycentric weights in a tetrahedron. For arguments that are no weights
this is an arbitrary point. -/
def develop (i : Fin 2) (u : Fin 4 → ℝ) : UpperHalfSpace3 :=
  if h : 0 < pairSum u ∧ 0 < u 1 + u 2 + u 3 then
    { base := (∑ k, (u k : ℂ) * toComplex (vertex i k 0) * toComplex (vertex i k 1)) /
        (u 1 + u 2 + u 3 : ℝ)
      height := √(pairSum u) / (u 1 + u 2 + u 3)
      height_pos := div_pos (Real.sqrt_pos.2 h.1) h.2 }
  else default

/-- The Hermitian matrix of a point given by weights. -/
theorem toHermitian_develop (i : Fin 2) {u : Fin 4 → ℝ} (hu : IsWeight u) :
    (develop i u).toHermitian = ((√(pairSum u))⁻¹ : ℝ) • tileForm i u := by
  obtain ⟨hd, hc⟩ := hu.pos
  have hs : √(pairSum u) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  set C := u 1 + u 2 + u 3 with hC
  set M := tileForm i u
  have hdet := det_tileForm i u
  rw [Matrix.det_fin_two] at hdet
  have h01 : M 0 1 = ∑ k, (u k : ℂ) * toComplex (vertex i k 0) * toComplex (vertex i k 1) := by
    fin_cases i <;>
      simp [M, tileForm, Fin.sum_univ_four, nullForm_apply, vertex]
  have h10 : M 1 0 = conj (M 0 1) := by
    simp [M, tileForm, Matrix.sum_apply, nullForm_apply, map_sum, mul_comm]
  have h11 : M 1 1 = (C : ℂ) := by
    fin_cases i <;>
      simp [M, hC, tileForm, Fin.sum_univ_four, nullForm_apply, vertex]
  change M 0 0 * M 1 1 - M 0 1 * M 1 0 = _ at hdet
  rw [h11, h10] at hdet
  have hCne : (C : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hsC : (√(pairSum u) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hsq : (√(pairSum u) : ℂ) ^ 2 = (pairSum u : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hd.le]
  have hbase : (develop i u).base = M 0 1 / (C : ℂ) := by
    rw [develop, dif_pos ⟨hd, hc⟩, h01]
  have hheight : (develop i u).height = √(pairSum u) / C := by
    rw [develop, dif_pos ⟨hd, hc⟩]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [toHermitian, hbase, hheight, h10, h11] <;> field_simp
  linear_combination hsq - hdet

/-- A point whose Hermitian matrix is proportional to a form with non-negative weights is the
point given by the normalised weights. -/
theorem exists_develop_eq (p : UpperHalfSpace3) (i : Fin 2) {w : Fin 4 → ℝ} {c : ℝ}
    (hw : ∀ k, 0 ≤ w k) (h : tileForm i w = c • p.toHermitian) (hsum : 0 < ∑ k, w k)
    (hc : 0 < c) : IsWeight (fun k => w k / ∑ l, w l) ∧ develop i
        (fun k => w k / ∑ l, w l) = p := by
  set S := ∑ l, w l with hS
  set u := fun k => w k / S with hu'
  have hform : tileForm i u = (c / S) • p.toHermitian := by
    have hcomb : tileForm i u = S⁻¹ • tileForm i w := by
      simp only [tileForm, Finset.smul_sum, smul_smul, hu']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_eq_inv_mul]
    rw [hcomb, h, smul_smul, div_eq_inv_mul]
  have hdet : pairSum u = (c / S) ^ 2 := by
    have hp : p.toHermitian.det = 1 := by
      have ht : (p.height : ℂ) ≠ 0 := by exact_mod_cast p.height_pos.ne'
      simp [toHermitian, Matrix.det_fin_two]
      field_simp
      ring
    have hd := congrArg Matrix.det hform
    rw [det_tileForm, Matrix.det_smul_of_tower, hp, Fintype.card_fin, Complex.real_smul, mul_one]
      at hd
    exact_mod_cast hd
  have hwt : IsWeight u := by
    refine ⟨fun k => div_nonneg (hw k) hsum.le, ?_, fun k hk => ?_⟩
    · simp only [hu', ← Finset.sum_div]
      exact div_self hsum.ne'
    · have h1 : ∑ l, u l = 1 := by
        simp only [hu', ← Finset.sum_div]
        exact div_self hsum.ne'
      have h0 : ∀ l, l ≠ k → u l = 0 := fun l hl => by
        have := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ k) u
        rw [h1, hk] at this
        exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => div_nonneg (hw x) hsum.le).1
          (by linarith) l (by simp [hl])
      have hz : pairSum u = 0 := by
        fin_cases k <;> simp [pairSum, h0]
      rw [hz] at hdet
      exact (pow_ne_zero 2 (div_pos hc hsum).ne') hdet.symm
  refine ⟨hwt, toHermitian_injective ?_⟩
  rw [toHermitian_develop i hwt, hform, hdet, Real.sqrt_sq (div_pos hc hsum).le,
    inv_smul_smul₀ (div_pos hc hsum).ne']

/-- If two points given by weights are in one orbit of `SL(2, ℤ[ω])`, each cusp of positive
weight goes to one of the same weight. -/
theorem weights_of_smul_develop_eq {g : SL(2, EisensteinInt)} {i j : Fin 2} {u u' : Fin 4 → ℝ}
    (hu : IsWeight u) (hu' : IsWeight u') (h : toSL g • develop i u = develop j u') :
    ∀ k, u k ≠ 0 → ∃ l, u' l = u k ∧ ∃ ε ∈ units,
      (g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k = ε • vertex j l := by
  have key : ∀ (g : SL(2, EisensteinInt)) (i j : Fin 2) (u u' : Fin 4 → ℝ), IsWeight u →
      IsWeight u' → toSL g • develop i u = develop j u' →
      ∃ c : ℝ, 1 ≤ c ∧ c * √(pairSum u') = √(pairSum u) ∧
        ∑ k, u k • nullForm ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k) =
          c • tileForm j u' := by
    intro g i j u u' hu hu' h
    have hsu := Real.sqrt_pos.2 hu.pos.1
    have hsu' := Real.sqrt_pos.2 hu'.pos.1
    refine ⟨√(pairSum u) / √(pairSum u'), ?_, div_mul_cancel₀ _ hsu'.ne', ?_⟩
    swap
    · have h1 := congrArg toHermitian h
      rw [toHermitian_smul, toHermitian_develop i hu, toHermitian_develop j hu', Matrix.mul_smul,
        Matrix.smul_mul, smul_tileForm] at h1
      have h2 := congrArg (fun M => (√(pairSum u)) • M) h1
      simp only [smul_smul, mul_inv_cancel₀ hsu.ne', one_smul] at h2
      rw [h2]
      ext a b
      simp [div_eq_mul_inv]
    · have h1 := congrArg toHermitian h
      rw [toHermitian_smul, toHermitian_develop i hu, toHermitian_develop j hu', Matrix.mul_smul,
        Matrix.smul_mul, smul_tileForm] at h1
      have h3 := congrArg (level j) h1
      rw [level_smul, level_smul, level_sum, tileForm, level_sum] at h3
      simp only [level_nullForm, tileNorm_vertex, Int.cast_one, mul_one, hu'.sum_eq_one] at h3
      rw [inv_mul_eq_div, div_eq_iff hsu.ne', inv_mul_eq_div] at h3
      rw [← h3, ← hu.sum_eq_one]
      refine Finset.sum_le_sum fun k _ => le_mul_of_one_le_right (hu.nonneg k) ?_
      exact_mod_cast one_le_tileNorm j (mulVec_vertex_ne_zero g i k)
  obtain ⟨c, hc, hcu, hform⟩ := key g i j u u' hu hu' h
  obtain ⟨c', hc', hcu', -⟩ := key g⁻¹ j i u' u hu' hu (by rw [map_inv, inv_smul_eq_iff, h])
  have hc1 : c = 1 := by
    have hone : c * c' = 1 := mul_right_cancel₀ (Real.sqrt_pos.2 hu.pos.1).ne'
      (by rw [mul_assoc, hcu', hcu, one_mul])
    nlinarith
  rw [hc1, one_smul] at hform
  have hlev := congrArg (level j) hform
  rw [level_sum, tileForm, level_sum] at hlev
  simp only [level_nullForm, tileNorm_vertex, Int.cast_one, mul_one, hu'.sum_eq_one] at hlev
  have hone : ∀ k, u k ≠ 0 →
      tileNorm j ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k) = 1 := by
    intro k hk
    have hterm : ∀ l ∈ Finset.univ, 0 ≤ u l *
        ((tileNorm j ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i l) : ℝ) - 1) := by
      intro l _
      refine mul_nonneg (hu.nonneg l) (sub_nonneg.2 ?_)
      exact_mod_cast one_le_tileNorm j (mulVec_vertex_ne_zero g i l)
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 (by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hlev, hu.sum_eq_one, sub_self])
      k (Finset.mem_univ k)
    rcases mul_eq_zero.1 hsum with h0 | h0
    · exact absurd h0 hk
    · exact_mod_cast sub_eq_zero.1 h0
  classical
  choose! σ ε hε hσ using fun k hk => exists_vertex_of_tileNorm_eq_one j (hone k hk)
  intro k hk
  refine ⟨σ k, ?_, ε k, hε k hk, hσ k hk⟩
  have hw : tileForm j u' = tileForm j (fun l => ∑ m with σ m = l, u m) := by
    rw [← hform, tileForm]
    simp only [Finset.sum_smul]
    rw [← Finset.sum_fiberwise Finset.univ σ]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m hm => ?_
    by_cases hm0 : u m = 0
    · simp [hm0]
    · rw [hσ m hm0, nullForm_units_smul (hε m hm0), (Finset.mem_filter.1 hm).2]
  rw [congrFun (tileForm_injective j hw) (σ k)]
  refine Finset.sum_eq_single_of_mem k (by simp) fun m hm hmk => ?_
  by_contra hm0
  have hnull : nullForm (vertex i m) = nullForm (vertex i k) := by
    have e : nullForm ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i m) =
        nullForm ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k) := by
      rw [hσ m hm0, hσ k hk, nullForm_units_smul (hε m hm0), nullForm_units_smul (hε k hk),
        (Finset.mem_filter.1 hm).2]
    have back : ∀ w, nullForm w = (toSL g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *
        nullForm ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ w) *
          (toSL g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := fun w => by
      rw [← nullForm_mulVec, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    rw [back, e, ← back]
  have hsingle : ∀ l, tileForm i (Pi.single l 1) = nullForm (vertex i l) := fun l => by
    simp [tileForm, Pi.single_apply]
  have := congrFun (tileForm_injective i (((hsingle m).trans hnull).trans (hsingle k).symm)) m
  simp [hmk] at this

/-- A matrix permuting cusps, up to units, carries points to points with permuted weights. -/
theorem smul_develop_of_perm {g : SL(2, EisensteinInt)} {i j : Fin 2} (σ : Equiv.Perm (Fin 4))
    (hσ : ∀ a, ∃ ε ∈ units,
      (g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex j a = ε • vertex i (σ a))
    {u : Fin 4 → ℝ} (hu : IsWeight u) :
    IsWeight (u ∘ σ) ∧ toSL g • develop j (u ∘ σ) = develop i u := by
  have hw : IsWeight (u ∘ σ) :=
    ⟨fun k => hu.nonneg _, (Equiv.sum_comp σ u).trans hu.sum_eq_one, fun k => hu.ne_one _⟩
  refine ⟨hw, toHermitian_injective ?_⟩
  have hform : ∑ k, u (σ k) •
      nullForm ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex j k) = tileForm i u := by
    rw [tileForm, ← Equiv.sum_comp σ (fun k => u k • nullForm (vertex i k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨ε, hε, he⟩ := hσ k
    rw [he, nullForm_units_smul hε]
  have hpair : pairSum (u ∘ σ) = pairSum u := by
    have h1 := congrArg Matrix.det hform
    simp only [← Function.comp_apply (f := u) (g := σ), ← smul_tileForm, Matrix.det_mul,
      Matrix.det_conjTranspose, Matrix.SpecialLinearGroup.det_coe, star_one, one_mul, mul_one,
      det_tileForm] at h1
    exact_mod_cast h1
  rw [toHermitian_smul, toHermitian_develop j hw, toHermitian_develop i hu, Matrix.mul_smul,
    Matrix.smul_mul, smul_tileForm, hpair]
  exact congrArg _ hform

/-! ### The translates cover -/

/-- The point with weights `W` in the tetrahedra over the unit square with corner zero. -/
theorem exists_develop_of_mem_square {q : UpperHalfSpace3} {m s : ℝ} (hm : m ∈ Set.Icc 0 1)
    (hs : s ∈ Set.Icc 0 1) (hz : q.base = (m : ℂ) + (s : ℂ) * omegaComplex)
    (hhigh : 1 ≤ Complex.normSq q.base + q.height ^ 2) :
    ∃ i u, IsWeight u ∧ develop i u = q := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ht := q.height_pos
  have hre : q.base.re = m - s / 2 := by simp [hz, omegaComplex]; ring
  have him : q.base.im = s * (√3 / 2) := by simp [hz, omegaComplex]
  set A := Complex.normSq q.base + q.height ^ 2 with hA
  have hAq : (q.base * conj q.base + (q.height : ℂ) ^ 2 : ℂ) = (A : ℂ) := by
    rw [Complex.mul_conj, hA]; push_cast; ring
  have hM : q.height • q.toHermitian = !![(A : ℂ), q.base; conj q.base, 1] := by
    have ht' : (q.height : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [show q.height • q.toHermitian = (q.height : ℂ) • q.toHermitian from by ext a b; simp,
      toHermitian, smul_smul, mul_inv_cancel₀ ht', one_smul, hAq]
  rcases le_total s m with hsm | hsm
  · refine ⟨0, _, exists_develop_eq q 0 (w := ![A - m, 1 - m, m - s, s]) (c := q.height) ?_ ?_ ?_
      ht⟩
    · intro k
      fin_cases k <;> simp <;> linarith [hm.1, hm.2, hs.1, hs.2]
    · rw [hM]
      ext a b
      fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
        simp [tileForm, Matrix.sum_apply, Fin.sum_univ_four, nullForm_apply, vertex,
          toComplex_re, toComplex_im, hre, him] <;>
        first
          | ring1
          | linear_combination (s / 4 : ℝ) * h3
          | grind
    · simp [Fin.sum_univ_four]; linarith [hm.2]
  · refine ⟨1, _, exists_develop_eq q 1 (w := ![A - s, 1 - s, m, s - m]) (c := q.height) ?_ ?_ ?_
      ht⟩
    · intro k
      fin_cases k <;> simp <;> linarith [hm.1, hm.2, hs.1, hs.2]
    · rw [hM]
      ext a b
      fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
        simp [tileForm, Matrix.sum_apply, Fin.sum_univ_four, nullForm_apply, vertex,
          toComplex_re, toComplex_im, hre, him] <;>
        first
          | ring1
          | linear_combination (s / 4 : ℝ) * h3
    · simp [Fin.sum_univ_four]; linarith [hm.1, hs.2]

/-- For each tetrahedron moved by a multiple of `ω`: the tetrahedron it is a translate of, the
element, and the permutation of the cusps. -/
def shift : Fin 4 → Fin 2 → Fin 2 × Matrix (Fin 2) (Fin 2) EisensteinInt × (Fin 4 → Fin 4) :=
  ![![(0, 1, ![0, 1, 2, 3]), (1, 1, ![0, 1, 2, 3])],
    ![(0, !![⟨1, -1⟩, ⟨-1, 0⟩; ⟨-1, -1⟩, ⟨1, 1⟩], ![3, 1, 0, 2]),
      (1, !![⟨2, 0⟩, ⟨0, -1⟩; ⟨-1, -1⟩, 0], ![3, 0, 2, 1])],
    ![(0, !![⟨2, 0⟩, ⟨0, -1⟩; ⟨-1, -1⟩, 0], ![1, 0, 3, 2]),
      (1, !![⟨-3, -3⟩, ⟨-2, 1⟩; ⟨0, 1⟩, ⟨1, 1⟩], ![3, 2, 1, 0])],
    ![(0, !![⟨-3, -3⟩, ⟨1, 4⟩; ⟨0, 1⟩, 1], ![1, 3, 2, 0]),
      (1, !![⟨-3, -3⟩, ⟨1, 4⟩; ⟨0, 1⟩, 1], ![1, 2, 0, 3])]]

/-- The data of `shift` are correct. -/
theorem shift_spec : ∀ k i, (shift k i).2.1.det = 1 ∧
    code ((shift k i).2.1.map residue) ∈ table ∧ Function.Bijective (shift k i).2.2 ∧
    ∀ a, ∃ ε ∈ units, (!![1, ⟨0, -(k : ℕ)⟩; 0, 1] * (shift k i).2.1) *ᵥ vertex (shift k i).1 a =
      ε • vertex i ((shift k i).2.2 a) := by
  decide +kernel

/-- Translates of the two tetrahedra by Riley's group cover hyperbolic space. -/
theorem exists_mem_develop (p : UpperHalfSpace3) :
    ∃ γ ∈ riley, ∃ i u, IsWeight u ∧ toSL γ • develop i u = p := by
  have hfin : ∀ B : ℝ, {x : EisensteinInt | Complex.normSq (toComplex x) ≤ B}.Finite := fun B => by
    simpa [normSq_toComplex] using finite_norm_le B
  obtain ⟨γ₀, hγ₀, hmin⟩ := exists_min_heightFactor hfin p ⟨1, riley.one_mem⟩
  set q := toSL γ₀ • p with hq
  set s := 2 * q.base.im / √3 with hs
  set m := q.base.re + s / 2 with hm
  set e : EisensteinInt := ⟨⌊m⌋, ⌊s⌋⟩ with he
  set k : Fin 4 := ⟨(⌊s⌋ % 4).toNat, by omega⟩ with hk
  set q' := toSL (translation (-e)) • q with hq'
  have hT : ∀ x, toSL (translation x) = translationMatrix (toComplex x) := fun x => by
    ext a b
    rw [toSL_apply]
    fin_cases a <;> fin_cases b <;> simp [translation, translationMatrix]
  have hbase : q.base = (m : ℂ) + (s : ℂ) * omegaComplex := by
    apply Complex.ext <;> simp [omegaComplex, hm, hs] <;> field_simp <;> ring
  have hbase' : q'.base = ((Int.fract m : ℝ) : ℂ) + ((Int.fract s : ℝ) : ℂ) * omegaComplex := by
    rw [hq', hT, translationMatrix_smul_base, hbase, map_neg, toComplex_apply, he, Int.fract,
      Int.fract]
    push_cast
    ring
  have hhigh : 1 ≤ Complex.normSq q'.base + q'.height ^ 2 := by
    obtain ⟨γ, hγ, hunit, hrow⟩ := exists_mem_cusp e
    have hle := hmin (γ * γ₀) (mul_mem hγ hγ₀)
    have hh : (toSL γ • q).height ≤ q.height := by
      rw [hq, ← mul_smul, ← map_mul]
      exact div_le_div_of_nonneg_left p.height_pos.le (p.heightFactor_pos _) hle
    have hN : 1 ≤ q.heightFactor (toSL γ) := by
      change q.height / q.heightFactor (toSL γ) ≤ q.height at hh
      rw [div_le_iff₀ (q.heightFactor_pos _)] at hh
      exact le_of_mul_le_mul_left (by simpa using hh) q.height_pos
    have h11 : toComplex (γ 1 1) = -(toComplex (γ 1 0) * toComplex e) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← map_mul, ← map_add, hrow, map_zero]
    rw [heightFactor, toSL_apply, toSL_apply, h11, ← sub_eq_add_neg, ← mul_sub, map_mul,
      normSq_toComplex, hunit, Int.cast_one, one_mul, one_mul] at hN
    rwa [hq', hT, translationMatrix_smul_base, translationMatrix_smul_height, map_neg,
      ← sub_eq_add_neg]
  obtain ⟨i, u, hu, hdev⟩ := exists_develop_of_mem_square
    ⟨Int.fract_nonneg m, (Int.fract_lt_one m).le⟩ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    hbase' hhigh
  obtain ⟨hdet, hcode, hbij, hperm⟩ := shift_spec k i
  set j := (shift k i).1
  set g : SL(2, EisensteinInt) := ⟨(shift k i).2.1, hdet⟩ with hg
  set σ := Equiv.ofBijective _ hbij
  obtain ⟨hu', hgd⟩ := smul_develop_of_perm (g := translation ⟨0, -(k : ℕ)⟩ * g) (j := j) σ
    (fun a => by
      rw [Matrix.SpecialLinearGroup.coe_mul]
      simpa [translation, hg, σ] using hperm a) hu
  refine ⟨γ₀⁻¹ * translation ⟨e.re, e.im - (k : ℕ)⟩ * g, ?_, j, u ∘ σ, hu', ?_⟩
  · refine mul_mem (mul_mem (inv_mem hγ₀) (translation_mem ?_)) ((mem_riley_iff g).2 hcode)
    change (4 : ℤ) ∣ ⌊s⌋ - ((⌊s⌋ % 4).toNat : ℤ)
    omega
  · have hsplit : translation ⟨e.re, e.im - (k : ℕ)⟩ =
        translation e * translation ⟨0, -(k : ℕ)⟩ := by
      rw [← translation_add]
      congr 1
      ext <;> simp [sub_eq_add_neg]
    rw [hsplit, show γ₀⁻¹ * (translation e * translation ⟨0, -(k : ℕ)⟩) * g =
        γ₀⁻¹ * translation e * (translation ⟨0, -(k : ℕ)⟩ * g) by group, map_mul, mul_smul, hgd,
      hdev, hq', map_mul, mul_smul, ← mul_smul (toSL (translation e)), ← map_mul,
      ← translation_add, add_neg_cancel,
      show translation 0 = 1 by decide +kernel, map_one, one_smul, hq, map_inv, inv_smul_smul]

end Canon.UpperHalfSpace3.FigureEight
