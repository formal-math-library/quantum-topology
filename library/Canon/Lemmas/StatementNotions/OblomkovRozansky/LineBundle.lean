import Canon.OblomkovRozansky.FreeHilbertLocal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Equivariant line bundles on the free flag Hilbert scheme of two points

For `n = 2` the quotient of the stable locus by `B` is a bundle of projective lines over the plane
of the diagonal entries, with homogeneous coordinates `u = X₀₁ v₁ + (X₀₀ - X₁₁) v₀` and
`w = Y₀₁ v₁`.  The functions twisted by the `m`-th power of the character `λ b₀₀` make the line
bundle of degree `m`.  A section over an intersection of charts is determined by its values there;
if it is invariant and of a weight of the torus it is determined by its values at the triples
`(X₀₀, X₁₁, u, w) = (x₀, x₁, 1, 1)`, which are a homogeneous polynomial in `x₀` and `x₁`.

## Main definitions

* `StatementNotions.FreeHilbertTwo.lineBundle`: the twists of the functions.
* `StatementNotions.FreeHilbertTwo.sliceValue`: the values at the normalised triples.

## Main results

* `StatementNotions.FreeHilbertTwo.IsWeight.eq_zero`: a section is determined by these values.
* `StatementNotions.FreeHilbertTwo.IsWeight.bound`: the exponents that occur on each chart.
* `StatementNotions.FreeHilbertTwo.exists_section`: every such exponent occurs.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky FreeTriple PeriodicComplex

namespace StatementNotions.FreeHilbertTwo

/-! ### The twists -/

/-- The upper left entry of `b`. -/
def cornerEntry : EquivGroup Unit 2 1 →* ℂ where
  toFun h := (matrixPart h : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  map_one' := by simp [matrixPart]
  map_mul' g h := mul_apply_self_of_blockTriangular (blockTriangular_matrixPart g)
    (blockTriangular_matrixPart h) 0

/-- The character `λ b₀₀`. -/
def fibreCharacter : EquivGroup Unit 2 1 →* ℂ where
  toFun h := (h.2.2.1 : ℂ) * cornerEntry h
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, Prod.snd_mul, Prod.fst_mul, Units.val_mul]
    ring

theorem fibreCharacter_ne_zero (h : EquivGroup Unit 2 1) : fibreCharacter h ≠ 0 := fun e => by
  have h1 := map_mul fibreCharacter h h⁻¹
  rw [mul_inv_cancel, map_one, e, zero_mul] at h1
  exact one_ne_zero h1

/-- The powers of the character. -/
def twistCharacter (m : ℤ) : EquivGroup Unit 2 1 →* ℂ where
  toFun h := fibreCharacter h ^ m
  map_one' := by simp
  map_mul' g h := by rw [map_mul, mul_zpow]

theorem twistCharacter_apply (m : ℤ) (h : EquivGroup Unit 2 1) :
    twistCharacter m h = fibreCharacter h ^ m :=
  rfl

theorem twistCharacter_mem (m : ℤ) :
    (fun h => twistCharacter m h) ∈ equivGroupRing unitFunctions 2 1 := by
  have hl : (fun h : EquivGroup Unit 2 1 => (h.2.2.1 : ℂ)) ∈ equivGroupRing unitFunctions 2 1 :=
    Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
  have hl' : (fun h : EquivGroup Unit 2 1 => (h.2.2.1 : ℂ)⁻¹) ∈ equivGroupRing unitFunctions 2 1 :=
    Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hb : (fun h : EquivGroup Unit 2 1 => cornerEntry h) ∈ equivGroupRing unitFunctions 2 1 :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, 0, 0), rfl⟩)))
  have hb' : (fun h : EquivGroup Unit 2 1 => (cornerEntry h)⁻¹) ∈
      equivGroupRing unitFunctions 2 1 :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, 0), rfl⟩))
  cases m with
  | ofNat k =>
    convert Subalgebra.pow_mem _ (Subalgebra.mul_mem _ hl hb) k using 1
    funext h
    simp [twistCharacter_apply, fibreCharacter]
  | negSucc k =>
    convert Subalgebra.pow_mem _ (Subalgebra.mul_mem _ hl' hb') (k + 1) using 1
    funext h
    simp [twistCharacter_apply, fibreCharacter, mul_pow, mul_comm]

/-- The functions on the triples of size two twisted by `(λ b₀₀) ^ m`, in even parity: the line
bundle of degree `m` on the fibres. -/
def lineBundle (m : ℤ) : PeriodicComplex 2 where
  carrier := functions 2
  rep :=
    { toFun := fun h => twistCharacter m h • functionRep 2 h
      map_one' := by simp
      map_mul' := fun g h => by simp [smul_smul, mul_comm] }
  rational f := smul_mem_regularMaps (twistCharacter_mem m) (isRationalRep_functionRep f)
  rep_smul h f x := by
    show twistCharacter m h • functionRep 2 h (f * x) =
      functionRep 2 h f * (twistCharacter m h • functionRep 2 h x)
    rw [functionRep_mul, mul_smul_comm]
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  differential := 0
  differential_differential _ := rfl
  sign_differential _ := by simp
  differential_rep _ _ := by simp

/-- A vector of a line bundle as a function. -/
abbrev asFunction {m : ℤ} (f : (lineBundle m).carrier) : functions 2 :=
  f

/-- The degree zero is the functions with their translation. -/
theorem lineBundle_zero_rep (h : EquivGroup Unit 2 1) (f : functions 2) :
    (lineBundle 0).rep h f = functionRep 2 h f := by
  show twistCharacter 0 h • functionRep 2 h f = _
  rw [twistCharacter_apply, zpow_zero, one_smul]

/-! ### The two charts -/

/-- The chart of the word `[a]` over the empty one. -/
def chart (a : Fin 2) : ChartIndex 2 :=
  ⟨toLex (Fin.cons [a] fun _ => []), ⟨((a, 0), ⟨fun _ => [], rfl⟩), rfl⟩⟩

theorem chart_injective : Function.Injective chart := fun a b e => by
  have := congrFun (congrArg ofLex (congrArg Subtype.val e)) 0
  simpa [chart] using this

theorem eq_chart (w : ChartIndex 2) : ∃ a, w = chart a := by
  obtain ⟨⟨⟨a, j⟩, ⟨w', hw'⟩⟩, e⟩ := w.2
  obtain rfl : w' = fun _ => [] := hw'
  exact ⟨a, Subtype.ext (ofLex.injective e.symm)⟩

/-- The homogeneous coordinates of the fibre. -/
def coordinate : Fin 2 → functions 2 :=
  ![entry 0 0 1 * vecEntry 1 + (entry 0 0 0 - entry 0 1 1) * vecEntry 0, entry 1 0 1 * vecEntry 1]

/-- The value of the first coordinate. -/
theorem evalAt_coordinate_zero (p : FreeTriple 2) :
    evalAt p (coordinate 0) = p.X 0 1 * p.v 1 + (p.X 0 0 - p.X 1 1) * p.v 0 :=
  rfl

/-- The value of the second coordinate. -/
theorem evalAt_coordinate_one (p : FreeTriple 2) :
    evalAt p (coordinate 1) = p.Y 0 1 * p.v 1 :=
  rfl

/-- A chart minor is the square of `v₁` times a coordinate. -/
theorem evalAt_chart (p : FreeTriple 2) (a : Fin 2) :
    evalAt p (chartFunction (chart a)) = p.v 1 ^ 2 * evalAt p (coordinate a) := by
  have hX : p.X 1 0 = 0 := p.upper (by decide : (0 : Fin 2) < 1)
  have hY : p.Y 1 0 = 0 := p.strictlyUpper (by decide)
  have hY' : p.Y 0 0 = 0 := p.strictlyUpper le_rfl
  have hY'' : p.Y 1 1 = 0 := p.strictlyUpper le_rfl
  rw [evalAt_chartMinor, cornerMinors_succ, cornerMinors_succ, Matrix.det_fin_two,
    Matrix.det_fin_one, cornerMinors, Fin.prod_univ_zero]
  fin_cases a <;>
    simp [chart, wordMatrix_apply, wordVec, pair, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      evalAt_coordinate_zero, evalAt_coordinate_one, hX, hY, hY', hY''] <;>
    ring

/-- Where a product of minors does not vanish none of them does. -/
theorem evalAt_chart_ne_zero {J : Finset (ChartIndex 2)} {p : FreeTriple 2}
    (hp : evalAt p (coverFunction J) ≠ 0) {w : ChartIndex 2} (hw : w ∈ J) :
    evalAt p (chartFunction w) ≠ 0 := by
  rw [map_prod] at hp
  exact Finset.prod_ne_zero_iff.1 hp w hw

/-! ### The values of a section -/

section Value

variable {m : ℤ} {J : Finset (ChartIndex 2)}

open Classical in
/-- The values of a section over an intersection of charts where their minors do not vanish, and
zero elsewhere. -/
def value (p : FreeTriple 2) (z : (lineBundle m).Local J) : ℂ :=
  z.liftOn (fun q => if evalAt p (coverFunction J) = 0 then 0
      else evalAt p (asFunction q.1) / evalAt p (q.2 : functions 2))
    fun q q' ⟨u, hu⟩ => by
      split_ifs with hp
      · rfl
      obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 q.2.2
      obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).1 q'.2.2
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 u.2
      have hne : ∀ N : ℕ, evalAt p (coverFunction J ^ N) ≠ 0 := fun N => by
        rw [map_pow]; exact pow_ne_zero _ hp
      have hu' := congrArg (evalAt p) (show (u : functions 2) * ((q'.2 : functions 2) *
        asFunction q.1) = (u : functions 2) * ((q.2 : functions 2) * asFunction q'.1) from hu)
      simp only [← hi, ← hj, ← hk] at hu' ⊢
      rw [map_mul, map_mul, map_mul, map_mul] at hu'
      rw [div_eq_div_iff (hne i) (hne j)]
      linear_combination mul_left_cancel₀ (hne k) hu'

/-- The value of a fraction. -/
theorem value_mk {p : FreeTriple 2} (hp : evalAt p (coverFunction J) ≠ 0)
    (x : (lineBundle m).carrier) (s : Submonoid.powers (coverFunction J)) :
    value p (LocalizedModule.mk x s) = evalAt p (asFunction x) / evalAt p (s : functions 2) := by
  rw [value, LocalizedModule.liftOn_mk, if_neg hp]

theorem value_toLocal {p : FreeTriple 2} (hp : evalAt p (coverFunction J) ≠ 0)
    (x : (lineBundle m).carrier) :
    value p ((lineBundle m).toLocal J x) = evalAt p (asFunction x) := by
  rw [LocalizedModule.mkLinearMap_apply, value_mk hp, OneMemClass.coe_one, map_one, div_one]

theorem value_add (p : FreeTriple 2) (y z : (lineBundle m).Local J) :
    value p (y + z) = value p y + value p z := by
  induction y, z using LocalizedModule.induction_on₂ with
  | h x x' s s' =>
    by_cases hp : evalAt p (coverFunction J) = 0
    · simp [value, LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, hp]
    · have hne : ∀ u : Submonoid.powers (coverFunction J), evalAt p (u : functions 2) ≠ 0 :=
        fun ⟨_, N, rfl⟩ => by
          show evalAt p (coverFunction J ^ N) ≠ 0
          rw [map_pow]; exact pow_ne_zero _ hp
      rw [LocalizedModule.mk_add_mk, value_mk hp, value_mk hp, value_mk hp,
        div_add_div _ _ (hne s) (hne s'), Submonoid.coe_mul, map_mul]
      congr 1
      show evalAt p ((s' : functions 2) * asFunction x + (s : functions 2) * asFunction x') = _
      rw [map_add, map_mul, map_mul]
      ring

theorem value_functions_smul (p : FreeTriple 2) (f : functions 2) (z : (lineBundle m).Local J) :
    value p (f • z) = evalAt p f * value p z := by
  induction z using LocalizedModule.induction_on with
  | h x s =>
    by_cases hp : evalAt p (coverFunction J) = 0
    · simp [value, LocalizedModule.smul'_mk, LocalizedModule.liftOn_mk, hp]
    · rw [LocalizedModule.smul'_mk, value_mk hp, value_mk hp,
        show asFunction (f • x : (lineBundle m).carrier) = f * asFunction x from rfl, map_mul,
        mul_div_assoc]

theorem value_smul (p : FreeTriple 2) (c : ℂ) (z : (lineBundle m).Local J) :
    value p (c • z) = c * value p z := by
  rw [← algebraMap_smul (functions 2) c z, value_functions_smul, AlgHom.commutes]
  rfl

/-- Evaluation at a triple, as a linear map. -/
def valueMap (p : FreeTriple 2) : (lineBundle m).Local J →ₗ[ℂ] ℂ where
  toFun := value p
  map_add' := value_add p
  map_smul' := value_smul p

@[simp] theorem valueMap_apply (p : FreeTriple 2) (z : (lineBundle m).Local J) :
    valueMap p z = value p z :=
  rfl

/-- A section that vanishes at all triples of the intersection is zero. -/
theorem eq_zero_of_value {z : (lineBundle m).Local J}
    (h : ∀ p, evalAt p (coverFunction J) ≠ 0 → value p z = 0) : z = 0 := by
  induction z using LocalizedModule.induction_on with
  | h x s =>
    rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
    refine ⟨⟨coverFunction J, Submonoid.mem_powers _⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_zero]
    show coverFunction J * ((s : functions 2) * asFunction x) = 0
    refine Subtype.ext (funext fun p => ?_)
    show evalAt p (coverFunction J * ((s : functions 2) * asFunction x)) = 0
    rw [map_mul, map_mul]
    by_cases hp : evalAt p (coverFunction J) = 0
    · rw [hp, zero_mul]
    · have hv := h p hp
      rw [value_mk hp] at hv
      rcases div_eq_zero_iff.1 hv with e | e <;> rw [e] <;> simp

/-- The value of a moved section. -/
theorem value_localRep (h : EquivGroup Unit 2 1) (z : (lineBundle m).Local J) {p : FreeTriple 2}
    (hp : evalAt p (coverFunction J) ≠ 0) :
    value p ((lineBundle m).localRep J h z) = twistCharacter m h * value (h⁻¹ • p) z := by
  have hc : coverWeight J h⁻¹ ≠ 0 := fun e => by
    simpa [e] using coverWeight_mul_inv J h⁻¹
  have hp' : evalAt (h⁻¹ • p) (coverFunction J) ≠ 0 := by
    rw [← evalAt_functionRep, ← pow_one (coverFunction J), functionRep_coverFunction, map_smul,
      pow_one, smul_eq_mul, pow_one]
    exact mul_ne_zero hc hp
  induction z using LocalizedModule.induction_on with
  | h x s =>
    have hs : evalAt (h⁻¹ • p) (s : functions 2) ≠ 0 := by
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
      rw [← hk, map_pow]
      exact pow_ne_zero _ hp'
    have e := congrArg (value p) ((lineBundle m).smul_localAct_mk J h x s)
    rw [value_functions_smul, value_toLocal hp, evalAt_functionRep] at e
    rw [show (lineBundle m).localRep J h (LocalizedModule.mk x s) =
      (lineBundle m).localAct J h (LocalizedModule.mk x s) from rfl, value_mk hp',
      ← mul_div_assoc, eq_div_iff hs, mul_comm, e]
    rfl

/-- A restriction keeps the values. -/
theorem value_restriction {I : Finset (ChartIndex 2)} (hIJ : I ⊆ J) (z : (lineBundle m).Local I)
    {p : FreeTriple 2} (hp : evalAt p (coverFunction J) ≠ 0) :
    value p (LocalizedCech.restrict (fun w : ChartIndex 2 => chartFunction w)
      (lineBundle m).toLocal I J z) = value p z := by
  have hp' : evalAt p (coverFunction I) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun w hw => evalAt_chart_ne_zero hp (hIJ hw)
  induction z using LocalizedModule.induction_on with
  | h x s =>
    have hs : evalAt p (s : functions 2) ≠ 0 := by
      obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
      rw [← hk, map_pow]
      exact pow_ne_zero _ hp'
    have e : (s : functions 2) • LocalizedCech.restrict
        (fun w : ChartIndex 2 => chartFunction w) (lineBundle m).toLocal I J
        (LocalizedModule.mk x s) =
        (lineBundle m).toLocal J x := by
      rw [← map_smul, LocalizedModule.smul'_mk,
        ← Submonoid.smul_def, LocalizedModule.mk_cancel]
      exact LocalizedCech.restrict_apply (fun w : ChartIndex 2 => chartFunction w)
        (lineBundle m).toLocal hIJ x
    have e' := congrArg (value p) e
    rw [value_functions_smul, value_toLocal hp] at e'
    rw [value_mk hp', eq_div_iff hs, mul_comm, e']

end Value

/-! ### The normalised triples -/

/-- The triple with diagonal `(x₀, x₁)` and coordinates `(a, r)`, vector the last basis vector. -/
def slicePoint (x₀ x₁ a r : ℂ) : FreeTriple 2 :=
  ⟨!![x₀, a; 0, x₁], !![0, r; 0, 0], ![0, 1],
    fun i j (h : j < i) => by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

theorem coordinate_slicePoint (x₀ x₁ a r : ℂ) (i : Fin 2) :
    evalAt (slicePoint x₀ x₁ a r) (coordinate i) = ![a, r] i := by
  fin_cases i <;> simp [evalAt_coordinate_zero, evalAt_coordinate_one, slicePoint]

theorem chart_slicePoint (x₀ x₁ a r : ℂ) (i : Fin 2) :
    evalAt (slicePoint x₀ x₁ a r) (chartFunction (chart i)) = ![a, r] i := by
  rw [evalAt_chart, coordinate_slicePoint]
  simp [slicePoint]

theorem cover_slicePoint (J : Finset (ChartIndex 2)) (x₀ x₁ : ℂ) :
    evalAt (slicePoint x₀ x₁ 1 1) (coverFunction J) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  obtain ⟨a, rfl⟩ := eq_chart w
  rw [chart_slicePoint]
  fin_cases a <;> rfl

/-- The functions along a regular curve are continuous. -/
theorem continuous_evalAt {γ : ℂ → FreeTriple 2}
    (hX : ∀ b i j, Continuous fun s => (γ s).pair b i j)
    (hv : ∀ i, Continuous fun s => (γ s).v i) (f : functions 2) :
    Continuous fun s => evalAt (γ s) f := by
  obtain ⟨f, hf⟩ := f
  show Continuous fun s => f (γ s)
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨⟨b, i, j⟩, rfl⟩ | ⟨i, rfl⟩
    exacts [hX b i j, hv i]
  | algebraMap r => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

theorem continuous_slicePoint (x₀ x₁ : ℂ) {a r : ℂ → ℂ} (ha : Continuous a) (hr : Continuous r)
    (f : functions 2) : Continuous fun s => evalAt (slicePoint x₀ x₁ (a s) (r s)) f :=
  continuous_evalAt (fun b i j => by
      fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [pair, slicePoint] <;>
        first
          | exact continuous_const
          | exact ha
          | exact hr)
    (fun i => by fin_cases i <;> simp [slicePoint] <;> exact continuous_const) f

/-! ### The group elements that normalise -/

/-- An element of the torus of `B` with the two scalings. -/
def torusElement (d₀ d₁ l μ : ℂˣ) : StrongGroup Unit 2 1 :=
  ((), fun _ => ![d₀, d₁], l, μ)

/-- The root of `B` for two points. -/
def root : Root 2 1 :=
  ⟨0, 0, 1, Fin.zero_lt_one⟩

theorem eq_root (a : Root 2 1) : a = root := by
  obtain ⟨k, i, j, h⟩ := a
  fin_cases k; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- The matrices of a triple moved by the torus. -/
theorem pair_torus_smul (d₀ d₁ l μ : ℂˣ) (p : FreeTriple 2) (b : Fin 2) (i j : Fin 2) :
    (strongIncl Unit 2 1 (torusElement d₀ d₁ l μ) • p).pair b i j =
      ![((l : ℂ) ^ 2)⁻¹, (l : ℂ) ^ 2 * (μ : ℂ) ^ 2] b *
        ((![d₀, d₁] i : ℂ) * p.pair b i j * ((![d₀, d₁] j : ℂ))⁻¹) := by
  rw [pair_smul]
  show _ * ((Matrix.diagonal fun i => (![d₀, d₁] i : ℂ)) * p.pair b *
    Matrix.diagonal fun i => (((![d₀, d₁] i)⁻¹ : ℂˣ) : ℂ)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Units.val_inv_eq_inv_val]
  fin_cases b <;> rfl

/-- The matrices of a triple moved along the root. -/
theorem pair_root_smul (t : ℂ) (p : FreeTriple 2) (b : Fin 2) :
    (rootSubgroup (G := Unit) root t • p).pair b =
      Matrix.transvection 0 1 t * p.pair b * Matrix.transvection 0 1 (-t) := by
  rw [pair_smul]
  fin_cases b <;> simp [pairFactor, conj, rootSubgroup, borelTransvection, matrixPart, root]

theorem pair_slicePoint (x₀ x₁ a r : ℂ) (b : Fin 2) :
    (slicePoint x₀ x₁ a r).pair b = ![!![x₀, a; 0, x₁], !![0, r; 0, 0]] b :=
  rfl

theorem torus_smul_slicePoint (d₀ d₁ l μ : ℂˣ) (x₀ x₁ a r : ℂ) (hd : (l : ℂ) * d₁ = 1) :
    strongIncl Unit 2 1 (torusElement d₀ d₁ l μ) • slicePoint x₀ x₁ a r =
      slicePoint (((l : ℂ) ^ 2)⁻¹ * x₀) (((l : ℂ) ^ 2)⁻¹ * x₁) (((l : ℂ) ^ 2)⁻¹ * (d₀ / d₁) * a)
        ((l : ℂ) ^ 2 * (μ : ℂ) ^ 2 * (d₀ / d₁) * r) := by
  refine FreeTriple.ext ?_ ?_ ?_
  · ext i j
    refine (pair_torus_smul _ _ _ _ _ 0 i j).trans ?_
    rw [pair_slicePoint]
    fin_cases i <;> fin_cases j <;> simp [slicePoint] <;>
      field_simp
  · ext i j
    refine (pair_torus_smul _ _ _ _ _ 1 i j).trans ?_
    rw [pair_slicePoint]
    fin_cases i <;> fin_cases j <;> simp [slicePoint] <;>
      field_simp
  · rw [v_smul]
    funext i
    fin_cases i <;>
      simp [matrixPart, strongIncl, torusElement, slicePoint, Matrix.mulVec_diagonal, hd]

theorem twistCharacter_torus (m : ℤ) (d₀ d₁ l μ : ℂˣ) :
    twistCharacter m (strongIncl Unit 2 1 (torusElement d₀ d₁ l μ)) = ((l : ℂ) * d₀) ^ m := by
  simp [twistCharacter_apply, fibreCharacter, cornerEntry, matrixPart, strongIncl, torusElement]

theorem twistCharacter_root (m : ℤ) (t : ℂ) :
    twistCharacter m (rootSubgroup (G := Unit) root t) = 1 := by
  simp [twistCharacter_apply, fibreCharacter, cornerEntry, matrixPart, rootSubgroup, root,
    Matrix.transvection]

/-- Every triple with `v₁ ≠ 0` and a coordinate not zero is moved by `B` to a normalised one. -/
theorem exists_normalised (p : FreeTriple 2) (i : Fin 2)
    (hv : p.v 1 ≠ 0) (hc : evalAt p (coordinate i) ≠ 0) :
    ∃ (d₀ d₁ : ℂˣ) (t a r : ℂ), ![a, r] i = 1 ∧
      strongIncl Unit 2 1 (torusElement d₀ d₁ 1 1) •
        rootSubgroup (G := Unit) root t • slicePoint (p.X 0 0) (p.X 1 1) a r = p := by
  let c := evalAt p (coordinate i)
  refine ⟨Units.mk0 c hc, Units.mk0 _ hv, p.v 0 / c, evalAt p (coordinate 0) / c,
    evalAt p (coordinate 1) / c, ?_, ?_⟩
  · fin_cases i <;> simp [c] at hc ⊢ <;> simp [hc]
  have hX : p.X 1 0 = 0 := p.upper (by decide : (0 : Fin 2) < 1)
  have hY : ∀ i j, (i, j) ≠ ((0, 1) : Fin 2 × Fin 2) → p.Y i j = 0 := fun i j h =>
    p.strictlyUpper (by fin_cases i <;> fin_cases j <;> simp_all)
  refine FreeTriple.ext ?_ ?_ ?_
  · ext i j
    refine (pair_torus_smul _ _ _ _ _ 0 i j).trans ?_
    rw [pair_root_smul, pair_slicePoint]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, hX, c,
        evalAt_coordinate_zero] <;>
      field_simp <;> ring
  · ext i j
    refine (pair_torus_smul _ _ _ _ _ 1 i j).trans ?_
    rw [pair_root_smul, pair_slicePoint]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, hY, c,
        evalAt_coordinate_one] <;>
      field_simp
  · rw [v_smul, v_smul]
    funext i
    fin_cases i <;>
      simp [matrixPart, strongIncl, torusElement, slicePoint, rootSubgroup, root, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.transvection, c] <;>
      field_simp

/-! ### The coordinates under the group -/

theorem diag_torus_smul (d₀ d₁ l μ : ℂˣ) (p : FreeTriple 2) (i : Fin 2) :
    (strongIncl Unit 2 1 (torusElement d₀ d₁ l μ) • p).X i i =
      ((l : ℂ) ^ 2)⁻¹ * p.X i i := by
  refine (pair_torus_smul _ _ _ _ _ 0 i i).trans ?_
  fin_cases i <;> simp [pair] <;> field_simp

theorem coordinate_torus_smul (d₀ d₁ l μ : ℂˣ) (p : FreeTriple 2) (i : Fin 2) :
    evalAt (strongIncl Unit 2 1 (torusElement d₀ d₁ l μ) • p) (coordinate i) =
      (d₀ : ℂ) * ![(l : ℂ)⁻¹, (l : ℂ) ^ 3 * (μ : ℂ) ^ 2] i * evalAt p (coordinate i) := by
  have hv : ∀ j : Fin 2, (strongIncl Unit 2 1 (torusElement d₀ d₁ l μ) • p).v j =
      (l : ℂ) * (![d₀, d₁] j : ℂ) * p.v j := fun j => by
    rw [v_smul]
    simp [matrixPart, strongIncl, torusElement, Matrix.mulVec_diagonal, mul_assoc]
  have hX : (strongIncl Unit 2 1 (torusElement d₀ d₁ l μ) • p).X 0 1 =
      ((l : ℂ) ^ 2)⁻¹ * ((d₀ : ℂ) * p.X 0 1 * (d₁ : ℂ)⁻¹) :=
    pair_torus_smul _ _ _ _ _ 0 0 1
  have hY : (strongIncl Unit 2 1 (torusElement d₀ d₁ l μ) • p).Y 0 1 =
      (l : ℂ) ^ 2 * (μ : ℂ) ^ 2 * ((d₀ : ℂ) * p.Y 0 1 * (d₁ : ℂ)⁻¹) :=
    pair_torus_smul _ _ _ _ _ 1 0 1
  fin_cases i <;>
    simp [evalAt_coordinate_zero, evalAt_coordinate_one, hv, hX, hY, diag_torus_smul] <;>
    field_simp

theorem root_smul_entries (t : ℂ) (p : FreeTriple 2) :
    let p' := rootSubgroup (G := Unit) root t • p
    p'.X 0 0 = p.X 0 0 ∧ p'.X 1 1 = p.X 1 1 ∧ p'.Y 0 1 = p.Y 0 1 ∧
      p'.X 0 1 = p.X 0 1 + t * (p.X 1 1 - p.X 0 0) ∧ p'.v 1 = p.v 1 ∧
        p'.v 0 = p.v 0 + t * p.v 1 := by
  intro p'
  have hX : p.X 1 0 = 0 := p.upper (by decide : (0 : Fin 2) < 1)
  have hY : ∀ i j, (i, j) ≠ ((0, 1) : Fin 2 × Fin 2) → p.Y i j = 0 := fun i j h =>
    p.strictlyUpper (by fin_cases i <;> fin_cases j <;> simp_all)
  have e : ∀ b i j, p'.pair b i j = (Matrix.transvection 0 1 t * p.pair b *
      Matrix.transvection 0 1 (-t) : Matrix (Fin 2) (Fin 2) ℂ) i j := fun b i j => by
    rw [pair_root_smul]
  refine ⟨(e 0 0 0).trans ?_, (e 0 1 1).trans ?_, (e 1 0 1).trans ?_, (e 0 0 1).trans ?_, ?_, ?_⟩
  any_goals rw [v_smul]
  all_goals
    simp [pair, rootSubgroup, root, matrixPart, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.transvection, hX, hY]
  ring

theorem coordinate_root_smul (t : ℂ) (p : FreeTriple 2) (i : Fin 2) :
    evalAt (rootSubgroup (G := Unit) root t • p) (coordinate i) = evalAt p (coordinate i) := by
  obtain ⟨h0, h1, hY, hX, hv1, hv0⟩ := root_smul_entries t p
  fin_cases i <;>
    simp [evalAt_coordinate_zero, evalAt_coordinate_one, h0, h1, hY, hX, hv1, hv0] <;> ring

theorem eq_torusElement (s : StrongGroup Unit 2 1) :
    s = torusElement (s.2.1 0 0) (s.2.1 0 1) s.2.2.1 s.2.2.2 :=
  Prod.ext rfl (Prod.ext (funext fun k => funext fun i => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    fin_cases i <;> rfl) rfl)

theorem cover_smul_ne_zero {J : Finset (ChartIndex 2)} (h : EquivGroup Unit 2 1)
    {p : FreeTriple 2} (hp : evalAt p (coverFunction J) ≠ 0) :
    evalAt (h • p) (coverFunction J) ≠ 0 := by
  rw [map_prod, Finset.prod_congr rfl fun w _ => evalAt_smul_chartMinor h p (ofLex w.1),
    Finset.prod_mul_distrib, ← map_prod]
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one (coverWeight_mul_inv J h)) hp

/-! ### Invariant sections of a weight -/

section Weight

variable {m : ℤ} {J : Finset (ChartIndex 2)}

/-- A section fixed by the radical of the degree `q ^ q t ^ t` of the torus. -/
def IsWeight (q t : ℤ) (z : (lineBundle m).Local J) : Prop :=
  (∀ c, (lineBundle m).localRep J (rootSubgroup root c) z = z) ∧
    ∀ s : StrongGroup Unit 2 1, (lineBundle m).localRep J (strongIncl Unit 2 1 s) z =
      ((s.2.2.1 : ℂ) ^ (-q) * (s.2.2.2 : ℂ) ^ (-t)) • z

/-- The values at the normalised triples that lie in both charts. -/
def sliceValue (z : (lineBundle m).Local J) (x₀ x₁ : ℂ) : ℂ :=
  value (slicePoint x₀ x₁ 1 1) z

theorem IsWeight.add {q t : ℤ} {y z : (lineBundle m).Local J} (hy : IsWeight q t y)
    (hz : IsWeight q t z) : IsWeight q t (y + z) :=
  ⟨fun c => by rw [map_add, hy.1, hz.1], fun s => by rw [map_add, hy.2, hz.2, smul_add]⟩

theorem IsWeight.smul {q t : ℤ} {z : (lineBundle m).Local J} (hz : IsWeight q t z) (c : ℂ) :
    IsWeight q t (c • z) :=
  ⟨fun a => by rw [map_smul, hz.1], fun s => by rw [map_smul, hz.2, smul_comm]⟩

theorem isWeight_zero (q t : ℤ) : IsWeight q t (0 : (lineBundle m).Local J) :=
  ⟨fun _ => map_zero _, fun _ => by rw [map_zero, smul_zero]⟩

theorem IsWeight.sub {q t : ℤ} {y z : (lineBundle m).Local J} (hy : IsWeight q t y)
    (hz : IsWeight q t z) : IsWeight q t (y - z) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ z]
  exact hy.add (hz.smul _)

variable {q t : ℤ} {z : (lineBundle m).Local J}

/-- The values at a triple moved by the torus. -/
theorem IsWeight.value_torus (hz : IsWeight q t z) (d₀ d₁ l μ : ℂˣ) {p : FreeTriple 2}
    (hp : evalAt p (coverFunction J) ≠ 0) :
    value (strongIncl Unit 2 1 (torusElement d₀ d₁ l μ) • p) z =
      (l : ℂ) ^ q * (μ : ℂ) ^ t * ((l : ℂ) * d₀) ^ m * value p z := by
  have e := congrArg (value (strongIncl Unit 2 1 (torusElement d₀ d₁ l μ) • p))
    (hz.2 (torusElement d₀ d₁ l μ))
  rw [value_localRep _ _ (cover_smul_ne_zero _ hp), inv_smul_smul, twistCharacter_torus,
    value_smul] at e
  rw [mul_assoc _ (((l : ℂ) * d₀) ^ m), e]
  simp only [torusElement, zpow_neg]
  field_simp

/-- The values are constant along the root. -/
theorem IsWeight.value_root (hz : IsWeight q t z) (c : ℂ) {p : FreeTriple 2}
    (hp : evalAt p (coverFunction J) ≠ 0) :
    value (rootSubgroup (G := Unit) root c • p) z = value p z := by
  have e := congrArg (value (rootSubgroup (G := Unit) root c • p)) (hz.1 c)
  rwa [value_localRep _ _ (cover_smul_ne_zero _ hp), inv_smul_smul, twistCharacter_root, one_mul,
    eq_comm] at e

/-- The values where both coordinates are not zero. -/
theorem IsWeight.value_slicePoint (hz : IsWeight q t z) (x₀ x₁ : ℂ) {a r : ℂ} (ha : a ≠ 0)
    (hr : r ≠ 0) :
    ∃ μ : ℂ, μ ^ 2 = r / a ∧
      value (slicePoint x₀ x₁ a r) z = μ ^ t * a ^ m * sliceValue z x₀ x₁ := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (r / a) two_pos
  have hμ0 : μ ≠ 0 := fun e => by simp [e, ha, hr, eq_comm] at hμ
  refine ⟨μ, hμ, ?_⟩
  have e := hz.value_torus (Units.mk0 a ha) 1 1 (Units.mk0 μ hμ0) (p := slicePoint x₀ x₁ 1 1)
    (by rw [cover_slicePoint]; exact one_ne_zero)
  rw [torus_smul_slicePoint _ _ _ _ _ _ _ _ (by simp)] at e
  simpa [sliceValue, hμ, ha] using e

/-- The values where both coordinates are not zero, in a degree `t = 2 k`. -/
theorem IsWeight.value_slicePoint_two {k : ℤ} (hz : IsWeight q (2 * k) z) (x₀ x₁ : ℂ) {a r : ℂ}
    (ha : a ≠ 0) (hr : r ≠ 0) :
    value (slicePoint x₀ x₁ a r) z = r ^ k * a ^ (m - k) * sliceValue z x₀ x₁ := by
  obtain ⟨μ, hμ, e⟩ := hz.value_slicePoint x₀ x₁ ha hr
  rw [e, zpow_mul, zpow_ofNat, hμ, div_zpow, zpow_sub₀ ha]
  ring

/-- An odd degree in `t` or in `q` has no value at the normalised triples. -/
theorem IsWeight.sliceValue_eq_zero_of_odd (hz : IsWeight q t z) (h : Odd t ∨ Odd q) (x₀ x₁ : ℂ) :
    sliceValue z x₀ x₁ = 0 := by
  have hp : evalAt (slicePoint x₀ x₁ 1 1) (coverFunction J) ≠ 0 := by
    rw [cover_slicePoint]; exact one_ne_zero
  have e : sliceValue z x₀ x₁ = -sliceValue z x₀ x₁ := by
    rcases h with h | h
    · have e := hz.value_torus 1 1 1 (-1) hp
      rw [torus_smul_slicePoint _ _ _ _ _ _ _ _ (by simp)] at e
      simpa [sliceValue, h.neg_one_zpow] using e
    · have e := hz.value_torus (-1) (-1) (-1) 1 hp
      rw [torus_smul_slicePoint _ _ _ _ _ _ _ _ (by simp)] at e
      simpa [sliceValue, h.neg_one_zpow] using e
  linear_combination e / 2

/-- Scaling of the diagonal entries. -/
theorem IsWeight.sliceValue_scale {k d : ℤ} (hz : IsWeight (4 * k - 2 * m - 2 * d) (2 * k) z)
    {c : ℂ} (hc : c ≠ 0) (x₀ x₁ : ℂ) :
    sliceValue z (c * x₀) (c * x₁) = c ^ d * sliceValue z x₀ x₁ := by
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ two_pos
  have hl0 : l ≠ 0 := fun e => by simp [e, hc, eq_comm] at hl
  obtain rfl : c = (l ^ 2)⁻¹ := by rw [hl, inv_inv]
  let L := Units.mk0 l hl0
  have e := hz.value_torus L L⁻¹ L (L ^ 2)⁻¹ (p := slicePoint x₀ x₁ 1 1)
    (by rw [cover_slicePoint]; exact one_ne_zero)
  rw [torus_smul_slicePoint _ _ _ _ _ _ _ _ (by simp [L, hl0])] at e
  have hμ : (((L ^ 2)⁻¹ : ℂˣ) : ℂ) = (l ^ 2)⁻¹ := by simp [L]
  have hexp : l ^ (4 * k - 2 * m - 2 * d) * ((l ^ 2)⁻¹) ^ (2 * k) * (l * l) ^ m =
      ((l ^ 2)⁻¹) ^ d := by
    rw [← sq, ← zpow_natCast l 2, ← zpow_neg, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hl0,
      ← zpow_add₀ hl0]
    congr 1
    push_cast
    ring
  have ha : (l ^ 2)⁻¹ * (l / l⁻¹) = 1 := by field_simp
  have hb : l ^ 2 * ((l ^ 2)⁻¹) ^ 2 * (l / l⁻¹) = 1 := by field_simp
  simp only [hμ, Units.val_inv_eq_inv_val, Units.val_mk0, L, ha, hb, mul_one, hexp] at e
  exact e

/-- A section of a weight is zero if it vanishes at the normalised triples of both charts. -/
theorem IsWeight.eq_zero (hz : IsWeight q t z) (hJ : J.Nonempty)
    (h : ∀ x₀ x₁, sliceValue z x₀ x₁ = 0) : z = 0 := by
  refine eq_zero_of_value fun p hp => ?_
  obtain ⟨w, hw⟩ := hJ
  obtain ⟨i, rfl⟩ := eq_chart w
  have hi := evalAt_chart_ne_zero hp hw
  rw [evalAt_chart] at hi
  obtain ⟨d₀, d₁, c, a, r, har, e⟩ := exists_normalised p i
    (pow_ne_zero_iff two_ne_zero |>.1 (left_ne_zero_of_mul hi)) (right_ne_zero_of_mul hi)
  have hσ : evalAt (slicePoint (p.X 0 0) (p.X 1 1) a r) (coverFunction J) ≠ 0 := by
    rw [← e] at hp
    have := cover_smul_ne_zero (J := J) (rootSubgroup (G := Unit) root c)⁻¹
      (cover_smul_ne_zero (J := J) (strongIncl Unit 2 1 (torusElement d₀ d₁ 1 1))⁻¹ hp)
    rwa [inv_smul_smul, inv_smul_smul] at this
  rw [← e, hz.value_torus _ _ _ _ (cover_smul_ne_zero _ hσ), hz.value_root _ hσ]
  suffices value (slicePoint (p.X 0 0) (p.X 1 1) a r) z = 0 by rw [this, mul_zero]
  generalize p.X 0 0 = x₀, p.X 1 1 = x₁ at hσ ⊢
  induction z using LocalizedModule.induction_on with
  | h x s =>
    rw [value_mk hσ]
    suffices evalAt (slicePoint x₀ x₁ a r) (asFunction x) = 0 by rw [this, zero_div]
    have hnum : ∀ b u : ℂ, b ≠ 0 → u ≠ 0 →
        evalAt (slicePoint x₀ x₁ b u) (asFunction x) = 0 := fun b u hb hu => by
      have hne : ∀ a : Fin 2, (![b, u] : Fin 2 → ℂ) a ≠ 0 := fun a => by
        fin_cases a <;> simpa
      have hbu : evalAt (slicePoint x₀ x₁ b u) (coverFunction J) ≠ 0 := by
        rw [map_prod]
        refine Finset.prod_ne_zero_iff.2 fun w _ => ?_
        obtain ⟨a, rfl⟩ := eq_chart w
        rw [chart_slicePoint]
        exact hne a
      obtain ⟨μ, -, e⟩ := hz.value_slicePoint x₀ x₁ hb hu
      rw [h, mul_zero, value_mk hbu, div_eq_zero_iff] at e
      refine e.resolve_right ?_
      obtain ⟨N, hN⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
      rw [← hN, map_pow]
      exact pow_ne_zero _ hbu
    fin_cases i
    · obtain rfl : a = 1 := har
      refine congrFun ((continuous_slicePoint x₀ x₁ continuous_const continuous_id
        (asFunction x)).ext_on (dense_compl_singleton (0 : ℂ)) continuous_const
          fun u hu => hnum 1 u one_ne_zero hu) r
    · obtain rfl : r = 1 := har
      refine congrFun ((continuous_slicePoint x₀ x₁ continuous_id continuous_const
        (asFunction x)).ext_on (dense_compl_singleton (0 : ℂ)) continuous_const
          fun u hu => hnum u 1 hu one_ne_zero) a

/-- On one chart the exponent of its other coordinate is not negative. -/
theorem IsWeight.bound {i : Fin 2} {k : ℤ} {z : (lineBundle m).Local {chart i}}
    (hz : IsWeight q (2 * k) z) (hk : ![k, m - k] i < 0) (x₀ x₁ : ℂ) :
    sliceValue z x₀ x₁ = 0 := by
  induction z using LocalizedModule.induction_on with
  | h x s =>
    obtain ⟨N, hN⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
    let γ : ℂ → FreeTriple 2 := fun u => slicePoint x₀ x₁ (![1, u] i) (![u, 1] i)
    have hγ : Continuous fun u => evalAt (γ u) (asFunction x) :=
      continuous_slicePoint x₀ x₁ (by fin_cases i <;> simp <;> fun_prop)
        (by fin_cases i <;> simp <;> fun_prop) _
    have hcover : ∀ u, evalAt (γ u) (coverFunction {chart i}) = 1 := fun u => by
      rw [coverFunction, Finset.prod_singleton, chart_slicePoint]
      fin_cases i <;> rfl
    have hnum : ∀ u, value (γ u) (LocalizedModule.mk x s : (lineBundle m).Local {chart i}) =
        evalAt (γ u) (asFunction x) := fun u => by
      rw [value_mk (by rw [hcover]; exact one_ne_zero), ← hN, map_pow, hcover, one_pow, div_one]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ![k, m - k] i = -((n : ℤ) + 1) :=
      ⟨(-(![k, m - k] i) - 1).toNat, by omega⟩
    have hval : ∀ u, u ≠ 0 → u ^ (n + 1) * evalAt (γ u) (asFunction x) =
        sliceValue (LocalizedModule.mk x s : (lineBundle m).Local {chart i}) x₀ x₁ := fun u hu => by
      rw [← hnum, hz.value_slicePoint_two x₀ x₁ (by fin_cases i <;> simp [hu])
        (by fin_cases i <;> simp [hu]), ← zpow_natCast, ← mul_assoc, ← mul_assoc]
      suffices u ^ ((n + 1 : ℕ) : ℤ) * (![u, 1] i) ^ k * (![1, u] i) ^ (m - k) = 1 by
        rw [this, one_mul]
      fin_cases i <;> simp at hn ⊢ <;> simp [hn, ← zpow_add₀ hu]
    have hext := ((continuous_pow (n + 1)).mul hγ).ext_on (dense_compl_singleton (0 : ℂ))
      continuous_const fun u hu => hval u hu
    simpa using (congrFun hext 0).symm

/-- The product of the powers of the coordinates with a function of the diagonal entries is the
value of a section where the exponents allow it. -/
theorem exists_section (i j : ℕ) (k : ℤ) (h₀ : chart 0 ∈ J ∨ k ≤ m) (h₁ : chart 1 ∈ J ∨ 0 ≤ k) :
    ∃ z : (lineBundle m).Local J, IsWeight (4 * k - 2 * m - 2 * ((i + j : ℕ) : ℤ)) (2 * k) z ∧
      ∀ x₀ x₁, sliceValue z x₀ x₁ = x₀ ^ i * x₁ ^ j := by
  classical
  let N := k.toNat + (-k).toNat + (m - k).toNat + (k - m).toNat
  let e : Fin 2 → ℤ := ![m - k, k]
  let extra : Fin 2 → ℕ := fun a => if chart a ∈ J then N else 0
  have hN : 0 ≤ k + N ∧ 0 ≤ m - k + N := by simp only [N]; omega
  have he : ∀ a, 0 ≤ e a + extra a := fun a => by
    fin_cases a <;> simp only [e, extra] <;> split_ifs <;>
      simp_all
  let G : functions 2 := entry 0 0 0 ^ i * entry 0 1 1 ^ j
  let num : functions 2 :=
    G * ∏ a, coordinate a ^ (e a + extra a).toNat * vecEntry 1 ^ (2 * extra a)
  let z : (lineBundle m).Local J :=
    LocalizedModule.mk (num : (lineBundle m).carrier) ⟨coverFunction J ^ N, N, rfl⟩
  have hval : ∀ p, evalAt p (coverFunction J) ≠ 0 → value p z =
      p.X 0 0 ^ i * p.X 1 1 ^ j * ∏ a, evalAt p (coordinate a) ^ e a := fun p hp => by
    have hcov : evalAt p (coverFunction J) =
        ∏ a, if chart a ∈ J then p.v 1 ^ 2 * evalAt p (coordinate a) else 1 := by
      rw [map_prod]
      trans ∏ w ∈ (Finset.univ.filter fun a => chart a ∈ J).image chart,
        evalAt p (chartFunction w)
      · refine Finset.prod_congr (Finset.ext fun w => ?_) fun _ _ => rfl
        obtain ⟨a, rfl⟩ := eq_chart w
        simp [chart_injective.eq_iff]
      · rw [Finset.prod_image fun a _ b _ h => chart_injective h, Finset.prod_filter]
        exact Finset.prod_congr rfl fun a _ => by rw [evalAt_chart]
    refine (value_mk hp (num : (lineBundle m).carrier) _).trans ?_
    show evalAt p num / evalAt p (coverFunction J ^ N) = _
    rw [map_pow, div_eq_iff (pow_ne_zero _ hp), map_mul, map_prod, hcov, ← Finset.prod_pow,
      map_mul, map_pow, map_pow, show evalAt p (entry 0 0 0) = p.X 0 0 from rfl,
      show evalAt p (entry 0 1 1) = p.X 1 1 from rfl,
      mul_assoc (p.X 0 0 ^ i * p.X 1 1 ^ j), ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    rw [map_mul, map_pow, map_pow, show evalAt p (vecEntry 1) = p.v 1 from rfl]
    by_cases ha : chart a ∈ J
    · have hc : evalAt p (coordinate a) ≠ 0 := by
        have := evalAt_chart_ne_zero hp ha
        rw [evalAt_chart] at this
        exact right_ne_zero_of_mul this
      have hx : extra a = N := if_pos ha
      rw [if_pos ha, ← zpow_natCast (evalAt p (coordinate a)), Int.toNat_of_nonneg (he a), hx,
        zpow_add₀ hc, zpow_natCast, mul_pow, pow_mul]
      ring
    · have hx : extra a = 0 := if_neg ha
      have h0 : 0 ≤ e a := by simpa [hx] using he a
      rw [if_neg ha, hx, one_pow, mul_one, ← zpow_natCast (evalAt p (coordinate a)),
        Int.toNat_of_nonneg (by simpa using h0)]
      simp
  have hprod : ∀ (f : Fin 2 → ℂ), ∏ a, f a ^ e a = f 0 ^ (m - k) * f 1 ^ k := fun f => by
    simp [Fin.prod_univ_two, e]
  refine ⟨z, ⟨fun c => ?_, fun s => ?_⟩, fun x₀ x₁ => ?_⟩
  · rw [← sub_eq_zero]
    refine eq_zero_of_value fun p hp => ?_
    rw [← valueMap_apply, map_sub, valueMap_apply, valueMap_apply, value_localRep _ _ hp,
      twistCharacter_root, one_mul, rootSubgroup_inv, sub_eq_zero]
    obtain ⟨h0, h1, -⟩ := root_smul_entries (-c) p
    rw [hval _ (cover_smul_ne_zero _ hp), hval _ hp]
    simp only [h0, h1, coordinate_root_smul]
  · rw [eq_torusElement s]
    generalize s.2.1 0 0 = d₀, s.2.1 0 1 = d₁, s.2.2.1 = l, s.2.2.2 = μ
    rw [← sub_eq_zero]
    refine eq_zero_of_value fun p hp => ?_
    obtain ⟨p', rfl⟩ : ∃ p', strongIncl Unit 2 1 (torusElement d₀ d₁ l μ) • p' = p :=
      ⟨_, smul_inv_smul _ p⟩
    have hp' : evalAt p' (coverFunction J) ≠ 0 := by
      simpa using cover_smul_ne_zero (J := J) (strongIncl Unit 2 1 (torusElement d₀ d₁ l μ))⁻¹ hp
    rw [← valueMap_apply, map_sub, valueMap_apply, valueMap_apply, value_localRep _ _ hp,
      inv_smul_smul, twistCharacter_torus, value_smul, sub_eq_zero, hval _ hp', hval _ hp, hprod,
      hprod, diag_torus_smul, diag_torus_smul, coordinate_torus_smul, coordinate_torus_smul]
    simp only [torusElement, Matrix.cons_val_zero, Matrix.cons_val_one]
    have key : (l : ℂ) ^ (-(4 * k - 2 * m - 2 * ((i + j : ℕ) : ℤ))) * (μ : ℂ) ^ (-(2 * k)) *
        ((((l : ℂ) ^ 2)⁻¹) ^ i * (((l : ℂ) ^ 2)⁻¹) ^ j) * ((d₀ : ℂ) * (l : ℂ)⁻¹) ^ (m - k) *
        ((d₀ : ℂ) * ((l : ℂ) ^ 3 * (μ : ℂ) ^ 2)) ^ k = ((l : ℂ) * d₀) ^ m := by
      have hl : (l : ℂ) ≠ 0 := l.ne_zero
      have hd : (d₀ : ℂ) ≠ 0 := d₀.ne_zero
      rw [show ((l : ℂ) ^ 2)⁻¹ = (l : ℂ) ^ (-2 : ℤ) by rw [zpow_neg]; norm_cast,
        show (l : ℂ)⁻¹ = (l : ℂ) ^ (-1 : ℤ) from (zpow_neg_one _).symm,
        ← zpow_natCast (l : ℂ) 3, ← zpow_natCast (μ : ℂ) 2]
      simp only [mul_zpow, ← zpow_natCast (_ ^ (-2 : ℤ)), ← zpow_mul]
      trans (l : ℂ) ^ (-(4 * k - 2 * m - 2 * ((i + j : ℕ) : ℤ)) + (-2 * (i : ℤ)) + (-2 * (j : ℤ)) +
          -1 * (m - k) + ((3 : ℕ) : ℤ) * k) * (μ : ℂ) ^ (-(2 * k) + ((2 : ℕ) : ℤ) * k) *
          (d₀ : ℂ) ^ (m - k + k)
      · simp only [zpow_add₀ hl, zpow_add₀ μ.ne_zero, zpow_add₀ hd]
        ring
      · rw [show -(2 * k) + ((2 : ℕ) : ℤ) * k = 0 by push_cast; ring, zpow_zero, mul_one,
          sub_add_cancel]
        congr 2
        push_cast
        ring
    rw [← key]
    simp only [mul_zpow, mul_pow]
    ring
  · rw [sliceValue, hval _ (by rw [cover_slicePoint]; exact one_ne_zero), hprod,
      coordinate_slicePoint, coordinate_slicePoint]
    simp [slicePoint]

end Weight

/-! ### Homogeneous functions of the diagonal entries -/

/-- A function at the normalised triples is a polynomial in the two diagonal entries. -/
theorem exists_polynomial_slice (f : functions 2) :
    ∃ P : MvPolynomial (Fin 2) ℂ, ∀ x₀ x₁,
      MvPolynomial.eval ![x₀, x₁] P = evalAt (slicePoint x₀ x₁ 1 1) f := by
  obtain ⟨f, hf⟩ := f
  show ∃ P : MvPolynomial (Fin 2) ℂ, ∀ x₀ x₁, _ = f (slicePoint x₀ x₁ 1 1)
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨⟨b, r, c⟩, rfl⟩ | ⟨r, rfl⟩
    · refine ⟨if b = 0 ∧ r = c then MvPolynomial.X r else
        MvPolynomial.C (if r = 0 ∧ c = 1 then 1 else 0), fun x₀ x₁ => ?_⟩
      fin_cases b <;> fin_cases r <;> fin_cases c <;> simp [pair, slicePoint]
    · refine ⟨MvPolynomial.C (if r = 1 then 1 else 0), fun x₀ x₁ => ?_⟩
      fin_cases r <;> simp [slicePoint]
  | algebraMap c => exact ⟨MvPolynomial.C c, fun _ _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨Q, hQ⟩ := hg
    exact ⟨P + Q, fun _ _ => by simp [hP, hQ]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨Q, hQ⟩ := hg
    exact ⟨P * Q, fun _ _ => by simp [hP, hQ]⟩

/-- A polynomial scaled by the power `d` is a combination of the monomials of degree `d`. -/
theorem exists_homogeneous (P : MvPolynomial (Fin 2) ℂ) (d : ℤ)
    (h : ∀ c x₀ x₁, c ≠ 0 → MvPolynomial.eval ![c * x₀, c * x₁] P =
      c ^ d * MvPolynomial.eval ![x₀, x₁] P) :
    (d < 0 → ∀ x₀ x₁, MvPolynomial.eval ![x₀, x₁] P = 0) ∧
      ∀ n : ℕ, d = n → ∃ a : Fin (n + 1) → ℂ, ∀ x₀ x₁, MvPolynomial.eval ![x₀, x₁] P =
        ∑ i, a i * (x₀ ^ (i : ℕ) * x₁ ^ (n - i)) := by
  classical
  let Q : ℂ → ℂ → Polynomial ℂ := fun x₀ x₁ => ∑ s ∈ P.support,
    Polynomial.C (P.coeff s * (x₀ ^ s 0 * x₁ ^ s 1)) * Polynomial.X ^ (s 0 + s 1)
  have hQ : ∀ c x₀ x₁, (Q x₀ x₁).eval c = MvPolynomial.eval ![c * x₀, c * x₁] P :=
    fun c x₀ x₁ => by
      rw [MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [Fin.prod_univ_two, mul_pow, pow_add]
      ring
  have hinf : ({0}ᶜ : Set ℂ).Infinite := (Set.finite_singleton 0).infinite_compl
  refine ⟨fun hd x₀ x₁ => ?_, fun n hn => ?_⟩
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, d = -((r : ℤ) + 1) := ⟨(-d - 1).toNat, by omega⟩
    have e := Polynomial.eq_of_infinite_eval_eq (Polynomial.X ^ (r + 1) * Q x₀ x₁)
      (Polynomial.C (MvPolynomial.eval ![x₀, x₁] P)) (hinf.mono fun c hc => by
        show _ = _
        rw [Polynomial.eval_mul, hQ, h c x₀ x₁ hc, hr, zpow_neg, ← Nat.cast_succ, zpow_natCast]
        simp [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (show c ≠ 0 from hc))])
    have e' := congrArg (Polynomial.eval 0) e
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow r.succ_ne_zero,
      zero_mul, Polynomial.eval_C] at e'
    exact e'.symm
  · have key : ∀ x₀ x₁, MvPolynomial.eval ![x₀, x₁] P = (Q x₀ x₁).coeff n := fun x₀ x₁ => by
      have e := Polynomial.eq_of_infinite_eval_eq (Q x₀ x₁)
        (Polynomial.C (MvPolynomial.eval ![x₀, x₁] P) * Polynomial.X ^ n)
        (hinf.mono fun c hc => by
          show _ = _
          rw [hQ, h c x₀ x₁ hc, hn, zpow_natCast]
          rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
            mul_comm])
      rw [e]
      simp
    have hmem : (fun x : ℂ × ℂ => MvPolynomial.eval ![x.1, x.2] P) ∈ Submodule.span ℂ
        (Set.range fun (i : Fin (n + 1)) (x : ℂ × ℂ) => x.1 ^ (i : ℕ) * x.2 ^ (n - i)) := by
      rw [show (fun x : ℂ × ℂ => MvPolynomial.eval ![x.1, x.2] P) = ∑ s ∈ P.support with
          s 0 + s 1 = n, P.coeff s • fun x : ℂ × ℂ => x.1 ^ s 0 * x.2 ^ s 1 from funext fun x => by
        simp only [key, Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun s _ => if_congr eq_comm rfl rfl]
      refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨s 0, by have := (Finset.mem_filter.1 hs).2; omega⟩,
        by simp [← (Finset.mem_filter.1 hs).2]⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
    exact ⟨a, fun x₀ x₁ => (congrFun ha (x₀, x₁)).symm.trans (by simp [Finset.sum_apply])⟩

/-- The monomials of one degree are independent functions. -/
theorem eq_zero_of_monomials {n : ℕ} {a : Fin (n + 1) → ℂ}
    (h : ∀ x₀ x₁ : ℂ, ∑ i, a i * (x₀ ^ (i : ℕ) * x₁ ^ (n - i)) = 0) : a = 0 := by
  have e : (∑ i, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) = 0 :=
    Polynomial.funext fun x => by simpa [Polynomial.eval_finsetSum] using h x 1
  funext i
  simpa [Polynomial.coeff_X_pow, Fin.val_inj] using congrArg (fun f => Polynomial.coeff f i) e

/-- The value at the normalised triples of a section of a weight is homogeneous. -/
theorem IsWeight.exists_monomials {m k d : ℤ} {J : Finset (ChartIndex 2)}
    {z : (lineBundle m).Local J} (hz : IsWeight (4 * k - 2 * m - 2 * d) (2 * k) z) :
    (d < 0 → ∀ x₀ x₁, sliceValue z x₀ x₁ = 0) ∧
      ∀ n : ℕ, d = n → ∃ a : Fin (n + 1) → ℂ, ∀ x₀ x₁, sliceValue z x₀ x₁ =
        ∑ i, a i * (x₀ ^ (i : ℕ) * x₁ ^ (n - i)) := by
  induction z using LocalizedModule.induction_on with
  | h x s =>
    obtain ⟨P, hP⟩ := exists_polynomial_slice (asFunction x)
    obtain ⟨N, hN⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
    have e : ∀ x₀ x₁, sliceValue (LocalizedModule.mk x s : (lineBundle m).Local J) x₀ x₁ =
        MvPolynomial.eval ![x₀, x₁] P := fun x₀ x₁ => by
      rw [sliceValue, value_mk (by rw [cover_slicePoint]; exact one_ne_zero), ← hN, map_pow,
        cover_slicePoint, one_pow, div_one, hP]
    simp only [e]
    exact exists_homogeneous P d fun c x₀ x₁ hc => by
      simpa only [e] using hz.sliceValue_scale hc x₀ x₁

end StatementNotions.FreeHilbertTwo
