import Canon.OblomkovRozansky.FreeHilbert
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Tests of the stable locus of the free flag Hilbert scheme
-/

noncomputable section

namespace OblomkovRozansky.FreeHilbertSanity

open Matrix MatrixFactorization FreeTriple

variable {n : ℕ}

/-- The triple of two strands with the given upper entries. -/
def pairTriple (a b c y v₀ v₁ : ℂ) : FreeTriple 2 where
  X := !![a, b; 0, c]
  Y := !![0, y; 0, 0]
  v := ![v₀, v₁]
  upper := fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢
  strictlyUpper := fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢

/-- The triple of one strand. -/
def oneTriple (x v : ℂ) : FreeTriple 1 where
  X := !![x]
  Y := 0
  v := ![v]
  upper := fun i j h => absurd h (by simp [Subsingleton.elim i j])
  strictlyUpper := fun _ _ _ => rfl

/-- The group element `(b, λ, μ)` on `n` strands. -/
def element (b : borelSubgroup n) (l m : ℂˣ) : EquivGroup Unit n 1 :=
  ((), fun _ => b, l, m)

theorem entries_upper_of_triple (p : FreeTriple n) (i j : Fin n) :
    (j < i → p.X i j = 0) ∧ (j ≤ i → p.Y i j = 0) :=
  ⟨fun h => p.upper h, fun h => p.strictlyUpper h⟩

theorem every_upper_pair_is_a_triple (X Y : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (hX : X.BlockTriangular id) (hY : ∀ ⦃i j : Fin n⦄, j ≤ i → Y i j = 0) :
    ∃! p : FreeTriple n, p.X = X ∧ p.Y = Y ∧ p.v = v :=
  ⟨⟨X, Y, v, hX, hY⟩, ⟨rfl, rfl, rfl⟩, fun p hp => FreeTriple.ext hp.1 hp.2.1 hp.2.2⟩

theorem no_triple_with_diagonal_Y : ¬∃ p : FreeTriple 2, p.Y 0 0 = 1 := fun ⟨_, hp⟩ =>
  one_ne_zero (hp.symm.trans (FreeTriple.strictlyUpper _ le_rfl))

theorem diagonal_X_allowed : ∃ p : FreeTriple 2, p.X 0 0 = 1 ∧ p.X 0 1 = 1 ∧ p.Y 0 1 = 1 :=
  ⟨pairTriple 1 1 0 1 0 0, by simp [pairTriple]⟩

theorem smul_scalars (l m : ℂˣ) (p : FreeTriple n) :
    ((element (n := n) (1 : borelSubgroup n) l m) • p).X = ((l : ℂ) ^ 2)⁻¹ • p.X ∧
      ((element (n := n) (1 : borelSubgroup n) l m) • p).Y = ((l : ℂ) ^ 2 * (m : ℂ) ^ 2) • p.Y ∧
        ((element (n := n) (1 : borelSubgroup n) l m) • p).v = (l : ℂ) • p.v := by
  refine ⟨?_, ?_, ?_⟩
  · show pairFactor ((element (n := n) (1 : borelSubgroup n) l m)) 0 • conj (matrixPart ((element (n := n) (1 : borelSubgroup n) l m))) p.pair 0 = _
    simp [element, pairFactor, conj, pair, matrixPart]
  · show pairFactor ((element (n := n) (1 : borelSubgroup n) l m)) 1 • conj (matrixPart ((element (n := n) (1 : borelSubgroup n) l m))) p.pair 1 = _
    simp [element, pairFactor, conj, pair, matrixPart]
  · show (l : ℂ) • (matrixPart ((element (n := n) (1 : borelSubgroup n) l m)) : Matrix (Fin n) (Fin n) ℂ) *ᵥ p.v = _
    simp [element, matrixPart]

theorem smul_borel (b : borelSubgroup n) (p : FreeTriple n) :
    let g : GL (Fin n) ℂ := b
    (element b 1 1 • p).X * (g : Matrix (Fin n) (Fin n) ℂ) = (g : Matrix _ _ ℂ) * p.X ∧
      (element b 1 1 • p).Y * (g : Matrix (Fin n) (Fin n) ℂ) = (g : Matrix _ _ ℂ) * p.Y ∧
        (element b 1 1 • p).v = (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ p.v := by
  refine ⟨?_, ?_, ?_⟩
  · show (pairFactor (element b 1 1) 0 • conj (matrixPart (element b 1 1)) p.pair 0) * _ = _
    simp [element, pairFactor, conj, pair, matrixPart, Matrix.mul_assoc]
  · show (pairFactor (element b 1 1) 1 • conj (matrixPart (element b 1 1)) p.pair 1) * _ = _
    simp [element, pairFactor, conj, pair, matrixPart, Matrix.mul_assoc]
  · show ((1 : ℂˣ) : ℂ) • (matrixPart (element b 1 1) : Matrix (Fin n) (Fin n) ℂ) *ᵥ p.v = _
    simp [element, matrixPart]

theorem transvection_moves (a b c y v₀ v₁ t : ℂ) :
    element (borelTransvection (0 : Fin 2) 1 (by decide) t) 1 1 • pairTriple a b c y v₀ v₁ =
      pairTriple a (b + t * c - t * a) c y (v₀ + t * v₁) v₁ := by
  refine FreeTriple.ext ?_ ?_ ?_
  · show pairFactor _ 0 • conj _ (pairTriple a b c y v₀ v₁).pair 0 = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [element, pairFactor, conj, pair, pairTriple, matrixPart, borelTransvection,
        transvection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring
  · show pairFactor _ 1 • conj _ (pairTriple a b c y v₀ v₁).pair 1 = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [element, pairFactor, conj, pair, pairTriple, matrixPart, borelTransvection,
        transvection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · show ((1 : ℂˣ) : ℂ) • _ *ᵥ (pairTriple a b c y v₀ v₁).v = _
    ext i
    fin_cases i <;>
      simp [element, pairTriple, matrixPart, borelTransvection, transvection, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- The action of the space is the action on triples. -/
theorem space_smul (h : EquivGroup Unit n 1) (p : (freeTripleSpace n).Point) :
    HSMul.hSMul h p = (HSMul.hSMul h (show FreeTriple n from p) : FreeTriple n) :=
  rfl

/-- `T_sc` acts on the two matrices of a point of the space by `torusScaling`, that is by
`(λ⁻² X, λ² μ² Y)`, and on its vector by `λ`. -/
theorem space_torus (l m : ℂˣ) (p q : (freeTripleSpace n).Point)
    (hq : q = element (1 : borelSubgroup n) l m • p) :
    (FreeTriple.X q, FreeTriple.Y q) = torusScaling (l, m) (FreeTriple.X p, FreeTriple.Y p) ∧
      FreeTriple.v q = (l : ℂ) • FreeTriple.v p := by
  subst hq
  have h := smul_scalars (n := n) l m p
  refine ⟨Prod.ext (h.1.trans ?_) (h.2.1.trans ?_), h.2.2⟩ <;> simp [torusScaling]

/-- The functions on the space that are the entries of `X`, of `Y` and of the vector have the weights
`λ²`, `λ⁻² μ⁻²` and `λ⁻¹` under translation by `(λ, μ)`. -/
theorem function_weights (l m : ℂˣ) (i j : Fin n) (p q : (freeTripleSpace n).Point)
    (hq : element (1 : borelSubgroup n) l m • q = p) :
    FreeTriple.X q i j = (l : ℂ) ^ 2 * FreeTriple.X p i j ∧
      FreeTriple.Y q i j = ((l : ℂ) ^ 2 * (m : ℂ) ^ 2)⁻¹ * FreeTriple.Y p i j ∧
        FreeTriple.v q i = (l : ℂ)⁻¹ * FreeTriple.v p i := by
  subst hq
  have h := smul_scalars (n := n) l m q
  refine ⟨Eq.symm ((congrArg _ (congrFun₂ h.1 i j)).trans ?_),
    Eq.symm ((congrArg _ (congrFun₂ h.2.1 i j)).trans ?_),
    Eq.symm ((congrArg _ (congrFun h.2.2 i)).trans ?_)⟩
  · rw [Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (by simp)]
  · rw [Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (by simp)]
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (by simp)]

theorem coordinates_regular (i j : Fin n) :
    (fun p : FreeTriple n => p.X i j) ∈ (freeTripleSpace n).ring ∧
      (fun p : FreeTriple n => p.Y i j) ∈ (freeTripleSpace n).ring ∧
        (fun p : FreeTriple n => p.v i) ∈ (freeTripleSpace n).ring :=
  ⟨(entry 0 i j).2, (entry 1 i j).2, (vecEntry i).2⟩

/-- A regular function is a polynomial along the line of the triples `(0, 0, t)`. -/
theorem comp_oneTriple_mem {f : FreeTriple 1 → ℂ} (hf : f ∈ (freeTripleSpace 1).ring) :
    (fun t => f (oneTriple 0 t)) ∈ polyRing := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨b, i, j⟩, rfl⟩ | ⟨i, rfl⟩
    · convert polyRing.zero_mem using 1
      funext t
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      fin_cases b <;> simp [pair, oneTriple]
    · convert id_mem_polyRing using 1
      funext t
      simp [oneTriple]
  | algebraMap c => exact polyRing.algebraMap_mem c
  | add x y _ _ hx hy => exact polyRing.add_mem hx hy
  | mul x y _ _ hx hy => exact polyRing.mul_mem hx hy

theorem indicator_not_regular :
    (fun p : FreeTriple 1 => if p.v 0 = 0 then (1 : ℂ) else 0) ∉ (freeTripleSpace 1).ring := by
  intro h
  have h' : (fun t : ℂ => if t = 0 then (1 : ℂ) else 0) ∈ polyRing := by
    simpa [oneTriple] using comp_oneTriple_mem h
  obtain ⟨d, hd⟩ := exists_hasDerivAt_of_mem_polyRing h' 0
  have h1 := hd.continuousAt.tendsto.comp
    (show Filter.Tendsto (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) Filter.atTop (nhds 0) from
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have h2 : (fun k : ℕ => if (1 : ℂ) / ((k : ℂ) + 1) = 0 then (1 : ℂ) else 0) = fun _ => 0 :=
    funext fun k => if_neg (by simp [Nat.cast_add_one_ne_zero k])
  simp only [Function.comp_def, h2, if_true] at h1
  exact one_ne_zero (tendsto_nhds_unique h1 tendsto_const_nhds)

theorem stable_one_iff (x v : ℂ) : oneTriple x v ∈ stableLocus 1 ↔ v ≠ 0 := by
  rw [mem_stableLocus_iff_adjoin]
  constructor
  · intro h hv
    obtain ⟨f, -, hf⟩ := h ![1]
    simpa [oneTriple, hv, mulVec, dotProduct] using congrFun hf 0
  · intro hv w
    refine ⟨algebraMap ℂ _ (w 0 / v), Subalgebra.algebraMap_mem _ _, ?_⟩
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [oneTriple, Algebra.algebraMap_eq_smul_one, smul_mulVec, hv]

theorem stable_by_X : pairTriple 0 1 0 0 0 1 ∈ stableLocus 2 := by
  rw [mem_stableLocus_iff_adjoin]
  intro w
  refine ⟨w 0 • !![0, 1; 0, 0] + w 1 • 1, add_mem
    (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp [pairTriple])) _)
    (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _), ?_⟩
  ext i
  fin_cases i <;> simp [pairTriple, mulVec, dotProduct]

theorem stable_by_Y : pairTriple 0 0 0 1 0 1 ∈ stableLocus 2 := by
  rw [mem_stableLocus_iff_adjoin]
  intro w
  refine ⟨w 0 • !![0, 1; 0, 0] + w 1 • 1, add_mem
    (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp [pairTriple])) _)
    (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _), ?_⟩
  ext i
  fin_cases i <;> simp [pairTriple, mulVec, dotProduct]

theorem not_stable_first_vector (a b c y : ℂ) : pairTriple a b c y 1 0 ∉ stableLocus 2 := by
  intro h
  let U : Submodule ℂ (Fin 2 → ℂ) := LinearMap.ker (LinearMap.proj (1 : Fin 2))
  have hU : U = ⊤ := h U (by simp [U, pairTriple]) fun k w hw => by
    have hw' : w 1 = 0 := hw
    show (_ *ᵥ w) 1 = 0
    fin_cases k <;> simp [pair, pairTriple, mulVec, dotProduct, hw']
  have : (Pi.single 1 1 : Fin 2 → ℂ) ∈ U := hU ▸ Submodule.mem_top
  simp [U] at this

theorem not_stable_scalar_matrices (a v₀ v₁ : ℂ) : pairTriple a 0 a 0 v₀ v₁ ∉ stableLocus 2 := by
  intro h
  let U : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {![v₀, v₁]}
  have hU : U = ⊤ := h U (Submodule.mem_span_singleton_self _) fun k w hw => by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
    refine Submodule.mem_span_singleton.2 ⟨(![a, 0] : Fin 2 → ℂ) k * r, ?_⟩
    ext i
    fin_cases k <;> fin_cases i <;> simp [pair, pairTriple, mulVec, dotProduct] <;> ring
  have hle := finrank_span_le_card (R := ℂ) ({![v₀, v₁]} : Set (Fin 2 → ℂ))
  rw [show Submodule.span ℂ {![v₀, v₁]} = ⊤ from hU, finrank_top] at hle
  simp at hle

theorem stable_invariant (h : EquivGroup Unit n 1) (p : FreeTriple n)
    (hp : p ∈ stableLocus n) : h • p ∈ stableLocus n :=
  smul_mem_stableLocus h hp

theorem chartMinor_one (x v : ℂ) :
    evalAt (oneTriple x v) (chartMinor fun _ => []) = v := by
  rw [evalAt_chartMinor, cornerMinors, Fin.prod_univ_one, cornerMinor,
    det_eq_elem_of_subsingleton _ ⟨0, le_rfl⟩]
  simp [cornerBlock, wordMatrix, wordVec, oneTriple]

theorem chartMinor_two (a b c y v₀ v₁ : ℂ) :
    evalAt (pairTriple a b c y v₀ v₁) (chartMinor ![[0], []]) =
      ((a * v₀ + b * v₁) * v₁ - v₀ * (c * v₁)) * v₁ := by
  rw [evalAt_chartMinor, cornerMinors_succ, cornerMinors, Fin.prod_univ_one, cornerMinor,
    det_eq_elem_of_subsingleton _ (⟨0, le_rfl⟩ : {r : Fin 1 // 0 ≤ r}), det_fin_two]
  simp [cornerBlock, wordMatrix, wordVec, pair, pairTriple, mulVec, dotProduct]

theorem chart_word_two : (fun _ => [] : Fin 1 → List (Fin 2)) ∈ chartTuples 1 ∧
    (Fin.cons [1] fun _ => [] : Fin 2 → List (Fin 2)) ∈ chartTuples 2 :=
  ⟨rfl, ⟨((1, 0), ⟨fun _ => [], rfl⟩), rfl⟩⟩

theorem charts_cover (p : FreeTriple n) :
    p ∈ stableLocus n ↔ ∃ w : ChartIndex n, evalAt p (chartMinor (ofLex w.1)) ≠ 0 :=
  mem_stableLocus_iff_exists_chart p

theorem torus_weights (l m : ℂˣ) (p : FreeTriple 2) :
    ((((), fun _ => (1 : borelSubgroup 2), l, m) : EquivGroup Unit 2 1) • p).Y 0 1 =
      ((l : ℂ) ^ 2 * (m : ℂ) ^ 2) * p.Y 0 1 := by
  have h := congrFun₂ (smul_scalars l m p).2.1 0 1
  rw [Matrix.smul_apply, smul_eq_mul] at h
  exact h

theorem vector_weight (l : ℂˣ) (p : FreeTriple 1) :
    ((((), fun _ => (1 : borelSubgroup 1), l, (1 : ℂˣ)) : EquivGroup Unit 1 1) • p).v 0 =
      (l : ℂ) * p.v 0 :=
  congrFun (smul_scalars l 1 p).2.2 0

theorem stable_through_Y_alone :
    ∃ p : FreeTriple 2, p.X = 0 ∧ p ∈ stableLocus 2 :=
  ⟨pairTriple 0 0 0 1 0 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [pairTriple],
    stable_by_Y⟩

theorem not_stable_of_zero_matrices (p : FreeTriple 2) (hX : p.X = 0) (hY : p.Y = 0) :
    p ∉ stableLocus 2 := by
  have hp : p = pairTriple 0 0 0 0 (p.v 0) (p.v 1) := FreeTriple.ext
    (hX.trans (by ext i j; fin_cases i <;> fin_cases j <;> simp [pairTriple]))
    (hY.trans (by ext i j; fin_cases i <;> fin_cases j <;> simp [pairTriple]))
    (by ext i; fin_cases i <;> simp [pairTriple])
  rw [hp]
  exact not_stable_scalar_matrices 0 _ _

theorem chartMinor_last_corner (p : FreeTriple 2) :
    evalAt p (chartMinor ![[0], []]) =
      ((p.X 0 0 * p.v 0 + p.X 0 1 * p.v 1) * p.v 1 - p.v 0 * (p.X 1 1 * p.v 1)) * p.v 1 := by
  have hp : p = pairTriple (p.X 0 0) (p.X 0 1) (p.X 1 1) (p.Y 0 1) (p.v 0) (p.v 1) :=
    FreeTriple.ext
      (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [pairTriple]
        exact p.upper (show (0 : Fin 2) < 1 by decide))
      (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [pairTriple] <;> exact p.strictlyUpper (by decide))
      (by ext i; fin_cases i <;> simp [pairTriple])
  conv_lhs => rw [hp]
  exact chartMinor_two _ _ _ _ _ _

/-- The diagonal entries of an element of `B` are nonzero. -/
theorem borel_diag_ne_zero (b : borelSubgroup n) (i : Fin n) :
    (b : GL (Fin n) ℂ).val i i ≠ 0 := fun h0 =>
  ((Matrix.isUnit_iff_isUnit_det _).1 (b : GL (Fin n) ℂ).isUnit).ne_zero
    ((Matrix.det_of_isUpperTriangular b.2).trans (Finset.prod_eq_zero (Finset.mem_univ i) h0))

/-- The chart minor of a tuple is multiplied by a nonzero constant under each element of
`B × T_sc`, so that the open set of the chart is stable under the group. -/
theorem chartMinor_semiinvariant (w : Fin n → List (Fin 2)) (h : EquivGroup Unit n 1) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ p, evalAt (h • p) (chartMinor w) = c * evalAt p (chartMinor w) := by
  refine ⟨chartWeight w h, mul_ne_zero ?_ ?_, fun p => evalAt_smul_chartMinor h p w⟩ <;>
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun r _ => ?_
  · refine mul_ne_zero h.2.2.1.ne_zero (List.prod_ne_zero ?_)
    simp only [List.mem_map, not_exists, not_and]
    intro a _
    fin_cases a <;> simp [pairFactor]
  · exact borel_diag_ne_zero (h.2.1 0) r

/-- A chart minor does not change under the elementary unipotent elements of `B`. -/
theorem chartMinor_transvection (w : Fin n → List (Fin 2)) (i j : Fin n) (hij : i < j) (t : ℂ)
    (p : FreeTriple n) :
    evalAt (element (borelTransvection i j hij t) 1 1 • p) (chartMinor w) =
      evalAt p (chartMinor w) := by
  rw [evalAt_smul_chartMinor]
  have hf : pairFactor (element (borelTransvection i j hij t) 1 1) = fun _ => 1 := by
    funext a
    fin_cases a <;> simp [pairFactor, element]
  have hne : ∀ r : Fin n, ¬(i = r ∧ j = r) := fun r e => hij.ne (e.1.trans e.2.symm)
  rw [chartWeight, hf]
  simp [element, matrixPart, transvection, hne]

/-- The open set of a chart is stable under `B` and under the torus. -/
theorem chart_open_stable (w : Fin n → List (Fin 2)) (h : EquivGroup Unit n 1)
    (p : FreeTriple n) :
    evalAt (h • p) (chartMinor w) ≠ 0 ↔ evalAt p (chartMinor w) ≠ 0 := by
  obtain ⟨c, hc, e⟩ := chartMinor_semiinvariant w h
  simp [e, hc]

/-- The value of the chart minor of one letter on two strands. -/
theorem chartMinor_two_letter (a : Fin 2) (p : FreeTriple 2) :
    evalAt p (chartMinor ![[a], []]) =
      p.v 1 * p.v 1 * (p.pair a 0 1 * p.v 1 + (p.pair a 0 0 - p.pair a 1 1) * p.v 0) := by
  have h := p.blockTriangular_pair a (show id (0 : Fin 2) < id 1 by decide)
  rw [evalAt_chartMinor, cornerMinors_succ, cornerMinors, Fin.prod_univ_one, cornerMinor,
    det_eq_elem_of_subsingleton _ (⟨0, le_rfl⟩ : {r : Fin 1 // 0 ≤ r}), det_fin_two]
  simp [cornerBlock, wordMatrix, wordVec, mulVec, dotProduct, h]
  ring

/-- On two strands the open set of a chart consists of the translates under `B` of the slice of the
source, `v = e₂` and the entry `(1, 2)` of the letter equal to `1`, and each point is such a
translate in exactly one way. -/
theorem chart_eq_orbit_of_slice (a : Fin 2) (p : FreeTriple 2) :
    evalAt p (chartMinor ![[a], []]) ≠ 0 ↔
      ∃! b : borelSubgroup 2, (element b⁻¹ 1 1 • p).v = ![0, 1] ∧
        (element b⁻¹ 1 1 • p).pair a 0 1 = 1 := by
  rw [chartMinor_two_letter]
  have hlow := p.blockTriangular_pair a (show id (0 : Fin 2) < id 1 by decide)
  have key : ∀ b : borelSubgroup 2,
      ((element b⁻¹ 1 1 • p).v = ![0, 1] ∧ (element b⁻¹ 1 1 • p).pair a 0 1 = 1) ↔
        (b : GL (Fin 2) ℂ).val 0 1 = p.v 0 ∧ (b : GL (Fin 2) ℂ).val 1 1 = p.v 1 ∧
          (b : GL (Fin 2) ℂ).val 0 0 =
            p.pair a 0 1 * p.v 1 + (p.pair a 0 0 - p.pair a 1 1) * p.v 0 := by
    intro b
    let g : GL (Fin 2) ℂ := b
    have hb : g.val 1 0 = 0 := b.2 (show id (0 : Fin 2) < id 1 by decide)
    have hf : pairFactor (element b⁻¹ 1 1) a = 1 := by
      fin_cases a <;> simp [pairFactor, element]
    have hA : g.val * (element b⁻¹ 1 1 • p).pair a = p.pair a * g.val := by
      rw [pair_smul]
      show g.val * (pairFactor (element b⁻¹ 1 1) a • _) = _
      rw [hf, one_smul]
      simp [conj, element, matrixPart, g, ← Matrix.mul_assoc]
    have h01 := congrFun₂ hA 0 1
    have h11 := congrFun₂ hA 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb, hlow] at h01 h11
    have hd : ∀ r, g.val r r ≠ 0 := fun r => borel_diag_ne_zero b r
    have hv : g.val *ᵥ (element b⁻¹ 1 1 • p).v = p.v := by
      simp [v_smul, element, matrixPart, g, mulVec_mulVec]
    have hA11 : (element b⁻¹ 1 1 • p).pair a 1 1 = p.pair a 1 1 :=
      mul_left_cancel₀ (hd 1) (by linear_combination h11)
    constructor
    · rintro ⟨e₁, e₂⟩
      rw [e₁] at hv
      have c0 := congrFun hv 0
      have c1 := congrFun hv 1
      simp [mulVec, dotProduct] at c0 c1
      refine ⟨c0, c1, ?_⟩
      rw [e₂, hA11] at h01
      linear_combination h01 + p.pair a 0 0 * c0 + p.pair a 0 1 * c1 - p.pair a 1 1 * c0
    · rintro ⟨c0, c1, c2⟩
      constructor
      · have e : g.val *ᵥ (element b⁻¹ 1 1 • p).v = g.val *ᵥ ![0, 1] := by
          rw [hv]
          funext r
          fin_cases r <;> simp [mulVec, dotProduct, g, c0, c1]
        exact Matrix.mulVec_injective_iff_isUnit.2 g.isUnit e
      · refine mul_left_cancel₀ (hd 0) ?_
        rw [hA11] at h01
        linear_combination h01 + (p.pair a 0 0 - p.pair a 1 1) * c0 + p.pair a 0 1 * c1 - c2
  constructor
  · intro h
    have h1 : p.v 1 ≠ 0 := fun e => h (by simp [e])
    have h2 := right_ne_zero_of_mul h
    let s := p.pair a 0 1 * p.v 1 + (p.pair a 0 0 - p.pair a 1 1) * p.v 0
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![s, p.v 0; 0, p.v 1]
    have hdet : M.det ≠ 0 := by simp [M, det_fin_two, s, h1, h2]
    let b : borelSubgroup 2 := ⟨GeneralLinearGroup.mkOfDetNeZero M hdet,
      fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp at hij
        rfl⟩
    refine ⟨b, (key b).2 ⟨rfl, rfl, rfl⟩, fun c hc => ?_⟩
    obtain ⟨c0, c1, c2⟩ := (key c).1 hc
    refine Subtype.ext (Units.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j
    · exact c2
    · exact c0
    · exact c.2 (show id (0 : Fin 2) < id 1 by decide)
    · exact c1
  · rintro ⟨b, hb, -⟩
    obtain ⟨-, c1, c2⟩ := (key b).1 hb
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact c1 ▸ borel_diag_ne_zero b 1
    · exact c1 ▸ borel_diag_ne_zero b 1
    · exact c2 ▸ borel_diag_ne_zero b 0

/-- `B` acts freely on each chart: an element fixing a triple of the chart is `1`. -/
theorem chart_action_free (w : Fin n → List (Fin 2)) (p : FreeTriple n) (b : borelSubgroup n)
    (hp : evalAt p (chartMinor w) ≠ 0) (hb : element b 1 1 • p = p) : b = 1 := by
  let g : GL (Fin n) ℂ := b
  have hf : pairFactor (element b 1 1) = fun _ => 1 := by
    funext a
    fin_cases a <;> simp [pairFactor, element]
  have hM : (g : Matrix (Fin n) (Fin n) ℂ) * wordMatrix p.pair p.v w =
      1 * wordMatrix p.pair p.v w := by
    rw [← wordMatrix_conj, one_mul]
    congr 1
    · conv_rhs => rw [← hb, pair_smul, hf]
      simp [element, matrixPart, g]
    · conv_rhs => rw [← hb, v_smul]
      simp [element, matrixPart, g]
  rw [evalAt_chartMinor] at hp
  exact Subtype.ext (Units.ext
    (((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_det_of_cornerMinors (isUnit_iff_ne_zero.2 hp))).mul_right_cancel hM))

/-- The tuple of powers of the second letter. -/
def yChain (n : ℕ) : Fin (n + 1) → List (Fin 2) :=
  fun i => List.replicate (n - i) 1

theorem yChain_mem_chartTuples : ∀ n, yChain n ∈ chartTuples (n + 1)
  | 0 => by
    show yChain 0 ∈ ({fun _ => []} : Set (Fin 1 → List (Fin 2)))
    exact funext fun i => by simp [yChain]
  | n + 1 => by
    refine ⟨((1, 0), ⟨yChain n, yChain_mem_chartTuples n⟩), funext fun i => ?_⟩
    cases i using Fin.cases <;> simp [yChain, List.replicate_succ]

/-- On the slice of the source whose ones are all next to the diagonal of `Y`, the minor of the
tuple of powers of `Y` is `1`, whatever `X` is. -/
theorem chartMinor_slice_Y (p : FreeTriple (n + 1)) (hv : p.v = Pi.single (Fin.last n) 1)
    (hY : ∀ i j : Fin (n + 1), p.Y i j = if (i : ℕ) + 1 = j then 1 else 0) :
    evalAt p (chartMinor (yChain n)) = 1 := by
  have hw : ∀ k, ∀ r : Fin (n + 1), k ≤ n →
      wordVec p.pair p.v (List.replicate k 1) r = if (r : ℕ) + k = n then 1 else 0 := by
    intro k
    induction k with
    | zero => intro r _; simp [wordVec, hv, Pi.single_apply, Fin.ext_iff]
    | succ k ih =>
      intro r hk
      rw [List.replicate_succ, wordVec, mulVec, dotProduct,
        Finset.sum_eq_single (⟨n - k, by omega⟩ : Fin (n + 1))]
      · rw [ih _ (by omega)]
        show p.Y r _ * _ = _
        rw [hY]
        simp only [show n - k + k = n by omega, if_true, mul_one]
        exact if_congr (by omega) rfl rfl
      · intro c _ hc
        rw [ih c (by omega), if_neg fun e => hc (Fin.ext (show (c : ℕ) = n - k by omega)),
          mul_zero]
      · simp
  have hone : wordMatrix p.pair p.v (yChain n) = 1 := by
    ext r i
    rw [wordMatrix, of_apply, yChain, hw _ _ (Nat.sub_le n i), Matrix.one_apply]
    simp only [Fin.ext_iff]
    exact if_congr (by have := i.is_le; omega) rfl rfl
  rw [evalAt_chartMinor, hone, cornerMinors]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [cornerMinor, cornerBlock, Matrix.submatrix_one _ Subtype.val_injective]

/-- The entries of a triple that may be chosen. -/
abbrev Coordinate (n : ℕ) : Type :=
  {q : Fin n × Fin n // q.1 ≤ q.2} ⊕ {q : Fin n × Fin n // q.1 < q.2} ⊕ Fin n

/-- The space is an affine space: a triple is a free choice of its entries. -/
def coordinates (n : ℕ) : (freeTripleSpace n).Point ≃ (Coordinate n → ℂ) where
  toFun p := Sum.elim (fun q => p.X q.1.1 q.1.2) (Sum.elim (fun q => p.Y q.1.1 q.1.2) p.v)
  invFun x :=
    { X := of fun i j => if h : i ≤ j then x (Sum.inl ⟨(i, j), h⟩) else 0
      Y := of fun i j => if h : i < j then x (Sum.inr (Sum.inl ⟨(i, j), h⟩)) else 0
      v := fun i => x (Sum.inr (Sum.inr i))
      upper := fun _ _ h => dif_neg (not_le.2 h)
      strictlyUpper := fun _ _ h => dif_neg (not_lt.2 h) }
  left_inv p := by
    refine FreeTriple.ext ?_ ?_ rfl
    · ext i j
      by_cases h : i ≤ j
      · simp [h]
      · simpa [h] using (p.upper (not_le.1 h)).symm
    · ext i j
      by_cases h : i < j
      · simp [h]
      · simpa [h] using (p.strictlyUpper (not_lt.1 h)).symm
  right_inv x := by
    funext c
    rcases c with q | q | i
    · exact dif_pos q.2
    · exact dif_pos q.2
    · rfl

/-- The regular functions are the polynomials in the entries, with no relation among these. -/
theorem regular_iff_polynomial (f : (freeTripleSpace n).Point → ℂ) :
    f ∈ (freeTripleSpace n).ring ↔
      ∃! P : MvPolynomial (Coordinate n) ℂ, ∀ p, f p = MvPolynomial.eval (coordinates n p) P := by
  constructor
  · intro hf
    refine existsUnique_of_exists_of_unique ?_ fun P Q hP hQ => MvPolynomial.funext fun x => by
      have h := (hP ((coordinates n).symm x)).symm.trans (hQ _)
      rwa [Equiv.apply_symm_apply] at h
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨⟨b, i, j⟩, rfl⟩ | ⟨i, rfl⟩
      · fin_cases b
        · by_cases h : i ≤ j
          · exact ⟨MvPolynomial.X (Sum.inl ⟨(i, j), h⟩), fun p => by
              rw [MvPolynomial.eval_X]
              rfl⟩
          · exact ⟨0, fun p => by
              rw [map_zero]
              exact p.upper (not_le.1 h)⟩
        · by_cases h : i < j
          · exact ⟨MvPolynomial.X (Sum.inr (Sum.inl ⟨(i, j), h⟩)), fun p => by
              rw [MvPolynomial.eval_X]
              rfl⟩
          · exact ⟨0, fun p => by
              rw [map_zero]
              exact p.strictlyUpper (not_lt.1 h)⟩
      · exact ⟨MvPolynomial.X (Sum.inr (Sum.inr i)), fun p => by
          rw [MvPolynomial.eval_X]
          rfl⟩
    | algebraMap c => exact ⟨MvPolynomial.C c, fun p => by
        rw [MvPolynomial.eval_C]
        rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      exact ⟨P + Q, fun p => by
        rw [map_add, ← hP, ← hQ]
        rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      exact ⟨P * Q, fun p => by
        rw [map_mul, ← hP, ← hQ]
        rfl⟩
  · rintro ⟨P, hP, -⟩
    obtain rfl : f = fun p => MvPolynomial.eval (coordinates n p) P := funext hP
    clear hP
    induction P using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact (functions n).algebraMap_mem c
    | add P Q hP hQ =>
      simp only [map_add]
      exact (functions n).add_mem hP hQ
    | mul_X P c hP =>
      have hc : (fun p => coordinates n p c) ∈ functions n := by
        rcases c with q | q | i
        exacts [(entry 0 q.1.1 q.1.2).2, (entry 1 q.1.1 q.1.2).2, (vecEntry i).2]
      simp only [map_mul, MvPolynomial.eval_X]
      exact (functions n).mul_mem hP hc

/-- The regular functions of the stable triples: on each chart a regular function of the triples,
divided by a power of the function of the chart. -/
def stableRing (n : ℕ) : Subalgebra ℂ (stableLocus n → ℂ) where
  carrier := {f | ∀ w : ChartIndex n, ∃ (k : ℕ) (a : functions n), ∀ p : stableLocus n,
    evalAt p.1 (chartFunction w) ≠ 0 →
      evalAt p.1 (chartFunction w) ^ k * f p = evalAt p.1 a}
  mul_mem' {f g} hf hg w := by
    obtain ⟨k, a, ha⟩ := hf w
    obtain ⟨l, b, hb⟩ := hg w
    exact ⟨k + l, a * b, fun p hp => by
      rw [map_mul, ← ha p hp, ← hb p hp, Pi.mul_apply]
      ring⟩
  add_mem' {f g} hf hg w := by
    obtain ⟨k, a, ha⟩ := hf w
    obtain ⟨l, b, hb⟩ := hg w
    exact ⟨k + l, chartFunction w ^ l * a + chartFunction w ^ k * b, fun p hp => by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha p hp, ← hb p hp, Pi.add_apply]
      ring⟩
  algebraMap_mem' c w := ⟨0, algebraMap ℂ _ c, fun p _ => by
    rw [pow_zero, one_mul, AlgHom.commutes]
    rfl⟩

/-- The function of a chart changes by a regular function of the group element. -/
theorem exists_chart_factor (w : ChartIndex n) :
    ∃ u ∈ equivGroupRing unitFunctions n 1, ∀ h p,
      evalAt (h • p) (chartFunction w) * u h = evalAt p (chartFunction w) := by
  by_cases hw : ∃ q : FreeTriple n, evalAt q (chartFunction w) ≠ 0
  · obtain ⟨q, hq⟩ := hw
    refine ⟨fun h => (evalAt q (chartFunction w))⁻¹ * evalAt (h⁻¹ • q) (chartFunction w),
      Subalgebra.smul_mem _ (inv_mem_equivGroupRing (regularMaps_complex.1
        (linearMap_comp_mem_regularMaps (LinearMap.proj q)
          (curry_mem_regularMaps (regular_smul_freeTriple (chartFunction w).2))))) _, fun h p => ?_⟩
    obtain ⟨c, -, hc⟩ := chartMinor_semiinvariant (ofLex w.1) h⁻¹
    have e := hc (h • p)
    rw [inv_smul_smul] at e
    show _ * ((evalAt q (chartFunction w))⁻¹ * evalAt (h⁻¹ • q) (chartMinor (ofLex w.1))) = _
    rw [hc, mul_comm c, inv_mul_cancel_left₀ hq, e, mul_comm]
  · push Not at hw
    exact ⟨0, Subalgebra.zero_mem _, fun h p => by rw [hw, hw, zero_mul]⟩

/-- A regular function of the stable triples, at a moved triple of a chart. -/
theorem stableRing_smul {f : stableLocus n → ℂ} {w : ChartIndex n} {k : ℕ} {a : functions n}
    (ha : ∀ p : stableLocus n, evalAt p.1 (chartFunction w) ≠ 0 →
      evalAt p.1 (chartFunction w) ^ k * f p = evalAt p.1 a) {u : EquivGroup Unit n 1 → ℂ}
    (hu : ∀ h p, evalAt (h • p) (chartFunction w) * u h = evalAt p (chartFunction w))
    (h : EquivGroup Unit n 1) (p : stableLocus n) (hp : evalAt p.1 (chartFunction w) ≠ 0) :
    evalAt p.1 (chartFunction w) ^ k * f ⟨h • p.1, smul_mem_stableLocus h p.2⟩ =
      u h ^ k * evalAt (h • p.1) a := by
  rw [← hu h] at hp ⊢
  rw [← ha ⟨h • p.1, smul_mem_stableLocus h p.2⟩ (left_ne_zero_of_mul hp)]
  ring

/-- The action on the stable triples is regular. -/
theorem regular_smul_stable {f : stableLocus n → ℂ} (hf : f ∈ stableRing n) :
    (fun q : EquivGroup Unit n 1 × stableLocus n =>
      f ⟨q.1 • q.2.1, smul_mem_stableLocus q.1 q.2.2⟩) ∈
        prodRing (equivGroupRing unitFunctions n 1) (stableRing n) := by
  let E := equivGroupRing unitFunctions n 1
  let F : EquivGroup Unit n 1 → stableLocus n → ℂ := fun h p =>
    f ⟨h • p.1, smul_mem_stableLocus h p.2⟩
  choose c hc using fun p : stableLocus n => (mem_stableLocus_iff_exists_chart p.1).1 p.2
  choose k a ha using hf
  choose u hu hchart using exists_chart_factor (n := n)
  let L : ChartIndex n → (FreeTriple n → ℂ) →ₗ[ℂ] (stableLocus n → ℂ) := fun w =>
    LinearMap.pi fun p =>
      (if c p = w then (evalAt p.1 (chartFunction w) ^ k w)⁻¹ else 0) • LinearMap.proj p.1
  have hF : F ∈ regularMaps E (stableLocus n → ℂ) := by
    have : F = ∑ w : ChartIndex n, fun h => u w h ^ k w • L w fun p => (a w).1 (h • p) := by
      funext h p
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (c p)]
      · have e := stableRing_smul (ha (c p)) (hchart (c p)) h p (hc p)
        refine ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (hc p))).2 e).trans ?_
        simp only [L, Pi.smul_apply, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
          if_true, smul_eq_mul]
        exact mul_left_comm _ _ _
      · intro w _ hw
        simp [L, hw.symm]
      · simp
    rw [this]
    exact Submodule.sum_mem _ fun w _ => smul_mem_regularMaps (E.pow_mem (hu w) _)
      (linearMap_comp_mem_regularMaps (L w) (curry_mem_regularMaps
        (regular_smul_freeTriple (a w).2)))
  have hF' := codRestrict_mem_regularMaps (U := Subalgebra.toSubmodule (stableRing n)) hF
    fun h w => ⟨k w, u w h ^ k w • functionRep n h⁻¹ (a w), fun p hp => by
      rw [stableRing_smul (ha w) (hchart w) h p hp, map_smul, evalAt_functionRep, inv_inv]
      rfl⟩
  refine regularMaps_induction (P := fun u => (fun q : EquivGroup Unit n 1 × stableLocus n =>
    (u q.1).1 q.2) ∈ prodRing E (stableRing n)) hF' (fun b hb v => ?_) fun u v hu hv => ?_
  · exact Subalgebra.mul_mem _ (fst_mem_prodRing hb) (snd_mem_prodRing v.2)
  · exact Subalgebra.add_mem _ hu hv

/-- The source's subset `ℂ⟨X, Y⟩ v = ℂⁿ` is open: outside of it some regular functions of the whole
space all vanish. -/
theorem stableLocus_open (n : ℕ) : ∃ s : Set (freeTripleSpace n).ring, s.Finite ∧
    ∀ p : FreeTriple n, (∀ w, ∃ f ∈ Algebra.adjoin ℂ {p.X, p.Y}, f *ᵥ p.v = w) ↔
      ∃ f ∈ s, f.1 p ≠ 0 := by
  refine ⟨Set.range (chartFunction (n := n)), Set.finite_range _, fun p => ?_⟩
  rw [← mem_stableLocus_iff_adjoin, mem_stableLocus_iff_exists_chart]
  exact (Set.exists_range_iff (p := fun f : (freeTripleSpace n).ring => f.1 p ≠ 0)).symm

/-- On one strand `v⁻¹` is regular on the open subset, but is no restriction of a regular function
of the whole space. -/
theorem inverse_regular_on_stable :
    (fun p => (p.1.v 0)⁻¹ : stableLocus 1 → ℂ) ∈ stableRing 1 ∧
      ∀ a ∈ (freeTripleSpace 1).ring, ¬∀ p : stableLocus 1, a p.1 = (p.1.v 0)⁻¹ := by
  refine ⟨fun w => ⟨1, 1, fun p hp => ?_⟩, fun a ha h => ?_⟩
  · have hw : ofLex w.1 = fun _ => [] := w.2
    have e : evalAt p.1 (chartMinor fun _ => []) = p.1.v 0 := by
      rw [evalAt_chartMinor, cornerMinors, Fin.prod_univ_one, cornerMinor,
        det_eq_elem_of_subsingleton _ ⟨0, le_rfl⟩]
      simp [cornerBlock, wordMatrix, wordVec]
    rw [chartFunction, hw, e] at hp ⊢
    rw [pow_one, map_one, mul_inv_cancel₀ hp]
  · obtain ⟨d, hd⟩ := exists_hasDerivAt_of_mem_polyRing
      (polyRing.mul_mem id_mem_polyRing (comp_oneTriple_mem ha)) 0
    have h1 := hd.continuousAt.tendsto.comp
      (show Filter.Tendsto (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) Filter.atTop (nhds 0) from
        tendsto_one_div_add_atTop_nhds_zero_nat)
    have h2 : ∀ k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) * a (oneTriple 0 (1 / ((k : ℂ) + 1))) = 1 := by
      intro k
      have hk : (1 : ℂ) / ((k : ℂ) + 1) ≠ 0 := one_div_ne_zero (Nat.cast_add_one_ne_zero k)
      have := h ⟨oneTriple 0 (1 / ((k : ℂ) + 1)), (stable_one_iff _ _).2 hk⟩
      rw [this]
      exact mul_inv_cancel₀ hk
    have h3 : Filter.Tendsto (fun _ : ℕ => (1 : ℂ)) Filter.atTop
        (nhds ((0 : ℂ) * a (oneTriple 0 0))) := by
      refine h1.congr fun k => ?_
      exact h2 k
    rw [zero_mul] at h3
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)

end OblomkovRozansky.FreeHilbertSanity

end
