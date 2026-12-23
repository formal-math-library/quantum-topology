import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Matrix

/-!
# The lines of the idempotent matrices of trace one

The images of the idempotent complex `2 × 2` matrices of trace one are lines in `ℂ²`.  The
general linear group acts transitively on the matrices by conjugation and moves the lines along.
The lines are locally trivial over the space of the matrices, but there is no continuous choice
of a non-zero vector in each of them: over the two discs of a sphere of such matrices it would
give two functions without zeros, hence with continuous logarithms, and the difference of the
logarithms would be a continuous logarithm on the unit circle.

## Main definitions and results

* `IdempotentLine.Idem`: the space of the matrices.
* `IdempotentLine.conjAction`: the action of the general linear group on them by conjugation.
* `IdempotentLine.line P`: the image of the matrix `P`.
* `IdempotentLine.chart i`: the trivialization over the matrices whose entry `i i` is not zero.
* `IdempotentLine.exists_smul_fstIdem`: the action on the matrices is transitive.
* `IdempotentLine.exists_section_eq_zero`: every continuous section of the lines has a zero.
-/

open Bundle Complex Matrix

namespace IdempotentLine

/-! ### The matrices and their lines -/

/-- The space of the idempotent complex `2 × 2` matrices of trace one. -/
abbrev Idem : Type := {P : Matrix (Fin 2) (Fin 2) ℂ // P * P = P ∧ P.trace = 1}

/-- The two diagonal entries of such a matrix have the sum one. -/
theorem Idem.apply_add_apply (P : Idem) : P.1 0 0 + P.1 1 1 = 1 := by
  have := P.2.2
  rwa [Matrix.trace, Fin.sum_univ_two] at this

/-- Such a matrix has rank one: its `2 × 2` minors vanish. -/
theorem Idem.apply_mul_apply (P : Idem) (i j k : Fin 2) :
    P.1 i i * P.1 j k = P.1 j i * P.1 i k := by
  have e : P.1 0 0 * P.1 0 0 + P.1 0 1 * P.1 1 0 = P.1 0 0 := by
    have := congrFun (congrFun P.2.1 0) 0
    rwa [Matrix.mul_apply, Fin.sum_univ_two] at this
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    first | ring1 | linear_combination P.1 0 0 * P.apply_add_apply - e

/-- One of the diagonal entries of such a matrix is not zero. -/
theorem Idem.exists_apply_ne_zero (P : Idem) : ∃ i, P.1 i i ≠ 0 := by
  by_contra! h
  have ht := P.apply_add_apply
  simp [h] at ht

/-- The general linear group acts on these matrices by conjugation. -/
noncomputable abbrev conjAction : MulAction (GL (Fin 2) ℂ) Idem where
  smul g P := ⟨g.1 * P.1 * g⁻¹.1, by
    constructor
    · calc g.1 * P.1 * g⁻¹.1 * (g.1 * P.1 * g⁻¹.1) = g.1 * (P.1 * (g⁻¹.1 * g.1) * P.1) * g⁻¹.1 := by
            simp only [mul_assoc]
        _ = _ := by rw [Units.inv_mul, mul_one, P.2.1]
    · rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, P.2.2]⟩
  one_smul P := Subtype.ext (by
    change 1 * P.1 * (1 : GL (Fin 2) ℂ)⁻¹.1 = P.1
    simp)
  mul_smul g h P := Subtype.ext (by
    change (g * h).1 * P.1 * (g * h)⁻¹.1 = g.1 * (h.1 * P.1 * h⁻¹.1) * g⁻¹.1
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc])

attribute [local instance] conjAction

/-- The action on the matrices is continuous. -/
instance : ContinuousSMul (GL (Fin 2) ℂ) Idem :=
  ⟨Continuous.subtype_mk (((Units.continuous_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)).matrix_mul
      (Units.continuous_val.comp (continuous_inv.comp continuous_fst))) _⟩

/-- The projection to the first coordinate. -/
def fstIdem : Idem :=
  ⟨!![1, 0; 0, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp, by simp [Matrix.trace]⟩

/-- Such a matrix is the product of a column `u`, which spans its image, and a row `l` with
`l u = 1`. -/
theorem Idem.exists_apply_eq_mul (P : Idem) :
    ∃ u l : Fin 2 → ℂ, l 0 * u 0 + l 1 * u 1 = 1 ∧ ∀ j k, P.1 j k = u j * l k := by
  obtain ⟨i, hi⟩ := P.exists_apply_ne_zero
  refine ⟨fun j => P.1 j i, fun k => P.1 i k / P.1 i i, ?_, fun j k => ?_⟩
  · have := congrFun (congrFun P.2.1 i) i
    rw [Matrix.mul_apply, Fin.sum_univ_two] at this
    field_simp
    exact this
  · rw [← mul_div_assoc, eq_div_iff hi, ← P.apply_mul_apply i j k, mul_comm]

/-- Every one of these matrices is conjugate to the projection to the first coordinate. -/
theorem exists_smul_fstIdem (P : Idem) : ∃ g : GL (Fin 2) ℂ, g • fstIdem = P := by
  obtain ⟨u, l, hl, hu⟩ := P.exists_apply_eq_mul
  refine ⟨⟨!![u 0, -l 1; u 1, l 0], !![l 0, l 1; -u 1, u 0], ?_, ?_⟩, Subtype.ext ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
    · linear_combination hl
    · ring
    · ring
    · linear_combination hl
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
    · linear_combination hl
    · ring
    · ring
    · linear_combination hl
  · ext a b
    rw [hu]
    change (!![u 0, -l 1; u 1, l 0] * !![1, 0; 0, 0] * !![l 0, l 1; -u 1, u 0] :
      Matrix (Fin 2) (Fin 2) ℂ) a b = _
    fin_cases a <;> fin_cases b <;> simp

/-- The action on the matrices is transitive. -/
instance : MulAction.IsPretransitive (GL (Fin 2) ℂ) Idem :=
  ⟨fun P Q => by
    obtain ⟨g, rfl⟩ := exists_smul_fstIdem P
    obtain ⟨h, rfl⟩ := exists_smul_fstIdem Q
    exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩⟩

/-- The image of such a matrix, a line in `ℂ²`. -/
noncomputable def line (P : Idem) : Submodule ℂ (Fin 2 → ℂ) where
  carrier := {v | P.1 *ᵥ v = v}
  add_mem' {v w} hv hw := (mulVec_add _ v w).trans (congrArg₂ (· + ·) hv hw)
  zero_mem' := mulVec_zero _
  smul_mem' c v hv := (mulVec_smul _ c v).trans (congrArg (c • ·) hv)

/-- The multiples of the columns of the matrix lie in its image. -/
theorem smul_col_mem_line (P : Idem) (c : ℂ) (i : Fin 2) : c • (fun j => P.1 j i) ∈ line P :=
  Submodule.smul_mem _ c (funext fun j => congrFun (congrFun P.2.1 j) i)

/-- A vector of the image is the multiple of the column `i` given by its coordinate `i`, when the
entry `i i` is not zero. -/
theorem eq_smul_col_of_mem_line {P : Idem} {v : Fin 2 → ℂ} (hv : v ∈ line P) (i : Fin 2)
    (hi : P.1 i i ≠ 0) : (v i / P.1 i i) • (fun j => P.1 j i) = v := by
  have h : ∀ a, P.1 a 0 * v 0 + P.1 a 1 * v 1 = v a := fun a => by
    have := congrFun (show P.1 *ᵥ v = v from hv) a
    rwa [mulVec, vec2_dotProduct] at this
  funext j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi, ← h i, ← h j]
  linear_combination (-v 0) * P.apply_mul_apply i j 0 + (-v 1) * P.apply_mul_apply i j 1

/-- An element of the general linear group carries the image of a matrix to the image of the
conjugate matrix. -/
theorem mulVec_mem_line (g : GL (Fin 2) ℂ) {P : Idem} {v : Fin 2 → ℂ} (hv : v ∈ line P) :
    g.1 *ᵥ v ∈ line (g • P) := by
  change (g.1 * P.1 * g⁻¹.1) *ᵥ (g.1 *ᵥ v) = g.1 *ᵥ v
  rw [mulVec_mulVec, mul_assoc, Units.inv_mul, mul_one, ← mulVec_mulVec, show P.1 *ᵥ v = v from hv]

/-! ### The total space of the lines -/

/-- The inclusion of the total space of the lines in the product with `ℂ²`. -/
def incl (z : TotalSpace ℂ fun P => line P) : Idem × (Fin 2 → ℂ) :=
  (z.proj, (z.snd : Fin 2 → ℂ))

/-- The inclusion is injective. -/
theorem incl_injective : Function.Injective incl := by
  rintro ⟨P, v⟩ ⟨Q, w⟩ h
  obtain rfl : P = Q := congrArg Prod.fst h
  exact congrArg (TotalSpace.mk P) (Subtype.ext (congrArg Prod.snd h))

/-- The total space has the topology of a subspace of the product with `ℂ²`. -/
noncomputable instance : TopologicalSpace (TotalSpace ℂ fun P => line P) :=
  .induced incl inferInstance

/-- The inclusion is continuous. -/
theorem continuous_incl : Continuous incl :=
  continuous_induced_dom

/-- The general linear group acts on the total space by `g (P, v) = (g P g⁻¹, g v)`. -/
noncomputable instance : MulAction (GL (Fin 2) ℂ) (TotalSpace ℂ fun P => line P) where
  smul g z := ⟨g • z.proj, ⟨g.1 *ᵥ z.snd, mulVec_mem_line g z.snd.2⟩⟩
  one_smul z := incl_injective (Prod.ext (one_smul _ z.proj) (one_mulVec _))
  mul_smul g h z := incl_injective (Prod.ext (mul_smul g h z.proj) (mulVec_mulVec _ g.1 h.1).symm)

/-- The action on the total space is continuous. -/
instance : ContinuousSMul (GL (Fin 2) ℂ) (TotalSpace ℂ fun P => line P) :=
  ⟨continuous_induced_rng.2 <|
    (continuous_fst.smul (continuous_fst.comp (continuous_incl.comp continuous_snd))).prodMk
      ((Units.continuous_val.comp continuous_fst).matrix_mulVec
        (continuous_snd.comp (continuous_incl.comp continuous_snd)))⟩

/-- The open set of the matrices whose entry `i i` is not zero. -/
def entrySet (i : Fin 2) : Set Idem :=
  {P | P.1 i i ≠ 0}

/-- This set is open. -/
theorem isOpen_entrySet (i : Fin 2) : IsOpen (entrySet i) :=
  isOpen_ne_fun (continuous_subtype_val.matrix_elem i i) continuous_const

/-- The trivialization of the lines over the matrices whose entry `i i` is not zero, by the
coordinate `i`. -/
noncomputable def chart (i : Fin 2) : Trivialization (Fin 1 → ℂ) (π ℂ fun P => line P) where
  toFun z := (z.proj, fun _ => (z.snd : Fin 2 → ℂ) i)
  invFun p := ⟨p.1, ⟨(p.2 0 / p.1.1 i i) • (fun j => p.1.1 j i), smul_col_mem_line _ _ _⟩⟩
  source := π ℂ (fun P => line P) ⁻¹' entrySet i
  target := entrySet i ×ˢ Set.univ
  map_source' _ hz := ⟨hz, Set.mem_univ _⟩
  map_target' _ hp := hp.1
  left_inv' z hz := congrArg (TotalSpace.mk z.proj)
    (Subtype.ext (eq_smul_col_of_mem_line z.snd.2 i hz))
  right_inv' p hp := Prod.ext rfl (funext fun a => by
    rw [Subsingleton.elim a 0]
    exact div_mul_cancel₀ _ hp.1)
  open_source := (isOpen_entrySet i).preimage (continuous_fst.comp continuous_incl)
  open_target := (isOpen_entrySet i).prod isOpen_univ
  continuousOn_toFun := ((continuous_fst.comp continuous_incl).prodMk (continuous_pi fun _ =>
    (continuous_apply i).comp (continuous_snd.comp continuous_incl))).continuousOn
  continuousOn_invFun := (Topology.IsInducing.continuousOn_iff ⟨rfl⟩).2 <|
    continuousOn_fst.prodMk <| continuousOn_pi.2 fun j => by
      have h : ∀ k, Continuous fun p : Idem × (Fin 1 → ℂ) => p.1.1 k i := fun k =>
        (continuous_subtype_val.matrix_elem k i).comp continuous_fst
      exact (((continuous_apply 0).comp continuous_snd).continuousOn.div (h i).continuousOn
        fun _ hp => hp.1).mul (h j).continuousOn
  baseSet := entrySet i
  open_baseSet := isOpen_entrySet i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-! ### There is no section without zeros -/

/-- The unit circle has no continuous logarithm. -/
theorem not_exists_continuous_log :
    ¬ ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z : ℂ, ‖z‖ = 1 → exp (L z) = z := by
  rintro ⟨L, hL, h⟩
  have key : ∀ t : ℝ, ∃ n : ℤ, L (exp (t * I)) - t * I = n * (2 * Real.pi * I) := fun t => by
    refine exp_eq_one_iff.1 ?_
    rw [exp_sub, h _ (norm_exp_ofReal_mul_I t), div_self (exp_ne_zero _)]
  choose n hn using key
  have hc : Continuous n := by
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    have e : (Int.cast ∘ n : ℝ → ℝ) =
        fun t : ℝ => ((L (exp (t * I)) - t * I) / (2 * Real.pi * I)).re := by
      funext t
      rw [hn, mul_div_cancel_right₀ _ two_pi_I_ne_zero]
      simp
    rw [e]
    exact continuous_re.comp (((hL.comp (continuous_exp.comp (by fun_prop))).sub
      (by fun_prop)).div_const _)
  have h0 := hn 0
  have h1 := hn (2 * Real.pi)
  rw [PreconnectedSpace.constant inferInstance hc (x := 2 * Real.pi) (y := 0), ← h0] at h1
  have h2 : exp ((2 * Real.pi : ℝ) * I) = 1 := by
    push_cast
    exact exp_two_pi_mul_I
  rw [h2] at h1
  simp at h1

/-- A continuous function on the plane without zeros has a continuous logarithm. -/
theorem exists_continuous_log {f : ℂ → ℂ} (hf : Continuous f) (h0 : ∀ z, f z ≠ 0) :
    ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z, exp (L z) = f z := by
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨f, hf⟩
    (exp_log (h0 0)) h0
  exact ⟨L, L.continuous, congrFun hL⟩

/-- The matrix with the image spanned by `u` and with the kernel of `l`, where `l u = 1`. -/
def ofPair (u l : Fin 2 → ℂ) (h : l ⬝ᵥ u = 1) : Idem :=
  ⟨vecMulVec u l, by rw [vecMulVec_mul_vecMulVec, h, one_smul], by
    rw [trace_vecMulVec, dotProduct_comm, h]⟩

/-- A vector in the image is a multiple of the spanning vector. -/
theorem eq_smul_of_mem_line_ofPair {u l : Fin 2 → ℂ} {h : l ⬝ᵥ u = 1} {v : Fin 2 → ℂ}
    (hv : v ∈ line (ofPair u l h)) : v = (l ⬝ᵥ v) • u :=
  (show vecMulVec u l *ᵥ v = v from hv).symm.trans
    ((vecMulVec_mulVec u l v).trans (by ext; simp [mul_comm]))

/-- One plus the square of a norm is not zero. -/
theorem one_add_normSq_ne_zero (z : ℂ) : 1 + (normSq z : ℂ) ≠ 0 := by
  have := normSq_nonneg z
  exact_mod_cast (by positivity : 1 + normSq z ≠ 0)

/-- The orthogonal projection onto the line spanned by `(1, z)`. -/
noncomputable def upper (z : ℂ) : Idem :=
  ofPair ![1, z] ((1 + (normSq z : ℂ))⁻¹ • ![1, star z]) (by
    have hz : star z * z = normSq z := normSq_eq_conj_mul_self.symm
    simp only [smul_dotProduct, vec2_dotProduct, cons_val_zero, cons_val_one, smul_eq_mul, one_mul,
      hz]
    exact inv_mul_cancel₀ (one_add_normSq_ne_zero z))

/-- The orthogonal projection onto the line spanned by `(w, 1)`. -/
noncomputable def lower (w : ℂ) : Idem :=
  ofPair ![w, 1] ((1 + (normSq w : ℂ))⁻¹ • ![star w, 1]) (by
    have hw : star w * w = normSq w := normSq_eq_conj_mul_self.symm
    simp only [smul_dotProduct, vec2_dotProduct, cons_val_zero, cons_val_one, smul_eq_mul, one_mul,
      hw]
    rw [add_comm (normSq w : ℂ)]
    exact inv_mul_cancel₀ (one_add_normSq_ne_zero w))

/-- The first family of projections is continuous. -/
theorem continuous_upper : Continuous upper := by
  have h : Continuous fun z : ℂ => (1 + (normSq z : ℂ))⁻¹ :=
    (continuous_const.add (continuous_ofReal.comp continuous_normSq)).inv₀ one_add_normSq_ne_zero
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply] <;> fun_prop

/-- The second family of projections is continuous. -/
theorem continuous_lower : Continuous lower := by
  have h : Continuous fun z : ℂ => (1 + (normSq z : ℂ))⁻¹ :=
    (continuous_const.add (continuous_ofReal.comp continuous_normSq)).inv₀ one_add_normSq_ne_zero
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply] <;> fun_prop

/-- On the unit circle the two families agree. -/
theorem upper_eq_lower {z : ℂ} (hz : ‖z‖ = 1) : upper z = lower (star z) := by
  have h : normSq z = 1 := by rw [normSq_eq_norm_sq, hz, one_pow]
  have h1 : z * (starRingEnd ℂ) z = 1 := by rw [mul_conj, h, ofReal_one]
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [upper, lower, ofPair, h, normSq_conj]
  · linear_combination (-(1 / 2 : ℂ)) * h1
  · ring
  · ring
  · linear_combination (1 / 2 : ℂ) * h1

/-- **Every continuous section of the lines has a zero.** -/
theorem exists_section_eq_zero {s : Idem → Fin 2 → ℂ} (hs : Continuous s)
    (h : ∀ P, s P ∈ line P) : ∃ P, s P = 0 := by
  by_contra! h0
  have hu : ∀ z, s (upper z) 1 = z * s (upper z) 0 := fun z => by
    rw [eq_smul_of_mem_line_ofPair (h (upper z))]
    simp [mul_comm]
  have hd : ∀ w, s (lower w) 0 = w * s (lower w) 1 := fun w => by
    rw [eq_smul_of_mem_line_ofPair (h (lower w))]
    simp [mul_comm]
  obtain ⟨F, hF, hF'⟩ := exists_continuous_log
    ((continuous_apply 0).comp (hs.comp continuous_upper)) fun z hz => h0 (upper z) <| by
      have hz : s (upper z) 0 = 0 := hz
      funext i
      fin_cases i
      · exact hz
      · exact (hu z).trans (by rw [hz, mul_zero]; rfl)
  obtain ⟨G, hG, hG'⟩ := exists_continuous_log
    ((continuous_apply 1).comp (hs.comp continuous_lower)) fun z hz => h0 (lower z) <| by
      have hz : s (lower z) 1 = 0 := hz
      funext i
      fin_cases i
      · exact (hd z).trans (by rw [hz, mul_zero]; rfl)
      · exact hz
  refine not_exists_continuous_log ⟨fun z => G (star z) - F z,
    (hG.comp continuous_star).sub hF, fun z hz => ?_⟩
  rw [exp_sub, hG', hF', div_eq_iff (by rw [← hF']; exact exp_ne_zero _)]
  change s (lower (star z)) 1 = z * s (upper z) 0
  rw [← upper_eq_lower hz, hu]

end IdempotentLine
