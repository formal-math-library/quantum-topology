/-
Nondegeneracy of the q-Shapovalov form of `V(λ)` and of its factor-wise product.
-/
import Canon.Lemmas.QuantumGroup.TensorShapovalov
import Canon.Lemmas.Crystal.Loop.Step

/-!
# The q-Shapovalov forms are nondegenerate

For every Cartan datum and every dominant weight `λ` the q-Shapovalov form of the integrable
highest weight module `V(λ)` is nondegenerate (`shapovalov_nondegenerate`), and so is the
factor-wise form on a tensor product `V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)`
(`piTensorShapovalovFlip_nondegenerate`).

The proof goes through the crystal lattice.  By the grand loop (`Crystal.loopInv`), each weight
space of `V(λ)` is spanned by monomials `f̃_{w₁} ⋯ f̃_{w_r} v_λ` in the Kashiwara operators on
which the polarization `( , )` is regular at `q = 0` and restricts there to the identity matrix
(`exists_isMonomialRepresentatives`).  A combination of such vectors that is orthogonal to all of
them vanishes: otherwise, scale it by a power of `q` so that its coefficients are regular at
`q = 0` and one of them is nonzero there, and pair it with the corresponding vector
(`Crystal.eq_zero_of_bilin_sum_smul_eq_zero`).  The q-Shapovalov form is
`⟨x, y⟩ = (bar x, y)`, and the bar involution preserves the weight spaces.  On a tensor product,
the pure tensors of these monomials are again orthonormal at `q = 0` for the product of the
polarizations, and the factor-wise form with its variables exchanged is `(x, y) ↦ (x, bar y)`.
-/

open scoped TensorProduct

namespace Crystal

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- A combination of a family of vectors, orthonormal at `q = 0` for a bilinear form, that is
orthogonal to every member of the family has zero coefficients. -/
theorem eq_zero_of_bilin_sum_smul_eq_zero {ι : Type*} (s : Finset ι)
    (B : LinearMap.BilinForm (RatFunc ℚ) V) (t : ι → V)
    (hB : ∀ j ∈ s, ∀ k ∈ s, B (t j) (t k) ∈ regularAtZero)
    (hB0 : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → evalZero (B (t j) (t k)) = 0)
    (hB1 : ∀ j ∈ s, evalZero (B (t j) (t j)) = 1)
    {c : ι → RatFunc ℚ} (h : ∀ k ∈ s, B (∑ j ∈ s, c j • t j) (t k) = 0) :
    ∀ j ∈ s, c j = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he, j₀, hj₀, hev⟩ := exists_X_zpow_mul_mem_regularAtZero s c hcon
  have h2 := (evalZero_bilin_sum_smul s B t hB hB0 hB1 he hj₀).2
  have h3 : ∑ j ∈ s, (RatFunc.X ^ e * c j) • t j =
      (RatFunc.X : RatFunc ℚ) ^ e • ∑ j ∈ s, c j • t j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
  rw [h3, map_smul, LinearMap.smul_apply, h j₀ hj₀, smul_zero, evalZero_zero] at h2
  exact hev h2.symm

/-- A product of functions regular at `q = 0`, one of which vanishes there, vanishes at
`q = 0`. -/
theorem evalZero_prod_eq_zero {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ)
    (hf : ∀ j ∈ s, f j ∈ regularAtZero) {k : ι} (hk : k ∈ s) (h0 : evalZero (f k) = 0) :
    evalZero (∏ j ∈ s, f j) = 0 := by
  classical
  rw [← Finset.mul_prod_erase s f hk,
    evalZero_mul (hf k hk) (prod_mem fun j hj => hf j (Finset.mem_of_mem_erase hj)), h0,
    zero_mul]

end Crystal

namespace QuantumGroup

namespace IntegrableModule.RootForm

open Crystal (regularAtZero evalZero)

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### One module -/

/-- The polarization of `V(λ)` is nondegenerate on every weight space: a vector of weight
`λ - ξ` orthogonal to all vectors of the same weight is zero. -/
theorem eq_zero_of_polarization_eq_zero_of_mem_weightSpace {ξ : I →₀ ℕ}
    {x : IntegrableModule.RootForm C n} (hx : x ∈ weightSpace C n ξ)
    (h : ∀ y ∈ weightSpace C n ξ, polarization C n x y = 0) : x = 0 := by
  have hl := loopInv C ξ.degree
  obtain ⟨s, hs⟩ := exists_isMonomialRepresentatives C n ξ
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (RatFunc ℚ)).mp
    (hs.weightSpace_le_span hx)
  have hc := Crystal.eq_zero_of_bilin_sum_smul_eq_zero Finset.univ (polarization C n)
    (fun w : s => mono C n (w : List I))
    (fun w _ w' _ => hs.polarization_mem (hl.formRegular n) le_rfl w.2 w'.2)
    (fun w _ w' _ hne => hs.evalZero_polarization_of_ne (hl.formOrthonormal n) le_rfl w.2 w'.2
      (fun h => hne (Subtype.ext h)))
    (fun w _ => hs.evalZero_polarization_self (hl.formOrthonormal n) le_rfl w.2)
    (c := c) (fun w _ => h _ (hs.mono_mem w.2).2)
  exact Finset.sum_eq_zero fun w _ => by rw [hc w (Finset.mem_univ w), zero_smul]

open Classical in
/-- The polarization of `V(λ)` is nondegenerate: a vector orthogonal to all vectors is zero. -/
theorem eq_zero_of_polarization_eq_zero {x : IntegrableModule.RootForm C n}
    (h : ∀ y, polarization C n x y = 0) : x = 0 := by
  have hx : x ∈ ⨆ ν : I →₀ ℕ, weightSpace C n ν := by
    rw [iSup_weightSpace]
    exact Submodule.mem_top
  obtain ⟨f, rfl⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ x).mp hx
  have hf : ∀ ν, (f ν : IntegrableModule.RootForm C n) = 0 := by
    intro ν
    refine eq_zero_of_polarization_eq_zero_of_mem_weightSpace C n (f ν).2 fun y hy => ?_
    have h1 := h y
    rw [DFinsupp.sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single ν] at h1
    · exact h1
    · intro ν' _ hν'
      exact polarization_eq_zero_of_mem_weightSpace C n (f ν').2 hy hν'
    · intro hν
      rw [DFinsupp.notMem_support_iff.mp hν, Submodule.coe_zero, map_zero, LinearMap.zero_apply]
  rw [DFinsupp.sum]
  exact Finset.sum_eq_zero fun ν _ => hf ν

/-- The q-Shapovalov form is nondegenerate on every weight space of `V(λ)`: a vector of weight
`λ - ξ` orthogonal to all vectors of the same weight is zero. -/
theorem eq_zero_of_shapovalov_eq_zero_of_mem_weightSpace {ξ : I →₀ ℕ}
    {x : IntegrableModule.RootForm C n} (hx : x ∈ weightSpace C n ξ)
    (h : ∀ y ∈ weightSpace C n ξ, Carrier.shapovalov C n x y = 0) : x = 0 := by
  have hbar : bar C n x ∈ weightSpace C n ξ := by
    obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_weightSpace C n hx
    rw [bar_smul_vector]
    exact smul_vector_mem_weightSpace C n (LusztigAlgebraB.bar_mem_weightSpace C hP)
  have h0 := eq_zero_of_polarization_eq_zero_of_mem_weightSpace C n hbar fun y hy => by
    rw [← shapovalov_apply]
    exact h y hy
  have h1 := congrArg (bar C n) h0
  rwa [bar_bar, map_zero] at h1

/-- **The q-Shapovalov form is nondegenerate**: a vector `x` of `V(λ)` with `⟨x, y⟩ = 0` for all
`y` is zero, and a vector `y` with `⟨x, y⟩ = 0` for all `x` is zero. -/
theorem shapovalov_nondegenerate : (Carrier.shapovalov C n).Nondegenerate := by
  refine ⟨fun x h => ?_, fun y h => ?_⟩
  · have h0 := eq_zero_of_polarization_eq_zero C n (x := bar C n x) fun y => by
      rw [← shapovalov_apply]
      exact h y
    have h1 := congrArg (bar C n) h0
    rwa [bar_bar, map_zero] at h1
  · refine eq_zero_of_polarization_eq_zero C n fun z => ?_
    rw [polarization_symm, ← bar_bar C n z, ← shapovalov_apply]
    exact h _

/-! ### Tensor products -/

/-- There is a set of words whose monomials `f̃_{w₁} ⋯ f̃_{w_r} v_λ` span `V(λ)` and are
orthonormal at `q = 0` for the polarization. -/
theorem exists_span_mono_eq_top_and_evalZero :
    ∃ R : Set (List I),
      Submodule.span (RatFunc ℚ) (Set.range fun w : R => mono C n (w : List I)) = ⊤ ∧
      (∀ w w' : R, polarization C n (mono C n w) (mono C n w') ∈ regularAtZero) ∧
      (∀ w : R, evalZero (polarization C n (mono C n w) (mono C n w)) = 1) ∧
      ∀ w w' : R, w ≠ w' → evalZero (polarization C n (mono C n w) (mono C n w')) = 0 := by
  choose s hs using fun ξ : I →₀ ℕ => exists_isMonomialRepresentatives C n ξ
  have hreg : ∀ ξ : I →₀ ℕ, FormRegular C n ξ.degree :=
    fun ξ => (loopInv C ξ.degree).formRegular n
  have horth : ∀ ξ : I →₀ ℕ, FormOrthonormal C n ξ.degree :=
    fun ξ => (loopInv C ξ.degree).formOrthonormal n
  refine ⟨{w | w ∈ s (LusztigFree.weight w)}, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff, ← iSup_weightSpace C n]
    refine iSup_le fun ξ => ((hs ξ).weightSpace_le_span).trans (Submodule.span_mono ?_)
    rintro _ ⟨w, rfl⟩
    have hw : (w : List I) ∈ s (LusztigFree.weight (w : List I)) := by
      rw [(hs ξ).weight_eq _ w.2]
      exact w.2
    exact ⟨⟨w, hw⟩, rfl⟩
  · intro w w'
    by_cases hww : LusztigFree.weight (w : List I) = LusztigFree.weight (w' : List I)
    · have hw' : (w' : List I) ∈ s (LusztigFree.weight (w : List I)) := by
        rw [hww]
        exact w'.2
      exact (hs _).polarization_mem (hreg _) le_rfl w.2 hw'
    · rw [polarization_eq_zero_of_mem_weightSpace C n (mono_mem_weightSpace C n _)
        (mono_mem_weightSpace C n _) hww]
      exact zero_mem _
  · intro w
    exact (hs _).evalZero_polarization_self (horth _) le_rfl w.2
  · intro w w' hne
    by_cases hww : LusztigFree.weight (w : List I) = LusztigFree.weight (w' : List I)
    · have hw' : (w' : List I) ∈ s (LusztigFree.weight (w : List I)) := by
        rw [hww]
        exact w'.2
      exact (hs _).evalZero_polarization_of_ne (horth _) le_rfl w.2 hw'
        fun h => hne (Subtype.ext h)
    · rw [polarization_eq_zero_of_mem_weightSpace C n (mono_mem_weightSpace C n _)
        (mono_mem_weightSpace C n _) hww, Crystal.evalZero_zero]

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- The product of the polarizations of the factors is nondegenerate on
`V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)`. -/
theorem eq_zero_of_piTensorPolarization_eq_zero
    {z : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)}
    (h : ∀ y, piTensorPolarization C lam z y = 0) : z = 0 := by
  classical
  choose R hspan hreg hone hzero using fun m => exists_span_mono_eq_top_and_evalZero C (lam m)
  let T : (∀ m, R m) → ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m) :=
    fun J => ⨂ₜ[RatFunc ℚ] m, mono C (lam m) (J m : List I)
  have hT : ∀ J K : ∀ m, R m, piTensorPolarization C lam (T J) (T K) =
      ∏ m, polarization C (lam m) (mono C (lam m) (J m)) (mono C (lam m) (K m)) :=
    fun J K => piTensorPolarization_tprod C lam _ _
  have hz : z ∈ Submodule.span (RatFunc ℚ) (Set.range T) := by
    rw [PiTensorProduct.span_range_tprod_of_span
      (fun m (w : R m) => mono C (lam m) (w : List I)) hspan]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  have hc := Crystal.eq_zero_of_bilin_sum_smul_eq_zero c.support (piTensorPolarization C lam) T
    (fun J _ K _ => by
      rw [hT]
      exact prod_mem fun m _ => hreg m (J m) (K m))
    (fun J _ K _ hJK => by
      obtain ⟨m, hm⟩ := Function.ne_iff.mp hJK
      rw [hT]
      exact Crystal.evalZero_prod_eq_zero _ _ (fun m _ => hreg m (J m) (K m))
        (Finset.mem_univ m) (hzero m _ _ hm))
    (fun J _ => by
      rw [hT]
      exact Crystal.evalZero_prod_eq_one _ _ fun m _ => hone m (J m))
    (c := c) (fun K _ => h (T K))
  refine Finset.sum_eq_zero fun J hJ => ?_
  change c J • T J = 0
  rw [hc J hJ, zero_smul]

/-- The tensor product of the bar involutions is an involution. -/
theorem piTensorBar_piTensorBar (z : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    piTensorBar C lam (piTensorBar C lam z) = z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smulₛₗ, map_smulₛₗ, piTensorBar_tprod, piTensorBar_tprod, ratFuncBar_ratFuncBar]
    congr 2
    funext m
    exact bar_bar C (lam m) (x m)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The product of the polarizations of the factors is symmetric. -/
theorem piTensorPolarization_symm (x y : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam
    m)) :
    piTensorPolarization C lam x y = piTensorPolarization C lam y x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod b y =>
      simp only [map_smul, LinearMap.smul_apply, piTensorPolarization_tprod, smul_eq_mul]
      rw [Finset.prod_congr rfl fun m _ => polarization_symm C (lam m) (x m) (y m)]
      ring
    | add y y' hy hy' => rw [map_add, map_add, LinearMap.add_apply, hy, hy']
  | add x x' hx hx' => rw [map_add, map_add, LinearMap.add_apply, hx, hx']

/-- **The factor-wise q-Shapovalov form is nondegenerate**: a tensor `x` of
`V(λ_1) ⊗ ⋯ ⊗ V(λ_ℓ)` with `⟨x, y⟩ = 0` for all `y` is zero, and a tensor `y` with
`⟨x, y⟩ = 0` for all `x` is zero. -/
theorem piTensorShapovalovFlip_nondegenerate : (Carrier.piTensorShapovalovFlip C lam).Nondegenerate
    := by
  refine ⟨fun x h => ?_, fun y h => ?_⟩
  · refine eq_zero_of_piTensorPolarization_eq_zero C lam fun z => ?_
    rw [← piTensorBar_piTensorBar C lam z, ← piTensorShapovalovFlip_apply]
    exact h _
  · have h0 := eq_zero_of_piTensorPolarization_eq_zero C lam (z := piTensorBar C lam y)
      fun x => by
        rw [piTensorPolarization_symm, ← piTensorShapovalovFlip_apply]
        exact h x
    have h1 := congrArg (piTensorBar C lam) h0
    rwa [piTensorBar_piTensorBar, map_zero] at h1

end IntegrableModule.RootForm

end QuantumGroup
