/-
The reduction at `h = 0` of the maps of the line modules.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.LineModule
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Pieces

/-!
# Maps of the line modules at `h = 0`

A map of the line modules commuting with `h` and the symmetric polynomials reduces at `h = 0` to a
matrix of operators.  The reduction is multiplicative, is onto in every degree, and kills no
idempotent of degree `0`, so it carries complete centred families of non-zero idempotents to such
families, with the same linking.

## Main definitions and results

* `QuantumGroup.PositivityRoute.lineReduce`, `QuantumGroup.PositivityRoute.lineMatrix`
* `QuantumGroup.PositivityRoute.hasCentredDecomposition_of_lineFamily`
-/

open Finset

noncomputable section

namespace QuantumGroup.PositivityRoute

attribute [local instance] fintype_word

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ}

/-- The value at `h = 0` of a class. -/
def lineReduce (w : Word ν) : LineQuotient C w →+* Pol ν :=
  AdjoinRoot.lift (RingHom.id (Pol ν)) 0 (by simp [relation])

theorem lineReduce_lineClass (w : Word ν) (g : Polynomial (Pol ν)) :
    lineReduce C w (lineClass C w g) = g.coeff 0 := by
  change AdjoinRoot.lift (RingHom.id (Pol ν)) 0 _ (AdjoinRoot.mk _ g) = _
  rw [AdjoinRoot.lift_mk]
  simp [Polynomial.coeff_zero_eq_eval_zero]

/-- The value at `h = 0`, linearly over the reals. -/
def lineReduceLinear (w : Word ν) : LineQuotient C w →ₗ[ℝ] Pol ν where
  toFun := lineReduce C w
  map_add' := map_add (lineReduce C w)
  map_smul' r x := by
    obtain ⟨g, rfl⟩ := lineClass_surjective C w x
    change lineReduce C w (r • lineClass C w g) = r • lineReduce C w (lineClass C w g)
    rw [← map_smul, lineReduce_lineClass, lineReduce_lineClass, Polynomial.coeff_smul]

theorem lineReduceLinear_apply (w : Word ν) (x : LineQuotient C w) :
    lineReduceLinear C w x = lineReduce C w x := rfl

/-- The entry from `j` to `i` at `h = 0` of a map of the line modules. -/
def lineEntry (φ : Module.End ℝ (LineModules C ν)) (i j : Word ν) : Module.End ℝ (Pol ν) :=
  lineReduceLinear C i ∘ₗ LinearMap.proj i ∘ₗ φ ∘ₗ
    LinearMap.single ℝ (fun w => LineQuotient C w) j ∘ₗ
      ((lineClass C j).comp Polynomial.CAlgHom).toLinearMap

theorem lineEntry_apply (φ : Module.End ℝ (LineModules C ν)) (i j : Word ν) (p : Pol ν) :
    lineEntry C φ i j p =
      lineReduce C i (φ (Pi.single j (lineClass C j (Polynomial.C p))) i) := rfl

variable {C}

/-- At `h = 0` the value of a map commuting with `h` depends only on the value of the argument. -/
theorem lineReduce_apply_eq_sum (φ : commutant (lineOperator C ν)) (x : LineModules C ν)
    (i : Word ν) :
    lineReduce C i ((φ : Module.End ℝ (LineModules C ν)) x i) =
      ∑ j, lineEntry C (φ : Module.End ℝ (LineModules C ν)) i j (lineReduce C j (x j)) := by
  choose g hg using fun w => lineClass_surjective C w (x w)
  let y : LineModules C ν := fun w => lineClass C w (g w).divX
  have hx : x = lineOperator C ν none y +
      ∑ j, Pi.single j (lineClass C j (Polynomial.C (lineReduce C j (x j)))) := by
    funext w
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_pi_single, if_pos (mem_univ w),
      lineOperator_none,
      ← hg w, lineReduce_lineClass, ← map_mul, ← map_add, Polynomial.X_mul_divX_add]
  conv_lhs => rw [hx, map_add, commutant_apply φ none, map_sum, Pi.add_apply, Finset.sum_apply,
    map_add, map_sum, lineOperator_none, map_mul, lineReduce_lineClass, Polynomial.coeff_X_zero,
    zero_mul, zero_add]
  rfl

variable (C ν) in
/-- The matrix at `h = 0` of a map commuting with `h` and the symmetric polynomials. -/
def lineMatrix : commutant (lineOperator C ν) →ₐ[ℝ]
    Matrix (Word ν) (Word ν) (Module.End ℝ (Pol ν)) where
  toFun φ := Matrix.of fun i j => lineEntry C (φ : Module.End ℝ (LineModules C ν)) i j
  map_one' := Matrix.ext fun i j => LinearMap.ext fun p => by
    change lineEntry C (1 : Module.End ℝ (LineModules C ν)) i j p = _
    rw [lineEntry_apply, Module.End.one_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      rw [Pi.single_eq_same, lineReduce_lineClass, Polynomial.coeff_C_zero, if_pos rfl]
      rfl
    · rw [Pi.single_eq_of_ne h, map_zero, if_neg h]
      rfl
  map_mul' φ ψ := Matrix.ext fun i j => LinearMap.ext fun p => by
    change lineEntry C ((φ : Module.End ℝ (LineModules C ν)) *
      (ψ : Module.End ℝ (LineModules C ν))) i j p = _
    rw [lineEntry_apply, Module.End.mul_apply, lineReduce_apply_eq_sum φ, Matrix.mul_apply,
      LinearMap.sum_apply]
    rfl
  map_zero' := Matrix.ext fun i j => LinearMap.ext fun p => by
    change lineEntry C (0 : Module.End ℝ (LineModules C ν)) i j p = 0
    rw [lineEntry_apply, LinearMap.zero_apply, Pi.zero_apply, map_zero]
  map_add' φ ψ := Matrix.ext fun i j => LinearMap.ext fun p => by
    change lineEntry C ((φ : Module.End ℝ (LineModules C ν)) +
      (ψ : Module.End ℝ (LineModules C ν))) i j p = _
    rw [lineEntry_apply, LinearMap.add_apply, Pi.add_apply, map_add]
    rfl
  commutes' r := Matrix.ext fun i j => LinearMap.ext fun p => by
    change lineEntry C (algebraMap ℝ (Module.End ℝ (LineModules C ν)) r) i j p = _
    rw [lineEntry_apply, Matrix.algebraMap_matrix_apply, Module.algebraMap_end_apply,
      Pi.smul_apply, ← lineReduceLinear_apply, map_smul, lineReduceLinear_apply]
    by_cases h : i = j
    · subst h
      rw [Pi.single_eq_same, lineReduce_lineClass, Polynomial.coeff_C_zero, if_pos rfl]
      rfl
    · rw [Pi.single_eq_of_ne h, map_zero, smul_zero, if_neg h]
      rfl

theorem lineMatrix_apply (φ : commutant (lineOperator C ν)) (i j : Word ν) :
    lineMatrix C ν φ i j = lineEntry C (φ : Module.End ℝ (LineModules C ν)) i j := rfl

/-- The entries of a map of degree `δ` are operators of that degree. -/
theorem lineMatrix_mem {d₀ δ : ℤ} {φ : commutant (lineOperator C ν)}
    (hφ : φ ∈ commutantDegree (lineOperator C ν) (lineWeights C ν d₀) δ) :
    lineMatrix C ν φ ∈ operatorMatrices C ν δ := by
  intro i j
  let F : LineQuotient C j →ₗ[ℝ] LineQuotient C i := LinearMap.proj i ∘ₗ
    (φ : Module.End ℝ (LineModules C ν)) ∘ₗ LinearMap.single ℝ (fun w => LineQuotient C w) j
  have hop : ∀ o m, (φ : Module.End ℝ (LineModules C ν))
      (Pi.single j (lineClass C j (o.elim Polynomial.X
        fun s : symmetricPart ν => Polynomial.C (s : Pol ν)) * m)) =
      lineOperator C ν o ((φ : Module.End ℝ (LineModules C ν)) (Pi.single j m)) := by
    intro o m
    rw [← commutant_apply φ o]
    refine congrArg _ (funext fun v => ?_)
    change _ = lineClass C v _ * (Pi.single j m : LineModules C ν) v
    by_cases hv : v = j
    · subst hv; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hv, mul_zero]
  refine ⟨⟨F, fun m => congrFun (hop none m) i,
    fun s hs m => congrFun (hop (some ⟨s, hs⟩) m) i, fun g => ?_⟩, fun n p hp => ?_⟩
  · obtain ⟨g', hg'⟩ := lineClass_surjective C i (F (lineClass C j g))
    refine ⟨g', hg'.symm, ?_⟩
    rw [← lineReduce_lineClass C i, hg', lineMatrix_apply]
    change lineReduce C i ((φ : Module.End ℝ (LineModules C ν))
      (Pi.single j (lineClass C j g)) i) = _
    rw [lineReduce_apply_eq_sum φ, sum_eq_single j (fun v _ hv => by
      rw [Pi.single_eq_of_ne hv, map_zero, map_zero]) (fun h => absurd (mem_univ j) h),
      Pi.single_eq_same, lineReduce_lineClass]
  · rw [lineMatrix_apply, lineEntry_apply]
    have hw := hφ.2 _ _ (single_mem_lineWeights C (d₀ := d₀) (w := j) (C_mem_lineDegree hp))
    rcases (mem_lineWeights_iff C).1 hw i with h0 | ⟨m, hm, g, hg, hgx⟩
    · rw [show (((φ : Module.End ℝ (LineModules C ν))
          (Pi.single j (lineClass C j (Polynomial.C p)))) i)
        = 0 from h0, map_zero]
      exact zero_mem _
    · refine Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem ?_ ?_)
      · simp only [operatorDegree, entryCount] at hm ⊢
        omega
      · rw [show ((φ : Module.End ℝ (LineModules C ν))
          (Pi.single j (lineClass C j (Polynomial.C p)))) i = lineClass C i g from hgx.symm,
          lineReduce_lineClass]
        simpa using (hg 0).1 (Nat.zero_le m)

/-- Every matrix of operators of degree `δ` is the reduction of a map of that degree. -/
theorem exists_lineMatrix_eq (d₀ δ : ℤ) {f : Matrix (Word ν) (Word ν) (Module.End ℝ (Pol ν))}
    (hf : f ∈ operatorMatrices C ν δ) :
    ∃ φ ∈ commutantDegree (lineOperator C ν) (lineWeights C ν d₀) δ, lineMatrix C ν φ = f := by
  classical
  choose F hF1 hF2 hF3 using fun i j => (hf i j).1
  let F' : ∀ i j, LineQuotient C j →ₗ[ℝ] LineQuotient C i := fun i j => F i j
  let φ₀ : Module.End ℝ (LineModules C ν) :=
    LinearMap.pi fun i => ∑ j, F' i j ∘ₗ LinearMap.proj j
  have hφ₀ : ∀ o x, φ₀ (lineOperator C ν o x) = lineOperator C ν o (φ₀ x) := fun o x => by
    funext i
    change _ = lineClass C i _ * φ₀ x i
    simp only [φ₀, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    cases o with
    | none => exact hF1 i j (x j)
    | some s => exact hF2 i j s.1 s.2 (x j)
  obtain ⟨φ', hφ', hP⟩ := exists_componentMap C d₀ δ φ₀ hφ₀
  refine ⟨⟨φ', mem_commutant_of_mem_degreeMaps hφ'⟩, hφ',
    Matrix.ext fun i j => LinearMap.ext fun p => ?_⟩
  suffices h : ∀ n (p : Pol ν), p.IsHomogeneous n →
      lineReduce C i (φ' (Pi.single j (lineClass C j (Polynomial.C p))) i) = f i j p by
    have := fun n => h n _ (MvPolynomial.homogeneousComponent_isHomogeneous n p)
    rw [lineMatrix_apply, ← MvPolynomial.sum_homogeneousComponent p, map_sum, map_sum]
    exact sum_congr rfl fun n _ => (lineEntry_apply C _ i j _).trans (this n)
  intro n p hp
  obtain ⟨P, -, hPc, hPφ⟩ := hP (2 * (n : ℤ) - entryCount C j - d₀)
  rw [hPφ _ (single_mem_lineWeights C (C_mem_lineDegree hp))]
  obtain ⟨g', hg', hg0⟩ := hF3 i j (Polynomial.C p)
  rw [Polynomial.coeff_C_zero] at hg0
  have hval : φ₀ (Pi.single j (lineClass C j (Polynomial.C p))) i = lineClass C i g' := by
    simp only [φ₀, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [sum_eq_single j (fun v _ hv => by rw [Pi.single_eq_of_ne hv, map_zero])
      (fun h => absurd (mem_univ j) h), Pi.single_eq_same]
    exact hg'
  have hshift := (hf i j).2 n p hp
  by_cases he : ∃ m : ℕ, operatorDegree C ν j i ((m : ℤ) - n) = δ
  · obtain ⟨m, hm⟩ := he
    rw [hPc _ i m g' (by simp only [operatorDegree, entryCount] at hm ⊢; omega) hval.symm,
      lineReduce_lineClass, coeff_lineComponent, if_pos (Nat.zero_le m), hg0, Nat.sub_zero,
      MvPolynomial.homogeneousComponent_eq_self]
    exact (iSup₂_le fun l hl => le_of_eq (by
      rw [show l = m by simp only [operatorDegree] at hl hm; omega]) :
        _ ≤ MvPolynomial.homogeneousSubmodule (Var ν) ℝ m) hshift
  · push Not at he
    rw [(Submodule.mem_bot ℝ).1 ((iSup₂_le fun l hl => absurd hl (he l) :
      _ ≤ (⊥ : Submodule ℝ (Pol ν))) hshift)]
    have hz := hφ'.2 _ _ (single_mem_lineWeights C (d₀ := d₀) (w := j) (C_mem_lineDegree hp))
    rw [hPφ _ (single_mem_lineWeights C (C_mem_lineDegree hp))] at hz
    rcases (mem_lineWeights_iff C).1 hz i with h0 | ⟨m, hm, -⟩
    · rw [h0, map_zero]
    · exact absurd (by simp only [operatorDegree, entryCount] at hm ⊢; omega) (he m)

/-- An idempotent of degree `0` that vanishes at `h = 0` is zero. -/
theorem eq_zero_of_lineMatrix_eq_zero {d₀ : ℤ} {e : commutant (lineOperator C ν)}
    (he : e ∈ commutantDegree (lineOperator C ν) (lineWeights C ν d₀) 0) (hee : IsIdempotentElem e)
    (h0 : lineMatrix C ν e = 0) : e = 0 := by
  classical
  obtain ⟨κ, hκ, hκ', U, ex, c, hexp, hdual, hsym, hlin, hU, hdeg, -⟩ := exists_symmetric_basis ν
  let E : Module.End ℝ (LineModules C ν) := e
  have hdvd : ∀ x : LineModules C ν, ∃ y, E x = lineOperator C ν none y := by
    intro x
    choose g hg using fun w => lineClass_surjective C w (E x w)
    refine ⟨fun w => lineClass C w (g w).divX, funext fun w => ?_⟩
    have hz : lineReduce C w (E x w) = 0 := by
      rw [lineReduce_apply_eq_sum e]
      refine sum_eq_zero fun j _ => ?_
      rw [← lineMatrix_apply, h0, Matrix.zero_apply, LinearMap.zero_apply]
    rw [← hg w, lineReduce_lineClass] at hz
    rw [lineOperator_none, ← map_mul, ← hg w]
    conv_lhs => rw [← Polynomial.X_mul_divX_add (g w), hz, map_zero, add_zero]
  have hidem : ∀ x, E (E x) = E x := fun x => LinearMap.congr_fun (congrArg Subtype.val hee.eq) x
  have hpow : ∀ (k : ℕ) x, ∃ y, E x = (lineOperator C ν none ^ k) y := by
    intro k
    induction k with
    | zero => exact fun x => ⟨E x, rfl⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨y', hy'⟩ := hdvd y
      refine ⟨y', ?_⟩
      have hcomm : ∀ (k : ℕ) z, E ((lineOperator C ν none ^ k) z) =
          (lineOperator C ν none ^ k) (E z) := fun k z => by
        induction k with
        | zero => rfl
        | succ k ih' =>
          rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih']
          exact commutant_apply e none _
      rw [← hidem x, hy, hcomm, hy', pow_succ, Module.End.mul_apply]
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  induction mem_span_lineGenerator C hexp hdual hsym hlin hdeg x
      using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul t a _ ha => simp [ha]
  | mem a ha =>
    obtain ⟨_, ⟨s, rfl⟩, i, rfl⟩ := ha
    rw [commutant_apply e (some s)]
    suffices h : E (lineGenerator C U i) = 0 by simp [E] at h; simp [h]
    funext v
    have hw := he.2 _ _ (lineGenerator_mem C hU d₀ i)
    rw [add_zero] at hw
    rcases (mem_lineWeights_iff C).1 hw v with hv | ⟨n, hn, g, hg, hgx⟩
    · exact hv
    obtain ⟨y, hy⟩ := hpow (n + 1) (lineGenerator C U i)
    obtain ⟨g', hg'⟩ := lineClass_surjective C v (y v)
    have hXpow : ((lineOperator C ν none ^ (n + 1)) y) v =
        lineClass C v (Polynomial.X ^ (n + 1) * g') := by
      rw [map_mul, map_pow, hg']
      clear hy
      induction n + 1 with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, lineOperator_none, ih, pow_succ', mul_assoc]
    obtain ⟨q, hq⟩ := exists_eq_add_of_lineClass_eq C
      ((hgx.trans (congrFun hy v)).trans hXpow)
    have hXmem : (Polynomial.X : Polynomial (Pol ν)) ^ (n + 1) ∈ lineDegree (Var ν) ℝ (n + 1) := by
      simpa using pow_mem_lineDegree X_mem_lineDegree (n + 1)
    have hcomp := congrArg (lineComponent n) hq
    rw [map_add, lineComponent_of_mem hg, if_pos rfl, lineComponent_mul hXmem, if_neg (by omega),
      zero_add, lineComponent_mul (relation_monic_mem C v).2.1] at hcomp
    change E (lineGenerator C U i) v = 0
    rw [show E (lineGenerator C U i) v = lineClass C v g from hgx.symm, hcomp]
    split_ifs
    · exact lineClass_relation_mul C v _
    · exact map_zero _

/-- A homomorphism onto in every degree that kills no member of a centred family keeps linking. -/
theorem IsCentredFamily.linked_map_iff {R R' κ : Type*} [Ring R] [Algebra ℝ R] [Ring R']
    [Algebra ℝ R'] {𝒜 : ℤ → Submodule ℝ R} [SetLike.GradedMonoid 𝒜] {ℬ : ℤ → Submodule ℝ R'}
    {g : κ → R} {z : κ → ℤ} (h : IsCentredFamily 𝒜 g z) (f : R →ₐ[ℝ] R')
    (hmaps : ∀ δ, ∀ x ∈ 𝒜 δ, f x ∈ ℬ δ) (hsurj : ∀ δ, ∀ y ∈ ℬ δ, ∃ x ∈ 𝒜 δ, f x = y)
    (hne : ∀ k, f (g k) ≠ 0) (a b : κ) : Linked ℬ (fun k => f (g k)) z a b ↔ Linked 𝒜 g z a b := by
  constructor
  · rintro ⟨y, hy, hfix, hy0⟩
    obtain ⟨x, hx, rfl⟩ := hsurj _ y hy
    refine ⟨g a * x * g b, mem_sandwich (h.mem_zero a) (h.mem_zero b) hx, ?_, fun h0 => hy0 ?_⟩
    · rw [← mul_assoc, ← mul_assoc, (h.idem a).eq, mul_assoc _ (g b) (g b), (h.idem b).eq]
    · rw [← hfix, ← map_mul, ← map_mul, h0, map_zero]
  · rintro ⟨x, hx, hfix, hx0⟩
    obtain ⟨y, hy, -, hxy, -⟩ := h.exists_inverse a b x hx hfix hx0
    exact ⟨f x, hmaps _ x hx, by rw [← map_mul, ← map_mul, hfix],
      fun h0 => hne a (by rw [← hxy, map_mul, h0, zero_mul])⟩

/-- A complete centred family of the line modules that refines the words and has symmetric
centres gives a centred decomposition of the weight. -/
theorem hasCentredDecomposition_of_lineFamily {d₀ : ℤ} {κ : Type} [Fintype κ] (p : κ → Word ν)
    (z : κ → ℤ) (g : κ → commutant (lineOperator C ν))
    (hg : IsCentredFamily (commutantDegree (lineOperator C ν) (lineWeights C ν d₀)) g z)
    (hc : CompleteOrthogonalIdempotents g) (hne : ∀ k, g k ≠ 0)
    (hsum : ∀ w, lineMatrix C ν (∑ k with p k = w, g k) = Matrix.single w w 1)
    (hsym : HasSymmetricCentres (commutantDegree (lineOperator C ν) (lineWeights C ν d₀)) g z p) :
    HasCentredDecomposition C ν := by
  classical
  have hne' : ∀ k, lineMatrix C ν (g k) ≠ 0 := fun k h0 =>
    hne k (eq_zero_of_lineMatrix_eq_zero (hg.mem_zero k) (hg.idem k) h0)
  have hsurj : ∀ δ, ∀ y ∈ operatorMatrices C ν δ,
      ∃ x ∈ commutantDegree (lineOperator C ν) (lineWeights C ν d₀) δ, lineMatrix C ν x = y :=
    fun δ y hy => exists_lineMatrix_eq d₀ δ hy
  have hmaps : ∀ δ, ∀ x ∈ commutantDegree (lineOperator C ν) (lineWeights C ν d₀) δ,
      lineMatrix C ν x ∈ operatorMatrices C ν δ := fun δ x hx => lineMatrix_mem hx
  refine ⟨κ, inferInstance, p, z, fun k => lineMatrix C ν (g k),
    hg.map (lineMatrix C ν) hmaps hsurj, hc.map (lineMatrix C ν).toRingHom, hne',
    fun w => by rw [← hsum w, map_sum], fun w i s => ?_⟩
  simp only [hg.linked_map_iff (lineMatrix C ν) hmaps hsurj hne']
  exact hsym w i s

end QuantumGroup.PositivityRoute
