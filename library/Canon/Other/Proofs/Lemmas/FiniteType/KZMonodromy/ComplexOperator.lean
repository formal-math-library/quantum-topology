import Canon.Other.Proofs.Lemmas.Analysis.Jet.Identity
import Canon.Other.Proofs.Lemmas.Analysis.LinearExpansion
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.ComplexIdentities
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The associator of two operators

On a finite-dimensional space the associator and the exponential of operators are computed in the
matrices of a basis. As functions of a parameter multiplying the operators, their matrix
coefficients are holomorphic on the parameters of non-resonance, a connected open set which
contains every irrational parameter when the spectra are rational.

## Main definitions

* `Canon.FiniteType.KZ.endPhi`: the associator of two operators.
* `Canon.FiniteType.KZ.endExp`: the exponential of an operator.
* `Canon.FiniteType.KZ.endNonResonant`: the parameters at which an operator is non-resonant.
-/

noncomputable section

open Set Topology

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

namespace Canon.FiniteType.KZ

open LinearExpansion (mat)

open SimplePole

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The associator of two operators. -/
def endPhi (A B : Module.End ℂ W) : Module.End ℂ W :=
  (mat W).symm (complexPhi (mat W A) (mat W B))

/-- The exponential of an operator. -/
def endExp (A : Module.End ℂ W) : Module.End ℂ W :=
  (mat W).symm (NormedSpace.exp (mat W A))

/-- The parameters at which the multiples of an operator are non-resonant. -/
def endNonResonant (A : Module.End ℂ W) : Set ℂ := nonResonantSet (mat W A)

/-- The parameters of non-resonance of an operator form an open set. -/
theorem isOpen_endNonResonant (A : Module.End ℂ W) : IsOpen (endNonResonant A) :=
  isOpen_nonResonantSet _

/-- Zero is a parameter of non-resonance. -/
theorem zero_mem_endNonResonant (A : Module.End ℂ W) : (0 : ℂ) ∈ endNonResonant A :=
  zero_mem_nonResonantSet _

/-- Countably many sets of parameters of non-resonance meet in a connected set. -/
theorem isPreconnected_iInter_endNonResonant {ι : Type*} [Countable ι]
    (A : ι → Module.End ℂ W) : IsPreconnected (⋂ i, endNonResonant (A i)) :=
  isPreconnected_iInter_nonResonantSet _

/-- With rational spectrum every irrational parameter is non-resonant. -/
theorem mem_endNonResonant {A : Module.End ℂ W}
    (hA : spectrum ℂ A ⊆ range ((↑) : ℚ → ℂ)) {z : ℂ} (hz : z ∉ range ((↑) : ℚ → ℂ)) :
    z ∈ endNonResonant A :=
  mem_nonResonantSet_of_spectrum (by rwa [AlgEquiv.spectrum_eq]) hz

omit [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] in
/-- A linear function on a finite-dimensional normed space of a holomorphic family is
holomorphic. -/
theorem differentiableOn_linearMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set ℂ} {F : ℂ → E} (L : E →ₗ[ℂ] ℂ)
    (hF : DifferentiableOn ℂ F U) : DifferentiableOn ℂ (fun z => L (F z)) U :=
  (LinearMap.toContinuousLinearMap L).differentiable.comp_differentiableOn hF

/-- Where the associator is defined, exchanging its arguments inverts it. -/
theorem endPhi_swap_mul {A B : Module.End ℂ W} {z : ℂ} (hA : z ∈ endNonResonant A)
    (hB : z ∈ endNonResonant B) : endPhi (z • B) (z • A) * endPhi (z • A) (z • B) = 1 := by
  rw [endPhi, endPhi, ← map_mul, map_smul, map_smul, complexPhi_swap_mul ⟨hA, hB⟩, map_one]

/-- An operator that intertwines both arguments intertwines the associators. -/
theorem endPhi_intertwine {A B A' B' X : Module.End ℂ W} (hA : X * A = A' * X)
    (hB : X * B = B' * X) {z : ℂ} (h₁ : z ∈ endNonResonant A) (h₂ : z ∈ endNonResonant B)
    (h₃ : z ∈ endNonResonant A') (h₄ : z ∈ endNonResonant B') :
    X * endPhi (z • A) (z • B) = endPhi (z • A') (z • B') * X := by
  have := complexPhi_intertwine (x := mat W X) (by rw [← map_mul, hA, map_mul])
    (by rw [← map_mul, hB, map_mul]) (A := mat W A) (B := mat W B)
    (A' := mat W A') (B' := mat W B') (z := z) ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
  apply (mat W).injective
  simpa [endPhi, map_mul] using this

/-- The pentagon relation of the associators of operators. -/
theorem endPhi_pentagon {T : Fin 4 → Fin 4 → Module.End ℂ W} (hT : IsInfinitesimalBraidFamily T)
    {z : ℂ} (h₁ : z ∈ endNonResonant (T 0 1)) (h₂ : z ∈ endNonResonant (T 1 2 + T 1 3))
    (h₃ : z ∈ endNonResonant (T 0 2 + T 1 2)) (h₄ : z ∈ endNonResonant (T 2 3))
    (h₅ : z ∈ endNonResonant (T 1 2)) (h₆ : z ∈ endNonResonant (T 0 1 + T 0 2))
    (h₇ : z ∈ endNonResonant (T 1 3 + T 2 3)) :
    endPhi (z • T 0 1) (z • (T 1 2 + T 1 3)) * endPhi (z • (T 0 2 + T 1 2)) (z • T 2 3) =
      endPhi (z • T 1 2) (z • T 2 3) * endPhi (z • (T 0 1 + T 0 2)) (z • (T 1 3 + T 2 3)) *
        endPhi (z • T 0 1) (z • T 1 2) := by
  have hE : IsInfinitesimalBraidFamily fun a b => mat W (T a b) :=
    ⟨fun a b => congrArg _ (hT.symm a b), fun a => (congrArg _ (hT.diag a)).trans (map_zero _),
      fun h₁ h₂ h₃ h₄ h₅ h₆ => (hT.disjoint h₁ h₂ h₃ h₄ h₅ h₆).map _,
      fun h₁ h₂ h₃ => by simpa using (hT.fourTerm h₁ h₂ h₃).map (mat W)⟩
  have := complexPhi_pentagon hE (z := z) (by rw [← map_add]; exact ⟨h₁, h₂⟩)
    (by rw [← map_add]; exact ⟨h₃, h₄⟩) ⟨h₅, h₄⟩
    (by rw [← map_add, ← map_add]; exact ⟨h₆, h₇⟩) ⟨h₁, h₅⟩
  apply (mat W).injective
  simpa [endPhi] using this

/-- An operator that intertwines two operators intertwines their exponentials. -/
theorem endExp_intertwine {A A' X : Module.End ℂ W} (hA : X * A = A' * X) :
    X * endExp A = endExp A' * X := by
  apply (mat W).injective
  simp only [endExp, map_mul, AlgEquiv.apply_symm_apply]
  have h : SemiconjBy (mat W X) (mat W A) (mat W A') := by
    rw [SemiconjBy, ← map_mul, hA, map_mul]
  exact h.exp_right

section Naturality

variable {W' : Type*} [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']

/-- Holomorphic families of operators whose Taylor coefficients a linear map intertwines are
intertwined by it. -/
theorem intertwine_of_taylor {U : Set ℂ} (hU : IsOpen U) (hU' : IsPreconnected U)
    (h0 : (0 : ℂ) ∈ U) {F : ℂ → Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ}
    {F' : ℂ → Matrix (Fin (Module.finrank ℂ W')) (Fin (Module.finrank ℂ W')) ℂ}
    (hF : DifferentiableOn ℂ F U) (hF' : DifferentiableOn ℂ F' U) (X : W →ₗ[ℂ] W')
    (h : ∀ k, X ∘ₗ (mat W).symm (Jet.taylor F k) = (mat W').symm (Jet.taylor F' k) ∘ₗ X)
    {z : ℂ} (hz : z ∈ U) : X ∘ₗ (mat W).symm (F z) = (mat W').symm (F' z) ∘ₗ X := by
  refine LinearMap.ext fun v => sub_eq_zero.1 <|
    (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  let L : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      ((φ ∘ₗ X ∘ₗ LinearMap.applyₗ v) ∘ₗ (mat W).symm.toLinearEquiv.toLinearMap)
  let L' : Matrix (Fin (Module.finrank ℂ W')) (Fin (Module.finrank ℂ W')) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      ((φ ∘ₗ LinearMap.applyₗ (X v)) ∘ₗ (mat W').symm.toLinearEquiv.toLinearMap)
  have he := Jet.eqOn_of_taylor_eq (f := fun w => L (F w)) (g := fun w => L' (F' w)) hU hU' h0
    (L.differentiable.comp_differentiableOn hF) (L'.differentiable.comp_differentiableOn hF')
    (fun k => ((Jet.taylor_clm L (hF.analyticAt (hU.mem_nhds h0)) k).trans
      (congrArg φ (LinearMap.congr_fun (h k) v))).trans
        (Jet.taylor_clm L' (hF'.analyticAt (hU.mem_nhds h0)) k).symm) hz
  rw [map_sub, sub_eq_zero]
  exact he

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ W'] in
/-- A linear map that intertwines two operators intertwines their products along a word. -/
theorem intertwine_wordProd (X : W →ₗ[ℂ] W') {A : Fin 2 → Module.End ℂ W}
    {A' : Fin 2 → Module.End ℂ W'} (h : ∀ j, X ∘ₗ A j = A' j ∘ₗ X) (l : List (Fin 2)) :
    X ∘ₗ (l.map A).prod = (l.map A').prod ∘ₗ X := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h, LinearMap.comp_assoc, ih,
      LinearMap.comp_assoc]

/-- A product along a word of the matrices of two operators is the matrix of their product. -/
theorem mat_symm_wordProd {W₀ : Type*} [AddCommGroup W₀] [Module ℂ W₀] [FiniteDimensional ℂ W₀]
    (C D : Module.End ℂ W₀) {k : ℕ} (f : Fin k → Fin 2) :
    (mat W₀).symm (List.ofFn fun i => ![mat W₀ C, mat W₀ D] (f i)).prod =
      ((List.ofFn f).map ![C, D]).prod := by
  rw [AlgEquiv.symm_apply_eq, map_list_prod, List.map_ofFn, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply]
  generalize f i = j
  fin_cases j <;> rfl

/-- A linear map between two spaces that intertwines both arguments intertwines the
associators. -/
theorem endPhi_naturality (X : W →ₗ[ℂ] W') {A B : Module.End ℂ W} {A' B' : Module.End ℂ W'}
    (hA : X ∘ₗ A = A' ∘ₗ X) (hB : X ∘ₗ B = B' ∘ₗ X) {z : ℂ} (h₁ : z ∈ endNonResonant A)
    (h₂ : z ∈ endNonResonant B) (h₃ : z ∈ endNonResonant A') (h₄ : z ∈ endNonResonant B') :
    X ∘ₗ endPhi (z • A) (z • B) = endPhi (z • A') (z • B') ∘ₗ X := by
  let U := (endNonResonant A ∩ endNonResonant B) ∩ (endNonResonant A' ∩ endNonResonant B')
  have hU : IsOpen U := ((isOpen_endNonResonant A).inter (isOpen_endNonResonant B)).inter
    ((isOpen_endNonResonant A').inter (isOpen_endNonResonant B'))
  have hU' : IsPreconnected U := by
    rw [← compl_compl U]
    refine (Set.Countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) ?_).isPreconnected
    simp only [U, compl_inter, countable_union]
    exact ⟨⟨countable_compl_nonResonantSet _, countable_compl_nonResonantSet _⟩,
      ⟨countable_compl_nonResonantSet _, countable_compl_nonResonantSet _⟩⟩
  have := intertwine_of_taylor hU hU'
    ⟨⟨zero_mem_endNonResonant A, zero_mem_endNonResonant B⟩,
      zero_mem_endNonResonant A', zero_mem_endNonResonant B'⟩
    (F := fun w : ℂ => complexPhi (w • mat W A) (w • mat W B))
    (F' := fun w : ℂ => complexPhi (w • mat W' A') (w • mat W' B'))
    ((differentiableOn_complexPhi_smul _ _).mono fun _ h => h.1)
    ((differentiableOn_complexPhi_smul _ _).mono fun _ h => h.2) X (fun k => ?_)
    (z := z) ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  · simpa only [endPhi, map_smul] using this
  · refine LinearMap.ext fun v => ?_
    simp only [taylor_complexPhi, map_sum, map_smul, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun f _ => congrArg _ ?_
    rw [mat_symm_wordProd, mat_symm_wordProd]
    exact LinearMap.congr_fun (intertwine_wordProd X
      (fun j => by fin_cases j <;> assumption) (List.ofFn f)) v

/-- A linear map between two spaces that intertwines two operators intertwines their
exponentials. -/
theorem endExp_naturality (X : W →ₗ[ℂ] W') {A : Module.End ℂ W} {A' : Module.End ℂ W'}
    (hA : X ∘ₗ A = A' ∘ₗ X) : X ∘ₗ endExp A = endExp A' ∘ₗ X := by
  have := intertwine_of_taylor isOpen_univ isPreconnected_univ (mem_univ _)
    (F := fun w : ℂ => NormedSpace.exp (w • mat W A))
    (F' := fun w : ℂ => NormedSpace.exp (w • mat W' A'))
    (differentiable_exp_smul _).differentiableOn (differentiable_exp_smul _).differentiableOn X
    (fun k => ?_) (z := 1) (mem_univ _)
  · simpa [endExp] using this
  · erw [Jet.taylor_exp_smul (mat W A) k, Jet.taylor_exp_smul (mat W' A') k]
    simp only [map_smul, map_pow, AlgEquiv.symm_apply_apply,
      LinearMap.comp_smul, LinearMap.smul_comp]
    refine congrArg _ ?_
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hA, LinearMap.comp_assoc]

end Naturality

end Canon.FiniteType.KZ
