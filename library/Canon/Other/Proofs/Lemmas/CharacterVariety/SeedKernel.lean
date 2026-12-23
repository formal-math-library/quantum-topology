import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalCombs
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalScalars
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalSymmetric
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Scalars of the kernel of a word on the tensors of combs

Closing a symmetric tensor of degree `2 m` by nested caps after a word of letters on the far half
gives, on combs, vectors of rows without handle of slightly larger colours, and is injective on the
tensors killed by a power of `w ^ N - 1`, for a word `w` whose image has transcendental trace.

## Main definitions

* `Canon.StrandShift.HandleLetter.freeImage`: the loop of a letter in the free group;
* `Canon.CharacterVariety.axisClosure`: the closing by the caps after a matrix.

## Main results

* `Canon.CharacterVariety.axisClosure_mem_diagramRows`
* `Canon.CharacterVariety.eq_zero_of_axisClosure_eq_zero`
-/

noncomputable section

namespace Canon

open Finset Matrix StrandShift

/-- The loop of a letter in the free group of the upper loops. -/
def StrandShift.HandleLetter.freeImage {g : ℕ} : HandleLetter g → FreeGroup (Fin g)
  | .upper i true => FreeGroup.of i
  | .upper i false => (FreeGroup.of i)⁻¹
  | .lower _ _ => 1

namespace CharacterVariety

variable {K : Type*} [Field K] [Algebra ℂ K] {g m : ℕ}
  (ρ : Fin g → Matrix.SpecialLinearGroup (Fin 2) K)

/-- The closing of tensors of degree `m + m` by nested caps after a matrix on the far half. -/
def axisClosure (m : ℕ) (f : Matrix (Fin 2) (Fin 2) K) :
    ((Fin (m + m) → Fin 2) → K) →ₗ[ℂ] ((Fin 0 → Fin 2) → K) :=
  blockMap (m + m) 0 ((classicalStrands K).arcCap m *
    (classicalStrands K).sh m (leadingOperator (strandMatrix (Fin m) f)))

theorem isHom_axisClosure (m : ℕ) (f : Matrix (Fin 2) (Fin 2) K) :
    (classicalStrands K).IsHom (m + m) 0 ((classicalStrands K).arcCap m *
      (classicalStrands K).sh m (leadingOperator (strandMatrix (Fin m) f))) := by
  refine IsHom.mul (m := m + m) ?_ ((isHom_leadingOperator _).sh m)
  simpa [two_mul] using (classicalStrands K).isHom_arcCap m

/-- A word of letters carries the closed petals to those of larger colours. -/
theorem exists_sh_petalClosure_word (m : ℕ) : ∀ (word : List (HandleLetter g)) (a : Fin g → ℕ),
    ∃ (a' : Fin g → ℕ) (M : StrandOperator K),
      IsClassical (m + rowOffset a g) (m + rowOffset a' g) M ∧
        (∀ i, a' i ≤ a i + word.length * m) ∧
        leadingOperator (strandMatrix (Fin m) (word.map (letterMatrix ρ)).prod) *
            (classicalStrands K).sh m ((classicalStrands K).petalClosure (petalTwist ρ) a g) =
          (classicalStrands K).sh m ((classicalStrands K).petalClosure (petalTwist ρ) a' g) * M
  | [], a => ⟨a, 1, IsClassical.one _, fun i => by simp, by
      simp [strandMatrix, tensorPowerMatrix_one]⟩
  | ℓ :: word, a => by
    obtain ⟨a₁, M₁, hM₁, ha₁, h₁⟩ := exists_sh_petalClosure_word m word a
    refine ⟨ℓ.colours m a₁, (classicalStrands K).letterMove (-1) m a₁ ℓ * M₁,
      (IsClassical.letterMove (-1) a₁ ℓ).mul hM₁, fun i => ?_, ?_⟩
    · have := ha₁ i
      simp only [List.length_cons, Nat.succ_mul]
      rcases ℓ with ⟨i', pos⟩ | ⟨t, pos⟩ <;> simp only [HandleLetter.colours]
      · rcases eq_or_ne i i' with rfl | hi
        · rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hi]
          omega
      · omega
    · rw [List.map_cons, List.prod_cons, strandMatrix, tensorPowerMatrix_mul, transpose_mul,
        leadingOperator_mul, mul_assoc]
      change leadingOperator (strandMatrix (Fin m) (letterMatrix ρ ℓ)) *
        (leadingOperator (strandMatrix (Fin m) (word.map (letterMatrix ρ)).prod) * _) = _
      rw [h₁, ← mul_assoc, ← sh_petalClosure_mul_letterMove, mul_assoc]

/-- The closing takes the tensor of a comb to a vector of a row without handle. -/
theorem axisClosure_mem_diagramRows (hg : 0 < g) (word : List (HandleLetter g))
    {σ : Fin g ⊕ Fin (2 * g - 3) → ℤ} {l : Fin (m + m + 1)} (hpath : IsCombPath σ l) {B : ℕ}
    (hB : ∀ i, petalColours σ i + word.length * m ≤ B) :
    axisClosure m (word.map (letterMatrix ρ)).prod (classicalCombVector ρ (m + m) σ l) ∈
      diagramRows (classicalPetalModel ρ 0) B := by
  set S := classicalStrands K
  set a := petalColours σ
  obtain ⟨a', M, hM, ha', h⟩ := exists_sh_petalClosure_word ρ m word a
  have hcomb : IsClassical 0 (m + m + rowOffset a g)
      (S.comb ((-1 : ℂˣ) ^ 2) (m + m) σ l (2 * g)) := by
    have := hpath.isClassical_comb (K := K) ((-1 : ℂˣ) ^ 2) (t := 2 * g) le_rfl
    rwa [bundleEnd_two_mul a le_rfl, combColour, pathColour, dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega), dif_neg (by omega), Int.toNat_zero] at this
  have hcap : IsClassical (m + (m + rowOffset a' g)) (rowOffset a' g) (S.arcCap m) :=
    (IsClassical.arcCap m).stable' (by omega) (by omega)
  have hshM : IsClassical (m + m + rowOffset a g) (m + (m + rowOffset a' g)) (S.sh m M) := by
    rw [add_assoc]
    exact hM.sh m
  have hz : IsClassical 0 (rowOffset a' g)
      (S.arcCap m * S.sh m M * S.comb ((-1 : ℂˣ) ^ 2) (m + m) σ l (2 * g)) :=
    (hcap.mul hshM).mul hcomb
  rw [axisClosure, classicalCombVector, classicalPetalModel_v,
    ← readBlock_mul (isHom_axisClosure m _)]
  have key : S.arcCap m * S.sh m (leadingOperator (strandMatrix (Fin m)
        (word.map (letterMatrix ρ)).prod)) * S.sh (m + m) (S.petalClosure (petalTwist ρ) a g) =
      S.sh 0 (S.petalClosure (petalTwist ρ) a' g) * (S.arcCap m * S.sh m M) := by
    rw [← S.sh_sh (rfl : m + m = _), mul_assoc, ← map_mul, h, map_mul, S.sh_sh (rfl : m + m = _),
      ← mul_assoc, ← two_mul, S.isHom_arcCap m, mul_assoc]
  rw [← mul_assoc, key, mul_assoc, ← classicalPetalModel_v]
  exact mem_diagramRows _ (fun i => (ha' i).trans (hB i)) hz.diagrammatic

/-- Matrices acting on tensors as complex linear maps. -/
def mulVecRingHom (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι K →+* Module.End ℂ (ι → K) where
  toFun M := M.mulVecLin.restrictScalars ℂ
  map_one' := LinearMap.ext fun v => Matrix.one_mulVec v
  map_mul' M N := LinearMap.ext fun v => (Matrix.mulVec_mulVec v M N).symm
  map_zero' := LinearMap.ext fun v => Matrix.zero_mulVec v
  map_add' M N := LinearMap.ext fun v => Matrix.add_mulVec M N v

omit [Algebra ℂ K] in
/-- The matrix of a word of letters is the image of the word. -/
theorem prod_letterMatrix (word : List (HandleLetter g)) :
    (word.map (letterMatrix ρ)).prod =
      (FreeGroup.lift ρ (word.map HandleLetter.freeImage).prod).1 := by
  induction word with
  | nil => simp
  | cons ℓ word ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul,
      Matrix.SpecialLinearGroup.coe_mul, ← ih]
    congr 1
    rcases ℓ with ⟨i, _ | _⟩ | ⟨t, pos⟩ <;>
      simp [letterMatrix, HandleLetter.freeImage, FreeGroup.lift_apply_of]

/-- The product of the letters acts by the tensor power of their matrix. -/
theorem prod_letterAction (j : ℕ) (word : List (HandleLetter g)) :
    (word.map (letterAction ρ j)).prod =
      mulVecRingHom _ (tensorPowerMatrix (Fin j) (word.map (letterMatrix ρ)).prod) := by
  induction word with
  | nil => simp [tensorPowerMatrix_one]
  | cons ℓ word ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, tensorPowerMatrix_mul,
      map_mul, ih]
    rfl

/-- The closing after a matrix with transcendental trace detects the symmetric tensors killed by a
power of its tensor power minus one. -/
theorem eq_zero_of_transcendental_trace {F₀ : Type*} [Field F₀] [Algebra F₀ K]
    (f : Matrix (Fin 2) (Fin 2) K) (hdet : f.det = 1) (htr : Transcendental F₀ (Matrix.trace f))
    {N : ℕ} (hN : 0 < N) (s : ℕ) {y : (Fin (m + m) → Fin 2) → K}
    (hsym : ∀ (π : Equiv.Perm (Fin (m + m))) o, y (o ∘ π) = y o)
    (hker : ((mulVecRingHom _ (tensorPowerMatrix (Fin (m + m)) f) ^ N - 1) ^ s) y = 0)
    (hclose : axisClosure m f y = 0) : y = 0 := by
  -- the tensor as one of an element from no strands
  set X : StrandOperator K := leadingOperator (n := 0) (Matrix.of fun _ o => y o)
  have hX : readBlock (m + m) X = y := by
    funext o
    simp [X, readBlock, leadingOperator_apply]
  set e : Fin (m + m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm
  set E := e.arrowCongr (Equiv.refl (Fin 2))
  set F := fun t : Fin m ⊕ Fin m → Fin 2 => y (t ∘ e) with hF
  have hpair : axisPairing m f F = 0 := by
    have h := congrFun hclose Fin.elim0
    rw [axisClosure, ← hX, ← readBlock_mul (isHom_axisClosure m f),
      readBlock_arcCap_mul f X (hX.symm ▸ hsym), hX, Pi.zero_apply] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  have hkerF : ((tensorPowerMatrix (Fin m ⊕ Fin m) f) ^ N - 1) ^ s *ᵥ F = 0 := by
    rw [← map_pow, ← map_one (mulVecRingHom (K := K) (Fin (m + m) → Fin 2)), ← map_sub,
      ← map_pow] at hker
    have hre : tensorPowerMatrix (Fin m ⊕ Fin m) f =
        Matrix.reindexAlgEquiv ℂ K E (tensorPowerMatrix (Fin (m + m)) f) := by
      ext t u
      simp [E, tensorPowerMatrix, ← Equiv.prod_comp e fun k => f (t k) (u k)]
    rw [hre, ← map_pow, ← map_one (Matrix.reindexAlgEquiv ℂ K E), ← map_sub, ← map_pow]
    funext t
    simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
      Equiv.symm_symm, Function.comp_apply]
    have : F ∘ E = y := by
      funext o
      simp [F, E, Function.comp_def]
    rw [this]
    exact congrFun hker _
  have h0 := eq_zero_of_axisPairing_eq_zero f hdet htr hN s F (fun π t => by
    simp only [F, Function.comp_assoc]
    rw [show π ∘ e = e ∘ (e.trans (π.trans e.symm)) from funext fun k => by simp,
      ← Function.comp_assoc]
    exact hsym _ _) hkerF hpair
  funext o
  simpa [F, Function.comp_def] using congrFun h0 (o ∘ e.symm)

/-- The closing after a word whose image has transcendental trace detects the symmetric tensors
killed by a power of the product of its letters minus one. -/
theorem eq_zero_of_axisClosure_eq_zero {F₀ : Type*} [Field F₀] [Algebra F₀ K]
    {word : List (HandleLetter g)}
    (htr : Transcendental F₀
      (Matrix.trace (FreeGroup.lift ρ (word.map HandleLetter.freeImage).prod).1))
    {N : ℕ} (hN : 0 < N) (s : ℕ) {y : (Fin (m + m) → Fin 2) → K}
    (hsym : ∀ (π : Equiv.Perm (Fin (m + m))) o, y (o ∘ π) = y o)
    (hker : ((((word.map (letterAction ρ (m + m))).prod) ^ N - 1) ^ s) y = 0)
    (hclose : axisClosure m (word.map (letterMatrix ρ)).prod y = 0) : y = 0 := by
  rw [prod_letterAction] at hker
  refine eq_zero_of_transcendental_trace (F₀ := F₀) _ ?_ ?_ hN s hsym hker hclose
  · rw [prod_letterMatrix]
    exact SpecialLinearGroup.det_coe _
  · rwa [prod_letterMatrix]

end CharacterVariety

end Canon

end
