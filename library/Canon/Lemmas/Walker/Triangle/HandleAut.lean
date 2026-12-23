/-
Automorphisms of the group of a punctured surface that act on every handle by a given matrix.
-/
import Canon.Lemmas.Walker.Assembly.Words
import Canon.Lemmas.Walker.CorrectionSum.Characters
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Changes of the generators of the handles

Every matrix of `SL(2, ℤ)` is the action on homology of an automorphism of the free group of a
punctured torus that fixes the commutator of the two generators.  On the free group of a punctured
surface of genus `g` one such automorphism for every handle gives an automorphism that fixes the
boundary word.  It carries the words of the handlebody with given slopes to those of a handlebody
with other slopes.

## Main results

* `ComparisonTheorems.Walker.exists_actsBy`: the automorphisms for one handle.
* `ComparisonTheorems.Walker.exists_mulEquiv_slopeWord`: the automorphisms for all handles.
-/

open Function Matrix
open Casson Casson.IsCassonOrientation

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- The homomorphism to the integers with the values `v` on the two generators. -/
def pairHom (v : Fin 2 → ℤ) : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun r => Multiplicative.ofAdd (v r)

/-- The boundary of a punctured torus. -/
def handleBoundary : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹

/-- An automorphism of the free group of a punctured torus fixes the boundary and acts on homology
by the matrix `M`. -/
def ActsBy (θ : MulAut (FreeGroup (Fin 2))) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  θ handleBoundary = handleBoundary ∧ ∀ v, (pairHom v).comp θ.toMonoidHom = pairHom (v ᵥ* M)

/-- The automorphism with the values `w` on the generators, when the endomorphism with the values
`w'` is its inverse. -/
theorem exists_actsBy_of_lift {M : Matrix (Fin 2) (Fin 2) ℤ} (w w' : Fin 2 → FreeGroup (Fin 2))
    (h : ∀ r, FreeGroup.lift w (w' r) = FreeGroup.of r)
    (h' : ∀ r, FreeGroup.lift w' (w r) = FreeGroup.of r)
    (hw : w 0 * w 1 * (w 0)⁻¹ * (w 1)⁻¹ = handleBoundary)
    (hM : ∀ v r, pairHom v (w r) = Multiplicative.ofAdd ((v ᵥ* M) r)) : ∃ θ, ActsBy θ M :=
  ⟨MonoidHom.toMulEquiv (FreeGroup.lift w) (FreeGroup.lift w')
    (FreeGroup.ext_hom _ _ fun r => by simpa using h' r)
    (FreeGroup.ext_hom _ _ fun r => by simpa using h r),
    Eq.trans (show FreeGroup.lift w handleBoundary = _ by simp [handleBoundary]) hw,
    fun v => FreeGroup.ext_hom _ _ fun r => by simpa [pairHom] using hM v r⟩

/-- **Every matrix of determinant one** is the action on homology of an automorphism that fixes the
boundary. -/
theorem exists_actsBy (M : SpecialLinearGroup (Fin 2) ℤ) : ∃ θ, ActsBy θ M := by
  have hM : M ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hM using Subgroup.closure_induction with
  | one => exact ⟨1, rfl, fun v => by simp; rfl⟩
  | mem M hM =>
    set a := FreeGroup.of (0 : Fin 2)
    set b := FreeGroup.of (1 : Fin 2)
    rcases hM with rfl | rfl
    · refine exists_actsBy_of_lift ![a * b * a⁻¹, a⁻¹] ![b⁻¹, b * a * b⁻¹] ?_ ?_ ?_ ?_
      · simp [Fin.forall_fin_two, a, b, mul_assoc]
      · simp [Fin.forall_fin_two, a, b, mul_assoc]
      · simp [handleBoundary, a, b, mul_assoc]
      · simp [Fin.forall_fin_two, a, b, pairHom, ModularGroup.S, vecMul, dotProduct]
    · refine exists_actsBy_of_lift ![a, b * a] ![a, b * a⁻¹] ?_ ?_ ?_ ?_
      · simp [Fin.forall_fin_two, a, b]
      · simp [Fin.forall_fin_two, a, b]
      · simp [handleBoundary, a, b, mul_assoc]
      · intro v r
        fin_cases r <;>
          simp [a, b, pairHom, ModularGroup.T, vecMul, dotProduct, ← ofAdd_add, add_comm]
  | mul M N _ _ hM hN =>
    obtain ⟨θ, hθ, hθ'⟩ := hM
    obtain ⟨η, hη, hη'⟩ := hN
    refine ⟨θ * η, by rw [MulAut.mul_apply, hη, hθ], fun v => ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, ← vecMul_vecMul, ← hη', ← hθ']
    rfl
  | inv M _ hM =>
    obtain ⟨θ, hθ, hθ'⟩ := hM
    refine ⟨θ⁻¹, ?_, fun v => ?_⟩
    · rw [MulAut.inv_apply, MulEquiv.symm_apply_eq, hθ]
    · have h := hθ' (v ᵥ* ↑M⁻¹)
      rw [vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, vecMul_one] at h
      rw [← h]
      ext1 x
      simp

/-- The group of the handle `i` in that of the punctured surface. -/
def handleHom (i : Fin g) : FreeGroup (Fin 2) →* FreeGroup (Fin (2 * g)) :=
  FreeGroup.map fun r => pairPlace g (i, r)

/-- Automorphisms of the groups of the handles that fix the boundary give an automorphism of the
group of the punctured surface that fixes the boundary word. -/
theorem exists_mulEquiv_handleHom (θ : Fin g → MulAut (FreeGroup (Fin 2)))
    (hθ : ∀ i, θ i handleBoundary = handleBoundary) :
    ∃ Θ : FreeGroup (Fin (2 * g)) ≃* FreeGroup (Fin (2 * g)),
      Θ (boundaryWord g) = boundaryWord g ∧ ∀ i x, Θ (handleHom i x) = handleHom i (θ i x) := by
  let f : (Fin g → MulAut (FreeGroup (Fin 2))) →
      FreeGroup (Fin (2 * g)) →* FreeGroup (Fin (2 * g)) := fun θ =>
    FreeGroup.lift fun k =>
      handleHom ((pairPlace g).symm k).1 (θ ((pairPlace g).symm k).1
        (FreeGroup.of ((pairPlace g).symm k).2))
  have hf : ∀ θ i x, f θ (handleHom i x) = handleHom i (θ i x) := fun θ i =>
    DFunLike.congr_fun (FreeGroup.ext_hom ((f θ).comp (handleHom i))
      ((handleHom i).comp (θ i).toMonoidHom) fun r => by simp [f, handleHom])
  have hof : ∀ k, FreeGroup.of k = handleHom ((pairPlace g).symm k).1
      (FreeGroup.of ((pairPlace g).symm k).2) := fun k => by simp [handleHom]
  have hinv : ∀ θ : Fin g → MulAut (FreeGroup (Fin 2)), (f θ).comp (f θ⁻¹) = MonoidHom.id _ :=
    fun θ => FreeGroup.ext_hom _ _ fun k => by
      rw [hof k, MonoidHom.comp_apply, hf, hf]
      simp
  refine ⟨MonoidHom.toMulEquiv (f θ) (f θ⁻¹) (by simpa using hinv θ⁻¹) (hinv θ), ?_, hf θ⟩
  change f θ (boundaryWord g) = boundaryWord g
  rw [boundaryWord, ← map_commutatorWord, commutatorWord_eq, commutatorWord_eq]
  unfold SU2Rep.commutatorProd
  refine congrArg List.prod (congrArg (List.take g) (congrArg List.ofFn (funext fun i => ?_)))
  have h := (hf θ i handleBoundary).trans (congrArg (handleHom i) (hθ i))
  simpa [handleBoundary, evenTerms_eq, oddTerms_eq, handleHom] using h

/-- **Change of the slopes.**  Matrices of determinant one for all handles give an automorphism of
the group of the punctured surface that fixes the boundary word.  It changes the words of a
handlebody with given slopes into those of the handlebody whose slopes are changed by the matrices,
and the determinant of a handlebody with words `u` and one with these slopes stays the same. -/
theorem exists_mulEquiv_slopeWord (M : Fin g → SpecialLinearGroup (Fin 2) ℤ) :
    ∃ Θ : FreeGroup (Fin (2 * g)) ≃* FreeGroup (Fin (2 * g)), Θ (boundaryWord g) = boundaryWord g ∧
      ∀ s s' : Fin g → ℤ × ℤ,
        (∀ i, ![(s i).1, -(s i).2] ᵥ* (M i : Matrix (Fin 2) (Fin 2) ℤ) = ![(s' i).1, -(s' i).2]) →
        (∀ k, FreeGroup.lift (slopeWord s) (Θ (FreeGroup.of k)) = slopeWord s' k) ∧
        ∀ u : Fin (2 * g) → FreeGroup (Fin g),
          slopeDet (fun k => FreeGroup.lift u (Θ (FreeGroup.of k))) s' = slopeDet u s := by
  choose θ hθ hθ' using fun i => exists_actsBy (M i)
  obtain ⟨Θ, hΘ, hΘ'⟩ := exists_mulEquiv_handleHom θ hθ
  have hof : ∀ i r, Θ (FreeGroup.of (pairPlace g (i, r))) =
      handleHom i (θ i (FreeGroup.of r)) := fun i r => by rw [← hΘ']; simp [handleHom]
  -- homomorphisms that are a multiple of one to the integers on a handle
  have key : ∀ {G : Type} [Group G] (f : FreeGroup (Fin (2 * g)) →* G) (i : Fin g)
      (h : Multiplicative ℤ →* G) (v : Fin 2 → ℤ),
      (∀ r, f (FreeGroup.of (pairPlace g (i, r))) = h (Multiplicative.ofAdd (v r))) →
      ∀ r, f (Θ (FreeGroup.of (pairPlace g (i, r)))) =
        h (Multiplicative.ofAdd ((v ᵥ* (M i : Matrix (Fin 2) (Fin 2) ℤ)) r)) :=
    fun f i h v hv r => by
    have h1 : f.comp (handleHom i) = h.comp (pairHom v) :=
      FreeGroup.ext_hom _ _ fun r => by simpa [handleHom, pairHom] using hv r
    have h2 := DFunLike.congr_fun (hθ' i v) (FreeGroup.of r)
    rw [hof]
    refine (DFunLike.congr_fun h1 _).trans ((congrArg h h2).trans ?_)
    simp [pairHom]
  refine ⟨Θ, hΘ, fun s s' hs => ⟨fun k => ?_, fun u => ?_⟩⟩
  · obtain ⟨⟨i, r⟩, rfl⟩ := (pairPlace g).surjective k
    rw [key (FreeGroup.lift (slopeWord s)) i (zpowersHom _ (FreeGroup.of i))
      ![(s i).1, -(s i).2] (fun r => by simp [slopeWord]), hs]
    simp [slopeWord]
  · obtain ⟨q, hq⟩ := exponentSum_hom (FreeGroupBasis.ofFreeGroup (Fin g))
    have h : ∀ l i r, exponentSum (FreeGroupBasis.ofFreeGroup (Fin g))
        (FreeGroup.lift u (Θ (FreeGroup.of (pairPlace g (i, r))))) l =
        ((fun r => exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (u (pairPlace g (i, r))) l) ᵥ*
          (M i : Matrix (Fin 2) (Fin 2) ℤ)) r := fun l i r => by
      have := key (((AddMonoidHom.toMultiplicative
        (Pi.evalAddMonoidHom (fun _ : Fin g => ℤ) l)).comp q).comp (FreeGroup.lift u)) i
        (MonoidHom.id _)
        (fun r => exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (u (pairPlace g (i, r))) l)
        (fun r => by simp [← hq]) r
      simpa [← hq] using congrArg Multiplicative.toAdd this
    unfold slopeDet
    congr 1
    ext l i
    have h0 := congrFun (hs i) 0
    have h1 := congrFun (hs i) 1
    simp only [vecMul, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one] at h0 h1
    simp only [slopeMatrix, classMatrix, of_apply, evenTerms_eq, oddTerms_eq, h, vecMul, dotProduct,
      Fin.sum_univ_two]
    set e := fun r => exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (u (pairPlace g (i, r))) l
    have hd := (M i).2
    rw [det_fin_two] at hd
    linear_combination ((s i).1 * e 1 + (s i).2 * e 0) * hd -
      (e 0 * M i 0 1 + e 1 * M i 1 1) * h0 + (e 0 * M i 0 0 + e 1 * M i 1 0) * h1

end ComparisonTheorems.Walker
