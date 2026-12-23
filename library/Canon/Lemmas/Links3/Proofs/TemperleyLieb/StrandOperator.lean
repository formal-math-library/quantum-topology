import Canon.Export.Invariant.TLTensorAction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Algebra
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandMap

/-!
# The action of diagrams on sequences of letters and on tensor powers

Two forms `c`, `d` on a finite set of letters that straighten each other give every morphism of the
Temperley–Lieb category an operator `Canon.TL.strandMap c d` on the functions of sequences of
letters, which changes the first letters alone.  For the letters `0`, `1` and the cup and the cap of
the natural module of quantum `sl₂`, the operators of the endomorphisms of `n` points are those of
the action `Export.tlTensorAction` on the `n`-th tensor power, applied to the first `n` letters.

## Main definitions

* `StrandOperator.capWeight`: the values of the cap.
* `StrandOperator.toDiagrams`: the presented Temperley–Lieb algebra maps onto the algebra of
  diagrams.
* `StrandOperator.onFirst`: an operator on a tensor power, applied to the first letters.

## Main results

* `StrandOperator.strandMap_toDiagrams`: the operators agree.
-/

noncomputable section

open Canon Canon.PlanarMatching CategoryTheory Export

namespace Published3.Links.StrandOperator

variable {R : Type*} [CommRing R] (ζ : Rˣ) (n : ℕ)

/-- The values of the cap: `1` at `v₀ ⊗ v₁`, `-ζ⁻¹` at `v₁ ⊗ v₀`, and `0` elsewhere. -/
def capWeight (x y : Fin 2) : R :=
  if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 0 then -((ζ⁻¹ : Rˣ) : R) else 0

/-- The cup and the cap straighten each other. -/
theorem isSnakePair : IsSnakePair (cupWeight ζ) (capWeight ζ) where
  top x y := by fin_cases x <;> fin_cases y <;> simp [cupWeight, capWeight]
  bottom x y := by fin_cases x <;> fin_cases y <;> simp [cupWeight, capWeight]

/-- A loop has the value `-ζ - ζ⁻¹`. -/
theorem loopValue_eq :
    loopValue (cupWeight ζ) (capWeight ζ) = -(ζ : R) - ((ζ⁻¹ : Rˣ) : R) := by
  simp [loopValue, cupWeight, capWeight]
  ring

/-- The generators of the presented Temperley–Lieb algebra, read as diagrams. -/
def toDiagrams : _root_.TemperleyLieb R (-(ζ : R) - ((ζ⁻¹ : Rˣ) : R)) n →ₐ[R]
    Canon.TemperleyLieb (loopValue (cupWeight ζ) (capWeight ζ)) n :=
  TemperleyLieb.Model.lift _ n (TL.e _) (fun i => by rw [TL.e_mul_self, loopValue_eq])
    (fun i j h => TL.e_mul_e_mul_e (by omega)) (fun i j h => TL.e_comm (.inl h))

/-- Every combination of diagrams comes from the presented algebra. -/
theorem toDiagrams_surjective : Function.Surjective (toDiagrams ζ n) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← TL.adjoin_range_e, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact ⟨_, TemperleyLieb.Model.lift_e ..⟩

/-- An operator on the functions of words of `n` letters, applied to the first `n` letters of
sequences. -/
def onFirst : Module.End R ((Fin n → Fin 2) → R) →ₐ[R] Module.End R ((ℕ → Fin 2) → R) :=
  AlgHom.ofLinearMap
    { toFun := fun T =>
        { toFun := fun φ s =>
            T (fun t => φ (prependLetters t (trailingLetters n s))) (leadingLetters n s)
          map_add' := fun φ ψ => funext fun s => congrFun (map_add T _ _) _
          map_smul' := fun r φ => funext fun s => congrFun (map_smul T r _) _ }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by ext; simp)
    (fun S T => LinearMap.ext fun φ => funext fun s => by simp)

/-- The value of an operator applied to the first letters. -/
theorem onFirst_apply (T : Module.End R ((Fin n → Fin 2) → R)) (φ : (ℕ → Fin 2) → R)
    (s : ℕ → Fin 2) : onFirst n T φ s =
      T (fun t => φ (prependLetters t (trailingLetters n s))) (leadingLetters n s) :=
  rfl

/-- The operator of the generator with index `i` is the cup after the cap at the letters `i` and
`i + 1`. -/
theorem strandMap_e (i : Fin (n - 1)) :
    TL.strandMap (cupWeight ζ) (capWeight ζ) (TL.e (n := n) _ i) =
      onFirst n (cupCapOp ζ (leftPos i) (rightPos i)) := by
  obtain ⟨j, hj⟩ := i
  obtain ⟨k, rfl⟩ : ∃ k, n = j + 2 + k := ⟨n - (j + 2), by omega⟩
  set δ := loopValue (cupWeight ζ) (capWeight ζ)
  have h : TL.e (n := j + 2 + k) δ ⟨j, hj⟩ = TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ j))
      (TL.diagram δ (nestedCap 1) ≫ TL.diagram δ (nestedCup 1))) (𝟙 (TLCat.of δ k)) := by
    rw [show nestedCap 1 = capAt (n := 0) 0 by decide +kernel,
      show nestedCup 1 = cupAt (n := 0) 0 by decide +kernel, TL.capAt_cupAt, TL.e, TL.e,
      TL.tensorHom_id_diagram, TL.tensorHom_diagram_id, id_tensor_capCup, capCup_tensor_id]
    rfl
  rw [h, TL.strandMap_tensorHom (isSnakePair ζ), TL.strandMap_tensorHom (isSnakePair ζ),
    TL.strandMap_comp (isSnakePair ζ), TL.strandMap_id, TL.strandMap_id, TL.strandMap_diagram,
    TL.strandMap_diagram, one_mul, map_one, mul_one]
  refine LinearMap.ext fun φ => funext fun s => ?_
  rw [IsSnakePair.strandShift_sh_apply, Module.End.mul_apply, IsSnakePair.leadingOperator_cup_apply,
    IsSnakePair.leadingOperator_cap_apply]
  have key (a b : Fin 2) : prependLetters (leadingLetters j s)
      (prependLetters ![a, b] (trailingLetters 2 (trailingLetters j s))) =
      prependLetters (setLetters (leadingLetters (j + 2 + k) s) (leftPos ⟨j, hj⟩)
        (rightPos ⟨j, hj⟩) a b) (trailingLetters (j + 2 + k) s) := by
    funext p
    by_cases h₁ : p < j
    · simp [prependLetters, leadingLetters, setLetters, leftPos, rightPos, h₁, h₁.ne,
        show p ≠ j + 1 by omega, show p < j + 2 + k by omega]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h₁)
      rcases p with - | - | p
      · simp [prependLetters, setLetters, leftPos, rightPos, show j < j + 2 + k by omega]
      · simp [prependLetters, setLetters, leftPos, rightPos, show j + 1 < j + 2 + k by omega]
      · simp [prependLetters, leadingLetters, trailingLetters, setLetters, leftPos, rightPos]
        split_ifs <;> exact congrArg s (by omega)
  rw [onFirst_apply, cupCapOp_apply, ← key, ← key]
  simp [Fin.sum_univ_two, capWeight, trailingLetters, leadingLetters, leftPos, rightPos,
    sub_eq_add_neg]

/-- The operators of the endomorphisms of `n` points are the actions on the `n`-th tensor power,
applied to the first `n` letters. -/
theorem strandMap_toDiagrams (x : _root_.TemperleyLieb R (-(ζ : R) - ((ζ⁻¹ : Rˣ) : R)) n) :
    TL.strandMap (cupWeight ζ) (capWeight ζ) (toDiagrams ζ n x) =
      onFirst n (tlTensorAction ζ n x) := by
  let F : Canon.TemperleyLieb (loopValue (cupWeight ζ) (capWeight ζ)) n →ₐ[R] _ :=
    AlgHom.ofLinearMap (TL.strandMap (cupWeight ζ) (capWeight ζ)) (TL.strandMap_id _ _ n)
      fun f g => TL.strandMap_comp (isSnakePair ζ) g f
  have h : F.comp (toDiagrams ζ n) = (onFirst n).comp (tlTensorAction ζ n) := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun i => ?_))
    have h₁ : toDiagrams ζ n (TemperleyLieb.e R _ n i) = TL.e _ i :=
      TemperleyLieb.Model.lift_e ..
    have h₂ : tlTensorAction ζ n (TemperleyLieb.e R _ n i) =
        cupCapOp ζ (leftPos i) (rightPos i) := TemperleyLieb.Model.lift_e ..
    exact (congrArg F h₁).trans ((strandMap_e ζ n i).trans (congrArg (onFirst n) h₂.symm))
  exact DFunLike.congr_fun h x

end Published3.Links.StrandOperator
