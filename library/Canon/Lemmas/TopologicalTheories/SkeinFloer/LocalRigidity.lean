/-
Local rigidity of SL₂(ℂ) representations without infinitesimal deformations.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.ReducedFiniteCharacters
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Tangent vectors of the relations

Let `s` be finitely many generators of a group `Γ` and `ρ` a representation in `SL₂(ℂ)`. The
value of a word at a tuple of matrices is differentiable, and a tangent vector at the values of
`ρ` that the differentials of all relations kill is a first-order deformation of `ρ`; conjugation
by matrices close to the identity is differentiable too.

## Main results

* `FarTopology.SkeinFloer.exists_deformation_of_forall_relation`: a tangent vector annihilated
  by all relations is a first-order deformation.
-/

open Matrix CharacterVariety Filter Topology TrivSqZeroExt

open scoped DualNumber

namespace FarTopology.SkeinFloer

variable {ι : Type*}

/-- The value of a word at a tuple of `2 × 2` matrices, an inverse letter being read as the
adjugate. -/
def evalWord {R : Type*} [CommRing R] (w : List (ι × Bool))
    (x : ι → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  (w.map fun l => cond l.2 (x l.1) (x l.1).adjugate).prod

/-- At a tuple of determinant one the value of a word is the value of the free group element in
`SL₂`. -/
theorem evalWord_coe {R : Type*} [CommRing R] (w : List (ι × Bool))
    (y : ι → SpecialLinearGroup (Fin 2) R) :
    evalWord w (fun i => (y i).1) = (FreeGroup.lift y (FreeGroup.mk w)).1 := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => simp [evalWord]
  | cons l w ih =>
    have ih' : evalWord w (fun i => (y i).1) =
        ((w.map fun l => cond l.2 (y l.1) (y l.1)⁻¹).prod).1 := ih
    simp only [evalWord, List.map_cons, List.prod_cons, SpecialLinearGroup.coe_mul] at ih' ⊢
    rw [ih']
    rcases l with ⟨i, _ | _⟩
    · simp [SpecialLinearGroup.coe_inv]
    · simp

/-- The value of a letter followed by its inverse is the determinant. -/
theorem evalWord_pair {R : Type*} [CommRing R] (i : ι) (x : ι → Matrix (Fin 2) (Fin 2) R) :
    evalWord [(i, true), (i, false)] x = (x i).det • 1 := by
  simp [evalWord, Matrix.mul_adjugate]

section Group

variable {Γ : Type*} [Group Γ] {s : ι → Γ}

/-- The value of a word at the images of the generators under a representation. -/
theorem evalWord_rep {R : Type*} [CommRing R] (σ : Γ →* SpecialLinearGroup (Fin 2) R)
    (w : List (ι × Bool)) :
    evalWord w (fun i => (σ (s i)).1) = (σ (FreeGroup.lift s (FreeGroup.mk w))).1 := by
  rw [evalWord_coe]
  congr 1
  exact DFunLike.congr_fun (show FreeGroup.lift (fun i => σ (s i)) = σ.comp (FreeGroup.lift s) from
    FreeGroup.ext_hom _ _ fun i => by simp) _

/-- **A tangent vector annihilated by all relations is a first-order deformation.** If a tuple
over the dual numbers has value one at every relation, it consists of the values at the generators
of a representation over the dual numbers. -/
theorem exists_deformation_of_forall_relation {R : Type*} [CommRing R]
    (hs : Subgroup.closure (Set.range s) = ⊤) (y : ι → Matrix (Fin 2) (Fin 2) R)
    (hy : ∀ w, FreeGroup.lift s (FreeGroup.mk w) = 1 → evalWord w y = 1) :
    ∃ σ : Γ →* SpecialLinearGroup (Fin 2) R, ∀ i, (σ (s i)).1 = y i := by
  have hdet : ∀ i, (y i).det = 1 := fun i => by
    have h := hy [(i, true), (i, false)] (by simp [FreeGroup.lift_mk])
    rw [evalWord_pair] at h
    simpa using congrFun (congrFun h 0) 0
  set f := FreeGroup.lift s with hf
  let y' : ι → SpecialLinearGroup (Fin 2) R := fun i => ⟨y i, hdet i⟩
  set Y := FreeGroup.lift y' with hY
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, hf, FreeGroup.range_lift_eq_closure, hs]
  have hker : f.ker ≤ Y.ker := fun x hx => by
    rw [MonoidHom.mem_ker] at hx ⊢
    obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
    refine Subtype.ext ?_
    rw [hY, ← evalWord_coe, SpecialLinearGroup.coe_one]
    exact hy w hx
  refine ⟨f.liftOfSurjective hsurj ⟨Y, hker⟩, fun i => ?_⟩
  have h := MonoidHom.liftOfRightInverse_comp_apply f _ (Function.rightInverse_surjInv hsurj)
    ⟨Y, hker⟩ (FreeGroup.of i)
  simp only [hf, FreeGroup.lift_apply_of] at h
  rw [h, hY, FreeGroup.lift_apply_of]

end Group

section Analysis

open scoped Matrix.Norms.Operator

variable [Fintype ι]

/-- The value of a word is differentiable, with the first-order part of its value at a tuple over
the dual numbers as derivative. -/
theorem exists_hasStrictFDerivAt_evalWord (w : List (ι × Bool))
    (x : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ D : (ι → Matrix (Fin 2) (Fin 2) ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      HasStrictFDerivAt (evalWord w) D x ∧ ∀ v,
        (evalWord w fun i => (x i).map inl + (v i).map inr : Matrix (Fin 2) (Fin 2) ℂ[ε]) =
          (evalWord w x).map inl + (D v).map inr := by
  induction w with
  | nil =>
    refine ⟨0, hasStrictFDerivAt_const (1 : Matrix (Fin 2) (Fin 2) ℂ) x, fun v => ?_⟩
    ext a c <;> simp [evalWord, Matrix.one_apply, apply_ite fst, apply_ite snd]
  | cons l w ih =>
    obtain ⟨D, hD, hDv⟩ := ih
    obtain ⟨i, b⟩ := l
    -- one letter is linear in the tuple
    obtain ⟨L, hL, hLv⟩ : ∃ L : (ι → Matrix (Fin 2) (Fin 2) ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        (∀ y, L y = cond b (y i) (y i).adjugate) ∧
          ∀ v, (cond b ((x i).map inl + (v i).map inr) ((x i).map inl + (v i).map inr).adjugate :
            Matrix (Fin 2) (Fin 2) ℂ[ε]) = (L x).map inl + (L v).map inr := by
      cases b
      · refine ⟨LinearMap.toContinuousLinearMap
          { toFun := fun y => (y i).adjugate
            map_add' := fun y z => by
              ext a c
              fin_cases a <;> fin_cases c <;> simp [Matrix.adjugate_fin_two, add_comm]
            map_smul' := fun r y => by
              ext a c
              fin_cases a <;> fin_cases c <;> simp [Matrix.adjugate_fin_two] },
          fun y => rfl, fun v => ?_⟩
        ext a c <;> fin_cases a <;> fin_cases c <;> simp [Matrix.adjugate_fin_two]
      · exact ⟨ContinuousLinearMap.proj i, fun y => rfl, fun v => rfl⟩
    have hfun : evalWord ((i, b) :: w) = fun y => L y * evalWord w y := by
      funext y
      simp [evalWord, hL]
    rw [hfun]
    refine ⟨_, L.hasStrictFDerivAt.mul' hD, fun v => ?_⟩
    rw [evalWord, List.map_cons, List.prod_cons, hLv]
    change ((L x).map inl + (L v).map inr) *
      evalWord w (fun i => (x i).map inl + (v i).map inr) = _
    rw [hDv]
    change _ = (L x * evalWord w x).map inl + (L x * D v + L v * evalWord w x).map inr
    ext a c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

omit [Fintype ι] in
/-- The derivative at zero of conjugation by `1 + A` is the commutator with `A`. -/
theorem hasStrictFDerivAt_conj_one_add (X : Matrix (Fin 2) (Fin 2) ℂ) :
    HasStrictFDerivAt (fun A : Matrix (Fin 2) (Fin 2) ℂ => (1 + A) * X * Ring.inverse (1 + A))
      ((ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ)).flip X -
        ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) X) 0 := by
  have h1 : HasStrictFDerivAt (fun A : Matrix (Fin 2) (Fin 2) ℂ => 1 + A)
      (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)) 0 :=
    (hasStrictFDerivAt_id 0).const_add 1
  have h2 : HasStrictFDerivAt (Ring.inverse : Matrix (Fin 2) (Fin 2) ℂ → _)
      (-ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin 2) (Fin 2) ℂ) 1 1) (1 + 0) := by
    simpa using hasStrictFDerivAt_ringInverse (𝕜 := ℂ) (1 : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
  have h3 := (h1.mul_const' X).mul' (h2.comp (0 : Matrix (Fin 2) (Fin 2) ℂ) h1)
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun A => ?_)
  change (1 + 0) * X * -(1 * A * 1) + A * X * Ring.inverse (1 + 0) = A * X - X * A
  simp [sub_eq_add_neg, add_comm]

variable {Γ : Type*} [Group Γ] {s : ι → Γ}

end Analysis

end FarTopology.SkeinFloer
