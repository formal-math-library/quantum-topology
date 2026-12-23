/-
The antipode and the sign characters of the specialised De Concini–Kac form.
-/
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.SmallModules

/-!
# The antipode and the sign characters of `U_ζ`

The De Concini–Kac form is stable under the antipode of the generic quantum group and the sign
characters take Laurent polynomial values on it, so both descend to the specialisation at every
unit `ζ`.

## Main results

* `Uq.deConciniKacSpecialization.exists_antipode`: an antiautomorphism with
  `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i` and `S K_μ = K_{-μ}`.
* `Uq.deConciniKacSpecialization.exists_signCharacter`: for every choice of signs `ε_i` a
  character that kills the `E_i` and `F_i` and takes the value `ε_i` at `K_i`.
-/

noncomputable section

open MulOpposite

namespace QuantumGroup.Uq.deConciniKacSpecialization

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)

/-- The antipode carries the form into itself. -/
theorem unop_antipode_mem {x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hx : x ∈ deConciniKacFormBase k (RootDatum.rootLattice C)) :
    unop (antipode (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) x) ∈ (deConciniKacFormBase k (RootDatum.rootLattice C)) := by
  rw [Subalgebra.mem_restrictScalars] at hx ⊢
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
    · rw [antipode_E, unop_op]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _
        (Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩)))
        (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)))
    · rw [antipode_F, unop_op]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _
        (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩))
        (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
    · rw [antipode_K, unop_op]
      exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
  | algebraMap a =>
    rw [IsScalarTower.algebraMap_apply (laurentSubalgebra k k) (RatFunc k)
      (Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)), AlgHom.commutes]
    rw [MulOpposite.algebraMap_apply, unop_op, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add a b _ _ ha hb => rw [map_add, unop_add]; exact Subalgebra.add_mem _ ha hb
  | mul a b _ _ ha hb => rw [map_mul, unop_mul]; exact Subalgebra.mul_mem _ hb ha

/-- The antipode, restricted to the form. -/
def antipodeBase : deConciniKacFormBase k (RootDatum.rootLattice C) →ₐ[k]
    (deConciniKacFormBase k (RootDatum.rootLattice C))ᵐᵒᵖ where
  toFun x := op ⟨_, unop_antipode_mem k C x.2⟩
  map_one' := unop_injective (Subtype.ext (by simp))
  map_mul' x y := unop_injective (Subtype.ext (by simp))
  map_zero' := unop_injective (Subtype.ext (by simp))
  map_add' x y := unop_injective (Subtype.ext (by simp))
  commutes' c := unop_injective (Subtype.ext (by
    simp [IsScalarTower.algebraMap_apply k (RatFunc k)
      (Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))]))

/-- **The antipode of `U_ζ`**: an antihomomorphism with `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i`
and `S K_μ = K_{-μ}`. -/
theorem exists_antipode :
    ∃ S : deConciniKacSpecialization k C ζ →ₐ[k] (deConciniKacSpecialization k C ζ)ᵐᵒᵖ,
      (∀ i, S (deConciniKacSpecialization.E k C ζ i) =
        op (-(deConciniKacSpecialization.E k C ζ i *
          deConciniKacSpecialization.K k C ζ (-Finsupp.single i 1)))) ∧
      (∀ i, S (deConciniKacSpecialization.F k C ζ i) =
        op (-(deConciniKacSpecialization.K k C ζ (Finsupp.single i 1) *
          deConciniKacSpecialization.F k C ζ i))) ∧
      ∀ μ, S (deConciniKacSpecialization.K k C ζ μ) =
        op (deConciniKacSpecialization.K k C ζ (-μ)) := by
  have hp : antipodeBase k C (deConciniKacParameter k (RootDatum.rootLattice C)) =
      op (deConciniKacParameter k (RootDatum.rootLattice C)) :=
    unop_injective (Subtype.ext (by simp [antipodeBase, deConciniKacParameter]))
  obtain ⟨S, hS, -⟩ := existsUnique_lift k C ζ
    ((AlgHom.op (mk k C ζ)).comp (antipodeBase k C))
    (by rw [AlgHom.comp_apply, hp, MulOpposite.algebraMap_apply]
        exact congrArg op (mk_parameter k C ζ))
  refine ⟨S, fun i => ?_, fun i => ?_, fun μ => ?_⟩
  all_goals
    refine (DFunLike.congr_fun hS _).trans ?_
  · simp only [deConciniKacSpecialization.E, deConciniKacSpecialization.K, ← map_mul, ← map_neg]
    refine congrArg op (congrArg (mk k C ζ) (Subtype.ext ?_))
    show unop (antipode (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)
      (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i)) = _
    rw [antipode_E, unop_op]
    rfl
  · simp only [deConciniKacSpecialization.F, deConciniKacSpecialization.K, ← map_mul, ← map_neg]
    refine congrArg op (congrArg (mk k C ζ) (Subtype.ext ?_))
    show unop (antipode (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)
      (Uq.F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i)) = _
    rw [antipode_F, unop_op]
    rfl
  · refine congrArg op (congrArg (mk k C ζ) (Subtype.ext ?_))
    simp [antipodeBase]

open Classical in
/-- **The sign characters of `U_ζ`**: any choice of signs is taken at the `K_i` by a character
that kills the `E_i` and the `F_i`. -/
theorem exists_signCharacter (ε : I → ℤˣ) :
    ∃ χ : deConciniKacSpecialization k C ζ →ₐ[k] k,
      (∀ i, χ (deConciniKacSpecialization.E k C ζ i) = 0) ∧
      (∀ i, χ (deConciniKacSpecialization.F k C ζ i) = 0) ∧
      ∀ i, χ (deConciniKacSpecialization.K k C ζ (Finsupp.single i 1)) = ((ε i : ℤ) : k) := by
  let s : (I →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun i =>
    if ε i = 1 then 0 else AddMonoidHom.id ℤ
  have hmem : ∀ x : deConciniKacFormBase k (RootDatum.rootLattice C),
      signHom (genericParameter k) (RootDatum.rootLattice C) s x ∈
      laurentSubalgebra k k := fun x => by
    refine algHom_mem_of_mem_adjoin k k (RootDatum.rootLattice C) _ ?_
      ((Subalgebra.mem_restrictScalars k).mp x.2)
    rintro y ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · rw [signHom_E]; exact Subalgebra.zero_mem _
    · rw [signHom_F]; exact Subalgebra.zero_mem _
    · rw [signHom_K]
      rcases Int.even_or_odd (s μ) with h | h <;> rw [h.neg_one_zpow]
      · exact Subalgebra.one_mem _
      · exact Subalgebra.neg_mem _ (Subalgebra.one_mem _)
  let f : deConciniKacFormBase k (RootDatum.rootLattice C) →ₐ[k] laurentSubalgebra k k :=
    (((signHom (genericParameter k) (RootDatum.rootLattice C) s).restrictScalars k).comp
      (deConciniKacFormBase k (RootDatum.rootLattice C)).val).codRestrict _ hmem
  have hp : f (deConciniKacParameter k (RootDatum.rootLattice C)) =
      ⟨RatFunc.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ :=
    Subtype.ext ((signHom (genericParameter k) (RootDatum.rootLattice C) s).commutes RatFunc.X)
  obtain ⟨χ, hχ, -⟩ := existsUnique_lift k C ζ ((evalAt k ζ).comp f)
    ((congrArg (evalAt k ζ) hp).trans (adjoinUnitEval_unit _ RatFunc.transcendental_X ζ))
  have hv : ∀ (x : deConciniKacFormBase k (RootDatum.rootLattice C)) (c : ℤ),
      signHom (genericParameter k) (RootDatum.rootLattice C) s x = c →
      χ (mk k C ζ x) = c := fun x c h => by
    refine (DFunLike.congr_fun hχ x).trans ?_
    have e : f x = (c : laurentSubalgebra k k) := Subtype.ext (h.trans (by simp))
    rw [AlgHom.comp_apply, e, map_intCast]
  refine ⟨χ, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact (hv _ 0 (by simp)).trans Int.cast_zero
  · exact (hv _ 0 (by simp)).trans Int.cast_zero
  · refine hv _ _ ?_
    rcases Int.units_eq_one_or (ε i) with h | h <;>
      simp [signHom_K, s, h]

end QuantumGroup.Uq.deConciniKacSpecialization

end
