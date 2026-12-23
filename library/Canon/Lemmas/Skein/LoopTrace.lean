/-
The trace of a free loop at a point of the character variety.
-/
import Canon.Skein.Representation.ClassicalShadow

/-!
# Traces of free loops at characters

A point of the `SL₂(ℂ)` character variety of a path connected space gives every free loop at most
one trace, and at the character of a representation that trace is the trace of the matrix of the
based loop.
-/

noncomputable section

open scoped MatrixGroups

namespace Skein

/-- At the character of a representation `ρ` the trace of a loop is the trace of the value of
`ρ` at the class of the loop, based through some path. -/
theorem hasLoopTrace_mk_iff {F : Type*} [TopologicalSpace F] [PathConnectedSpace F]
    (ρ : PathConnectedSpace.FundamentalGroup F →* SL(2, ℂ))
    (ℓ : C(Circle, F)) (c : ℂ) :
    HasLoopTrace (sl2CharacterVariety.mk ρ) ℓ c ↔
      ∃ p : Path (PathConnectedSpace.nonempty (X := F)).some (ℓ 1),
        (ρ (FundamentalGroup.Concat.mk ((p.trans ℓ.circleLoop).trans p.symm)) :
          Matrix (Fin 2) (Fin 2) ℂ).trace = c := by
  have key : ∀ γ, SLRepRing.lift ρ
      (characterTrace ℂ 2 (PathConnectedSpace.FundamentalGroup F) γ).1 =
      (ρ γ : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    intro γ
    change SLRepRing.lift ρ
      (∑ i, Ideal.Quotient.mk (slRepIdeal ℂ 2 (PathConnectedSpace.FundamentalGroup F))
        (MvPolynomial.X (γ, i, i))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact MvPolynomial.aeval_X (R := ℂ)
      (fun y : PathConnectedSpace.FundamentalGroup F × Fin 2 × Fin 2 =>
        (ρ y.1 : Matrix (Fin 2) (Fin 2) ℂ) y.2.1 y.2.2) (γ, i, i)
  refine exists_congr fun p => ?_
  change _ ∈ RingHom.ker _ ↔ _
  simp only [RingHom.mem_ker, map_sub, AlgHom.comp_apply, AlgHom.commutes, Subalgebra.coe_val,
    key, Algebra.algebraMap_self_apply, sub_eq_zero]

/-- The trace of the universal representation is a class function: `t_{agb} = t_g` when
`ba = 1`. -/
theorem characterTrace_mul_mul {G : Type*} [Group G] {a b : G} (hba : b * a = 1) (g : G) :
    characterTrace ℂ 2 G (a * g * b) = characterTrace ℂ 2 G g := by
  apply Subtype.ext
  change (universalRep ℂ 2 G (a * g * b) : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G)).trace =
    (universalRep ℂ 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G)).trace
  rw [map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, hba, map_one,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- `d⁻¹ · (d · x) = x` for classes of paths. -/
theorem homotopicQuotient_symm_trans_cancel {X : Type*} [TopologicalSpace X] {a b c : X}
    (d : Path.Homotopic.Quotient a b) (x : Path.Homotopic.Quotient b c) :
    d.symm.trans (d.trans x) = x := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The trace of a free loop at a character is unique: the classes `[p · ℓ · p⁻¹]` for different
paths `p` are conjugate, traces are conjugation invariant, and `r` is a proper ideal. -/
theorem hasLoopTrace_unique {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {r : sl2CharacterVarietyOfSpace X} {ℓ : C(Circle, X)} {c c' : ℂ} (h : HasLoopTrace r ℓ c)
    (h' : HasLoopTrace r ℓ c') : c = c' := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨p', hp'⟩ := h'
  have hconj : FundamentalGroup.Concat.mk ((p'.trans ℓ.circleLoop).trans p'.symm) =
      FundamentalGroup.Concat.mk (p'.trans p.symm) *
        FundamentalGroup.Concat.mk ((p.trans ℓ.circleLoop).trans p.symm) *
        FundamentalGroup.Concat.mk (p.trans p'.symm) := by
    rw [FundamentalGroup.Concat.mk_mul_mk, FundamentalGroup.Concat.mk_mul_mk]
    change MulOpposite.op _ = MulOpposite.op _
    congr 1
    change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, homotopicQuotient_symm_trans_cancel]
  have hinv : FundamentalGroup.Concat.mk (p.trans p'.symm) *
      FundamentalGroup.Concat.mk (p'.trans p.symm) = 1 := by
    rw [FundamentalGroup.Concat.mk_mul_mk]
    change MulOpposite.op _ = MulOpposite.op _
    congr 1
    change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk (Path.refl _)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, homotopicQuotient_symm_trans_cancel,
      Path.Homotopic.Quotient.trans_symm]
    rfl
  rw [hconj, characterTrace_mul_mul hinv] at hp'
  by_contra hne
  apply r.isMaximal.ne_top
  have hmem := Ideal.sub_mem _ hp' hp
  rw [sub_sub_sub_cancel_left, ← map_sub] at hmem
  exact Ideal.eq_top_of_isUnit_mem _ hmem ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 hne)).map _)

end Skein
