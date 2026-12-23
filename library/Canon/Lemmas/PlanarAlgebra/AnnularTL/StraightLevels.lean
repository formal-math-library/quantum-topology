/-
The spaces between which annular tangles act are algebras of tangles with straight strings.
-/
import Canon.Lemmas.PlanarAlgebra.AnnularTL.Form

/-!
# The spaces of a planar algebra at the boundaries of annular tangles

Jones gives the empty boundary with shaded region the algebra `P₁,₁` of the tangles with one
straight string, and the other boundaries the algebras `P₀,ₖ` of all tangles.

## Main results

* `PlanarAlgebraB.Presentation.IsPlanar.levelSpace_eq_straight`.
-/

universe u v w

namespace PlanarAlgebraB.Presentation

open AnnularTL

variable {L : ℕ → Type u} {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl}

/-- **The spaces of a planar algebra at the boundaries of annular tangles** are the algebras
`P₀,₀` and `P₁,₁` at the two empty boundaries and `P₀,ₖ` at `[k]`. -/
theorem IsPlanar.levelSpace_eq_straight (hΦ : Φ.IsPlanar) (a : ShadedObj) :
    Φ.levelSpace a =
      Subalgebra.toSubmodule (Φ.straight (levelIndex a - a.weight) (levelIndex a)) := by
  have h0 : ∀ k, Subalgebra.toSubmodule (Φ.straight 0 k) = ⊤ := fun k => by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    obtain ⟨y, rfl⟩ := Φ.surjective k x
    induction y using MonoidAlgebra.induction_on with
    | of X =>
      obtain ⟨⟨w, h⟩⟩ := X
      exact Algebra.subset_adjoin ⟨w, h, fun p hp => absurd hp p.not_lt_zero, rfl⟩
    | add y z hy hz => exact map_add (Φ.toFun k) y z ▸ add_mem hy hz
    | smul c y hy => exact map_smul (Φ.toFun k) c y ▸ Submodule.smul_mem _ c hy
  rcases a with (_ | _) | k
  · exact (LinearMap.range_eq_top.2 (Φ.surjective 0)).trans (h0 0).symm
  · have := Module.finite_of_finrank_pos (one_pos.trans_eq hΦ.2.1.symm)
    refine Submodule.eq_of_le_of_finrank_eq (S₂ := Subalgebra.toSubmodule (Φ.straight 1 1)) ?_
      ((IsPlanar.finrank_levelSpace_empty hΦ true).trans hΦ.2.1.symm)
    rintro _ ⟨y, rfl⟩
    exact toFun_addStrandLeft_mem_straight Φ y
  · refine (LinearMap.range_eq_top.2 (Φ.surjective k)).trans (Eq.trans (h0 k).symm ?_)
    exact congrArg (fun j => Subalgebra.toSubmodule (Φ.straight j k)) (Nat.sub_self (k : ℕ)).symm

end PlanarAlgebraB.Presentation
