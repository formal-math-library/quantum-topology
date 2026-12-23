import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.InvariantTwist
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Obstruction
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Substitution
import Canon.Other.Proofs.Lemmas.FiniteType.StrandSystem.Cocycle

/-!
# Solutions of the linearised relations are coboundaries

An invariant element in three legs that every counit kills and that satisfies
the linearised pentagon and hexagon relations is the coboundary of an invariant symmetric element
in two legs that both counits kill. Coefficients are any commutative `ℚ`-algebra: the cocycle
theorem is applied to the strand system with its scalars restricted to `ℚ`.

## Main results

* `Canon.FiniteType.LinearRelations.exists_isSymmetricInvariant`: the theorem.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- A strand system seen over the rational numbers. -/
def StrandSystem.restrictRat {V : ℕ → Type*} [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)]
    [∀ m, Module ℚ (V m)] [∀ m, IsScalarTower ℚ k (V m)] (S : StrandSystem k V) :
    StrandSystem ℚ V where
  degree := S.degree
  subst σ := (S.subst σ).restrictScalars ℚ
  subst_id := S.subst_id
  subst_subst := S.subst_subst
  alternatingSum T hT x := by
    refine Eq.trans (Finset.sum_congr rfl fun U _ ↦ ?_) (S.alternatingSum T hT x)
    rw [LinearMap.restrictScalars_apply, ← algebraMap_smul k ((-1 : ℚ) ^ U.card)]
    simp

/-- A solution of the linearised relations is the coboundary of a twist coefficient. -/
theorem LinearRelations.exists_isSymmetricInvariant {φ : EnvelopingPower k g 3}
    (hφ : LinearRelations φ) {n : ℕ} (hn : n ≠ 0) :
    ∃ a, IsSymmetricInvariant n a ∧
      legMap ![some 0, some 0, some 1] a + legMap ![some 0, some 1, none] a -
        legMap ![none, some 0, some 1] a - legMap ![some 0, some 1, some 1] a = φ := by
  obtain ⟨d, hd⟩ := exists_mem_degreeLE φ
  let S := (EnvelopingPower.strandSystem k g d).restrictRat
  let x : ↥(degreeLE k g 3 d ⊓ invariants k g 3) := ⟨φ, hd, hφ.invariant⟩
  have p : ∀ {a b : ℕ} (f : Fin b → Fin a) (f' : Fin b → Option (Fin a)),
      (∀ j, f' j = some (f j)) → ∀ x : ↥(degreeLE k g a d ⊓ invariants k g a),
      (S.pull f x : EnvelopingPower k g b) = legMap f' x.1 := fun f f' h x => by
    rw [funext h, StrandSystem.pull]
    refine (coe_strandSystem_subst _ x).trans ?_
    rw [substLegs_singleton]
    rfl
  have hext : ∀ {a b : ℕ} (ι : Fin a ↪ Fin b) (f : Fin b → Option (Fin a)),
      (∀ j i, f j = some i ↔ ι i = j) → ∀ x : ↥(degreeLE k g a d ⊓ invariants k g a),
      (S.extend ι x : EnvelopingPower k g b) = legMap f x.1 := fun ι f h x => by
    rw [StrandSystem.extend]
    refine (coe_strandSystem_subst _ x).trans ?_
    simp only [← h, substLegs_filter]
    rfl
  obtain ⟨ψ, hs, hε, hψ⟩ := S.exists_coboundary_of_hexagon x
    (fun i => Subtype.ext ((p _ _ (fun _ => rfl) x).trans (hφ.counit i)))
    (Subtype.ext (by
      simp only [Submodule.coe_add]
      rw [hext _ ![none, some 0, some 1, some 2] (by decide) x,
        hext _ ![some 0, some 1, some 2, none] (by decide) x, StrandSystem.double,
        StrandSystem.double, StrandSystem.double,
        p _ ![some 0, some 1, some 1, some 2] (by decide) x,
        p _ ![some 0, some 1, some 2, some 2] (by decide) x,
        p _ ![some 0, some 0, some 1, some 2] (by decide) x]
      exact hφ.pentagon))
    (Subtype.ext (by
      simp only [Submodule.coe_add]
      rw [StrandSystem.permute, StrandSystem.permute,
        p _ ![some 2, some 0, some 1] (by decide) x, p _ ![some 1, some 0, some 2] (by decide) x]
      exact hφ.hexagon))
  refine ⟨-ψ.1, ⟨(invariants k g 2).neg_mem ψ.2.2, ?_, ?_, ?_⟩, ?_⟩
  · have e := congrArg Subtype.val hs
    rw [StrandSystem.permute, p _ ![some 1, some 0] (by decide) ψ] at e
    rw [map_neg, e]
  · have e := congrArg Subtype.val (hε 0)
    rw [StrandSystem.delete, p _ ![some (1 : Fin 2)] (by decide) ψ] at e
    rw [map_neg, if_neg hn, neg_eq_zero, e, ZeroMemClass.coe_zero]
  · have e := congrArg Subtype.val (hε 1)
    rw [StrandSystem.delete, p _ ![some (0 : Fin 2)] (by decide) ψ] at e
    rw [map_neg, if_neg hn, neg_eq_zero, e, ZeroMemClass.coe_zero]
  · have e := congrArg Subtype.val hψ
    rw [StrandSystem.coboundary_apply, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_add,
      hext _ ![none, some 0, some 1] (by decide) ψ,
      hext _ ![some 0, some 1, none] (by decide) ψ, StrandSystem.double, StrandSystem.double,
      p _ ![some 0, some 1, some 1] (by decide) ψ,
      p _ ![some 0, some 0, some 1] (by decide) ψ] at e
    simp only [map_neg, x] at e ⊢
    rw [e]
    abel

end Canon.FiniteType
