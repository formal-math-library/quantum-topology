/-
Which surface groups have good representations in a connected reductive group.
-/
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.StatementNotions.CentreHigher.GoodFunction

/-!
# Surfaces with good representations

The fundamental group of a closed surface of genus at least two has good representations in every
connected reductive group.  In genus zero and one it has them only in a torus, where every
representation is good.

## Main result

* `ChainFactorization.ClassicalCharacterVariety.Representation.exists_isGood_iff`
-/

open AffineGroup Algebra.TensorProduct QuantumGroup TensorProduct
open ShortProofs.GoodLocus StatementNotions.CentreHigher StatementNotions.SurfaceRelations

noncomputable section

namespace ChainFactorization.ClassicalCharacterVariety.Representation

section Hopf

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ}

/-- A point fixes a representation exactly when it commutes with its values. -/
theorem conj_eq_iff_commute {h : Points ℂ H ℂ} {ρ : Representation H g} :
    conj h ρ = ρ ↔ ∀ i, Commute h (ρ.1 i) := by
  rw [Subtype.ext_iff, funext_iff]
  exact forall_congr' fun i => mul_inv_eq_iff_eq_mul

/-- In genus zero and one the values of a representation commute. -/
theorem commute_of_le_one (hg : g ≤ 1) (ρ : Representation H g) (i j : Loops g) :
    Commute (ρ.1 i) (ρ.1 j) := by
  have h : ∀ n, Commute (ρ.1 (.inl n)) (ρ.1 (.inr n)) := fun n => by
    obtain rfl : g = 1 := by have := n.isLt; omega
    have h1 := ρ.2
    rw [commutatorProduct, List.ofFn_succ, List.ofFn_zero, List.prod_singleton,
      commutatorElement_eq_one_iff_commute] at h1
    rwa [Subsingleton.elim n 0]
  have hs : ∀ n m : Fin g, n = m := fun n m => Fin.ext (by omega)
  rcases i with n | n <;> rcases j with m | m <;> obtain rfl := hs n m
  exacts [.refl _, h n, (h n).symm, .refl _]

/-- In a commutative group every representation is good. -/
theorem isGood_of_commute (h : ∀ x y : Points ℂ H ℂ, Commute x y) (ρ : Representation H g) :
    ρ.IsGood := by
  have hc : ∀ x, conj x ρ = ρ := fun x => conj_eq_iff_commute.2 fun _ => h _ _
  refine ⟨⟨{f | ρ.eval f = 0}, Set.ext fun σ => ?_⟩, fun x => iff_of_true (hc x)
    (Subgroup.mem_center_iff.2 fun y => h y x)⟩
  simp only [hc, Set.range_const, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨fun hσ f hf => hσ ▸ hf, fun hσ => eval_injective ?_⟩
  refine AlgHom.ext fun f => sub_eq_zero.1 ?_
  simpa using hσ (f - algebraMap ℂ _ (ρ.eval f)) (by simp)

/-- Two points are values of a representation at the loops of one handle, in genus at least two. -/
theorem exists_values (hg : 2 ≤ g) (x y : Points ℂ H ℂ) :
    ∃ ρ : Representation H g, ρ.1 (.inl ⟨0, by omega⟩) = x ∧ ρ.1 (.inr ⟨0, by omega⟩) = y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hg
  refine ⟨⟨Sum.elim (Fin.cons x (Fin.cons y 1)) (Fin.cons y (Fin.cons x 1)), ?_⟩, rfl, rfl⟩
  rw [commutatorProduct, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
    List.prod_eq_one (by simp), mul_one]
  exact (congrArg _ (commutatorElement_inv x y).symm).trans (mul_inv_cancel _)

/-- In genus at least two no function of one handle vanishes at all representations. -/
theorem exists_eval_handleFunction_ne_zero [IsDomain H] [Algebra.FiniteType ℂ H] (hg : 2 ≤ g)
    {F : H ⊗[ℂ] H} (hF : F ≠ 0) :
    ∃ ρ : Representation H g, ρ.eval (RepRing.mk H g (handleFunction ⟨0, by omega⟩ F)) ≠ 0 := by
  have := LanglandsSatake.isDomain_tensorProduct (k := ℂ) H H
  have : Algebra.FiniteType ℂ (H ⊗[ℂ] H) := .trans (S := H) inferInstance inferInstance
  obtain ⟨p, hp⟩ := Unicity.exists_algHom_apply_ne_zero (k := ℂ) hF
  obtain ⟨ρ, hx, hy⟩ := exists_values hg (.of (p.comp includeLeft)) (.of (p.comp includeRight))
  have h (i : Loops g) (a : H) : ρ.eval (RepRing.mk H g ((universalPoint H g i).hom a)) =
      (ρ.1 i).hom a := congrArg (fun x => x.hom a) (map_framedLift_universalPoint ρ.1 i)
  refine ⟨ρ, (DFunLike.congr_fun (f := (ρ.eval.comp (RepRing.mk H g)).comp (handleFunction _))
    (Algebra.TensorProduct.ext' fun a b => ?_) F).trans_ne hp⟩
  simp only [AlgHom.comp_apply, handleFunction, productMap_apply_tmul, map_mul, h, hx, hy]
  simp [← map_mul]

end Hopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **Surface groups with good representations** in a connected reductive group: those of genus at
least two, and all if the group is commutative. -/
theorem exists_isGood_iff (G : ReductiveDatum I Λ) (g : ℕ) :
    (∃ ρ : Representation (ClassicalFunctions G) g, ρ.IsGood) ↔
      2 ≤ g ∨ ∀ x y : Points ℂ (ClassicalFunctions G) ℂ, x * y = y * x := by
  constructor
  · rintro ⟨ρ, hρ⟩
    refine or_iff_not_imp_left.2 fun hg x y => ?_
    have h1 : ∀ i, ρ.1 i ∈ Subgroup.center _ := fun i =>
      (hρ.2 _).1 (conj_eq_iff_commute.2 (commute_of_le_one (by omega) ρ i))
    have h2 : y ∈ Subgroup.center _ := (hρ.2 _).1 (conj_eq_iff_commute.2 fun i =>
      Subgroup.mem_center_iff.1 (h1 i) y)
    exact Subgroup.mem_center_iff.1 h2 x
  · rintro (hg | h)
    · obtain ⟨F, hF, -, hρ⟩ := exists_forall_isGood G (⟨0, by omega⟩ : Fin g)
      have := finiteType_classicalFunctions G
      have := isDomain_classicalFunctions G
      obtain ⟨ρ, h⟩ := exists_eval_handleFunction_ne_zero hg hF
      exact ⟨ρ, hρ ρ h⟩
    · exact ⟨⟨1, by simp [commutatorProduct]⟩, isGood_of_commute h _⟩

end ChainFactorization.ClassicalCharacterVariety.Representation
