/-
Two inner actions of a Hopf algebra on the algebra of a loop.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Action
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixAction

/-!
# Inner actions on the algebra of a loop

Let `L` and `L'` be the R-matrix of `Rep_q(G)` and its opposite with one leg in a Hopf algebra `H`,
and `l, m : H → B` algebra maps.  If the matrices `L' L` of the loop, mapped by `l`, commute with
the coproducts mapped by `m`, then `H` acts on the image of `l` through `m` as it does through `l`.

* `StatementNotions.GenusOne.IsRMatrixLeg.innerAct_eq`: the two actions agree.
-/

open Coalgebra TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.GenusOne

variable {I Λ : Type*} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {H B : Type*} [Ring H] [HopfAlgebra ℂ H] [Ring B] [Algebra ℂ B]
  {D : RibbonDatum G ℂ q} {ρ : ∀ V : FreeLusztigRep G ℂ q, H →ₐ[ℂ] Module.End ℂ V.obj.V}
  {L L' : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] H}

/-- **Two inner actions on the algebra of a loop agree** if the second commutes with the matrices
of the loop, as the first does. -/
theorem IsRMatrixLeg.innerAct_eq (hR : IsRMatrixLeg D ρ L L') {Z : Set H}
    (hH : Algebra.adjoin ℂ ({u | ∃ V ξ, entriesOf (L' V * L V) ξ = u} ∪ Z) = ⊤) {l m : H →ₐ[ℂ] B}
    (hlZ : ∀ z ∈ Z, ∀ b, Commute (l z) b)
    (h : ∀ V u, Commute (secondLeg _ l (L' V * L V)) (secondLeg _ m (firstLeg (ρ V) u))) (u v : H) :
    innerAct m u (l v) = innerAct l u (l v) := by
  have h1 (V) (φ : H →ₐ[ℂ] B) (u : H) :
      secondLeg _ φ (firstLeg (ρ V) u) = Algebra.TensorProduct.map (ρ V) φ (comul u) := by
    rw [firstLeg, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    generalize comul (R := ℂ) u = X
    induction X with
    | zero => simp
    | add X Y hX hY => rw [map_add, map_add, map_add, hX, hY]
    | tmul a b => simp
  have hl (V u) : Commute (secondLeg _ l (L' V * L V)) (secondLeg _ l (firstLeg (ρ V) u)) := by
    have h2 : Commute (L' V * L V) (firstLeg (ρ V) u) := by
      rw [Commute, SemiconjBy, mul_assoc, (hR.isRMatrixOn V).lower_mul, ← mul_assoc,
        (hR.isRMatrixOn V).upper_mul, mul_assoc]
    exact h2.map _
  have hent {E : Type _} [Ring E] [Algebra ℂ E] (f : B →ₗ[ℂ] B) (X : E ⊗[ℂ] B)
      (ξ : Module.Dual ℂ E) : entriesOf (f.lTensor E X) ξ = f (entriesOf X ξ) := by
    induction X with
    | zero => simp
    | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
    | tmul e a => simp [entriesOf_tmul]
  have hv : v ∈ (⊤ : Subalgebra ℂ H) := trivial
  rw [← hH] at hv
  induction hv using Algebra.adjoin_induction generalizing u with
  | mem v hv =>
    rcases hv with ⟨V, ξ, rfl⟩ | hv
    · have h3 (φ : H →ₐ[ℂ] B) (hφ : ∀ u, Commute (secondLeg _ l (L' V * L V))
          (secondLeg _ φ (firstLeg (ρ V) u))) : innerAct φ u (l (entriesOf (L' V * L V) ξ)) =
          entriesOf ((conjMap (ρ V) u).rTensor B (secondLeg _ l (L' V * L V))) ξ := by
        rw [← lTensor_innerAct φ (ρ V) (fun u => h1 V φ u ▸ hφ u), hent, entriesOf_map]
      rw [h3 m (h V), h3 l (hl V)]
    · have h3 (φ : H →ₐ[ℂ] B) : innerAct φ u (l v) = counit (R := ℂ) u • l v :=
        (forall_innerAct_eq_iff φ).2 (fun h => (hlZ v hv _).symm) u
      rw [h3, h3]
  | algebraMap r =>
    have h3 (φ : H →ₐ[ℂ] B) : innerAct φ u (l (algebraMap ℂ H r)) =
        counit (R := ℂ) u • l (algebraMap ℂ H r) :=
      (forall_innerAct_eq_iff φ).2 (fun h => by
        rw [AlgHom.commutes]
        exact (Algebra.commutes _ _).symm) u
    rw [h3, h3]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | mul x y _ _ hx hy =>
    rw [map_mul, innerAct_mul m (ℛ ℂ u).eq, innerAct_mul l (ℛ ℂ u).eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hx, hy]

end StatementNotions.GenusOne

end
