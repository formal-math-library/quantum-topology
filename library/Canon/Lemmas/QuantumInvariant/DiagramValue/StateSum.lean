/-
The traces of braids in the ribbon category of the modules of a quantum group are state sums.
-/
import Canon.Lemmas.Links3.QuantumInvariant.EnhancedAgreement
import Canon.Lemmas.QuantumInvariant.ColourTrace
import Canon.Lemmas.QuantumInvariant.DiagramValue.TensorPower
import Canon.Lemmas.Tilting.LowRank.Dimension
import Canon.ReshetikhinTuraev.Invariant

/-!
# Traces of braids and state sums

A class of finite-dimensional modules of type 1 of a quantum group, closed under tensor products and
duals, is a ribbon category: the braiding is given by the R-matrix, and the twist by the R-matrix
and `K_{2ρ}`.  For a module `M` of the class with a basis, the trace of a braid on the tensor power
`M^{⊗ n}`, cut down to parts of `M` on the components of the closure, is the state sum of
Reshetikhin and Turaev on the closed braid.

## Main results

* `QuantumGroup.RestrictedUq.ribbonTrace_eq_smul`: the trace of an endomorphism in the category.
* `QuantumGroup.RestrictedUq.braidMatrix_eq`: the matrix of the braiding.
* `QuantumGroup.RestrictedUq.ribbonTrace_tensorPowMap_rep`: the trace of a braid.
-/

open CategoryTheory MonoidalCategory QuantumInvariant IsLinkValue QuantumGroup
open scoped TensorProduct

universe u v

noncomputable section

namespace QuantumGroup.RestrictedUq

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [Algebra ℚ k] {s : kˣ}
  {P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)))}
  [P.IsMonoidal] [Fact C.IsFiniteType] [Fact (∀ M, P M → P Mᘁ)] [BraidedCategory P.FullSubcategory]
  {θ : 𝟭 P.FullSubcategory ≅ 𝟭 P.FullSubcategory}

/-- In a module of type 1 at a parameter that is not a root of unity, the trace of `K_{2ρ}` after an
endomorphism is that of `K_{-2ρ}`. -/
theorem trace_K_twoRho_comp (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    {X : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hX : IsTypeOne X.ρ) {ι : Type} [Fintype ι] [DecidableEq ι] (B : Module.Basis ι k X.V)
    (f : X ⟶ X) :
    LinearMap.trace k X.V
        (X.ρ (K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho) ∘ₗ f.1) =
      (LinearMap.toMatrix B B
          (X.ρ (K (RootDatum.rootLattice C) k (s ^ C.index) (-C.twoRho))) *
        LinearMap.toMatrix B B f.1).trace := by
  have : CharZero k := algebraRat.charZero k
  have h := trace_K_neg_twoRho_mul_eq two_ne_zero Fact.out hq
    (iSup_weightVectors_uqMatrix (hζ := val_qRoot_sub_val_inv_ne_zero hq) (b := B) hX)
    (Z := LinearMap.toMatrix B B f.1) fun u => ?_
  · rw [uqMatrix_K, uqMatrix_K] at h
    rw [LinearMap.trace_eq_matrix_trace k B, LinearMap.toMatrix_comp B B B]
    exact h.symm
  · refine (LinearMap.toMatrix_comp B B B _ _).symm.trans (Eq.trans ?_
      (LinearMap.toMatrix_comp B B B _ _))
    exact congrArg _ (f.2 _)

/-- The trace of an endomorphism `f` in the ribbon category is the trace of `K_{2ρ} f`. -/
theorem ribbonTrace_eq_smul (hP : ∀ M, P M → IsTypeOne M.ρ) {w : List I} (hw : C.IsLongestWord w)
    (hβ : ∀ X Y : P.FullSubcategory, (β_ X Y).hom.hom.1 = braiding C s X.obj.ρ Y.obj.ρ w)
    (hθ : ∀ X : P.FullSubcategory, (θ.hom.app X).hom.1 = twist C s X.obj.ρ w)
    {X : P.FullSubcategory} (f : X ⟶ X) :
    TensorCat.ribbonTrace θ f = LinearMap.trace k X.obj.V
      (X.obj.ρ (K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho) ∘ₗ f.hom.1) •
        𝟙 (𝟙_ P.FullSubcategory) := by
  rw [TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
  exact coevaluation_comp_twist_comp_braiding_comp_evaluation C s P hP hw f (θ.hom.app X) (hθ X)
    _ (hβ X Xᘁ)

section Trace

variable {M : P.FullSubcategory} {ι : Type} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι k M.obj.V)

omit [Fact C.IsFiniteType] [Fact (∀ M, P M → P Mᘁ)] in
/-- The matrix of the braiding of a module with itself is that of the matrix module of the quantum
group, with the factors exchanged. -/
theorem braidMatrix_eq (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hM : IsTypeOne M.obj.ρ)
    {w : List I} (hβ : (β_ M M).hom.hom.1 = braiding C s M.obj.ρ M.obj.ρ w) :
    Hopf.FDRep.braidMatrix b = (QuantumGroup.braiding C s
      (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) M.obj.ρ b)
      (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) M.obj.ρ b) w).submatrix Prod.swap Prod.swap := by
  rw [Hopf.FDRep.braidMatrix, hβ, braiding_eq_op₂ b hq hM w]
  exact LinearMap.toMatrix_toLin _ _ _

/-- **The trace of a braid in the ribbon category of modules is a state sum.**  Let `M` be a module
with a basis adapted to its decomposition into irreducible modules of different highest weights, and
let the components of the closure of the word `w` carry some of these weights, `κ`.  The trace of
the braid of `w`, drawn from the other side and read backwards, after the projections of the factors
of `M^{⊗ n}` to their summands, is the state sum on the closed braid with the colours `κ`. -/
theorem ribbonTrace_tensorPowMap_rep (hP : ∀ M, P M → IsTypeOne M.ρ) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀)
    (hβ : ∀ X Y : P.FullSubcategory, (β_ X Y).hom.hom.1 = braiding C s X.obj.ρ Y.obj.ρ w₀)
    (hθ : ∀ X : P.FullSubcategory, (θ.hom.app X).hom.1 = twist C s X.obj.ρ w₀)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {col : ι → I → ℤ}
    (hsum : IsHighestWeightSum C s (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) M.obj.ρ b) col)
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (κ : ReshetikhinTuraev.Component w → I → ℤ)
    (p : Fin n → (M ⟶ M)) (hp : ∀ j, LinearMap.toMatrix b b (p j).hom.1 = Matrix.diagonal fun a =>
      if col a = κ (ReshetikhinTuraev.Component.mk w j.rev) then 1 else 0) :
    TensorCat.ribbonTrace θ (ReshetikhinTuraev.braidClosureValue.tensorPowMap n p ≫
        (BraidRep.rep M n (Braid.BraidGroup.mk n
          (FreeGroup.mk (w.map fun x => (x.1.rev, x.2)).reverse))).hom) =
      braidValue C s (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) M.obj.ρ b) col
        (QuantumGroup.braiding C s (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) M.obj.ρ b)
          (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) M.obj.ρ b) w₀) w
        (fun k μ => if κ k = μ then 1 else 0) • 𝟙 (𝟙_ P.FullSubcategory) := by
  set ρ' := uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) M.obj.ρ b
  have hX := hP _ (BraidRep.tensorPow M n).property
  rw [ribbonTrace_eq_smul hP hw₀ hβ hθ,
    trace_K_twoRho_comp hq hX (Hopf.FDRep.powBasis b n)
      (_ : (BraidRep.tensorPow M n).obj ⟶ (BraidRep.tensorPow M n).obj)]
  congr 1
  set c := QuantumGroup.braiding C s ρ' ρ' w₀ with hc
  let e : (Fin n → ι) ≃ (Fin n → ι) := Fin.revPerm.arrowCongr (Equiv.refl ι)
  have he : (fun f : Fin n → ι => f ∘ Fin.rev) = e := rfl
  have hG : LinearMap.toMatrix (Hopf.FDRep.powBasis b n) (Hopf.FDRep.powBasis b n)
      ((BraidRep.tensorPow M n).obj.ρ
        (K (RootDatum.rootLattice C) k (s ^ C.index) (-C.twoRho))) =
      (powOp (ρ' (Uq.K k (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)))).submatrix e e := by
    rw [Hopf.FDRep.toMatrix_tensorPow_ρ b (isGroupLikeElem_K _ k _ _), uqMatrix_K]
    ext x y
    exact Fintype.prod_equiv Fin.revPerm _ _ fun j => by
      rw [← he]
      simp
      rfl
  have hQ : Hopf.FDRep.powMatrix b (ReshetikhinTuraev.braidClosureValue.tensorPowMap n p) =
      (colourProj col (κ ∘ ReshetikhinTuraev.Component.mk w)).submatrix e e := by
    ext x y
    rw [Hopf.FDRep.powMatrix_tensorPowMap_apply, colourProj, Matrix.submatrix_apply]
    simp only [hp]
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.diagonal_apply_eq]
      simp only [Matrix.diagonal_apply_eq]
      by_cases h : col ∘ e x = κ ∘ ReshetikhinTuraev.Component.mk w
      · rw [if_pos h]
        exact Finset.prod_eq_one fun j _ => if_pos (by simpa [← he] using congrFun h j.rev)
      · rw [if_neg h]
        obtain ⟨j, hj⟩ := Function.ne_iff.1 h
        exact Finset.prod_eq_zero (Finset.mem_univ j.rev)
          (if_neg fun h' => hj (by simpa [← he] using h'))
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
      rw [Matrix.diagonal_apply_ne _ (e.injective.ne hxy)]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.diagonal_apply_ne (i := x j) _ hj)
  have hW : Hopf.FDRep.powMatrix b (BraidRep.rep M n (Braid.BraidGroup.mk n
      (FreeGroup.mk (w.map fun x => (x.1.rev, x.2)).reverse))).hom =
        (wordOp c w).submatrix e e := by
    rw [Hopf.FDRep.powMatrix_rep, braidMatrix_eq b hq (hP _ M.property) (hβ M M), wordOp_swap, he,
      List.map_map]
    congr 2
    convert List.map_id w using 2
    funext x
    simp
  have hf : LinearMap.toMatrix (Hopf.FDRep.powBasis b n) (Hopf.FDRep.powBasis b n)
      (ReshetikhinTuraev.braidClosureValue.tensorPowMap n p ≫
        (BraidRep.rep M n (Braid.BraidGroup.mk n
          (FreeGroup.mk (w.map fun x => (x.1.rev, x.2)).reverse))).hom).hom.1 =
      (wordOp c w * colourProj col (κ ∘ ReshetikhinTuraev.Component.mk w)).submatrix e e := by
    refine (Hopf.FDRep.powMatrix_comp b _ _).trans ?_
    rw [hQ, hW, Matrix.submatrix_mul_equiv]
  have hb := braiding_exchange_and_isUnit C s ρ' hq hsum w₀ hw₀
  rw [hf, hG, Matrix.submatrix_mul_equiv, braidValue_eq_trace_colourProj C s ρ'
    (fun a a' h => by_contra fun h' => h (hsum.1 _ a a' h')) hb.1 w κ, ← mul_assoc,
    Matrix.trace_mul_comm (colourProj _ _)]
  exact Fintype.sum_equiv e _ _ fun f => rfl

end Trace

end QuantumGroup.RestrictedUq

end
