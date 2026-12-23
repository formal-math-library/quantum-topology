/-
The operator `τ_i` of Lusztig's algebra and the braid operator of `V(λ)`.
-/
import Canon.Lemmas.QuantumGroup.IntegrableBraid
import Canon.Lemmas.QuantumGroup.LusztigBridge.Braid
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidSubstInv

/-!
# The operator `τ_i` of `f` and the braid operator of `V(λ)`

Lusztig's algebra `f` acts on the integrable module `V(λ)` through `θ_i ↦ F_i`.  In terms of
the quantum group `U_v` at Lusztig's parameter `v = q⁻¹`, into which `f` embeds by `θ_i ↦ E_i`,
this action is the restriction of the action of `U_v` on `V(λ)` in which `E_i` acts as `F_i`,
`F_i` as `E_i` and `K_μ` as `K_μ`.  Under this action the braid operator `T_i` of `V(λ)`
implements the automorphism `σ T_i σ` of `U_v`, that is, Lusztig's `T'_{i,-1}`, which restricts
to the operator `τ_i` of `f` on the kernel of `r_i`.

## Main definitions and results

* `QuantumGroup.Uq.exists_lift_symbols_eq`: every element of the quantum group of the root
  lattice datum is a polynomial in the `E_j`, `F_j`, `K_j`, `K_j⁻¹`.
* `QuantumGroup.IntegrableModule.RootForm.flipRep`: the action of `U_v` on `V(λ)` with `E_i` and `F_i`
  exchanged.
* `QuantumGroup.IntegrableModule.RootForm.braidOp_mul_flipRep`: `T_i ρ'(u) = ρ'(σ T_i σ u) T_i` for
  this action `ρ'`.
* `QuantumGroup.IntegrableModule.RootForm.braidInv_smul_braidOp`: `(τ_i x) • (T_i y) = T_i (x • y)` for
  `x` in the kernel of `r_i`.
-/

namespace QuantumGroup

open Finsupp

namespace Uq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- For the root lattice datum, every element of the quantum group is a polynomial in the
generators `E_j`, `F_j`, `K_j` and `K_j⁻¹`. -/
theorem exists_lift_symbols_eq (u : Uq k q (RootDatum.rootLattice C)) :
    ∃ z : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I),
      FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice C))
        (Sum.elim (F k q (RootDatum.rootLattice C))
          (Sum.elim (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))))) z = u := by
  induction u using induction_on with
  | algebraMap r => exact ⟨algebraMap k _ r, AlgHom.commutes _ r⟩
  | E i => exact ⟨FreeAlgebra.ι k (Sum.inl i), by simp⟩
  | F i => exact ⟨FreeAlgebra.ι k (Sum.inr (Sum.inl i)), by simp⟩
  | K μ =>
    induction μ using Finsupp.induction_linear with
    | zero => exact ⟨1, by rw [map_one, K_zero]⟩
    | add μ ν hμ hν =>
      obtain ⟨a, ha⟩ := hμ
      obtain ⟨b, hb⟩ := hν
      exact ⟨a * b, by rw [map_mul, ha, hb, K_mul_K]⟩
    | single j m =>
      induction m using Int.induction_on with
      | zero => exact ⟨1, by rw [map_one, single_zero, K_zero]⟩
      | succ m ih =>
        obtain ⟨a, ha⟩ := ih
        refine ⟨a * FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))), ?_⟩
        rw [map_mul, ha, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inr, Sum.elim_inl,
          K_mul_K, ← single_add]
      | pred m ih =>
        obtain ⟨a, ha⟩ := ih
        refine ⟨a * FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))), ?_⟩
        rw [map_mul, ha, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inr, Sum.elim_inr,
          K_mul_K, ← single_add, sub_eq_add_neg]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | mul x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by rw [map_mul, ha, hb]⟩

end Uq

namespace IntegrableModule.RootForm

open LusztigFree (vParameter)

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The action on `V(λ)` of the quantum group at Lusztig's parameter `v = q⁻¹`, for the root
lattice datum, in which the generator `E_i` acts as the operator `F_i` of `V(λ)`, the generator
`F_i` as the operator `E_i`, and `K_μ` as the operator `K_μ`: the operators of `V(λ)`, read in
this way, satisfy the defining relations at `v`.  The action of Lusztig's algebra `f` on
`V(λ)` is its restriction along `θ_i ↦ E_i`. -/
noncomputable def flipRep :
    Uq (RatFunc ℚ) vParameter (RootDatum.rootLattice C) →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  Uq.lift (opF C n) (opE C n) (opTorus C n (RootDatum.rootLattice C) (rootWeight C n))
    (opTorus_zero C n (RootDatum.rootLattice C) (rootWeight C n))
    (opTorus_mul_opTorus C n (RootDatum.rootLattice C) (rootWeight C n))
    (fun μ i => by rw [opTorus_mul_opF, inv_zpow'])
    (fun μ i => by rw [opTorus_mul_opE, inv_zpow', neg_neg])
    (fun i => by
      rw [← neg_sub, opE_mul_opF_sub_opTorus C n (RootDatum.rootLattice C) (rootWeight_root C n) i,
        inv_pow, inv_inv, ← neg_smul, ← inv_neg, neg_sub])
    (fun i j hij => (opE_mul_opF_of_ne C n j i (Ne.symm hij)).symm)
    (fun i j hij => by
      have h := qSerre_opF C n i j hij
      rw [inv_pow]
      simpa only [qSerre, qBinomial_inv] using h)
    (fun i j hij => by
      have h := qSerre_opE C n (RootDatum.rootLattice C) (rootWeight_root C n) i j hij
      rw [inv_pow]
      simpa only [qSerre, qBinomial_inv] using h)

/-- In the action with `E` and `F` exchanged, `E_i` acts as the operator `F_i`. -/
@[simp]
theorem flipRep_E (i : I) :
    flipRep C n (Uq.E (RatFunc ℚ) vParameter (RootDatum.rootLattice C) i) = opF C n i :=
  Uq.lift_E _ _ _ _ _ _ _ _ _ _ _ i

/-- In the action with `E` and `F` exchanged, `F_i` acts as the operator `E_i`. -/
@[simp]
theorem flipRep_F (i : I) :
    flipRep C n (Uq.F (RatFunc ℚ) vParameter (RootDatum.rootLattice C) i) = opE C n i :=
  Uq.lift_F _ _ _ _ _ _ _ _ _ _ _ i

/-- In the action with `E` and `F` exchanged, `K_μ` acts as the operator `K_μ`. -/
@[simp]
theorem flipRep_K (μ : I →₀ ℤ) :
    flipRep C n (Uq.K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) μ) =
      opTorus C n (RootDatum.rootLattice C) (rootWeight C n) μ :=
  Uq.lift_K _ _ _ _ _ _ _ _ _ _ _ μ

/-- The action with `E` and `F` exchanged sends a word in the generators `E_j`, `F_j`, `K_j`,
`K_j⁻¹` to the word in the operators `F_j`, `E_j`, `K_j`, `K_j⁻¹` of `V(λ)`. -/
theorem flipRep_lift (x : FreeAlgebra (RatFunc ℚ) (I ⊕ I ⊕ I ⊕ I)) :
    flipRep C n (FreeAlgebra.lift (RatFunc ℚ)
      (Sum.elim (Uq.E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
        (Sum.elim (Uq.F (RatFunc ℚ) vParameter (RootDatum.rootLattice C))
          (Sum.elim (fun j => Uq.K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (single j 1))
            (fun j => Uq.K (RatFunc ℚ) vParameter (RootDatum.rootLattice C) (single j (-1))))))
      x) =
      FreeAlgebra.lift (RatFunc ℚ)
        (Sum.elim (opF C n) (Sum.elim (opE C n) (Sum.elim (opK C n) (opKInv C n)))) x := by
  rw [← AlgHom.comp_apply]
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun s => ?_)) x
  rcases s with j | j | j | j
  · simp
  · simp
  · simpa using opTorus_root C n (RootDatum.rootLattice C) (rootWeight_root C n) j
  · simpa [single_neg] using
      opTorus_neg_root C n (RootDatum.rootLattice C) (rootWeight_root C n) j

section FiniteType

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The action of Lusztig's algebra `f` on `V(λ)` is the restriction, along the embedding
`θ_i ↦ E_i` of `f` into the quantum group at `v = q⁻¹`, of the action with `E` and `F`
exchanged. -/
theorem flipRep_toUq (hC : C.IsFiniteType) (x : LusztigAlgebraB C) :
    flipRep C n (LusztigAlgebraB.toUq hC x) = actionHom C n x := by
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective (C := C) x
  have h : (flipRep C n).comp (FreeAlgebra.lift (RatFunc ℚ)
        (Uq.E (RatFunc ℚ) vParameter (RootDatum.rootLattice C))) =
      (actionHom C n).comp (LusztigAlgebraB.mk C) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, flipRep_E]
    exact (actionHom_theta C n i).symm
  exact DFunLike.congr_fun h a

/-- **The braid operator and the automorphism `σ T_i σ`.**  In finite type, under the action of
the quantum group at `v = q⁻¹` on `V(λ)` with `E` and `F` exchanged, the braid operator of
`V(λ)` implements the conjugate of the braid automorphism `T_i` by the anti-involution `σ`,
which is Lusztig's `T'_{i,-1}`: `T_i ρ'(u) = ρ'(σ T_i σ u) T_i` for every `u`. -/
theorem braidOp_mul_flipRep (hC : C.IsFiniteType) (i : I)
    (u : Uq (RatFunc ℚ) vParameter (RootDatum.rootLattice C)) :
    braidOp C n i * flipRep C n u =
      flipRep C n (Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C)
        (Uq.braid (RatFunc ℚ) vParameter hC LusztigAlgebraB.inv_mk0_X_pow_ne_one i
          (Uq.sigma (RatFunc ℚ) vParameter (RootDatum.rootLattice C) u))) *
        braidOp C n i := by
  obtain ⟨z, rfl⟩ := Uq.exists_lift_symbols_eq u
  rw [← Uq.lift_braidSubstInv hC LusztigAlgebraB.inv_mk0_X_pow_ne_one i z, flipRep_lift,
    flipRep_lift]
  exact braidOp_mul_lift_braidSubstInv C n hC i z

/-- **The action of `f` on `V(λ)` and the operator `τ_i`.**  For `x` in the kernel of `r_i`
and `y` in `V(λ)`, `(τ_i x) • (T_i y) = T_i (x • y)`, where `T_i` is the braid operator of
`V(λ)`. -/
theorem braidInv_smul_braidOp (hC : C.IsFiniteType) (i : I) {x : LusztigAlgebraB C}
    (hx : LusztigAlgebraB.derRight C i x = 0) (y : IntegrableModule.RootForm C n) :
    LusztigAlgebraB.braidInv hC i x • braidOp C n i y = braidOp C n i (x • y) := by
  have h := congrArg (fun T : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n) => T y)
    (braidOp_mul_flipRep C n hC i (LusztigAlgebraB.toUq hC x))
  simp only [Module.End.mul_apply] at h
  rw [← LusztigAlgebraB.toUq_braidInv hC i hx, flipRep_toUq, flipRep_toUq] at h
  exact h.symm

end FiniteType

end IntegrableModule.RootForm

end QuantumGroup
