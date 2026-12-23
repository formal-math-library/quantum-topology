/-
The monodromy of the small quantum group on highest weight vectors.
-/
import Canon.Lemmas.Hopf.DrinfeldMapTrace
import Canon.Lemmas.StatementNotions.SmallHopf.DualTwistValue
import Canon.Lemmas.StatementNotions.SmallHopf.RMatrix

/-!
# The monodromy on highest weight vectors

Let `R` be the R-matrix of the small quantum group for the data `D` of a braiding.  The map
`f ↦ (id ⊗ f)(R₂₁ R)` sends the coefficient of a highest weight vector of weight `y` to an element
that multiplies the vectors of weight `x` by the inverse of the double braiding
`q^B (x, y) q^B (y, x)`.

## Main result

* `Supplements.SmallHopf.rep_contractSnd_monodromy`
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs Checks.TwistValue StatementNotions StatementNotions.SmallHopf

noncomputable section

namespace Supplements.SmallHopf

section

variable {k H V W : Type*} [Field k] [Ring H] [Algebra k H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
  (f : Module.Dual k W) (v : V) (w : W)

/-- The contraction of the second leg against a matrix coefficient. -/
theorem apply_contractSnd (X : H ⊗[k] H) :
    ρ (Hopf.contractSnd k X (f ∘ₗ LinearMap.applyₗ w ∘ₗ σ.toLinearMap)) v =
      TensorProduct.rid k V (f.lTensor V (pairRep ρ σ X (v ⊗ₜ[k] w))) := by
  induction X with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x y =>
    rw [Hopf.contractSnd_tmul, map_smul]
    rfl

/-- The exchange of the legs. -/
theorem rid_lTensor_pairRep_comm (X : H ⊗[k] H) :
    TensorProduct.rid k V (f.lTensor V (pairRep ρ σ (TensorProduct.comm k H H X) (v ⊗ₜ[k] w))) =
      TensorProduct.lid k V (f.rTensor V (pairRep σ ρ X (w ⊗ₜ[k] v))) := by
  induction X with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x y => rfl

end

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- A linear map that kills the lower terms of the quasi-R-matrix sees only the leading part of the
R-matrix on `v ⊗ w`. -/
theorem apply_rMatrix_tmul (D : RibbonDatum G ℂ q) (V W : FreeLusztigRep G ℂ q) {x y : Λ}
    {v : V.obj.V} {w : W.obj.V} (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (φ : V.obj.V ⊗[ℂ] W.obj.V →ₗ[ℂ] M)
    (hφ : ∀ ν : I →₀ ℤ, 0 ≤ ν → ν ≠ 0 →
      ∀ v' ∈ V.obj.weight (x - Finsupp.linearCombination ℤ G.root ν),
        ∀ w' ∈ W.obj.weight (y + Finsupp.linearCombination ℤ G.root ν), φ (v' ⊗ₜ[ℂ] w') = 0) :
    φ (rMatrix D V W (v ⊗ₜ[ℂ] w)) =
      (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • φ (v ⊗ₜ[ℂ] w) := by
  classical
  let ψ : W.obj.V ⊗[ℂ] V.obj.V →ₗ[ℂ] M := φ ∘ₗ (TensorProduct.comm ℂ W.obj.V V.obj.V).toLinearMap
  have hΘ := isQuasiRMatrix_quasiFamily (G := G) (k := ℂ) (q := q)
  have hψ (ν : I →₀ ℤ) (hν : ν ≠ 0) :
      ψ (LusztigRep.flipAction W.obj V.obj (quasiFamily G q ν) (w ⊗ₜ[ℂ] v)) = 0 := by
    by_cases hpos : 0 ≤ ν
    · obtain ⟨Θ₀, -, hd⟩ := hΘ.exists_isSpecialization G.isFiniteType
      obtain ⟨n, a, b, hab, -, h2⟩ := hd ν
      have h2' : quasiFamily G q ν = ∑ s, RestrictedUq.ofLusztigForm _ ℂ q (a s) ⊗ₜ[ℂ]
          RestrictedUq.ofLusztigForm _ ℂ q (b s) := h2
      rw [h2', map_sum, LinearMap.sum_apply, map_sum]
      exact Finset.sum_eq_zero fun s _ => hφ ν hpos hν _
        (V.obj.ofRootLattice_neg_apply hv (a s) (hab s).1 (hab s).2.1) _
        (W.obj.ofRootLattice_pos_apply hw (b s) (hab s).2.2.1 (hab s).2.2.2).1
    · rw [hΘ.eq_zero hpos, map_zero, LinearMap.zero_apply, map_zero]
  have h1 : ψ (∑ᶠ ν, LusztigRep.flipAction W.obj V.obj (quasiFamily G q ν) (w ⊗ₜ[ℂ] v)) =
      φ (v ⊗ₜ[ℂ] w) := by
    rw [map_finsum ψ ((FreeLusztigRep.finite_setOf_flipAction_ne_zero W V hΘ).subset fun ν hν h0 =>
      hν (by rw [h0, LinearMap.zero_apply])), finsum_eq_single _ 0 hψ, hΘ.zero, map_one]
    rfl
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ V W hv hw, map_smul, map_smul,
    quasiOperator_eq_conj, LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm,
    TensorProduct.comm_tmul, FreeLusztigRep.finsum_flipAction_apply W V hΘ]
  exact congrArg _ h1

/-- A linear form that kills all weights but the one of `v` sees only the leading part of the
R-matrix on `v ⊗ w`. -/
theorem lid_rTensor_rMatrix (D : RibbonDatum G ℂ q) (V W : FreeLusztigRep G ℂ q) {x y : Λ}
    {v : V.obj.V} {w : W.obj.V} (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y)
    {f : Module.Dual ℂ V.obj.V} (hf : ∀ z, z ≠ x → ∀ u ∈ V.obj.weight z, f u = 0) :
    TensorProduct.lid ℂ W.obj.V (f.rTensor W.obj.V (rMatrix D V W (v ⊗ₜ[ℂ] w))) =
      (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • f v • w :=
  apply_rMatrix_tmul D V W hv hw ((TensorProduct.lid ℂ W.obj.V).toLinearMap ∘ₗ f.rTensor W.obj.V)
    fun _ _ hν _ hv' w' _ =>
      (congrArg (· • w') (hf _ (fun h => hν (G.linearCombination_root_injective
        ((sub_eq_self.1 h).trans (map_zero _).symm))) _ hv')).trans (zero_smul _ _)

variable {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}

/-- The contraction of the monodromy against the coefficient of a highest weight vector. -/
theorem rep_contractSnd_monodromy (hR : ∀ V W : FreeLusztigRep G ℂ q,
      Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
        (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W)
    (V L : FreeLusztigRep G ℂ q) {x y : Λ} {v : V.obj.V} {w : L.obj.V} (hv : v ∈ V.obj.weight x)
    (hw : w ∈ L.obj.weight y)
    (hE : ∀ i n, n ≠ 0 → L.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i n) w = 0)
    {f : Module.Dual ℂ L.obj.V} (hf : ∀ z, z ≠ y → ∀ u ∈ L.obj.weight z, f u = 0) (hf1 : f w = 1) :
    rep V (Hopf.contractSnd ℂ (TensorProduct.comm ℂ _ _ R * R)
      (f ∘ₗ LinearMap.applyₗ w ∘ₗ (rep L).toLinearMap)) v =
        (((D.bicharacter x y * D.bicharacter y x)⁻¹ : ℂˣ) : ℂ) • v := by
  have h1 : pairRep (rep V) (rep L) R (v ⊗ₜ[ℂ] w) =
      (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (v ⊗ₜ[ℂ] w) :=
    (LinearMap.congr_fun (hR V L) _).trans (rMatrix_tmul_of_forall_E_eq_zero D V L hv hw hE)
  have h2 : pairRep (rep L) (rep V) R (w ⊗ₜ[ℂ] v) = rMatrix D L V (w ⊗ₜ[ℂ] v) :=
    LinearMap.congr_fun (hR L V) _
  rw [apply_contractSnd, map_mul, Module.End.mul_apply, h1, map_smul, map_smul, map_smul,
    rid_lTensor_pairRep_comm, h2, lid_rTensor_rMatrix D L V hw hv hf, hf1, one_smul, smul_smul,
    ← Units.val_mul, ← mul_inv]

end Supplements.SmallHopf
