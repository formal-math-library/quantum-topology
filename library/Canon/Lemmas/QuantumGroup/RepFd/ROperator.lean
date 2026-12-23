/-
The R-matrix and the braiding of two weight modules of finite dimension of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.RepFd.InternalSum
import Canon.Lemmas.QuantumGroup.RepFd.TensorLegs
import Canon.QuantumGroup.ReductiveDatum

/-!
# The R-matrix of two weight modules of a quantum group

Let `G` be the root datum of a connected reductive group with weight lattice `Λ`, `k` a field and
`q` a unit of `k` that is not a root of unity.  A *weight module* of the quantum group
`U = Uq k q G.latticeDatum` is a module `ρ` on a vector space `V` with a grading `w` by `Λ` such
that `K_μ` multiplies the vectors of degree `x` by `q ^ ⟨x, μ⟩` and `E_i`, `F_i` raise and lower
the degree by `α_i` (`Uq.IsWeightRep`).

For two weight modules of finite dimension and a bicharacter `χ` of `Λ` with
`χ (α_i, y) = q ^ (d_i ⟨y, α_i^∨⟩) = χ (y, α_i)` (`Uq.IsBraidingForm`; for instance
`χ (x, y) = s ^ B (x, y)` for a root `s` of `q` and a suitable symmetric form `B`), the R-matrix
is the operator `R = Π Θ⁻¹` on `V ⊗ W`, where `Π` multiplies `v ⊗ w` by `χ (x, y)` for `v` of
degree `x` and `w` of degree `y`, and `Θ` is the quasi-R-matrix (`Uq.quasiOp`).  The braiding is
`R` followed by the exchange of the factors.

## Main definitions

* `Uq.IsWeightRep ρ w`, `Uq.IsBraidingForm G q χ`.
* `Uq.diagOp χ hV hW`: the operator `Π`.
* `Uq.rOp χ ρ σ hV hW`: the R-matrix `Π Θ⁻¹`.
* `Uq.braidOp χ ρ σ hV hW : V ⊗ W → W ⊗ V`: the braiding; `Uq.braidOpInv` is its inverse.

## Main results

* `Uq.braidOp_comp_tensorRep`: the braiding commutes with the action of the quantum group.
* `Uq.braidOpInv_comp_braidOp`, `Uq.braidOp_comp_braidOpInv`: it is invertible.
* `Uq.braidOp_tmul_of_forall_E_eq_zero`, `Uq.braidOp_tmul_of_forall_F_eq_zero`: on `v ⊗ w` with
  `v` killed by the `E_i`, or `w` killed by the `F_i`, the braiding is `χ (x, y) • w ⊗ v`.
* `Uq.map_comp_braidOp`: the braiding is natural.
-/

open scoped TensorProduct

namespace QuantumGroup

/-- If `a x = x b` for a unit `x` of a ring, then `x⁻¹ a = b x⁻¹`. -/
theorem ringInverse_mul_eq_mul_ringInverse {T : Type*} [Ring T] {x a b : T} (hx : IsUnit x)
    (h : a * x = x * b) : Ring.inverse x * a = b * Ring.inverse x := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_assoc, Units.mul_inv,
    mul_one]

namespace Uq

section diagOp

variable {Λ : Type*} [DecidableEq Λ] {k : Type*} [Field k]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {wV : Λ → Submodule k V} {wW : Λ → Submodule k W}

/-- The diagonal factor `Π` of the R-matrix of two graded modules: it multiplies `v ⊗ w` by
`χ x y` for `v` of degree `x` and `w` of degree `y`. -/
noncomputable def diagOp (χ : Λ → Λ → kˣ) (hV : DirectSum.IsInternal wV)
    (hW : DirectSum.IsInternal wW) : Module.End k (V ⊗[k] W) :=
  hV.tensorDiag hW fun x y => ((χ x y : kˣ) : k)

/-- The diagonal factor multiplies `v ⊗ w` by `χ x y` for `v` of degree `x` and `w` of degree
`y`. -/
theorem diagOp_tmul (χ : Λ → Λ → kˣ) (hV : DirectSum.IsInternal wV)
    (hW : DirectSum.IsInternal wW) {x y : Λ} {v : V} (hv : v ∈ wV x) {w : W} (hw : w ∈ wW y) :
    diagOp χ hV hW (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (v ⊗ₜ[k] w) :=
  DirectSum.IsInternal.tensorDiag_tmul hV hW _ hv hw

/-- The diagonal factor is invertible. -/
theorem isUnit_diagOp (χ : Λ → Λ → kˣ) (hV : DirectSum.IsInternal wV)
    (hW : DirectSum.IsInternal wW) : IsUnit (diagOp χ hV hW) :=
  DirectSum.IsInternal.isUnit_tensorDiag hV hW χ

/-- The diagonal factor of the inverse form is the inverse of the diagonal factor. -/
theorem diagOp_inv_mul_diagOp (χ : Λ → Λ → kˣ) (hV : DirectSum.IsInternal wV)
    (hW : DirectSum.IsInternal wW) :
    diagOp (fun x y => (χ x y)⁻¹) hV hW * diagOp χ hV hW = 1 := by
  rw [diagOp, diagOp, DirectSum.IsInternal.tensorDiag_mul]
  simp only [Units.inv_mul]
  exact DirectSum.IsInternal.tensorDiag_one hV hW

/-- The diagonal factor of the inverse form is the inverse of the diagonal factor. -/
theorem diagOp_mul_diagOp_inv (χ : Λ → Λ → kˣ) (hV : DirectSum.IsInternal wV)
    (hW : DirectSum.IsInternal wW) :
    diagOp χ hV hW * diagOp (fun x y => (χ x y)⁻¹) hV hW = 1 := by
  rw [diagOp, diagOp, DirectSum.IsInternal.tensorDiag_mul]
  simp only [Units.mul_inv]
  exact DirectSum.IsInternal.tensorDiag_one hV hW

end diagOp

section braidingForm

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [Monoid k] {q : kˣ}

/-- A function `χ` on pairs of weights with values in the units of `k` is a *braiding form* for
the quantum group of `G` at `q` if it is multiplicative in each variable and
`χ (α_i, y) = q ^ (d_i ⟨y, α_i^∨⟩) = χ (y, α_i)` for every simple root `α_i`: it is `q ^ B` for
a symmetric bilinear form `B` on the weight lattice, possibly with values in fractions, that
restricts to the symmetrised Cartan matrix on the simple roots. -/
structure IsBraidingForm (G : ReductiveDatum I Λ) (q : kˣ) (χ : Λ → Λ → kˣ) : Prop where
  /-- Multiplicativity in the first variable. -/
  add_left : ∀ x x' y, χ (x + x') y = χ x y * χ x' y
  /-- Multiplicativity in the second variable. -/
  add_right : ∀ x y y', χ x (y + y') = χ x y * χ x y'
  /-- The value at a simple root in the first variable. -/
  root_left : ∀ i y, χ (G.root i) y = q ^ (G.latticeDatum.root i y)
  /-- The value at a simple root in the second variable. -/
  root_right : ∀ i x, χ x (G.root i) = q ^ (G.latticeDatum.root i x)

namespace IsBraidingForm

variable {χ : Λ → Λ → kˣ}

/-- A braiding form at a difference in the first variable. -/
theorem sub_left (hχ : IsBraidingForm G q χ) (x x' y : Λ) :
    χ (x - x') y = χ x y * (χ x' y)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← hχ.add_left, sub_add_cancel]

/-- A braiding form at a difference in the second variable. -/
theorem sub_right (hχ : IsBraidingForm G q χ) (x y y' : Λ) :
    χ x (y - y') = χ x y * (χ x y')⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← hχ.add_right, sub_add_cancel]

/-- The image of a braiding form under a homomorphism of monoids is a braiding form at the
image of `q`. -/
theorem map {L : Type*} [Monoid L] (f : k →* L) (hχ : IsBraidingForm G q χ) :
    IsBraidingForm G (Units.map f q) fun x y => Units.map f (χ x y) where
  add_left x x' y := by rw [hχ.add_left, map_mul]
  add_right x y y' := by rw [hχ.add_right, map_mul]
  root_left i y := by rw [hχ.root_left, map_zpow]
  root_right i x := by rw [hχ.root_right, map_zpow]

end IsBraidingForm

end braidingForm

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [Field k] {q : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A grading `w` of a module `ρ` of the quantum group of a connected reductive group by the
weight lattice makes it a *weight module* if the module is the direct sum of the graded pieces,
`K_μ` multiplies the vectors of degree `x` by `q ^ ⟨x, μ⟩`, and `E_i` and `F_i` raise and lower
the degree by the simple root `α_i`. -/
structure IsWeightRep [DecidableEq Λ] (ρ : Uq k q G.latticeDatum →ₐ[k] Module.End k V)
    (w : Λ → Submodule k V) : Prop where
  /-- The module is the direct sum of the graded pieces. -/
  isInternal : DirectSum.IsInternal w
  /-- `K_μ` multiplies the vectors of degree `x` by `q ^ ⟨x, μ⟩`. -/
  K_apply : ∀ (μ : Λ →+ ℤ) (x : Λ) (v : V), v ∈ w x →
    ρ (K k q G.latticeDatum μ) v = ((q ^ μ x : kˣ) : k) • v
  /-- `E_i` raises the degree by `α_i`. -/
  E_mem : ∀ (i : I) (x : Λ) (v : V), v ∈ w x → ρ (E k q G.latticeDatum i) v ∈ w (x + G.root i)
  /-- `F_i` lowers the degree by `α_i`. -/
  F_mem : ∀ (i : I) (x : Λ) (v : V), v ∈ w x → ρ (F k q G.latticeDatum i) v ∈ w (x - G.root i)


variable [DecidableEq Λ] {ρ : Uq k q G.latticeDatum →ₐ[k] Module.End k V}
  {σ : Uq k q G.latticeDatum →ₐ[k] Module.End k W} {wV : Λ → Submodule k V}
  {wW : Λ → Submodule k W}

section diag

variable {χ : Λ → Λ → kˣ} (hχ : IsBraidingForm G q χ) (hV : IsWeightRep ρ wV)
  (hW : IsWeightRep σ wW)

include hχ hV hW

/-- `Π (E_i ⊗ 1) = (E_i ⊗ K_i) Π`. -/
theorem diagOp_mul_legL_E (i : I) :
    diagOp χ hV.isInternal hW.isInternal * legL ρ W (E k q G.latticeDatum i) =
      legL ρ W (E k q G.latticeDatum i) *
        legR V σ (K k q G.latticeDatum (G.latticeDatum.root i)) *
        diagOp χ hV.isInternal hW.isInternal :=
  hV.isInternal.tensor_ext hW.isInternal fun x y v hv w hw => by
    simp only [Module.End.mul_apply, legL_apply_tmul]
    rw [diagOp_tmul χ _ _ (hV.E_mem i x v hv) hw, diagOp_tmul χ _ _ hv hw, map_smul,
      map_smul, legR_apply_tmul, legL_apply_tmul, hW.K_apply _ y w hw, TensorProduct.tmul_smul,
      smul_smul, hχ.add_left, hχ.root_left, Units.val_mul]

/-- `Π (1 ⊗ E_i) = (K_i ⊗ E_i) Π`. -/
theorem diagOp_mul_legR_E (i : I) :
    diagOp χ hV.isInternal hW.isInternal * legR V σ (E k q G.latticeDatum i) =
      legL ρ W (K k q G.latticeDatum (G.latticeDatum.root i)) *
        legR V σ (E k q G.latticeDatum i) * diagOp χ hV.isInternal hW.isInternal :=
  hV.isInternal.tensor_ext hW.isInternal fun x y v hv w hw => by
    simp only [Module.End.mul_apply, legR_apply_tmul]
    rw [diagOp_tmul χ _ _ hv (hW.E_mem i y w hw), diagOp_tmul χ _ _ hv hw, map_smul,
      map_smul, legR_apply_tmul, legL_apply_tmul, hV.K_apply _ x v hv,
      ← TensorProduct.smul_tmul', smul_smul, hχ.add_right, hχ.root_right, Units.val_mul]

/-- `Π (F_i ⊗ 1) = (F_i ⊗ K_i⁻¹) Π`. -/
theorem diagOp_mul_legL_F (i : I) :
    diagOp χ hV.isInternal hW.isInternal * legL ρ W (F k q G.latticeDatum i) =
      legL ρ W (F k q G.latticeDatum i) *
        legR V σ (K k q G.latticeDatum (-G.latticeDatum.root i)) *
        diagOp χ hV.isInternal hW.isInternal :=
  hV.isInternal.tensor_ext hW.isInternal fun x y v hv w hw => by
    simp only [Module.End.mul_apply, legL_apply_tmul]
    rw [diagOp_tmul χ _ _ (hV.F_mem i x v hv) hw, diagOp_tmul χ _ _ hv hw, map_smul,
      map_smul, legR_apply_tmul, legL_apply_tmul, hW.K_apply _ y w hw, TensorProduct.tmul_smul,
      smul_smul, hχ.sub_left, hχ.root_left, Units.val_mul, AddMonoidHom.neg_apply, zpow_neg]

/-- `Π (1 ⊗ F_i) = (K_i⁻¹ ⊗ F_i) Π`. -/
theorem diagOp_mul_legR_F (i : I) :
    diagOp χ hV.isInternal hW.isInternal * legR V σ (F k q G.latticeDatum i) =
      legL ρ W (K k q G.latticeDatum (-G.latticeDatum.root i)) *
        legR V σ (F k q G.latticeDatum i) * diagOp χ hV.isInternal hW.isInternal :=
  hV.isInternal.tensor_ext hW.isInternal fun x y v hv w hw => by
    simp only [Module.End.mul_apply, legR_apply_tmul]
    rw [diagOp_tmul χ _ _ hv (hW.F_mem i y w hw), diagOp_tmul χ _ _ hv hw, map_smul,
      map_smul, legR_apply_tmul, legL_apply_tmul, hV.K_apply _ x v hv,
      ← TensorProduct.smul_tmul', smul_smul, hχ.sub_right, hχ.root_right, Units.val_mul,
      AddMonoidHom.neg_apply, zpow_neg]

omit hχ in
/-- `Π` commutes with `K_μ ⊗ 1`. -/
theorem diagOp_mul_legL_K (μ : Λ →+ ℤ) :
    diagOp χ hV.isInternal hW.isInternal * legL ρ W (K k q G.latticeDatum μ) =
      legL ρ W (K k q G.latticeDatum μ) * diagOp χ hV.isInternal hW.isInternal :=
  hV.isInternal.tensor_ext hW.isInternal fun x y v hv w hw => by
    simp only [Module.End.mul_apply, legL_apply_tmul]
    rw [diagOp_tmul χ _ _ hv hw, hV.K_apply _ x v hv, map_smul, legL_apply_tmul,
      hV.K_apply _ x v hv, ← TensorProduct.smul_tmul', map_smul, diagOp_tmul χ _ _ hv hw,
      smul_comm]

omit hχ in
/-- `Π` commutes with `1 ⊗ K_μ`. -/
theorem diagOp_mul_legR_K (μ : Λ →+ ℤ) :
    diagOp χ hV.isInternal hW.isInternal * legR V σ (K k q G.latticeDatum μ) =
      legR V σ (K k q G.latticeDatum μ) * diagOp χ hV.isInternal hW.isInternal :=
  hV.isInternal.tensor_ext hW.isInternal fun x y v hv w hw => by
    simp only [Module.End.mul_apply, legR_apply_tmul]
    rw [diagOp_tmul χ _ _ hv hw, hW.K_apply _ y w hw, map_smul, legR_apply_tmul,
      hW.K_apply _ y w hw, TensorProduct.tmul_smul, map_smul, diagOp_tmul χ _ _ hv hw,
      smul_comm]

end diag

section rOp

variable [DecidableEq I]

/-- The R-matrix `R = Π Θ⁻¹` of two graded modules of a quantum group, as an operator on
`V ⊗ W`: the inverse of the quasi-R-matrix followed by the diagonal factor of `χ`. -/
noncomputable def rOp (χ : Λ → Λ → kˣ) (ρ : Uq k q G.latticeDatum →ₐ[k] Module.End k V)
    (σ : Uq k q G.latticeDatum →ₐ[k] Module.End k W) (hV : DirectSum.IsInternal wV)
    (hW : DirectSum.IsInternal wW) : Module.End k (V ⊗[k] W) :=
  diagOp χ hV hW * Ring.inverse (quasiOp ρ σ)

/-- The braiding `V ⊗ W → W ⊗ V` of two graded modules of a quantum group: the R-matrix
followed by the exchange of the two factors. -/
noncomputable def braidOp (χ : Λ → Λ → kˣ) (ρ : Uq k q G.latticeDatum →ₐ[k] Module.End k V)
    (σ : Uq k q G.latticeDatum →ₐ[k] Module.End k W) (hV : DirectSum.IsInternal wV)
    (hW : DirectSum.IsInternal wW) : V ⊗[k] W →ₗ[k] W ⊗[k] V :=
  (TensorProduct.comm k V W).toLinearMap ∘ₗ rOp χ ρ σ hV hW

/-- The inverse `W ⊗ V → V ⊗ W` of the braiding of two graded modules of a quantum group: the
exchange of the factors followed by `Θ Π⁻¹`. -/
noncomputable def braidOpInv (χ : Λ → Λ → kˣ) (ρ : Uq k q G.latticeDatum →ₐ[k] Module.End k V)
    (σ : Uq k q G.latticeDatum →ₐ[k] Module.End k W) (hV : DirectSum.IsInternal wV)
    (hW : DirectSum.IsInternal wW) : W ⊗[k] V →ₗ[k] V ⊗[k] W :=
  (quasiOp ρ σ * diagOp (fun x y => (χ x y)⁻¹) hV hW) ∘ₗ
    (TensorProduct.comm k V W).symm.toLinearMap

omit [DecidableEq Λ] [DecidableEq I] in
/-- The exchange of the factors turns the first leg of `V ⊗ W` into the second leg of
`W ⊗ V`. -/
theorem comm_comp_legL (ρ : Uq k q G.latticeDatum →ₐ[k] Module.End k V) (W : Type*)
    [AddCommGroup W] [Module k W] (x : Uq k q G.latticeDatum) :
    (TensorProduct.comm k V W).toLinearMap ∘ₗ legL ρ W x =
      legR W ρ x ∘ₗ (TensorProduct.comm k V W).toLinearMap :=
  TensorProduct.ext' fun _ _ => rfl

omit [DecidableEq Λ] [DecidableEq I] in
/-- The exchange of the factors turns the second leg of `V ⊗ W` into the first leg of
`W ⊗ V`. -/
theorem comm_comp_legR (V : Type*) [AddCommGroup V] [Module k V]
    (σ : Uq k q G.latticeDatum →ₐ[k] Module.End k W) (x : Uq k q G.latticeDatum) :
    (TensorProduct.comm k V W).toLinearMap ∘ₗ legR V σ x =
      legL σ V x ∘ₗ (TensorProduct.comm k V W).toLinearMap :=
  TensorProduct.ext' fun _ _ => rfl

variable {χ : Λ → Λ → kˣ} [FiniteDimensional k V]

section generators

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hχ : IsBraidingForm G q χ)
  (hV : IsWeightRep ρ wV) (hW : IsWeightRep σ wW)

include hq hχ hV hW

/-- `R Δ(E_i) = Δ^op(E_i) R`. -/
theorem rOp_mul_tensorRep_E (i : I) :
    rOp χ ρ σ hV.isInternal hW.isInternal * tensorRep ρ σ (E k q G.latticeDatum i) =
      (legL ρ W (E k q G.latticeDatum i) +
        legL ρ W (K k q G.latticeDatum (G.latticeDatum.root i)) *
          legR V σ (E k q G.latticeDatum i)) * rOp χ ρ σ hV.isInternal hW.isInternal := by
  have hK : legR V σ (K k q G.latticeDatum (G.latticeDatum.root i)) *
      legR V σ (K k q G.latticeDatum (-G.latticeDatum.root i)) = 1 := by
    rw [← map_mul, K_mul_K, add_neg_cancel, K_zero, map_one]
  have h1 := ringInverse_mul_eq_mul_ringInverse (isUnit_quasiOp G.isFiniteType hq)
    (tensorRep_E_mul_quasiOp (ρ := ρ) (σ := σ) G.isFiniteType hq i)
  have h2 := diagOp_mul_legL_E hχ hV hW i
  have h3 := diagOp_mul_legR_E hχ hV hW i
  have h4 := diagOp_mul_legR_K (χ := χ) hV hW (-G.latticeDatum.root i)
  calc rOp χ ρ σ hV.isInternal hW.isInternal * tensorRep ρ σ (E k q G.latticeDatum i)
      = diagOp χ hV.isInternal hW.isInternal * legR V σ (E k q G.latticeDatum i) *
          Ring.inverse (quasiOp ρ σ) +
        diagOp χ hV.isInternal hW.isInternal * legL ρ W (E k q G.latticeDatum i) *
          legR V σ (K k q G.latticeDatum (-G.latticeDatum.root i)) *
          Ring.inverse (quasiOp ρ σ) := by
        rw [rOp, mul_assoc, h1]
        noncomm_ring
    _ = legL ρ W (K k q G.latticeDatum (G.latticeDatum.root i)) *
          legR V σ (E k q G.latticeDatum i) * diagOp χ hV.isInternal hW.isInternal *
          Ring.inverse (quasiOp ρ σ) +
        legL ρ W (E k q G.latticeDatum i) *
          (legR V σ (K k q G.latticeDatum (G.latticeDatum.root i)) *
            legR V σ (K k q G.latticeDatum (-G.latticeDatum.root i))) *
          diagOp χ hV.isInternal hW.isInternal * Ring.inverse (quasiOp ρ σ) := by
        rw [h2, h3, mul_assoc (legL ρ W (E k q G.latticeDatum i) * _), h4]
        noncomm_ring
    _ = _ := by
        rw [hK, rOp]
        noncomm_ring

/-- `R Δ(F_i) = Δ^op(F_i) R`. -/
theorem rOp_mul_tensorRep_F (i : I) :
    rOp χ ρ σ hV.isInternal hW.isInternal * tensorRep ρ σ (F k q G.latticeDatum i) =
      (legR V σ (F k q G.latticeDatum i) + legL ρ W (F k q G.latticeDatum i) *
        legR V σ (K k q G.latticeDatum (-G.latticeDatum.root i))) *
          rOp χ ρ σ hV.isInternal hW.isInternal := by
  have hK : legL ρ W (K k q G.latticeDatum (G.latticeDatum.root i)) *
      legL ρ W (K k q G.latticeDatum (-G.latticeDatum.root i)) = 1 := by
    rw [← map_mul, K_mul_K, add_neg_cancel, K_zero, map_one]
  have h1 := ringInverse_mul_eq_mul_ringInverse (isUnit_quasiOp G.isFiniteType hq)
    (tensorRep_F_mul_quasiOp (ρ := ρ) (σ := σ) G.isFiniteType hq i)
  have h2 := diagOp_mul_legL_F hχ hV hW i
  have h3 := diagOp_mul_legR_F hχ hV hW i
  have h4 := diagOp_mul_legL_K (χ := χ) hV hW (G.latticeDatum.root i)
  calc rOp χ ρ σ hV.isInternal hW.isInternal * tensorRep ρ σ (F k q G.latticeDatum i)
      = diagOp χ hV.isInternal hW.isInternal * legL ρ W (F k q G.latticeDatum i) *
          Ring.inverse (quasiOp ρ σ) +
        diagOp χ hV.isInternal hW.isInternal *
          legL ρ W (K k q G.latticeDatum (G.latticeDatum.root i)) *
          legR V σ (F k q G.latticeDatum i) * Ring.inverse (quasiOp ρ σ) := by
        rw [rOp, mul_assoc, h1]
        noncomm_ring
    _ = legL ρ W (F k q G.latticeDatum i) *
          legR V σ (K k q G.latticeDatum (-G.latticeDatum.root i)) *
          diagOp χ hV.isInternal hW.isInternal * Ring.inverse (quasiOp ρ σ) +
        legL ρ W (K k q G.latticeDatum (G.latticeDatum.root i)) *
          legL ρ W (K k q G.latticeDatum (-G.latticeDatum.root i)) *
          legR V σ (F k q G.latticeDatum i) * diagOp χ hV.isInternal hW.isInternal *
          Ring.inverse (quasiOp ρ σ) := by
        rw [h2, h4, mul_assoc (legL ρ W (K k q G.latticeDatum (G.latticeDatum.root i))), h3]
        noncomm_ring
    _ = _ := by
        rw [hK, rOp]
        noncomm_ring

omit hχ in
/-- `R Δ(K_μ) = Δ(K_μ) R`. -/
theorem rOp_mul_tensorRep_K (μ : Λ →+ ℤ) :
    rOp χ ρ σ hV.isInternal hW.isInternal * tensorRep ρ σ (K k q G.latticeDatum μ) =
      tensorRep ρ σ (K k q G.latticeDatum μ) * rOp χ ρ σ hV.isInternal hW.isInternal := by
  have h1 := ringInverse_mul_eq_mul_ringInverse (isUnit_quasiOp G.isFiniteType hq)
    (tensorRep_K_mul_quasiOp (ρ := ρ) (σ := σ) G.isFiniteType hq μ)
  have h2 := diagOp_mul_legL_K (χ := χ) hV hW μ
  have h3 := diagOp_mul_legR_K (χ := χ) hV hW μ
  rw [rOp, mul_assoc, h1, ← mul_assoc, ← mul_assoc, tensorRep_K, ← mul_assoc, h2,
    mul_assoc (legL ρ W _), h3, ← mul_assoc]

/-- **The braiding commutes with the action of the quantum group** on the tensor products. -/
theorem braidOp_comp_tensorRep (u : Uq k q G.latticeDatum) :
    braidOp χ ρ σ hV.isInternal hW.isInternal ∘ₗ tensorRep ρ σ u =
      tensorRep σ ρ u ∘ₗ braidOp χ ρ σ hV.isInternal hW.isInternal := by
  induction u using induction_on with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, LinearMap.comp_smul, LinearMap.smul_comp]
    rfl
  | E i =>
    have h : (TensorProduct.comm k V W).toLinearMap ∘ₗ
        (legL ρ W (E k q G.latticeDatum i) +
          legL ρ W (K k q G.latticeDatum (G.latticeDatum.root i)) *
            legR V σ (E k q G.latticeDatum i)) =
        tensorRep σ ρ (E k q G.latticeDatum i) ∘ₗ (TensorProduct.comm k V W).toLinearMap := by
      rw [tensorRep_E]
      refine TensorProduct.ext' fun v w => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
        Module.End.mul_apply, legL_apply_tmul, legR_apply_tmul, map_add,
        TensorProduct.comm_tmul]
      exact add_comm _ _
    rw [braidOp, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
      rOp_mul_tensorRep_E hq hχ hV hW, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h,
      LinearMap.comp_assoc]
  | F i =>
    have h : (TensorProduct.comm k V W).toLinearMap ∘ₗ
        (legR V σ (F k q G.latticeDatum i) + legL ρ W (F k q G.latticeDatum i) *
          legR V σ (K k q G.latticeDatum (-G.latticeDatum.root i))) =
        tensorRep σ ρ (F k q G.latticeDatum i) ∘ₗ (TensorProduct.comm k V W).toLinearMap := by
      rw [tensorRep_F]
      exact TensorProduct.ext' fun v w => rfl
    rw [braidOp, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
      rOp_mul_tensorRep_F hq hχ hV hW, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h,
      LinearMap.comp_assoc]
  | K μ =>
    have h : (TensorProduct.comm k V W).toLinearMap ∘ₗ tensorRep ρ σ (K k q G.latticeDatum μ) =
        tensorRep σ ρ (K k q G.latticeDatum μ) ∘ₗ (TensorProduct.comm k V W).toLinearMap := by
      rw [tensorRep_K, tensorRep_K]
      exact TensorProduct.ext' fun v w => rfl
    rw [braidOp, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
      rOp_mul_tensorRep_K hq hV hW, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h,
      LinearMap.comp_assoc]
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | mul x y hx hy =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]

end generators

section inverse

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (χ) (ρ) (σ) (hV : DirectSum.IsInternal wV)
  (hW : DirectSum.IsInternal wW)

include hq

/-- The inverse of the braiding, on the left. -/
theorem braidOpInv_comp_braidOp :
    braidOpInv χ ρ σ hV hW ∘ₗ braidOp χ ρ σ hV hW = LinearMap.id := by
  have h2 := diagOp_inv_mul_diagOp χ hV hW
  have h3 := Ring.mul_inverse_cancel _ (isUnit_quasiOp (ρ := ρ) (σ := σ) G.isFiniteType hq)
  have h4 : quasiOp ρ σ * diagOp (fun x y => (χ x y)⁻¹) hV hW * rOp χ ρ σ hV hW = 1 := by
    rw [rOp, mul_assoc, ← mul_assoc (diagOp (fun x y => (χ x y)⁻¹) hV hW), h2, one_mul, h3]
  refine LinearMap.ext fun t => ?_
  simp only [braidOpInv, braidOp, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rw [← Module.End.mul_apply, h4]
  rfl

/-- The inverse of the braiding, on the right. -/
theorem braidOp_comp_braidOpInv :
    braidOp χ ρ σ hV hW ∘ₗ braidOpInv χ ρ σ hV hW = LinearMap.id := by
  have h2 := diagOp_mul_diagOp_inv χ hV hW
  have h3 := Ring.inverse_mul_cancel _ (isUnit_quasiOp (ρ := ρ) (σ := σ) G.isFiniteType hq)
  have h4 : rOp χ ρ σ hV hW * (quasiOp ρ σ * diagOp (fun x y => (χ x y)⁻¹) hV hW) = 1 := by
    rw [rOp, mul_assoc, ← mul_assoc (Ring.inverse (quasiOp ρ σ)), h3, one_mul, h2]
  refine LinearMap.ext fun t => ?_
  simp only [braidOpInv, braidOp, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← Module.End.mul_apply, h4, Module.End.one_apply, LinearEquiv.apply_symm_apply]
  rfl

variable {χ ρ σ}

/-- **The braiding on a highest weight vector in the first factor**: if every `E_i` kills the
vector `v` of degree `x`, and `w` has degree `y`, then the braiding sends `v ⊗ w` to
`χ x y • w ⊗ v`. -/
theorem braidOp_tmul_of_forall_E_eq_zero {x y : Λ} {v : V} (hv : v ∈ wV x)
    (hE : ∀ i, ρ (E k q G.latticeDatum i) v = 0) {w : W} (hw : w ∈ wW y) :
    braidOp χ ρ σ hV hW (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v) := by
  have h1 := quasiOp_apply_tmul_of_forall_E_eq_zero (σ := σ) G.isFiniteType hq hE w
  have h2 : Ring.inverse (quasiOp ρ σ) (v ⊗ₜ[k] w) = v ⊗ₜ[k] w := by
    conv_lhs => rw [← h1]
    rw [← Module.End.mul_apply,
      Ring.inverse_mul_cancel _ (isUnit_quasiOp (ρ := ρ) (σ := σ) G.isFiniteType hq),
      Module.End.one_apply]
  rw [braidOp, LinearMap.comp_apply, rOp, Module.End.mul_apply, h2, diagOp_tmul χ hV hW hv hw,
    map_smul]
  rfl

/-- **The braiding on a lowest weight vector in the second factor**: if every `F_i` kills the
vector `w` of degree `y`, and `v` has degree `x`, then the braiding sends `v ⊗ w` to
`χ x y • w ⊗ v`. -/
theorem braidOp_tmul_of_forall_F_eq_zero {x y : Λ} {v : V} (hv : v ∈ wV x) {w : W}
    (hw : w ∈ wW y) (hF : ∀ i, σ (F k q G.latticeDatum i) w = 0) :
    braidOp χ ρ σ hV hW (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v) := by
  have h1 := quasiOp_apply_tmul_of_forall_F_eq_zero (ρ := ρ) G.isFiniteType hq v hF
  have h2 : Ring.inverse (quasiOp ρ σ) (v ⊗ₜ[k] w) = v ⊗ₜ[k] w := by
    conv_lhs => rw [← h1]
    rw [← Module.End.mul_apply,
      Ring.inverse_mul_cancel _ (isUnit_quasiOp (ρ := ρ) (σ := σ) G.isFiniteType hq),
      Module.End.one_apply]
  rw [braidOp, LinearMap.comp_apply, rOp, Module.End.mul_apply, h2, diagOp_tmul χ hV hW hv hw,
    map_smul]
  rfl

/-- **The braiding is natural**: for linear maps `f : V → V'` and `g : W → W'` that preserve
the gradings and commute with the `E_i` and with the `F_i`, the braidings of `(V, W)` and of
`(V', W')` are intertwined by `f ⊗ g` and `g ⊗ f`. -/
theorem map_comp_braidOp {V' W' : Type*} [AddCommGroup V'] [Module k V'] [AddCommGroup W']
    [Module k W'] [FiniteDimensional k V'] {ρ' : Uq k q G.latticeDatum →ₐ[k] Module.End k V'}
    {σ' : Uq k q G.latticeDatum →ₐ[k] Module.End k W'} {wV' : Λ → Submodule k V'}
    {wW' : Λ → Submodule k W'} (hV' : DirectSum.IsInternal wV')
    (hW' : DirectSum.IsInternal wW') (f : V →ₗ[k] V') (g : W →ₗ[k] W')
    (hf : ∀ i, f ∘ₗ ρ (E k q G.latticeDatum i) = ρ' (E k q G.latticeDatum i) ∘ₗ f)
    (hg : ∀ i, g ∘ₗ σ (F k q G.latticeDatum i) = σ' (F k q G.latticeDatum i) ∘ₗ g)
    (hfw : ∀ x, ∀ v ∈ wV x, f v ∈ wV' x) (hgw : ∀ y, ∀ w ∈ wW y, g w ∈ wW' y) :
    TensorProduct.map g f ∘ₗ braidOp χ ρ σ hV hW =
      braidOp χ ρ' σ' hV' hW' ∘ₗ TensorProduct.map f g := by
  have hΘ := map_comp_quasiOp G.isFiniteType hq f g hf hg
  have hu := isUnit_quasiOp (ρ := ρ) (σ := σ) G.isFiniteType hq
  have hu' := isUnit_quasiOp (ρ := ρ') (σ := σ') G.isFiniteType hq
  have hΘi : ∀ t, TensorProduct.map f g (Ring.inverse (quasiOp ρ σ) t) =
      Ring.inverse (quasiOp ρ' σ') (TensorProduct.map f g t) := by
    intro t
    have e1 : Ring.inverse (quasiOp ρ' σ') (quasiOp ρ' σ'
        (TensorProduct.map f g (Ring.inverse (quasiOp ρ σ) t))) =
        TensorProduct.map f g (Ring.inverse (quasiOp ρ σ) t) := by
      rw [← Module.End.mul_apply, Ring.inverse_mul_cancel _ hu', Module.End.one_apply]
    have e2 : quasiOp ρ' σ' (TensorProduct.map f g (Ring.inverse (quasiOp ρ σ) t)) =
        TensorProduct.map f g t := by
      have e3 := LinearMap.congr_fun hΘ (Ring.inverse (quasiOp ρ σ) t)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← Module.End.mul_apply,
        Ring.mul_inverse_cancel _ hu, Module.End.one_apply] at e3
      exact e3.symm
    rw [← e1, e2]
  have hD : ∀ t, TensorProduct.map f g (diagOp χ hV hW t) =
      diagOp χ hV' hW' (TensorProduct.map f g t) := by
    intro t
    have e : TensorProduct.map f g ∘ₗ diagOp χ hV hW =
        diagOp χ hV' hW' ∘ₗ TensorProduct.map f g :=
      hV.tensor_ext hW fun x y v hv w hw => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, diagOp_tmul χ hV hW hv hw, map_smul,
          TensorProduct.map_tmul, diagOp_tmul χ hV' hW' (hfw x v hv) (hgw y w hw)]
    exact LinearMap.congr_fun e t
  have hc : ∀ t, TensorProduct.map g f (TensorProduct.comm k V W t) =
      TensorProduct.comm k V' W' (TensorProduct.map f g t) := by
    intro t
    have e : TensorProduct.map g f ∘ₗ (TensorProduct.comm k V W).toLinearMap =
        (TensorProduct.comm k V' W').toLinearMap ∘ₗ TensorProduct.map f g :=
      TensorProduct.ext' fun v w => rfl
    exact LinearMap.congr_fun e t
  refine LinearMap.ext fun t => ?_
  simp only [braidOp, rOp, LinearMap.comp_apply, Module.End.mul_apply, LinearEquiv.coe_coe]
  rw [hc, hD, hΘi]

end inverse

end rOp

end Uq

end QuantumGroup
