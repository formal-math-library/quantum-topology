/-
The tensor square of the vector representation of quantum `SL₂` is the sum of `V(2)` and the
trivial representation.
-/
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorSl2
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorWeight
import Canon.Lemmas.QuantumGroup.LusztigRep.WeylBasis
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RestrictedCharacter

/-!
# The tensor square of `V(1)` for quantum `SL₂`

Over a commutative ring `k` with a unit `q`, the Weyl module `V(1) = k²` of `SL₂` has the basis
`e₀`, `e₁` and `V(2) = k³` the basis `f₀`, `f₁`, `f₂`.

* `RestrictedUq.comp_eq_comp_of_divided`: a linear map between two graded representations of
  the integral form, on whose graded pieces the `K_μ` act by the scalars `q ^ ⟨x, μ⟩`, that
  preserves the degrees and commutes with the divided powers `E_i^(r)`, `F_i^(r)` commutes with
  the whole action;
* `RestrictedUq.tensorRep_sl2Vect_E_eq_zero`, `RestrictedUq.tensorRep_sl2Vect_F_eq_zero`: the
  divided powers that kill a basis tensor of `V(1) ⊗ V(1)`;
* `LusztigRep.cgIncl`, `LusztigRep.cgUnit`: the maps `V(2) → V(1) ⊗ V(1)`,
  `f₀ ↦ e₀ ⊗ e₀`, `f₁ ↦ e₁ ⊗ e₀ + q⁻¹ e₀ ⊗ e₁`, `f₂ ↦ e₁ ⊗ e₁`, and `k → V(1) ⊗ V(1)`,
  `1 ↦ e₀ ⊗ e₁ - q⁻¹ e₁ ⊗ e₀`; `LusztigRep.cgProj`, `LusztigRep.cgCounit`: the projections, for
  an inverse `u` of `q + q⁻¹`; they commute with the action (`LusztigRep.cgIncl_comp_ρ`,
  `LusztigRep.cgUnit_comp_ρ`, `LusztigRep.comp_eq_comp_of_retraction`), preserve the degrees and
  decompose the identity (`LusztigRep.cgIncl_comp_cgProj_add`): when `q + q⁻¹` is a unit,
  `V(1) ⊗ V(1)` is the direct sum of `V(2)` and the trivial representation;
* `LusztigRep.exists_eq_smul_F_of_sl2Vect_invariant`: when `q + q⁻¹ = 0` the invariant vectors
  of `V(1) ⊗ V(1)` are multiples of `F (e₀ ⊗ e₀)`, so that the trivial representation does not
  split off.
-/

universe u

open TensorProduct

namespace QuantumGroup

namespace RestrictedUq

section Divided

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [CommRing k] {q : kˣ}
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- A linear map between two graded representations of the integral form, on whose graded
pieces `K_μ` acts by `q ^ ⟨x, μ⟩`, that preserves the degrees and commutes with the divided
powers `E_i^(r)` and `F_i^(r)` commutes with the action of the quantum group. -/
theorem comp_eq_comp_of_divided {ρ : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k M}
    {σ : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k N} {P : Λ → Submodule k M}
    {Q : Λ → Submodule k N} (hP : ⨆ x, P x = ⊤)
    (hρ : ∀ (μ : Λ →+ ℤ) (x : Λ), ∀ v ∈ P x,
      ρ (K G.latticeDatum k q μ) v = ((q ^ μ x : kˣ) : k) • v)
    (hσ : ∀ (μ : Λ →+ ℤ) (x : Λ), ∀ w ∈ Q x,
      σ (K G.latticeDatum k q μ) w = ((q ^ μ x : kˣ) : k) • w)
    {f : M →ₗ[k] N} (hw : ∀ x, ∀ v ∈ P x, f v ∈ Q x)
    (hE : ∀ i r, f ∘ₗ ρ (E G.latticeDatum k q i r) = σ (E G.latticeDatum k q i r) ∘ₗ f)
    (hF : ∀ i r, f ∘ₗ ρ (F G.latticeDatum k q i r) = σ (F G.latticeDatum k q i r) ∘ₗ f)
    (a : RestrictedUq G.latticeDatum k q) : f ∘ₗ ρ a = σ a ∘ₗ f := by
  refine Hopf.isRepHom_of_adjoin_eq_top (adjoin_generators G.latticeDatum k q) ?_ a
  rintro _ ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
  · exact hE i n
  · exact hF i n
  · refine LinearMap.ext fun v => ?_
    have hv : v ∈ ⨆ x, P x := hP ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem x v hv =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hρ μ x v hv, map_smul,
        hσ μ x (f v) (hw x v hv)]
    | zero => rw [map_zero, map_zero]
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]

end Divided

end RestrictedUq

end QuantumGroup

/-- An endomorphism that multiplies a vector by `c` has powers that multiply it by the powers
of `c`. -/
theorem Module.End.pow_apply_of_apply_eq_smul {k M : Type*} [CommRing k] [AddCommGroup M]
    [Module k M] {f : Module.End k M} {c : k} {v : M} (h : f v = c • v) (m : ℕ) :
    (f ^ m) v = c ^ m • v := by
  induction m with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, one_smul]
  | succ m ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ']

namespace QuantumGroup

namespace RestrictedUq

open ReductiveDatum

variable (k : Type u) [CommRing k] (q : kˣ)

/-- In `V(1)`, `K_μ` multiplies each basis vector by a scalar. -/
theorem sl2Vect_K_single (μ : ℤ →+ ℤ) (a : Fin 2) :
    sl2.weylRep k q 1 1 rfl (K sl2.latticeDatum k q μ) (Pi.single a 1 : Fin 2 → k) =
      ((q ^ μ (1 - (a : ℕ) • sl2.root default) : kˣ) : k) • (Pi.single a 1 : Fin 2 → k) :=
  sl2.weylRep_K_apply k q 1 1 rfl μ _ _ (sl2.single_mem_weylDegree k 1 1 a (1 : k))

/-- In `V(1) ⊗ V(1)`, `E^(r) (e_a ⊗ e_b) = 0` when `a + b < r`. -/
theorem tensorRep_sl2Vect_E_eq_zero (r : ℕ) (a b : Fin 2) (h : (a : ℕ) + (b : ℕ) < r) :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (E sl2.latticeDatum k q 0 r)
        (Pi.single a 1 ⊗ₜ[k] Pi.single b 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) = 0 := by
  rw [tensorRep_E, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [LinearMap.smul_apply, TensorProduct.map_tmul]
  by_cases has : (a : ℕ) < s
  · rw [sl2Vect_E_eq_zero k q s a has, zero_tmul, smul_zero]
  · rw [map_mul, Module.End.mul_apply, sl2Vect_E_eq_zero k q (r - s) b (by omega), map_zero,
      tmul_zero, smul_zero]

/-- In `V(1) ⊗ V(1)`, `F^(r) (e_a ⊗ e_b) = 0` when `2 < a + b + r`. -/
theorem tensorRep_sl2Vect_F_eq_zero (r : ℕ) (a b : Fin 2) (h : 2 < (a : ℕ) + (b : ℕ) + r) :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (F sl2.latticeDatum k q 0 r)
        (Pi.single a 1 ⊗ₜ[k] Pi.single b 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) = 0 := by
  rw [tensorRep_F, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [LinearMap.smul_apply, TensorProduct.map_tmul]
  have hs' : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  by_cases hbs : 1 < (b : ℕ) + (r - s)
  · rw [sl2Vect_F_eq_zero k q (r - s) b hbs, tmul_zero, smul_zero]
  · rw [map_mul, Module.End.mul_apply, map_pow,
      Module.End.pow_apply_of_apply_eq_smul (sl2Vect_K_single k q _ a), map_smul,
      sl2Vect_F_eq_zero k q s a (by omega), smul_zero, zero_tmul, smul_zero]

/-- In `V(1) ⊗ V(1)`, the divided power `F^(2)` sends `e₀ ⊗ e₀` to `e₁ ⊗ e₁`. -/
theorem tensorRep_sl2Vect_F_two_up_up :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (F sl2.latticeDatum k q 0 2)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  have hroot : sl2.latticeDatum.root 0 (1 : ℤ) = 1 := rfl
  have hd : sl2.cartan.d 0 = 1 := rfl
  rw [tensorRep_F, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tsub_zero, tsub_self, mul_zero, zero_mul, pow_zero, one_smul, pow_one, one_mul,
    F_zero, map_one, mul_one, LinearMap.add_apply, LinearMap.smul_apply,
    TensorProduct.map_tmul, Module.End.one_apply, map_mul, Module.End.mul_apply,
    sl2Vect_F_single_zero, sl2Vect_F_eq_zero k q 2 0 Nat.one_lt_two, sl2Vect_K_single_zero,
    AddMonoidHom.neg_apply, hroot, zpow_neg, zpow_one, tmul_zero, zero_tmul, zero_add, add_zero,
    map_smul, smul_tmul', Nat.add_one_sub_one, hd, smul_smul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one]

/-- In `V(2)`, `E^(r) f_b = 0` when `b < r`. -/
theorem sl2Adj_E_eq_zero (r : ℕ) (b : Fin 3) (h : (b : ℕ) < r) :
    sl2.weylRep k q 2 2 rfl (E sl2.latticeDatum k q 0 r) (Pi.single b 1 : Fin 3 → k) =
      (0 : Fin 3 → k) := by
  funext a
  refine (sl2.weylRep_E_single k q 2 2 rfl 0 r a b).trans ?_
  rw [if_neg (by omega)]
  rfl

/-- In `V(2)`, `E f₁ = (q + q⁻¹) f₀`. -/
theorem sl2Adj_E_single_one :
    sl2.weylRep k q 2 2 rfl (E sl2.latticeDatum k q 0 1) (Pi.single 1 1 : Fin 3 → k) =
      ((q : k) + ((q⁻¹ : kˣ) : k)) • (Pi.single 0 1 : Fin 3 → k) := by
  have hd : sl2.cartan.d 0 = 1 := rfl
  funext a
  refine (sl2.weylRep_E_single k q 2 2 rfl 0 1 a 1).trans ?_
  fin_cases a
  · simp [qBinomial_one_right, qInt_two, hd]
  · simp
  · simp

/-- In `V(2)`, `E f₂ = f₁`. -/
theorem sl2Adj_E_single_two :
    sl2.weylRep k q 2 2 rfl (E sl2.latticeDatum k q 0 1) (Pi.single 2 1 : Fin 3 → k) =
      (Pi.single 1 1 : Fin 3 → k) := by
  funext a
  refine (sl2.weylRep_E_single k q 2 2 rfl 0 1 a 2).trans ?_
  fin_cases a
  · simp
  · simp [qBinomial_self]
  · simp

/-- In `V(2)`, `E^(2) f₂ = f₀`. -/
theorem sl2Adj_E_two_single_two :
    sl2.weylRep k q 2 2 rfl (E sl2.latticeDatum k q 0 2) (Pi.single 2 1 : Fin 3 → k) =
      (Pi.single 0 1 : Fin 3 → k) := by
  funext a
  refine (sl2.weylRep_E_single k q 2 2 rfl 0 2 a 2).trans ?_
  fin_cases a
  · simp [qBinomial_self]
  · simp
  · simp

/-- In `V(2)`, `F^(r) f_b = 0` when `2 < b + r`. -/
theorem sl2Adj_F_eq_zero (r : ℕ) (b : Fin 3) (h : 2 < (b : ℕ) + r) :
    sl2.weylRep k q 2 2 rfl (F sl2.latticeDatum k q 0 r) (Pi.single b 1 : Fin 3 → k) =
      (0 : Fin 3 → k) := by
  funext a
  refine (sl2.weylRep_F_single k q 2 2 rfl 0 r a b).trans ?_
  rw [if_neg (by omega)]
  rfl

/-- In `V(2)`, `F f₀ = f₁`. -/
theorem sl2Adj_F_single_zero :
    sl2.weylRep k q 2 2 rfl (F sl2.latticeDatum k q 0 1) (Pi.single 0 1 : Fin 3 → k) =
      (Pi.single 1 1 : Fin 3 → k) := by
  funext a
  refine (sl2.weylRep_F_single k q 2 2 rfl 0 1 a 0).trans ?_
  fin_cases a
  · simp
  · simp [qBinomial_self]
  · simp

/-- In `V(2)`, `F f₁ = (q + q⁻¹) f₂`. -/
theorem sl2Adj_F_single_one :
    sl2.weylRep k q 2 2 rfl (F sl2.latticeDatum k q 0 1) (Pi.single 1 1 : Fin 3 → k) =
      ((q : k) + ((q⁻¹ : kˣ) : k)) • (Pi.single 2 1 : Fin 3 → k) := by
  have hd : sl2.cartan.d 0 = 1 := rfl
  funext a
  refine (sl2.weylRep_F_single k q 2 2 rfl 0 1 a 1).trans ?_
  fin_cases a
  · simp
  · simp
  · simp [qBinomial_one_right, qInt_two, hd]

/-- In `V(2)`, `F^(2) f₀ = f₂`. -/
theorem sl2Adj_F_two_single_zero :
    sl2.weylRep k q 2 2 rfl (F sl2.latticeDatum k q 0 2) (Pi.single 0 1 : Fin 3 → k) =
      (Pi.single 2 1 : Fin 3 → k) := by
  funext a
  refine (sl2.weylRep_F_single k q 2 2 rfl 0 2 a 0).trans ?_
  fin_cases a
  · simp
  · simp
  · simp [qBinomial_self]

end RestrictedUq

namespace LusztigRep

open ReductiveDatum RestrictedUq

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The coordinate of a tensor of `k² ⊗ k²` at the basis tensor `e_a ⊗ e_b`. -/
def sl2Coord (a b : Fin 2) : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.proj a) (LinearMap.proj b)

/-- The coordinate of `v ⊗ w` at `e_a ⊗ e_b` is `v_a w_b`. -/
theorem sl2Coord_tmul (a b : Fin 2) (v w : Fin 2 → k) :
    sl2Coord k a b (v ⊗ₜ[k] w) = v a * w b :=
  rfl

/-- The map `V(2) → V(1) ⊗ V(1)` with `f₀ ↦ e₀ ⊗ e₀`, `f₁ ↦ e₁ ⊗ e₀ + q⁻¹ e₀ ⊗ e₁` and
`f₂ ↦ e₁ ⊗ e₁`. -/
def cgIncl : (Fin 3 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k) :=
  (LinearMap.proj 0).smulRight (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1) +
    (LinearMap.proj 1).smulRight
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 + ((q⁻¹ : kˣ) : k) • Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1) +
    (LinearMap.proj 2).smulRight (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1)

/-- The value of `LusztigRep.cgIncl` on a vector. -/
theorem cgIncl_apply (v : Fin 3 → k) :
    cgIncl k q v = v 0 • (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) +
      v 1 • (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 +
        ((q⁻¹ : kˣ) : k) • Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1) +
      v 2 • (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1) :=
  rfl

/-- The map `k → V(1) ⊗ V(1)` with `1 ↦ e₀ ⊗ e₁ - q⁻¹ e₁ ⊗ e₀`. -/
def cgUnit : k →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k) :=
  LinearMap.toSpanSingleton k _
    (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 - ((q⁻¹ : kˣ) : k) • Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1)

/-- The value of `LusztigRep.cgUnit` on a scalar. -/
theorem cgUnit_apply (c : k) :
    cgUnit k q c = c • (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 -
      ((q⁻¹ : kˣ) : k) • Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  rfl

/-- The map `V(1) ⊗ V(1) → V(2)` with `e₀ ⊗ e₀ ↦ f₀`, `e₀ ⊗ e₁ ↦ u f₁`, `e₁ ⊗ e₀ ↦ q u f₁` and
`e₁ ⊗ e₁ ↦ f₂`. -/
def cgProj (u : k) : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 3 → k) :=
  (sl2Coord k 0 0).smulRight (Pi.single 0 1) +
    (u • sl2Coord k 0 1 + ((q : k) * u) • sl2Coord k 1 0).smulRight (Pi.single 1 1) +
    (sl2Coord k 1 1).smulRight (Pi.single 2 1)

/-- The value of `LusztigRep.cgProj` on a pure tensor. -/
theorem cgProj_tmul (u : k) (v w : Fin 2 → k) :
    cgProj k q u (v ⊗ₜ[k] w) = (v 0 * w 0) • (Pi.single 0 1 : Fin 3 → k) +
      (u * (v 0 * w 1) + (q : k) * u * (v 1 * w 0)) • (Pi.single 1 1 : Fin 3 → k) +
      (v 1 * w 1) • (Pi.single 2 1 : Fin 3 → k) :=
  rfl

/-- The map `V(1) ⊗ V(1) → k` with `e₀ ⊗ e₁ ↦ q u`, `e₁ ⊗ e₀ ↦ -u` that kills `e₀ ⊗ e₀` and
`e₁ ⊗ e₁`. -/
def cgCounit (u : k) : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] k :=
  ((q : k) * u) • sl2Coord k 0 1 - u • sl2Coord k 1 0

/-- The value of `LusztigRep.cgCounit` on a pure tensor. -/
theorem cgCounit_tmul (u : k) (v w : Fin 2 → k) :
    cgCounit k q u (v ⊗ₜ[k] w) = (q : k) * u * (v 0 * w 1) - u * (v 1 * w 0) :=
  rfl

/-- `f₀ ↦ e₀ ⊗ e₀`. -/
theorem cgIncl_single_zero :
    cgIncl k q (Pi.single 0 1) =
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  simp [cgIncl_apply]

/-- `f₁ ↦ e₁ ⊗ e₀ + q⁻¹ e₀ ⊗ e₁`. -/
theorem cgIncl_single_one :
    cgIncl k q (Pi.single 1 1) =
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 +
        ((q⁻¹ : kˣ) : k) • Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  simp [cgIncl_apply]

/-- `f₂ ↦ e₁ ⊗ e₁`. -/
theorem cgIncl_single_two :
    cgIncl k q (Pi.single 2 1) =
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  simp [cgIncl_apply]

/-- `1 ↦ e₀ ⊗ e₁ - q⁻¹ e₁ ⊗ e₀`. -/
theorem cgUnit_one :
    cgUnit k q 1 = (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 -
      ((q⁻¹ : kˣ) : k) • Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  rw [cgUnit_apply, one_smul]

/-- `e₀ ⊗ e₀ ↦ f₀`. -/
theorem cgProj_up_up (u : k) :
    cgProj k q u (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1) = (Pi.single 0 1 : Fin 3 → k) := by
  simp [cgProj_tmul]

/-- `e₀ ⊗ e₁ ↦ u f₁`. -/
theorem cgProj_up_down (u : k) :
    cgProj k q u (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1) = u • (Pi.single 1 1 : Fin 3 → k) := by
  simp [cgProj_tmul]

/-- `e₁ ⊗ e₀ ↦ q u f₁`. -/
theorem cgProj_down_up (u : k) :
    cgProj k q u (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1) =
      ((q : k) * u) • (Pi.single 1 1 : Fin 3 → k) := by
  simp [cgProj_tmul]

/-- `e₁ ⊗ e₁ ↦ f₂`. -/
theorem cgProj_down_down (u : k) :
    cgProj k q u (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1) = (Pi.single 2 1 : Fin 3 → k) := by
  simp [cgProj_tmul]

/-- `e₀ ⊗ e₀ ↦ 0`. -/
theorem cgCounit_up_up (u : k) :
    cgCounit k q u (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1) = 0 := by
  simp [cgCounit_tmul]

/-- `e₀ ⊗ e₁ ↦ q u`. -/
theorem cgCounit_up_down (u : k) :
    cgCounit k q u (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1) = (q : k) * u := by
  simp [cgCounit_tmul]

/-- `e₁ ⊗ e₀ ↦ -u`. -/
theorem cgCounit_down_up (u : k) :
    cgCounit k q u (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1) = -u := by
  simp [cgCounit_tmul]

/-- `e₁ ⊗ e₁ ↦ 0`. -/
theorem cgCounit_down_down (u : k) :
    cgCounit k q u (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1) = 0 := by
  simp [cgCounit_tmul]

variable {k q}

/-- The projection onto `V(2)` is a retraction of the inclusion of `V(2)`. -/
theorem cgProj_comp_cgIncl {u : k} (hu : u * ((q : k) + ((q⁻¹ : kˣ) : k)) = 1) :
    cgProj k q u ∘ₗ cgIncl k q = LinearMap.id := by
  refine LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_single, LinearMap.id_comp]
  match b with
  | 0 => exact (congrArg _ (cgIncl_single_zero k q)).trans (cgProj_up_up k q u)
  | 1 =>
    refine (congrArg _ (cgIncl_single_one k q)).trans ?_
    rw [map_add, map_smul, cgProj_down_up, cgProj_up_down, LinearMap.coe_single]
    linear_combination (norm := module) hu • (Pi.single 1 1 : Fin 3 → k)
  | 2 => exact (congrArg _ (cgIncl_single_two k q)).trans (cgProj_down_down k q u)

/-- The projection onto the trivial summand is a retraction of its inclusion. -/
theorem cgCounit_comp_cgUnit {u : k} (hu : u * ((q : k) + ((q⁻¹ : kˣ) : k)) = 1) :
    cgCounit k q u ∘ₗ cgUnit k q = LinearMap.id := by
  refine LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, cgUnit_one, map_sub, map_smul, cgCounit_up_down, cgCounit_down_up,
    LinearMap.id_apply, smul_eq_mul]
  linear_combination hu

/-- The projection onto `V(2)` kills the invariant vector. -/
theorem cgProj_comp_cgUnit (u : k) : cgProj k q u ∘ₗ cgUnit k q = 0 := by
  refine LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, cgUnit_one, map_sub, map_smul, cgProj_up_down, cgProj_down_up,
    LinearMap.zero_apply]
  linear_combination (norm := module) (-u * Units.inv_mul q) • (Pi.single 1 1 : Fin 3 → k)

/-- The projection onto the trivial summand kills `V(2)`. -/
theorem cgCounit_comp_cgIncl (u : k) : cgCounit k q u ∘ₗ cgIncl k q = 0 := by
  refine LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.coe_single, LinearMap.zero_comp,
    LinearMap.zero_apply]
  match b with
  | 0 => exact (congrArg _ (cgIncl_single_zero k q)).trans (cgCounit_up_up k q u)
  | 1 =>
    refine (congrArg _ (cgIncl_single_one k q)).trans ?_
    rw [map_add, map_smul, cgCounit_down_up, cgCounit_up_down, smul_eq_mul]
    linear_combination u * Units.inv_mul q
  | 2 => exact (congrArg _ (cgIncl_single_two k q)).trans (cgCounit_down_down k q u)

/-- The two projections decompose the identity of `V(1) ⊗ V(1)`. -/
theorem cgIncl_comp_cgProj_add {u : k} (hu : u * ((q : k) + ((q⁻¹ : kˣ) : k)) = 1) :
    cgIncl k q ∘ₗ cgProj k q u + cgUnit k q ∘ₗ cgCounit k q u = LinearMap.id := by
  refine TensorProduct.ext (LinearMap.pi_ext' fun a => LinearMap.ext_ring
    (LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_))
  simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.coe_comp, LinearMap.coe_single,
    Function.comp_apply, TensorProduct.mk_apply, LinearMap.add_apply, LinearMap.id_coe, id_eq]
  match a, b with
  | 0, 0 =>
    simp only [cgProj_up_up, cgCounit_up_up, cgIncl_single_zero, map_zero, add_zero]
  | 0, 1 =>
    simp only [cgProj_up_down, cgCounit_up_down, map_smul, cgIncl_single_one, cgUnit_apply]
    linear_combination (norm := module)
      hu • (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) +
        (-u * Units.mul_inv q) •
          (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k))
  | 1, 0 =>
    simp only [cgProj_down_up, cgCounit_down_up, map_smul, cgIncl_single_one, cgUnit_apply]
    linear_combination (norm := module)
      hu • (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) +
        (u * Units.mul_inv q) •
          (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k))
  | 1, 1 =>
    simp only [cgProj_down_down, cgCounit_down_down, cgIncl_single_two, map_zero, add_zero]

variable (k q)

/-- The inclusion of `V(2)` commutes with the divided powers of `E`. -/
theorem cgIncl_comp_E (r : ℕ) :
    cgIncl k q ∘ₗ sl2.weylRep k q 2 2 rfl (E sl2.latticeDatum k q 0 r) =
      tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (E sl2.latticeDatum k q 0 r) ∘ₗ cgIncl k q := by
  refine LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.coe_single]
  match b, r with
  | b, 0 => rw [E_zero, map_one, map_one, Module.End.one_apply, Module.End.one_apply]
  | 0, r + 1 =>
    rw [sl2Adj_E_eq_zero k q (r + 1) 0 (Nat.succ_pos r), map_zero, cgIncl_single_zero,
      tensorRep_sl2Vect_E_eq_zero k q (r + 1) 0 0 (Nat.succ_pos r)]
  | 1, 1 =>
    rw [sl2Adj_E_single_one, map_smul, cgIncl_single_zero, cgIncl_single_one, map_add, map_smul,
      tensorRep_sl2Vect_E_down_up, tensorRep_sl2Vect_E_up_down]
    module
  | 1, r + 2 =>
    rw [sl2Adj_E_eq_zero k q (r + 2) 1 (by omega), map_zero, cgIncl_single_one, map_add,
      map_smul, tensorRep_sl2Vect_E_eq_zero k q (r + 2) 1 0 (by omega),
      tensorRep_sl2Vect_E_eq_zero k q (r + 2) 0 1 (by omega), smul_zero, add_zero]
  | 2, 1 =>
    rw [sl2Adj_E_single_two, cgIncl_single_one, cgIncl_single_two,
      tensorRep_sl2Vect_E_down_down, add_comm]
  | 2, 2 =>
    rw [sl2Adj_E_two_single_two, cgIncl_single_zero, cgIncl_single_two,
      tensorRep_sl2Vect_E_two_down_down]
  | 2, r + 3 =>
    rw [sl2Adj_E_eq_zero k q (r + 3) 2 (by omega), map_zero, cgIncl_single_two,
      tensorRep_sl2Vect_E_eq_zero k q (r + 3) 1 1 (by omega)]

/-- The inclusion of `V(2)` commutes with the divided powers of `F`. -/
theorem cgIncl_comp_F (r : ℕ) :
    cgIncl k q ∘ₗ sl2.weylRep k q 2 2 rfl (F sl2.latticeDatum k q 0 r) =
      tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (F sl2.latticeDatum k q 0 r) ∘ₗ cgIncl k q := by
  refine LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.coe_single]
  match b, r with
  | b, 0 => rw [F_zero, map_one, map_one, Module.End.one_apply, Module.End.one_apply]
  | 0, 1 =>
    rw [sl2Adj_F_single_zero, cgIncl_single_one, cgIncl_single_zero,
      tensorRep_sl2Vect_F_up_up]
  | 0, 2 =>
    rw [sl2Adj_F_two_single_zero, cgIncl_single_two, cgIncl_single_zero,
      tensorRep_sl2Vect_F_two_up_up]
  | 0, r + 3 =>
    rw [sl2Adj_F_eq_zero k q (r + 3) 0 (by omega), map_zero, cgIncl_single_zero,
      tensorRep_sl2Vect_F_eq_zero k q (r + 3) 0 0 (by omega)]
  | 1, 1 =>
    rw [sl2Adj_F_single_one, map_smul, cgIncl_single_two, cgIncl_single_one, map_add, map_smul,
      tensorRep_sl2Vect_F_down_up, tensorRep_sl2Vect_F_up_down]
    module
  | 1, r + 2 =>
    rw [sl2Adj_F_eq_zero k q (r + 2) 1 (by omega), map_zero, cgIncl_single_one, map_add,
      map_smul, tensorRep_sl2Vect_F_eq_zero k q (r + 2) 1 0 (by omega),
      tensorRep_sl2Vect_F_eq_zero k q (r + 2) 0 1 (by omega), smul_zero, add_zero]
  | 2, r + 1 =>
    rw [sl2Adj_F_eq_zero k q (r + 1) 2 (by omega), map_zero, cgIncl_single_two,
      tensorRep_sl2Vect_F_eq_zero k q (r + 1) 1 1 (by omega)]

/-- The inclusion of the invariant vector commutes with the divided powers of `E`. -/
theorem cgUnit_comp_E (r : ℕ) :
    cgUnit k q ∘ₗ trivialRep sl2.latticeDatum k q (E sl2.latticeDatum k q 0 r) =
      tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (E sl2.latticeDatum k q 0 r) ∘ₗ cgUnit k q := by
  refine LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, trivialRep_E, cgUnit_one]
  match r with
  | 0 =>
    rw [if_pos rfl, Module.End.one_apply, E_zero, cgUnit_one,
      map_one (tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)),
      Module.End.one_apply]
  | 1 =>
    rw [if_neg one_ne_zero, LinearMap.zero_apply, map_zero, map_sub, map_smul,
      tensorRep_sl2Vect_E_up_down, tensorRep_sl2Vect_E_down_up, smul_smul, Units.inv_mul,
      one_smul, sub_self]
  | r + 2 =>
    rw [if_neg (by omega), LinearMap.zero_apply, map_zero, map_sub, map_smul,
      tensorRep_sl2Vect_E_eq_zero k q (r + 2) 0 1 (by omega),
      tensorRep_sl2Vect_E_eq_zero k q (r + 2) 1 0 (by omega), smul_zero, sub_zero]

/-- The inclusion of the invariant vector commutes with the divided powers of `F`. -/
theorem cgUnit_comp_F (r : ℕ) :
    cgUnit k q ∘ₗ trivialRep sl2.latticeDatum k q (F sl2.latticeDatum k q 0 r) =
      tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (F sl2.latticeDatum k q 0 r) ∘ₗ cgUnit k q := by
  refine LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, trivialRep_F, cgUnit_one]
  match r with
  | 0 =>
    rw [if_pos rfl, Module.End.one_apply, F_zero, cgUnit_one,
      map_one (tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)),
      Module.End.one_apply]
  | 1 =>
    rw [if_neg one_ne_zero, LinearMap.zero_apply, map_zero, map_sub, map_smul,
      tensorRep_sl2Vect_F_up_down, tensorRep_sl2Vect_F_down_up, smul_smul, Units.inv_mul,
      one_smul, sub_self]
  | r + 2 =>
    rw [if_neg (by omega), LinearMap.zero_apply, map_zero, map_sub, map_smul,
      tensorRep_sl2Vect_F_eq_zero k q (r + 2) 0 1 (by omega),
      tensorRep_sl2Vect_F_eq_zero k q (r + 2) 1 0 (by omega), smul_zero, sub_zero]

/-- The degrees of the basis tensors of `V(1) ⊗ V(1)`: `e₀ ⊗ e₀` has degree `2`, `e₀ ⊗ e₁` and
`e₁ ⊗ e₀` have degree `0`, and `e₁ ⊗ e₁` has degree `-2`. -/
theorem sl2Vect_tmul_mem_tensorGrading :
    (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) ∈
        Submodule.tensorGrading (sl2.weylDegree k 1 1) (sl2.weylDegree k 1 1) 2 ∧
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) ∈
        Submodule.tensorGrading (sl2.weylDegree k 1 1) (sl2.weylDegree k 1 1) 0 ∧
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) ∈
        Submodule.tensorGrading (sl2.weylDegree k 1 1) (sl2.weylDegree k 1 1) 0 ∧
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) ∈
        Submodule.tensorGrading (sl2.weylDegree k 1 1) (sl2.weylDegree k 1 1) (-2) := by
  have h0 : (Pi.single 0 1 : Fin 2 → k) ∈ sl2.weylDegree k 1 1 1 :=
    sl2.single_mem_weylDegree k 1 1 (0 : Fin 2) (1 : k)
  have h1 : (Pi.single 1 1 : Fin 2 → k) ∈ sl2.weylDegree k 1 1 (-1) :=
    sl2.single_mem_weylDegree k 1 1 (1 : Fin 2) (1 : k)
  have h00 := Submodule.tmul_mem_tensorGrading h0 h0
  have h01 := Submodule.tmul_mem_tensorGrading h0 h1
  have h10 := Submodule.tmul_mem_tensorGrading h1 h0
  have h11 := Submodule.tmul_mem_tensorGrading h1 h1
  rw [show (1 : ℤ) + 1 = 2 by norm_num] at h00
  rw [show (1 : ℤ) + -1 = 0 by norm_num] at h01
  rw [show (-1 : ℤ) + 1 = 0 by norm_num] at h10
  rw [show (-1 : ℤ) + -1 = -2 by norm_num] at h11
  exact ⟨h00, h01, h10, h11⟩

/-- The inclusion of `V(2)` preserves the degrees. -/
theorem cgIncl_mem_weight (x : ℤ) (v : Fin 3 → k) (hv : v ∈ sl2.weylDegree k 2 2 x) :
    cgIncl k q v ∈ Submodule.tensorGrading (sl2.weylDegree k 1 1) (sl2.weylDegree k 1 1) x := by
  obtain ⟨h00, h01, h10, h11⟩ := sl2Vect_tmul_mem_tensorGrading k
  rw [cgIncl_apply]
  refine add_mem (add_mem ?_ ?_) ?_
  · by_cases hx : x = 2
    · rw [hx]
      exact Submodule.smul_mem _ _ h00
    · rw [hv 0 fun h => hx h.symm, zero_smul]
      exact zero_mem _
  · by_cases hx : x = 0
    · rw [hx]
      exact Submodule.smul_mem _ _ (add_mem h10 (Submodule.smul_mem _ _ h01))
    · rw [hv 1 fun h => hx h.symm, zero_smul]
      exact zero_mem _
  · by_cases hx : x = -2
    · rw [hx]
      exact Submodule.smul_mem _ _ h11
    · rw [hv 2 fun h => hx h.symm, zero_smul]
      exact zero_mem _

/-- The inclusion of the invariant vector preserves the degrees. -/
theorem cgUnit_mem_weight (x : ℤ) (c : k) (hc : c ∈ singleDegree k k (0 : ℤ) x) :
    cgUnit k q c ∈ Submodule.tensorGrading (sl2.weylDegree k 1 1) (sl2.weylDegree k 1 1) x := by
  obtain ⟨-, h01, h10, -⟩ := sl2Vect_tmul_mem_tensorGrading k
  by_cases hx : x = 0
  · rw [hx, cgUnit_apply]
    exact Submodule.smul_mem _ _ (sub_mem h01 (Submodule.smul_mem _ _ h10))
  · rw [eq_zero_of_mem_singleDegree k k hx hc, map_zero]
    exact zero_mem _

/-- Two vectors of `V(1)` of degrees `a` and `b` have the product of their coordinates at
`e_i` and `e_j` equal to zero unless the degree of `e_i ⊗ e_j` is `a + b`. -/
theorem sl2Vect_coord_mul_eq_zero {a b : ℤ} {v w : Fin 2 → k} (hv : v ∈ sl2.weylDegree k 1 1 a)
    (hw : w ∈ sl2.weylDegree k 1 1 b) (i j : Fin 2)
    (h : (1 - (i : ℕ) • sl2.root default) + (1 - (j : ℕ) • sl2.root default) ≠ a + b) :
    v i * w j = 0 := by
  by_cases hi : 1 - (i : ℕ) • sl2.root default = a
  · by_cases hj : 1 - (j : ℕ) • sl2.root default = b
    · exact absurd (congrArg₂ (· + ·) hi hj) h
    · rw [hw j hj, mul_zero]
  · rw [hv i hi, zero_mul]

/-- The projection onto `V(2)` preserves the degrees. -/
theorem cgProj_mem_weight (u : k) (x : ℤ) (t : (Fin 2 → k) ⊗[k] (Fin 2 → k))
    (ht : t ∈ Submodule.tensorGrading (sl2.weylDegree k 1 1) (sl2.weylDegree k 1 1) x) :
    cgProj k q u t ∈ sl2.weylDegree k 2 2 x := by
  refine Submodule.tensorGrading_induction (p := fun t => cgProj k q u t ∈ sl2.weylDegree k 2 2 x)
    ?_ ?_ ?_ ?_ ht
  · rw [map_zero]
    exact zero_mem _
  · intro a b hab v hv w hw
    rw [cgProj_tmul]
    refine add_mem (add_mem ?_ ?_) ?_
    · by_cases hx : x = 2
      · rw [hx]
        exact Submodule.smul_mem _ _ (sl2.single_mem_weylDegree k 2 2 (0 : Fin 3) (1 : k))
      · rw [sl2Vect_coord_mul_eq_zero k hv hw 0 0 (hab ▸ fun h => hx h.symm), zero_smul]
        exact zero_mem _
    · by_cases hx : x = 0
      · rw [hx]
        exact Submodule.smul_mem _ _ (sl2.single_mem_weylDegree k 2 2 (1 : Fin 3) (1 : k))
      · rw [sl2Vect_coord_mul_eq_zero k hv hw 0 1 (hab ▸ fun h => hx h.symm),
          sl2Vect_coord_mul_eq_zero k hv hw 1 0 (hab ▸ fun h => hx h.symm), mul_zero, mul_zero,
          add_zero, zero_smul]
        exact zero_mem _
    · by_cases hx : x = -2
      · rw [hx]
        exact Submodule.smul_mem _ _ (sl2.single_mem_weylDegree k 2 2 (2 : Fin 3) (1 : k))
      · rw [sl2Vect_coord_mul_eq_zero k hv hw 1 1 (hab ▸ fun h => hx h.symm), zero_smul]
        exact zero_mem _
  · intro s t hs ht
    rw [map_add]
    exact add_mem hs ht
  · intro c t ht
    rw [map_smul]
    exact Submodule.smul_mem _ _ ht

/-- The projection onto the trivial summand preserves the degrees. -/
theorem cgCounit_mem_weight (u : k) (x : ℤ) (t : (Fin 2 → k) ⊗[k] (Fin 2 → k))
    (ht : t ∈ Submodule.tensorGrading (sl2.weylDegree k 1 1) (sl2.weylDegree k 1 1) x) :
    cgCounit k q u t ∈ singleDegree k k (0 : ℤ) x := by
  by_cases hx : x = 0
  · rw [hx, singleDegree_self]
    exact Submodule.mem_top
  · suffices h : cgCounit k q u t = 0 by
      rw [h]
      exact zero_mem _
    refine Submodule.tensorGrading_induction (p := fun t => cgCounit k q u t = 0)
      ?_ ?_ ?_ ?_ ht
    · exact map_zero _
    · intro a b hab v hv w hw
      rw [cgCounit_tmul, sl2Vect_coord_mul_eq_zero k hv hw 0 1 (hab ▸ fun h => hx h.symm),
        sl2Vect_coord_mul_eq_zero k hv hw 1 0 (hab ▸ fun h => hx h.symm), mul_zero, mul_zero,
        sub_zero]
    · intro s t hs ht
      rw [map_add, hs, ht, add_zero]
    · intro c t ht
      rw [map_smul, ht, smul_zero]

/-- If a representation on `T` is decomposed by two maps `i`, `j` that commute with the
actions and two linear projections `p`, `r`, then the projection `p` commutes with the
actions. -/
theorem comp_eq_comp_of_retraction {R A M N T : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T]
    {ρ : A →ₐ[R] Module.End R M} {σ : A →ₐ[R] Module.End R N} {τ : A →ₐ[R] Module.End R T}
    {i : M →ₗ[R] T} {j : N →ₗ[R] T} {p : T →ₗ[R] M} {r : T →ₗ[R] N}
    (hi : ∀ a, i ∘ₗ ρ a = τ a ∘ₗ i) (hj : ∀ a, j ∘ₗ σ a = τ a ∘ₗ j)
    (hpi : p ∘ₗ i = LinearMap.id) (hpj : p ∘ₗ j = 0) (h : i ∘ₗ p + j ∘ₗ r = LinearMap.id)
    (a : A) : p ∘ₗ τ a = ρ a ∘ₗ p := by
  calc p ∘ₗ τ a = p ∘ₗ τ a ∘ₗ (i ∘ₗ p + j ∘ₗ r) := by rw [h, LinearMap.comp_id]
    _ = p ∘ₗ ((i ∘ₗ ρ a) ∘ₗ p + (j ∘ₗ σ a) ∘ₗ r) := by
      rw [hi, hj, LinearMap.comp_add, LinearMap.comp_assoc, LinearMap.comp_assoc]
    _ = (p ∘ₗ i) ∘ₗ ρ a ∘ₗ p + (p ∘ₗ j) ∘ₗ σ a ∘ₗ r := by
      simp only [LinearMap.comp_add, LinearMap.comp_assoc]
    _ = ρ a ∘ₗ p := by rw [hpi, hpj, LinearMap.id_comp, LinearMap.zero_comp, add_zero]

/-- The inclusion of `V(2)` into `V(1) ⊗ V(1)` commutes with the action of the quantum
group. -/
theorem cgIncl_comp_ρ (a : RestrictedUq sl2.latticeDatum k q) :
    cgIncl k q ∘ₗ sl2.weylRep k q 2 2 rfl a =
      tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl) a ∘ₗ
        cgIncl k q :=
  comp_eq_comp_of_divided (iSup_coordDegree k _) (sl2.weylRep_K_apply k q 2 2 rfl)
    (fun μ _ _ ht => tensorRep_K_apply (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl) μ ht)
    (cgIncl_mem_weight k q)
    (fun i r => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact cgIncl_comp_E k q r)
    (fun i r => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact cgIncl_comp_F k q r) a

/-- The inclusion of the invariant vector of `V(1) ⊗ V(1)` commutes with the action of the
quantum group. -/
theorem cgUnit_comp_ρ (a : RestrictedUq sl2.latticeDatum k q) :
    cgUnit k q ∘ₗ trivialRep sl2.latticeDatum k q a =
      tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl) a ∘ₗ
        cgUnit k q :=
  comp_eq_comp_of_divided (iSup_singleDegree k k (0 : ℤ))
    (fun μ x v hv => by
      rw [trivialRep_K, Module.End.one_apply]
      by_cases hx : x = 0
      · rw [hx, map_zero, zpow_zero, Units.val_one, one_smul]
      · rw [eq_zero_of_mem_singleDegree k k hx hv, smul_zero])
    (fun μ _ _ ht => tensorRep_K_apply (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl) μ ht)
    (cgUnit_mem_weight k q)
    (fun i r => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact cgUnit_comp_E k q r)
    (fun i r => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact cgUnit_comp_F k q r) a

/-- A tensor of `k² ⊗ k²` is the combination of the basis tensors with its coordinates. -/
theorem sum_sl2Coord_smul (t : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :
    t = sl2Coord k 0 0 t • (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) +
      sl2Coord k 0 1 t • (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) +
      sl2Coord k 1 0 t • (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) +
      sl2Coord k 1 1 t • (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  have h : (LinearMap.id : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (sl2Coord k 0 0).smulRight (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1) +
      (sl2Coord k 0 1).smulRight (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1) +
      (sl2Coord k 1 0).smulRight (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1) +
      (sl2Coord k 1 1).smulRight (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1) := by
    refine TensorProduct.ext (LinearMap.pi_ext' fun a => LinearMap.ext_ring
      (LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_))
    simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.coe_comp, LinearMap.coe_single,
      Function.comp_apply, TensorProduct.mk_apply, LinearMap.add_apply, LinearMap.id_coe, id_eq,
      LinearMap.smulRight_apply, sl2Coord_tmul]
    match a, b with
    | 0, 0 => simp
    | 0, 1 => simp
    | 1, 0 => simp
    | 1, 1 => simp
  exact LinearMap.congr_fun h t

/-- When `q + q⁻¹ = 0`, a vector of `V(1) ⊗ V(1)` that `E` and `F` kill is a multiple of
`F (e₀ ⊗ e₀)`. -/
theorem exists_eq_smul_F_of_sl2Vect_invariant (hq : (q : k) + ((q⁻¹ : kˣ) : k) = 0)
    {t : (Fin 2 → k) ⊗[k] (Fin 2 → k)}
    (hE : tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
      (E sl2.latticeDatum k q 0 1) t = 0)
    (hF : tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
      (F sl2.latticeDatum k q 0 1) t = 0) :
    ∃ c : k, t = c • tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl)
      (sl2.weylRep k q 1 1 rfl) (F sl2.latticeDatum k q 0 1)
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  have ht := sum_sl2Coord_smul k t
  generalize sl2Coord k 0 0 t = c00 at ht
  generalize sl2Coord k 0 1 t = c01 at ht
  generalize sl2Coord k 1 0 t = c10 at ht
  generalize sl2Coord k 1 1 t = c11 at ht
  subst ht
  simp only [map_add, map_smul, tensorRep_sl2Vect_E_up_up, tensorRep_sl2Vect_E_up_down,
    tensorRep_sl2Vect_E_down_up, tensorRep_sl2Vect_E_down_down] at hE
  simp only [map_add, map_smul, tensorRep_sl2Vect_F_up_up, tensorRep_sl2Vect_F_up_down,
    tensorRep_sl2Vect_F_down_up, tensorRep_sl2Vect_F_down_down] at hF
  have e1 := congrArg (sl2Coord k 1 0) hE
  have e2 := congrArg (sl2Coord k 0 0) hE
  have e3 := congrArg (sl2Coord k 1 0) hF
  simp [sl2Coord_tmul] at e1 e2 e3
  refine ⟨c10, ?_⟩
  rw [tensorRep_sl2Vect_F_up_up, e1, e3]
  linear_combination (norm := module) (e2 - c10 * hq) •
    (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k))

end LusztigRep

end QuantumGroup
