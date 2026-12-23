/-
The invariant pairing of the vector representation of quantum `SL₂` and the braiding.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidedSl2
import Canon.Lemmas.QuantumGroup.LusztigRep.ClebschGordanSl2

/-!
# The invariant pairing of `V(1)` for quantum `SL₂`

Over a commutative ring `k` with a unit `q`, the vector representation `V(1) = k²` of `SL₂` has
the basis `e₀` of degree `1` and `e₁ = F e₀` of degree `-1`.

* `LusztigRep.cgCounit_comp_ρ`: the pairing `V(1) ⊗ V(1) → k` with `e₀ ⊗ e₁ ↦ q u`,
  `e₁ ⊗ e₀ ↦ -u`, zero on `e₀ ⊗ e₀` and `e₁ ⊗ e₁`, commutes with the action of the quantum
  group, over every commutative ring.
* `FreeLusztigRep.sl2VectPairing k q`: the morphism `V(1) ⊗ V(1) ⟶ 𝟙` of `Rep_q^fd(SL₂)` with
  `e₀ ⊗ e₁ ↦ q` and `e₁ ⊗ e₀ ↦ -1`.
* `FreeLusztigRep.hom_sl2Vect_tensor_unit_up_up`, `hom_sl2Vect_tensor_unit_down_down`,
  `hom_sl2Vect_tensor_unit_down_up`: every morphism `V(1) ⊗ V(1) ⟶ 𝟙` kills `e₀ ⊗ e₀` and
  `e₁ ⊗ e₁`, and its value at `e₁ ⊗ e₀` is `-q⁻¹` times its value at `e₀ ⊗ e₁`.
* `FreeLusztigRep.braiding_sl2Vect_singlet`: a braiding with the R-matrix law on highest weight
  vectors, for a form `χ` with `χ (1, 1) = s`, `χ (1, -1) = s⁻¹` and `s ^ 2 = q`, multiplies
  the invariant vector `e₀ ⊗ e₁ - q⁻¹ e₁ ⊗ e₀` by `-s⁻³`.
* `FreeLusztigRep.hom_comp_braiding_sl2Vect`: such a braiding multiplies every morphism
  `V(1) ⊗ V(1) ⟶ 𝟙` by `-s⁻³`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

namespace LusztigRep

open ReductiveDatum RestrictedUq

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The pairing of `V(1) ⊗ V(1)` commutes with the divided powers of `E`. -/
theorem cgCounit_comp_E (u : k) (r : ℕ) :
    cgCounit k q u ∘ₗ
        tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
          (E sl2.latticeDatum k q 0 r) =
      trivialRep sl2.latticeDatum k q (E sl2.latticeDatum k q 0 r) ∘ₗ cgCounit k q u := by
  refine TensorProduct.ext (LinearMap.pi_ext' fun a => LinearMap.ext_ring
    (LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_))
  simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.coe_comp, LinearMap.coe_single,
    Function.comp_apply, TensorProduct.mk_apply]
  rw [trivialRep_E]
  match r, a, b with
  | 0, a, b => rw [E_zero, map_one, if_pos rfl, Module.End.one_apply, Module.End.one_apply]
  | 1, 0, 0 =>
    rw [tensorRep_sl2Vect_E_up_up, map_zero, if_neg one_ne_zero, LinearMap.zero_apply]
  | 1, 0, 1 =>
    rw [tensorRep_sl2Vect_E_up_down, cgCounit_up_up, if_neg one_ne_zero, LinearMap.zero_apply]
  | 1, 1, 0 =>
    rw [tensorRep_sl2Vect_E_down_up, map_smul, cgCounit_up_up, smul_zero, if_neg one_ne_zero,
      LinearMap.zero_apply]
  | 1, 1, 1 =>
    rw [tensorRep_sl2Vect_E_down_down, map_add, map_smul, cgCounit_up_down, cgCounit_down_up,
      if_neg one_ne_zero, LinearMap.zero_apply, smul_eq_mul, ← mul_assoc, Units.inv_mul,
      one_mul, add_neg_cancel]
  | 2, 0, 0 =>
    rw [tensorRep_sl2Vect_E_eq_zero k q 2 0 0 (by decide), map_zero, if_neg (by omega),
      LinearMap.zero_apply]
  | 2, 0, 1 =>
    rw [tensorRep_sl2Vect_E_eq_zero k q 2 0 1 (by decide), map_zero, if_neg (by omega),
      LinearMap.zero_apply]
  | 2, 1, 0 =>
    rw [tensorRep_sl2Vect_E_eq_zero k q 2 1 0 (by decide), map_zero, if_neg (by omega),
      LinearMap.zero_apply]
  | 2, 1, 1 =>
    rw [tensorRep_sl2Vect_E_two_down_down, cgCounit_up_up, if_neg (by omega),
      LinearMap.zero_apply]
  | r + 3, a, b =>
    rw [tensorRep_sl2Vect_E_eq_zero k q (r + 3) a b (by have := a.isLt; have := b.isLt; omega),
      map_zero, if_neg (by omega), LinearMap.zero_apply]

/-- The pairing of `V(1) ⊗ V(1)` commutes with the divided powers of `F`. -/
theorem cgCounit_comp_F (u : k) (r : ℕ) :
    cgCounit k q u ∘ₗ
        tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
          (F sl2.latticeDatum k q 0 r) =
      trivialRep sl2.latticeDatum k q (F sl2.latticeDatum k q 0 r) ∘ₗ cgCounit k q u := by
  refine TensorProduct.ext (LinearMap.pi_ext' fun a => LinearMap.ext_ring
    (LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_))
  simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.coe_comp, LinearMap.coe_single,
    Function.comp_apply, TensorProduct.mk_apply]
  rw [trivialRep_F]
  match r, a, b with
  | 0, a, b => rw [F_zero, map_one, if_pos rfl, Module.End.one_apply, Module.End.one_apply]
  | 1, 0, 0 =>
    rw [tensorRep_sl2Vect_F_up_up, map_add, map_smul, cgCounit_up_down, cgCounit_down_up,
      if_neg one_ne_zero, LinearMap.zero_apply, smul_eq_mul, ← mul_assoc, Units.inv_mul,
      one_mul, neg_add_cancel]
  | 1, 0, 1 =>
    rw [tensorRep_sl2Vect_F_up_down, cgCounit_down_down, if_neg one_ne_zero,
      LinearMap.zero_apply]
  | 1, 1, 0 =>
    rw [tensorRep_sl2Vect_F_down_up, map_smul, cgCounit_down_down, smul_zero,
      if_neg one_ne_zero, LinearMap.zero_apply]
  | 1, 1, 1 =>
    rw [tensorRep_sl2Vect_F_down_down, map_zero, if_neg one_ne_zero, LinearMap.zero_apply]
  | 2, 0, 0 =>
    rw [tensorRep_sl2Vect_F_two_up_up, cgCounit_down_down, if_neg (by omega),
      LinearMap.zero_apply]
  | 2, 0, 1 =>
    rw [tensorRep_sl2Vect_F_eq_zero k q 2 0 1 (by decide), map_zero, if_neg (by omega),
      LinearMap.zero_apply]
  | 2, 1, 0 =>
    rw [tensorRep_sl2Vect_F_eq_zero k q 2 1 0 (by decide), map_zero, if_neg (by omega),
      LinearMap.zero_apply]
  | 2, 1, 1 =>
    rw [tensorRep_sl2Vect_F_eq_zero k q 2 1 1 (by decide), map_zero, if_neg (by omega),
      LinearMap.zero_apply]
  | r + 3, a, b =>
    rw [tensorRep_sl2Vect_F_eq_zero k q (r + 3) a b (by omega), map_zero, if_neg (by omega),
      LinearMap.zero_apply]

/-- The pairing of `V(1) ⊗ V(1)` commutes with the action of the quantum group, over every
commutative ring. -/
theorem cgCounit_comp_ρ (u : k) (a : RestrictedUq sl2.latticeDatum k q) :
    cgCounit k q u ∘ₗ
        tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl) a =
      trivialRep sl2.latticeDatum k q a ∘ₗ cgCounit k q u :=
  comp_eq_comp_of_divided
    (Submodule.iSup_tensorGrading (weyl sl2 k q 1 1 rfl).iSup_weight
      (weyl sl2 k q 1 1 rfl).iSup_weight)
    (fun μ _ _ ht => tensorRep_K_apply (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl) μ ht)
    (fun μ x v hv => by
      rw [trivialRep_K, Module.End.one_apply]
      by_cases hx : x = 0
      · rw [hx, map_zero, zpow_zero, Units.val_one, one_smul]
      · rw [eq_zero_of_mem_singleDegree k k hx hv, smul_zero])
    (cgCounit_mem_weight k q u)
    (fun i r => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact cgCounit_comp_E k q u r)
    (fun i r => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact cgCounit_comp_F k q u r) a

end LusztigRep

namespace RestrictedUq

open ReductiveDatum

variable {k : Type u} [CommRing k] {q : kˣ}

/-- A linear form on `V(1) ⊗ V(1)` that commutes with `F`, acting on `k` by zero, takes at
`e₁ ⊗ e₀` the value `-q⁻¹` times its value at `e₀ ⊗ e₁`: it kills
`F (e₀ ⊗ e₀) = e₁ ⊗ e₀ + q⁻¹ e₀ ⊗ e₁`. -/
theorem apply_sl2Vect_down_up_of_comm_F_trivialRep (e : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] k)
    (hF : ∀ t, e (tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
        (F sl2.latticeDatum k q 0 1) t) =
      trivialRep sl2.latticeDatum k q (F sl2.latticeDatum k q 0 1) (e t)) :
    e ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      -((q⁻¹ : kˣ) : k) * e ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) := by
  have h := hF ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k))
  rw [tensorRep_sl2Vect_F_up_up, trivialRep_F, if_neg one_ne_zero, LinearMap.zero_apply, map_add,
    map_smul, smul_eq_mul] at h
  linear_combination h

/-- A linear form `e` on `k² ⊗ k²` that kills `e₀ ⊗ e₀` and `e₁ ⊗ e₁` and has
`e (e₁ ⊗ e₀) = -q⁻¹ e (e₀ ⊗ e₁)` is multiplied by `-s⁻³` by the map `c` with the values of the
R-matrix of `s`, a square root of `q`, followed by the exchange of the factors. -/
theorem comp_eq_neg_inv_pow_three_smul (e : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] k)
    (c : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k)) {s : kˣ}
    (hs : s ^ 2 = q)
    (e00 : e ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) = 0)
    (e11 : e ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) = 0)
    (e10 : e ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      -((q⁻¹ : kˣ) : k) * e ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (c00 : c ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (s : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))
    (c01 : c ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((s⁻¹ : kˣ) : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))
    (c10 : c ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((s : k) - ((q⁻¹ : kˣ) : k) * ((s⁻¹ : kˣ) : k)) •
          ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) +
        (((q⁻¹ : kˣ) : k) * (s : k)) •
          ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (c11 : c ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((q : k) * ((s⁻¹ : kˣ) : k)) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k))) :
    e ∘ₗ c = (-((s⁻¹ : kˣ) : k) ^ 3) • e := by
  have hqi : ((q⁻¹ : kˣ) : k) = ((s⁻¹ : kˣ) : k) ^ 2 := by
    rw [← hs, ← inv_pow, Units.val_pow_eq_pow_val]
  refine TensorProduct.ext (LinearMap.pi_ext' fun a => LinearMap.ext_ring
    (LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_))
  simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.coe_comp, LinearMap.coe_single,
    Function.comp_apply, TensorProduct.mk_apply, LinearMap.smul_apply]
  match a, b with
  | 0, 0 => rw [c00, map_smul, e00, smul_zero, smul_zero]
  | 0, 1 =>
    rw [c01, map_smul, e10, hqi, smul_eq_mul, smul_eq_mul]
    ring
  | 1, 0 =>
    rw [c10, map_add, map_smul, map_smul, e10, hqi, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  | 1, 1 => rw [c11, map_smul, e11, smul_zero, smul_zero]

/-- A linear map `c` of `k² ⊗ k²` with the values of the R-matrix of `s`, a square root of `q`,
followed by the exchange of the factors, multiplies `e₀ ⊗ e₁ - q⁻¹ e₁ ⊗ e₀` by `-s⁻³`. -/
theorem apply_sl2Vect_singlet
    (c : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k)) {s : kˣ}
    (hs : s ^ 2 = q)
    (c01 : c ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((s⁻¹ : kˣ) : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))
    (c10 : c ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((s : k) - ((q⁻¹ : kˣ) : k) * ((s⁻¹ : kˣ) : k)) •
          ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) +
        (((q⁻¹ : kˣ) : k) * (s : k)) •
          ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k))) :
    c ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) -
        ((q⁻¹ : kˣ) : k) • (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (-((s⁻¹ : kˣ) : k) ^ 3) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) -
          ((q⁻¹ : kˣ) : k) • (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) := by
  have hqi : ((q⁻¹ : kˣ) : k) = ((s⁻¹ : kˣ) : k) ^ 2 := by
    rw [← hs, ← inv_pow, Units.val_pow_eq_pow_val]
  have hss : (s : k) * ((s⁻¹ : kˣ) : k) = 1 := Units.mul_inv s
  rw [map_sub, map_smul, c01, c10, hqi]
  linear_combination (norm := module)
    (-((s⁻¹ : kˣ) : k) * hss) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) -
      (((s⁻¹ : kˣ) : k) ^ 3 * hss) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k))

/-- If the map `c` of a tensor product multiplies the linear map `e` by `a`, and `θ` is the
multiplication by `t`, then `e ∘ (θ ⊗ id) ∘ c` is `e` multiplied by `t * a`. -/
theorem comp_map_comp_eq_smul {M N P : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] [AddCommGroup P] [Module k P] (e : M ⊗[k] N →ₗ[k] P)
    (c : M ⊗[k] N →ₗ[k] M ⊗[k] N) (θ : M →ₗ[k] M) {t a : k} (hθ : θ = t • LinearMap.id)
    (hc : e ∘ₗ c = a • e) :
    e ∘ₗ TensorProduct.map θ LinearMap.id ∘ₗ c = (t * a) • e := by
  rw [hθ, TensorProduct.map_smul_left, TensorProduct.map_id, LinearMap.smul_comp,
    LinearMap.id_comp, LinearMap.comp_smul, hc, smul_smul]

end RestrictedUq

namespace FreeLusztigRep

open ReductiveDatum RestrictedUq

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The **invariant pairing** of the vector representation of `SL₂`: the morphism
`V(1) ⊗ V(1) ⟶ 𝟙` of `Rep_q^fd(SL₂)` with `e₀ ⊗ e₁ ↦ q`, `e₁ ⊗ e₀ ↦ -1` that kills `e₀ ⊗ e₀`
and `e₁ ⊗ e₁`. -/
def sl2VectPairing : sl2Vect k q ⊗ sl2Vect k q ⟶ 𝟙_ (FreeLusztigRep sl2 k q) :=
  ObjectProperty.homMk ⟨LusztigRep.cgCounit k q 1, LusztigRep.cgCounit_comp_ρ k q 1,
    LusztigRep.cgCounit_mem_weight k q 1⟩

/-- The linear map of the invariant pairing of `V(1)`. -/
theorem sl2VectPairing_hom_val :
    (sl2VectPairing k q).hom.1 = LusztigRep.cgCounit k q 1 :=
  rfl

variable {k q}

/-- Every morphism `V(1) ⊗ V(1) ⟶ 𝟙` of `Rep_q^fd(SL₂)` kills `e₀ ⊗ e₀`, of degree `2`. -/
theorem hom_sl2Vect_tensor_unit_up_up
    (e : sl2Vect k q ⊗ sl2Vect k q ⟶ 𝟙_ (FreeLusztigRep sl2 k q)) :
    e.hom.1 ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) = (0 : k) :=
  eq_zero_of_mem_singleDegree k k (two_ne_zero : (2 : ℤ) ≠ 0)
    (e.hom.2.2 2 _ (LusztigRep.sl2Vect_tmul_mem_tensorGrading k).1)

/-- Every morphism `V(1) ⊗ V(1) ⟶ 𝟙` of `Rep_q^fd(SL₂)` kills `e₁ ⊗ e₁`, of degree `-2`. -/
theorem hom_sl2Vect_tensor_unit_down_down
    (e : sl2Vect k q ⊗ sl2Vect k q ⟶ 𝟙_ (FreeLusztigRep sl2 k q)) :
    e.hom.1 ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) = (0 : k) :=
  eq_zero_of_mem_singleDegree k k (by decide : (-2 : ℤ) ≠ 0)
    (e.hom.2.2 (-2) _ (LusztigRep.sl2Vect_tmul_mem_tensorGrading k).2.2.2)

/-- The value of a morphism `V(1) ⊗ V(1) ⟶ 𝟙` of `Rep_q^fd(SL₂)` at `e₁ ⊗ e₀` is `-q⁻¹` times
its value at `e₀ ⊗ e₁`: it kills `F (e₀ ⊗ e₀) = e₁ ⊗ e₀ + q⁻¹ e₀ ⊗ e₁`. -/
theorem hom_sl2Vect_tensor_unit_down_up
    (e : sl2Vect k q ⊗ sl2Vect k q ⟶ 𝟙_ (FreeLusztigRep sl2 k q)) :
    e.hom.1 ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (-((q⁻¹ : kˣ) : k)) •
        e.hom.1 ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) :=
  RestrictedUq.apply_sl2Vect_down_up_of_comm_F_trivialRep e.hom.1
    fun t => LinearMap.congr_fun (e.hom.2.1 _) t

section pin

variable (B : BraidedCategory (FreeLusztigRep sl2 k q)) {χ : ℤ → ℤ → kˣ}
  (hB : ∀ (X Y : FreeLusztigRep sl2 k q) (x y : ℤ) (v : X.obj.V) (w : Y.obj.V),
    v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
    (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E sl2.latticeDatum k q i n) v = 0) →
    (B.braiding X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v))

include hB

/-- **The braiding on the invariant pairings of `V(1)`.**  A braiding of `Rep_q^fd(SL₂)` with
the R-matrix law on highest weight vectors, for a form `χ` with `χ (1, 1) = s`,
`χ (1, -1) = s⁻¹` and `s ^ 2 = q`, multiplies every morphism `V(1) ⊗ V(1) ⟶ 𝟙` by `-s⁻³`. -/
theorem hom_comp_braiding_sl2Vect {s : kˣ} (h11 : χ 1 1 = s) (h1m : χ 1 (-1) = s⁻¹)
    (hs : s ^ 2 = q) (e : sl2Vect k q ⊗ sl2Vect k q ⟶ 𝟙_ (FreeLusztigRep sl2 k q)) :
    e.hom.1 ∘ₗ (B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.1 =
      (-((s⁻¹ : kˣ) : k) ^ 3) • e.hom.1 := by
  have c00 := braiding_sl2Vect_up_up B hB
  have c01 := braiding_sl2Vect_up_down B hB
  have c10 := braiding_sl2Vect_down_up B hB
  have c11 := braiding_sl2Vect_down_down B hB
  rw [h11] at c00
  rw [h1m] at c01 c11
  rw [h11, h1m] at c10
  exact RestrictedUq.comp_eq_neg_inv_pow_three_smul e.hom.1
    (B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.1 hs (hom_sl2Vect_tensor_unit_up_up e)
    (hom_sl2Vect_tensor_unit_down_down e) (hom_sl2Vect_tensor_unit_down_up e) c00 c01 c10 c11

/-- **The braiding on the invariant vector of `V(1) ⊗ V(1)`.**  A braiding of `Rep_q^fd(SL₂)`
with the R-matrix law on highest weight vectors, for a form `χ` with `χ (1, 1) = s`,
`χ (1, -1) = s⁻¹` and `s ^ 2 = q`, multiplies the invariant vector `e₀ ⊗ e₁ - q⁻¹ e₁ ⊗ e₀` by
`-s⁻³`. -/
theorem braiding_sl2Vect_singlet {s : kˣ} (h11 : χ 1 1 = s) (h1m : χ 1 (-1) = s⁻¹)
    (hs : s ^ 2 = q) :
    (B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) -
          ((q⁻¹ : kˣ) : k) • (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (-((s⁻¹ : kˣ) : k) ^ 3) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) -
          ((q⁻¹ : kˣ) : k) • (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) := by
  have c01 := braiding_sl2Vect_up_down B hB
  have c10 := braiding_sl2Vect_down_up B hB
  rw [h1m] at c01
  rw [h11, h1m] at c10
  exact RestrictedUq.apply_sl2Vect_singlet
    (B.braiding (sl2Vect k q) (sl2Vect k q)).hom.hom.1 hs c01 c10

end pin

end FreeLusztigRep

end QuantumGroup

end
