/-
The quasi-R-matrix of two objects of `Rep_q(G)` in rank zero and in rank one.
-/
import Canon.QuantumGroup.LusztigRepQuasiR
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraid
import Canon.Lemmas.QuantumGroup.LusztigRep.WeylBasis
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.RootSystem.RankOneWord

/-!
# The quasi-R-matrix in rank zero and in rank one

For a torus the longest element of the Weyl group has the empty reduced word, and the
quasi-R-matrix `QuantumGroup.LusztigRep.quasiR V W []` is the identity
(`LusztigRep.quasiR_nil_of_isEmpty`).  In rank one, with the simple root `i`, the word is `[i]`
and

`Θ = ∑_n (-1)^n q_i^(-n(n-1)/2) {n}_i F_i^(n) ⊗ E_i^(n)`

(`LusztigRep.quasiR_rankOne`); on `v ⊗ w` with `E_i^(n) w = 0` for `n ≥ 2` this is
`v ⊗ w - (q_i - q_i⁻¹) F_i v ⊗ E_i w` (`LusztigRep.quasiR_rankOne_apply_tmul_of_E_eq_zero`), and
it is the identity when all `E_i^(n)`, `n ≥ 1`, act by zero on `W`, or all `F_i^(n)` on `V`.

The file also has the data `LusztigRep.sl2RibbonDatum k s` of the braiding of `SL₂` for a square
root `s` of `q`, and the linear form `LusztigRep.tmulCoord a b` that reads off the coefficient
of `e_a ⊗ e_b` in a tensor product of two modules of coordinate vectors.
-/

universe u

open TensorProduct

noncomputable section

namespace QuantumGroup

namespace LusztigRep

section Coord

variable {k : Type*} [CommRing k] {ι κ : Type*}

/-- The linear form on `k^ι ⊗ k^κ` that sends `v ⊗ w` to `v a * w b`: the coefficient of
`e_a ⊗ e_b`. -/
def tmulCoord (a : ι) (b : κ) : (ι → k) ⊗[k] (κ → k) →ₗ[k] k :=
  TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (LinearMap.proj a) (LinearMap.proj b))

/-- The linear form `tmulCoord a b` sends `v ⊗ w` to `v a * w b`. -/
theorem tmulCoord_tmul (a : ι) (b : κ) (v : ι → k) (w : κ → k) :
    tmulCoord a b (v ⊗ₜ[k] w) = v a * w b :=
  rfl

/-- When there are no simple roots, the empty word is the reduced word of the longest element
of the Weyl group. -/
theorem isLongestWord_nil_of_isEmpty {I : Type*} [IsEmpty I] (C : CartanDatum I) :
    C.IsLongestWord [] := by
  refine ⟨C.isReducedWord_nil, fun w' _ => ?_⟩
  rcases w' with _ | ⟨i, _⟩
  · exact le_rfl
  · exact isEmptyElim i

end Coord

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- For a torus the quasi-R-matrix along the empty word is the identity. -/
theorem quasiR_nil_of_isEmpty [IsEmpty I] (V W : LusztigRep G k q) : quasiR V W [] = 1 := by
  rw [quasiR, if_pos (isLongestWord_nil_of_isEmpty G.cartan)]
  exact map_one _

/-- For a list that is not a reduced word of the longest element of the Weyl group the
quasi-R-matrix is zero. -/
theorem quasiR_eq_zero_of_not_isLongestWord (V W : LusztigRep G k q) {w : List I}
    (hw : ¬ G.cartan.IsLongestWord w) : quasiR V W w = 0 := by
  rw [quasiR, if_neg hw]

variable [Subsingleton I]

/-- In rank one the quasi-R-matrix is the operator
`∑_n (-1)^n q_i^(-n(n-1)/2) {n}_i F_i^(n) ⊗ E_i^(n)`. -/
theorem quasiR_rankOne (V W : LusztigRep G k q) (i : I) :
    quasiR V W [i] =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V.V) (N := W.V)
        (∑ᶠ n : ℕ, ((-1) ^ n * (((q ^ G.cartan.d i) ^ (-(n.choose 2 : ℤ)) : kˣ) : k) *
            curlyQFactorial (q ^ G.cartan.d i) n) •
          (V.ρ (RestrictedUq.F G.latticeDatum k q i n) ⊗ₜ[k]
            W.ρ (RestrictedUq.E G.latticeDatum k q i n))) := by
  rw [quasiR, if_pos (G.cartan.isLongestWord_singleton i)]
  congr 1
  change (List.ofFn fun r : Fin 1 => _).reverse.prod = _
  rw [List.ofFn_succ, List.ofFn_zero, List.reverse_singleton, List.prod_singleton]
  rfl

/-- The coefficient of the quasi-R-matrix at `n = 0` is `1`. -/
theorem quasiR_rankOne_coeff_zero (v : kˣ) :
    (-1) ^ 0 * (((v ^ (-((0 : ℕ).choose 2 : ℤ)) : kˣ) : k)) * curlyQFactorial v 0 = 1 := by
  simp [curlyQFactorial]

/-- The coefficient of the quasi-R-matrix at `n = 1` is `-(v - v⁻¹)`. -/
theorem quasiR_rankOne_coeff_one (v : kˣ) :
    (-1) ^ 1 * (((v ^ (-((1 : ℕ).choose 2 : ℤ)) : kˣ) : k)) * curlyQFactorial v 1 =
      -((v : k) - ((v⁻¹ : kˣ) : k)) := by
  simp [curlyQFactorial]

/-- In rank one the quasi-R-matrix is the identity on `V ⊗ W` when all divided powers
`E_i^(n)` with `n ≥ 1` act by zero on `W`. -/
theorem quasiR_rankOne_of_E_eq_zero (V W : LusztigRep G k q) (i : I)
    (h : ∀ n : ℕ, n ≠ 0 → W.ρ (RestrictedUq.E G.latticeDatum k q i n) = 0) :
    quasiR V W [i] = 1 := by
  rw [quasiR_rankOne, finsum_eq_single _ 0 fun n hn => by rw [h n hn, tmul_zero, smul_zero],
    quasiR_rankOne_coeff_zero, one_smul, RestrictedUq.F_zero, RestrictedUq.E_zero, map_one,
    map_one]
  exact map_one _

/-- In rank one the quasi-R-matrix is the identity on `V ⊗ W` when all divided powers
`F_i^(n)` with `n ≥ 1` act by zero on `V`. -/
theorem quasiR_rankOne_of_F_eq_zero (V W : LusztigRep G k q) (i : I)
    (h : ∀ n : ℕ, n ≠ 0 → V.ρ (RestrictedUq.F G.latticeDatum k q i n) = 0) :
    quasiR V W [i] = 1 := by
  rw [quasiR_rankOne, finsum_eq_single _ 0 fun n hn => by rw [h n hn, zero_tmul, smul_zero],
    quasiR_rankOne_coeff_zero, one_smul, RestrictedUq.F_zero, RestrictedUq.E_zero, map_one,
    map_one]
  exact map_one _

/-- In rank one, on a finitely generated object `V`, the quasi-R-matrix sends `v ⊗ w` to
`∑_n (-1)^n q_i^(-n(n-1)/2) {n}_i F_i^(n) v ⊗ E_i^(n) w`. -/
theorem quasiR_rankOne_apply_tmul (V W : LusztigRep G k q) [Module.Finite k V.V] (i : I)
    (v : V.V) (w : W.V) :
    quasiR V W [i] (v ⊗ₜ[k] w) =
      ∑ᶠ n : ℕ, ((-1) ^ n * (((q ^ G.cartan.d i) ^ (-(n.choose 2 : ℤ)) : kˣ) : k) *
          curlyQFactorial (q ^ G.cartan.d i) n) •
        (V.ρ (RestrictedUq.F G.latticeDatum k q i n) v ⊗ₜ[k]
          W.ρ (RestrictedUq.E G.latticeDatum k q i n) w) := by
  rw [quasiR_rankOne]
  exact endTensorEnd_finsum_smul_tmul_apply
    (fun n => V.ρ (RestrictedUq.F G.latticeDatum k q i n))
    (fun n => W.ρ (RestrictedUq.E G.latticeDatum k q i n)) _ (V.finite_rho_F i) v w

/-- In rank one, on a finitely generated object `V` and a vector `w` of `W` that is killed by
the divided powers `E_i^(n)` with `n ≥ 2`, the quasi-R-matrix sends `v ⊗ w` to
`v ⊗ w - (q_i - q_i⁻¹) F_i v ⊗ E_i w`. -/
theorem quasiR_rankOne_apply_tmul_of_E_eq_zero (V W : LusztigRep G k q) [Module.Finite k V.V]
    (i : I) (v : V.V) (w : W.V)
    (h : ∀ n : ℕ, 2 ≤ n → W.ρ (RestrictedUq.E G.latticeDatum k q i n) w = 0) :
    quasiR V W [i] (v ⊗ₜ[k] w) =
      v ⊗ₜ[k] w - (((q ^ G.cartan.d i : kˣ) : k) - (((q ^ G.cartan.d i)⁻¹ : kˣ) : k)) •
        (V.ρ (RestrictedUq.F G.latticeDatum k q i 1) v ⊗ₜ[k]
          W.ρ (RestrictedUq.E G.latticeDatum k q i 1) w) := by
  rw [quasiR_rankOne_apply_tmul, finsum_eq_sum_of_support_subset _ (s := {0, 1})
    (fun n hn => by
      rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra hcon
      rw [not_or] at hcon
      exact hn (by
        change _ • (_ ⊗ₜ[k] _) = 0
        rw [h n (by omega), tmul_zero, smul_zero])),
    Finset.sum_pair zero_ne_one, quasiR_rankOne_coeff_zero, one_smul, RestrictedUq.F_zero,
    RestrictedUq.E_zero, map_one, map_one, Module.End.one_apply, Module.End.one_apply,
    quasiR_rankOne_coeff_one, neg_smul, ← sub_eq_add_neg]

end General

section Sl2

open ReductiveDatum RestrictedUq

variable (k : Type u) [CommRing k]

/-- The data of the braiding of `Rep_q(SL₂)` for a square root `s` of `q = s ^ 2`: the weight
lattice is `ℤ`, the form is `(x, y) = x y / 2` with values in `(1/2)ℤ`, carried by
`2 (x, y) = x y`, the root of `q` is `s`, and the parity is zero. -/
def sl2RibbonDatum (s : kˣ) : RibbonDatum sl2 k (s ^ 2) where
  denom := 2
  denom_ne_zero := two_ne_zero
  form := AddMonoidHom.mul
  form_symm := fun x y => mul_comm x y
  form_root := fun x i => by
    change x * 2 = 2 * (((1 : ℕ) : ℤ) • x)
    rw [Nat.cast_one, one_smul, mul_comm]
  qRoot := s
  qRoot_zpow := zpow_ofNat s 2
  parity := 0
  parity_root := fun _ => rfl

/-- For the data `sl2RibbonDatum k s` the map `q^B` is `(x, y) ↦ s ^ (x y)`. -/
theorem sl2RibbonDatum_bicharacter (s : kˣ) (x y : ℤ) :
    (sl2RibbonDatum k s).bicharacter x y = s ^ (x * y) :=
  rfl

variable (q : kˣ)

/-- In the vector representation of `SL₂` the divided powers `E^(n)` with `n ≥ 2` are zero. -/
theorem sl2Vector_E_eq_zero (i : Fin 1) {n : ℕ} (hn : 2 ≤ n) (w : Fin 2 → k) :
    (sl2Vector k q).ρ (E sl2.latticeDatum k q i n) w = 0 := by
  have h : ∀ b : Fin 2, (sl2Vector k q).ρ (E sl2.latticeDatum k q i n) (Pi.single b 1) = 0 :=
    fun b => weyl_E_single_eq_zero sl2 k q 1 1 sl2_coroot_default_one i n b (by omega)
  rw [sl2Vector_eq_add k w, map_add, map_smul, map_smul, h, h, smul_zero, smul_zero, add_zero]

/-- On the tensor product of a finitely generated object `V` of `Rep_q(SL₂)` with the vector
representation the quasi-R-matrix sends `v ⊗ w` to `v ⊗ w - (q - q⁻¹) F v ⊗ E w`. -/
theorem quasiR_sl2Vector_right_apply_tmul (V : LusztigRep sl2 k q) [Module.Finite k V.V]
    (v : V.V) (w : Fin 2 → k) :
    quasiR V (sl2Vector k q) [0] (v ⊗ₜ[k] w) =
      v ⊗ₜ[k] w - ((q : k) - ((q⁻¹ : kˣ) : k)) •
        (V.ρ (F sl2.latticeDatum k q 0 1) v ⊗ₜ[k]
          (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 1) w) := by
  have h := quasiR_rankOne_apply_tmul_of_E_eq_zero V (sl2Vector k q) 0 v w
    fun n hn => sl2Vector_E_eq_zero k q 0 hn w
  rw [h]
  have hd : q ^ sl2.cartan.d 0 = q := pow_one q
  rw [hd]

/-- The Weyl module `V(2)` of `SL₂`, an object of `Rep_q(SL₂)`: the free module of rank three
with basis `e_0`, `e_1`, `e_2` of degrees `2`, `0`, `-2`. -/
abbrev sl2WeylTwo : LusztigRep sl2 k q :=
  weyl sl2 k q 2 2 rfl

/-- The basis vector `e_0` of `V(2)` has degree `2`. -/
theorem sl2WeylTwo_single_zero_mem (c : k) :
    (Pi.single 0 c : Fin 3 → k) ∈ (sl2WeylTwo k q).weight 2 := by
  have h := sl2.single_mem_weylDegree k 2 2 0 c
  rwa [Fin.val_zero, zero_smul, sub_zero] at h

/-- The basis vector `e_1` of `V(2)` has degree `0`. -/
theorem sl2WeylTwo_single_one_mem (c : k) :
    (Pi.single 1 c : Fin 3 → k) ∈ (sl2WeylTwo k q).weight 0 :=
  sl2.single_mem_weylDegree k 2 2 1 c

/-- In `V(2)`, `F e_0 = e_1`. -/
theorem sl2WeylTwo_F_single_zero (i : Fin 1) :
    (sl2WeylTwo k q).ρ (F sl2.latticeDatum k q i 1) (Pi.single 0 1) = Pi.single 1 1 := by
  rw [weyl_F_single sl2 k q 2 2 rfl i 1 1 0 rfl]
  change qBinomial (q ^ sl2.cartan.d default) 1 1 • _ = _
  rw [qBinomial_self, one_smul]

end Sl2

end LusztigRep

end QuantumGroup

end
