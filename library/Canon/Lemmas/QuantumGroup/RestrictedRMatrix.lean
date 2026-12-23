/-
The product formula of the restricted quantum group as a case of the product formula in general
data, and its values on highest weight vectors.
-/
import Canon.QuantumGroup.RestrictedBraiding
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.WeightData
import Canon.Lemmas.RootSystem.RankOneWord

/-!
# The product formula of the restricted quantum group: general data, highest weight vectors

`QuantumGroup.RestrictedUq.rMatrixAlong` writes the product formula for the R-matrix with the
operators of two modules of the restricted quantum group.

* It is the product formula `QuantumGroup.rMatrixFormula` in general data, fed with these operators
  (`QuantumGroup.RestrictedUq.rMatrixAlong_eq_rMatrix`), so that the values of the latter apply.
* The weight projection of weight `x` fixes the vectors of weight `x` and kills those of the
  other weights (`weightProj_apply_of_mem`, `weightProj_apply_of_mem_of_ne`).
* On the tensor `v ⊗ u` of a highest weight vector `v` of weight `x` and a vector `u` of weight
  `y` the product formula is the scalar `q^(x, y)`: the divided powers of the root vectors kill
  `v`, and only the diagonal factor is left (`endTensorEnd_rMatrixAlong_apply_tmul`).
* On a highest weight vector `v` of weight `x` the twist is `q^(x, x) K_{2ρ}`
  (`twist_apply_of_highestWeight`).

In the last two statements the module has finitely many weights, the divided powers `E_i^(t)`
vanish on it for large `t`, conjugation by the braid elements along the initial segments of the
word fixes the identity, and the vector `v` is killed by the divided powers `E_r^(t)`, `t ≠ 0`,
of the root vectors of the word.
-/

namespace QuantumGroup

namespace RestrictedUq

open TensorProduct

section GeneralData

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {B : Type*} [CommRing B]
  (s : Bˣ)
variable {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
  (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)
  (σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W)

/-- The product formula along a word is the product formula in general data,
`QuantumGroup.rMatrixFormula`, fed with the values `q^(x, y) = s ^ (D (x, y))` of the diagonal factor, the
parameters `q_i = q ^ d i`, and the divided powers and the weight projections of the two
modules. -/
theorem rMatrixAlong_eq_rMatrix (w : List I) :
    rMatrixAlong C s ρ σ w =
      QuantumGroup.rMatrixFormula (fun x y => ((s ^ C.scaledWeightForm x y : Bˣ) : B))
        (fun i => (s ^ C.index) ^ C.d i)
        (fun i n => ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i n))
        (fun i n => ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i n))
        (weightProj ρ)
        (fun i n => σ (E (RootDatum.rootLattice C) B (s ^ C.index) i n))
        (fun i n => σ (F (RootDatum.rootLattice C) B (s ^ C.index) i n))
        (weightProj σ) w :=
  rfl

variable {C} in
/-- The R-matrix along a reduced word of the longest element is the product formula along that
word. -/
theorem rMatrix_eq_rMatrixAlong {w : List I} (hw : C.IsLongestWord w) :
    rMatrix C s ρ σ w = rMatrixAlong C s ρ σ w :=
  if_pos hw

variable {C} in
/-- For a list that is not a reduced word of the longest element the R-matrix is `0`. -/
theorem rMatrix_of_not_isLongestWord {w : List I} (h : ¬ C.IsLongestWord w) :
    rMatrix C s ρ σ w = 0 :=
  if_neg h

/-- When the index set has at most one element, the R-matrix along the one-letter word is the
product formula: the one-letter word is the only reduced word of the longest element. -/
theorem rMatrix_singleton_eq_rMatrixAlong [Subsingleton I] (i : I) :
    rMatrix C s ρ σ [i] = rMatrixAlong C s ρ σ [i] :=
  rMatrix_eq_rMatrixAlong s ρ σ (C.isLongestWord_singleton i)

end GeneralData

section WeightProj

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
variable {V : Type*} [AddCommGroup V] [Module B V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)

/-- The weight projection of weight `x` fixes the vectors of weight `x`, when the weight space
of `x` is complementary to the span of the others. -/
theorem weightProj_apply_of_mem {x : I → ℤ}
    (hc : IsCompl (weightSpace ρ x) (⨆ y : {y : I → ℤ // y ≠ x}, weightSpace ρ y)) {v : V}
    (hv : v ∈ weightSpace ρ x) : weightProj ρ x v = v := by
  rw [weightProj, dif_pos hc]
  exact Submodule.projection_apply_of_mem_left hc hv

/-- The weight projection of weight `y` kills the vectors of every other weight `x`. -/
theorem weightProj_apply_of_mem_of_ne {x y : I → ℤ} (hxy : x ≠ y) {v : V}
    (hv : v ∈ weightSpace ρ x) : weightProj ρ y v = 0 := by
  rw [weightProj]
  split_ifs with hc
  · exact (Submodule.projection_apply_eq_zero_iff hc).mpr
      (Submodule.mem_iSup_of_mem (⟨x, hxy⟩ : {z : I → ℤ // z ≠ y}) hv)
  · rfl

end WeightProj

section HighestWeight

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {B : Type*} [CommRing B]
  (s : Bˣ)
variable {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
  (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)
  (σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W)

/-- Conjugation by the braid elements along a word sends `0` to `0`. -/
theorem braidConjugate_zero (w : List I) : braidConjugate C s ρ w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have h : braidConjugate C s ρ (i :: w) 0 =
        braidElt (qRoot C s i)
            (fun n => ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i n))
            (fun n => ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i n))
            (coordProj (weightProj ρ) i) * braidConjugate C s ρ w 0 *
          braidElt (qRoot C s i)⁻¹
            (fun n => ρ (F (RootDatum.rootLattice C) B (s ^ C.index) i n))
            (fun n => ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i n))
            (fun n => coordProj (weightProj ρ) i (-n)) := rfl
    rw [h, ih, mul_zero, zero_mul]

variable {ρ σ}

/-- The diagonal factor of the R-matrix multiplies the tensor of a vector of weight `x` and a
vector of weight `y` by the value `χ x y`, for two modules with finitely many weights. -/
theorem endTensorEnd_finsum_weightProj_apply_tmul
    (hfρ : (Function.support (weightProj ρ)).Finite)
    (hfσ : (Function.support (weightProj σ)).Finite) (χ : (I → ℤ) → (I → ℤ) → B)
    {x y : I → ℤ} {v : V} {u : W} (hv : v ∈ weightSpace ρ x)
    (hcv : IsCompl (weightSpace ρ x) (⨆ z : {z : I → ℤ // z ≠ x}, weightSpace ρ z))
    (hu : u ∈ weightSpace σ y)
    (hcu : IsCompl (weightSpace σ y) (⨆ z : {z : I → ℤ // z ≠ y}, weightSpace σ z)) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
        (∑ᶠ z : (I → ℤ) × (I → ℤ), χ z.1 z.2 • (weightProj ρ z.1 ⊗ₜ[B] weightProj σ z.2))
        (v ⊗ₜ[B] u) = χ x y • (v ⊗ₜ[B] u) := by
  have hPv : ∀ a, weightProj ρ a v = if a = x then v else 0 := by
    intro a
    split_ifs with h
    · rw [h]
      exact weightProj_apply_of_mem ρ hcv hv
    · exact weightProj_apply_of_mem_of_ne ρ (Ne.symm h) hv
  have hPu : ∀ b, weightProj σ b u = if b = y then u else 0 := by
    intro b
    split_ifs with h
    · rw [h]
      exact weightProj_apply_of_mem σ hcu hu
    · exact weightProj_apply_of_mem_of_ne σ (Ne.symm h) hu
  rw [WeightData.finsum_prod_eq_sum _ hfρ.toFinset hfσ.toFinset]
  · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul, hPv, hPu,
      TensorProduct.ite_tmul, TensorProduct.tmul_ite, smul_ite, smul_zero, Finset.sum_ite_eq',
      Set.Finite.mem_toFinset, Function.mem_support]
    by_cases hx : weightProj ρ x = 0
    · have hv0 : v = 0 := by
        rw [← weightProj_apply_of_mem ρ hcv hv, hx, LinearMap.zero_apply]
      simp [hv0]
    by_cases hy : weightProj σ y = 0
    · have hu0 : u = 0 := by
        rw [← weightProj_apply_of_mem σ hcu hu, hy, LinearMap.zero_apply]
      simp [hu0]
    simp [hx, hy]
  · rintro a b (h | h)
    · rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
      simp [h]
    · rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
      simp [h]

/-- The factor of one root in the product formula, a sum `∑ c t • X t ⊗ Y t` with `c 0 = 1`,
`X 0 = 1`, `Y 0 = 1` and finitely many terms, fixes the tensor `v ⊗ u` when the `X t`, `t ≠ 0`,
kill `v`. -/
theorem endTensorEnd_finsum_smul_tmul_apply_tmul (c : ℕ → B) (X : ℕ → Module.End B V)
    (Y : ℕ → Module.End B W) (N : ℕ) (hN : ∀ t, N ≤ t → X t = 0) (hc : c 0 = 1) (hX : X 0 = 1)
    (hY : Y 0 = 1) {v : V} (hv : ∀ t, t ≠ 0 → X t v = 0) (u : W) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (∑ᶠ t : ℕ, c t • (X t ⊗ₜ[B] Y t))
      (v ⊗ₜ[B] u) = v ⊗ₜ[B] u := by
  rw [WeightData.finsum_nat_eq_sum_range _ (N + 1)
    (fun t ht => by rw [hN t (by omega), TensorProduct.zero_tmul, smul_zero]),
    map_sum, LinearMap.sum_apply, Finset.sum_eq_single 0]
  · rw [hc, hX, hY, one_smul, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, Module.End.one_apply, Module.End.one_apply]
  · intro t _ ht
    rw [map_smul, LinearMap.smul_apply, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, hv t ht, TensorProduct.zero_tmul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h

/-- The coefficient of the term `t = 0` of a root in the product formula is `1`. -/
theorem coeff_zero (u : Bˣ) :
    ((u ^ (0 * (0 + 1) / 2) : Bˣ) : B) * (1 - ((u ^ (-2 : ℤ) : Bˣ) : B)) ^ 0 * qFactorial u 0 =
      1 := by
  simp [qFactorial]

/-- The product formula on the tensor of a highest weight vector and a weight vector.  Let `ρ`
and `σ` be modules with finitely many weights, on which the divided powers `E_i^(t)` vanish for
large `t`, and let `w` be a word such that conjugation by the braid elements along its initial
segments fixes the identity of both modules.  If `v` has weight `x` in `ρ` and is killed by the
divided powers `E_r^(t)`, `t ≠ 0`, of the root vectors of `w`, and `u` has weight `y` in `σ`,
then the product formula multiplies `v ⊗ u` by `q^(x, y) = s ^ (D (x, y))`. -/
theorem endTensorEnd_rMatrixAlong_apply_tmul
    (hfρ : (Function.support (weightProj ρ)).Finite)
    (hfσ : (Function.support (weightProj σ)).Finite)
    (hN : ∀ i, ∃ N, ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i t) = 0)
    (w : List I) (h1ρ : ∀ r : Fin w.length, braidConjugate C s ρ (w.take r) 1 = 1)
    (h1σ : ∀ r : Fin w.length, braidConjugate C s σ (w.take r) 1 = 1)
    {x y : I → ℤ} {v : V} {u : W} (hv : v ∈ weightSpace ρ x)
    (hcv : IsCompl (weightSpace ρ x) (⨆ z : {z : I → ℤ // z ≠ x}, weightSpace ρ z))
    (hu : u ∈ weightSpace σ y)
    (hcu : IsCompl (weightSpace σ y) (⨆ z : {z : I → ℤ // z ≠ y}, weightSpace σ z))
    (hE : ∀ (r : Fin w.length) (t : ℕ), t ≠ 0 → braidConjugate C s ρ (w.take r)
      (ρ (E (RootDatum.rootLattice C) B (s ^ C.index) (w.get r) t)) v = 0) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (rMatrixAlong C s ρ σ w)
      (v ⊗ₜ[B] u) = ((s ^ C.scaledWeightForm x y : Bˣ) : B) • (v ⊗ₜ[B] u) := by
  have key : ∀ l : List (Module.End B V ⊗[B] Module.End B W),
      (∀ S ∈ l, Module.endTensorEndAlgHom (R := B) (S := B) (A := B) S (v ⊗ₜ[B] u) =
        v ⊗ₜ[B] u) →
      Module.endTensorEndAlgHom (R := B) (S := B) (A := B) l.prod (v ⊗ₜ[B] u) = v ⊗ₜ[B] u := by
    intro l
    induction l with
    | nil => intro _; rw [List.prod_nil, map_one, Module.End.one_apply]
    | cons S l ih =>
      intro h
      rw [List.prod_cons, map_mul, Module.End.mul_apply,
        ih fun T hT => h T (List.mem_cons_of_mem S hT), h S List.mem_cons_self]
  rw [rMatrixAlong, map_mul, Module.End.mul_apply, key,
    endTensorEnd_finsum_weightProj_apply_tmul C s hfρ hfσ
      (fun x y => ((s ^ C.scaledWeightForm x y : Bˣ) : B)) hv hcv hu hcu]
  intro S hS
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).mp hS
  obtain ⟨N, hN'⟩ := hN (w.get r)
  refine endTensorEnd_finsum_smul_tmul_apply_tmul _ _ _ N (fun t ht => ?_) (coeff_zero _) ?_ ?_
    (hE r) u
  · rw [hN' t ht, braidConjugate_zero]
  · rw [E_zero, map_one, h1ρ r]
  · rw [F_zero, map_one, h1σ r]

/-- The element `∑ β α` of a two-tensor `Z (a ⊗ b)` kills every vector that `a` kills. -/
theorem mul'_comm_mul_tmul_apply_eq_zero (Z : Module.End B V ⊗[B] Module.End B V)
    (a b : Module.End B V) {v : V} (hv : a v = 0) :
    LinearMap.mul' B (Module.End B V)
      (TensorProduct.comm B (Module.End B V) (Module.End B V) (Z * (a ⊗ₜ[B] b))) v = 0 := by
  induction Z using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, map_zero, LinearMap.zero_apply]
  | tmul z₁ z₂ =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comm_tmul, LinearMap.mul'_apply,
      Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, hv, map_zero, map_zero,
      map_zero]
  | add Z₁ Z₂ h₁ h₂ => rw [add_mul, map_add, map_add, LinearMap.add_apply, h₁, h₂, add_zero]

/-- Multiplying a two-tensor `Z` on the right by the factor of one root of the product formula,
a sum `∑ c t • X t ⊗ Y t` with `c 0 = 1`, `X 0 = 1`, `Y 0 = 1` and finitely many terms, does not
change the value of `∑ β α` on a vector that the `X t`, `t ≠ 0`, kill. -/
theorem mul'_comm_mul_finsum_apply (Z : Module.End B V ⊗[B] Module.End B V) (c : ℕ → B)
    (X Y : ℕ → Module.End B V) (N : ℕ) (hN : ∀ t, N ≤ t → X t = 0) (hc : c 0 = 1)
    (hX : X 0 = 1) (hY : Y 0 = 1) {v : V} (hv : ∀ t, t ≠ 0 → X t v = 0) :
    LinearMap.mul' B (Module.End B V)
        (TensorProduct.comm B (Module.End B V) (Module.End B V)
          (Z * ∑ᶠ t : ℕ, c t • (X t ⊗ₜ[B] Y t))) v =
      LinearMap.mul' B (Module.End B V)
        (TensorProduct.comm B (Module.End B V) (Module.End B V) Z) v := by
  rw [WeightData.finsum_nat_eq_sum_range _ (N + 1)
    (fun t ht => by rw [hN t (by omega), TensorProduct.zero_tmul, smul_zero]),
    Finset.mul_sum, map_sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single 0]
  · rw [hc, hX, hY, one_smul, ← Algebra.TensorProduct.one_def, mul_one]
  · intro t _ ht
    rw [mul_smul_comm, map_smul, map_smul, LinearMap.smul_apply,
      mul'_comm_mul_tmul_apply_eq_zero Z _ _ (hv t ht), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h

/-- The twist on a highest weight vector.  Let `ρ` be a module with finitely many weights, on
which the divided powers `E_i^(t)` vanish for large `t`, and let `w` be a reduced word of the
longest element such that conjugation by the braid elements along the initial segments of `w`
fixes the identity.  If `v`
has weight `x`, is killed by the divided powers `E_r^(t)`, `t ≠ 0`, of the root vectors of `w`,
and is multiplied by `γ` by `K_{2ρ}`, then the twist multiplies `v` by `q^(x, x) γ`, which is
`q^(x, x + 2ρ)`. -/
theorem twist_apply_of_highestWeight
    (hfρ : (Function.support (weightProj ρ)).Finite)
    (hN : ∀ i, ∃ N, ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice C) B (s ^ C.index) i t) = 0)
    {w : List I} (hw : C.IsLongestWord w)
    (h1 : ∀ r : Fin w.length, braidConjugate C s ρ (w.take r) 1 = 1)
    {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x)
    (hcv : IsCompl (weightSpace ρ x) (⨆ z : {z : I → ℤ // z ≠ x}, weightSpace ρ z))
    (hE : ∀ (r : Fin w.length) (t : ℕ), t ≠ 0 → braidConjugate C s ρ (w.take r)
      (ρ (E (RootDatum.rootLattice C) B (s ^ C.index) (w.get r) t)) v = 0)
    {γ : B} (hg : ρ (K (RootDatum.rootLattice C) B (s ^ C.index) C.twoRho) v = γ • v) :
    twist C s ρ w v = (((s ^ C.scaledWeightForm x x : Bˣ) : B) * γ) • v := by
  have key : ∀ (l : List (Module.End B V ⊗[B] Module.End B V)),
      (∀ S ∈ l, ∀ Z : Module.End B V ⊗[B] Module.End B V,
        LinearMap.mul' B (Module.End B V)
            (TensorProduct.comm B (Module.End B V) (Module.End B V) (Z * S)) v =
          LinearMap.mul' B (Module.End B V)
            (TensorProduct.comm B (Module.End B V) (Module.End B V) Z) v) →
      ∀ Z : Module.End B V ⊗[B] Module.End B V,
        LinearMap.mul' B (Module.End B V)
            (TensorProduct.comm B (Module.End B V) (Module.End B V) (Z * l.prod)) v =
          LinearMap.mul' B (Module.End B V)
            (TensorProduct.comm B (Module.End B V) (Module.End B V) Z) v := by
    intro l
    induction l with
    | nil => intro _ Z; rw [List.prod_nil, mul_one]
    | cons S l ih =>
      intro h Z
      rw [List.prod_cons, ← mul_assoc, ih (fun T hT => h T (List.mem_cons_of_mem S hT)),
        h S List.mem_cons_self]
  have hPv : ∀ a, weightProj ρ a v = if a = x then v else 0 := by
    intro a
    split_ifs with h
    · rw [h]
      exact weightProj_apply_of_mem ρ hcv hv
    · exact weightProj_apply_of_mem_of_ne ρ (Ne.symm h) hv
  rw [twist, rMatrix_eq_rMatrixAlong s ρ ρ hw, rMatrixAlong, ← mul_assoc, key]
  · rw [WeightData.finsum_prod_eq_sum _ hfρ.toFinset hfρ.toFinset]
    · simp only [Finset.mul_sum, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        map_sum, map_smul, TensorProduct.comm_tmul, LinearMap.mul'_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, Module.End.mul_apply, hPv, apply_ite, map_zero, hg, smul_zero]
      by_cases hx : weightProj ρ x = 0
      · have hv0 : v = 0 := by
          rw [← weightProj_apply_of_mem ρ hcv hv, hx, LinearMap.zero_apply]
        simp [hv0]
      simp [hx, smul_smul]
    · rintro a b (h | h)
      · rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
        simp [h]
      · rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
        simp [h]
  · intro S hS Z
    obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).mp hS
    obtain ⟨N, hN'⟩ := hN (w.get r)
    refine mul'_comm_mul_finsum_apply Z _ _ _ N (fun t ht => ?_) (coeff_zero _) ?_ ?_ (hE r)
    · rw [hN' t ht, braidConjugate_zero]
    · rw [E_zero, map_one, h1 r]
    · rw [F_zero, map_one, h1 r]

end HighestWeight

end RestrictedUq

end QuantumGroup
