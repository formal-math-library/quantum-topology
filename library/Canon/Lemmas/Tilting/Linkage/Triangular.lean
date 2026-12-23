/-
The product formula for the R-matrix of the restricted quantum group is triangular for the
weights of the first factor.
-/
import Canon.Lemmas.Tilting.Linkage.BraidConjugateOne
import Canon.Lemmas.Tilting.TypeOneDecomposition
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The R-matrix is triangular

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero, `s` a unit of `k`
(roots of unity included), and `ρ` on `U`, `σ` on `V` finite-dimensional modules of type 1 of
the restricted quantum group at `q = s ^ D`.  The product formula `rMatrixAlong` along a reduced
word `w` is the diagonal factor times, for every position `r` of the word, the sum of the terms
`c_t E_r^(t) ⊗ F_r^(t)`, where `E_r^(t)` raises the weight by `t` times the root of the position
`r`, a non-zero combination of simple roots with coefficients `≥ 0`.  So on `u ⊗ v`, `u` of
weight `a`, all terms but the diagonal one have their first factor in weights strictly above
`a`:

* `QuantumGroup.RestrictedUq.higherPart ρ V a`: the span of the tensors `u' ⊗ v'` with `u'` of
  weight `a + β`, `β` a non-zero combination of simple roots with coefficients `≥ 0`;
* `QuantumGroup.RestrictedUq.endTensorEnd_rMatrixAlong_apply_tmul_sub_mem_higherPart`: for `u`
  of weight `a` and `v` of weight `b`, the vector `R (u ⊗ v) - q^(a, b) u ⊗ v` lies in
  `higherPart ρ V a`.

That the root vectors shift the weights is a hypothesis of these statements (`hE`).
-/

universe u

namespace QuantumGroup.RestrictedUq

open TensorProduct

section Higher

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {U : Type*} [AddCommGroup U] [Module k U]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k U)
  (V : Type*) [AddCommGroup V] [Module k V]

/-- The part of `U ⊗ V` strictly above the weight `a` in the first factor: the span of the
tensors `u ⊗ v` with `u` of weight `a + β`, where `β` is a non-zero combination of simple roots
with coefficients `≥ 0` (given by its coefficients). -/
def higherPart (a : I → ℤ) : Submodule k (U ⊗[k] V) :=
  Submodule.span k {z | ∃ (β : I → ℤ) (u : U) (v : V), 0 ≤ β ∧ β ≠ 0 ∧
    u ∈ weightSpace ρ (a + C.toWeight β) ∧ u ⊗ₜ[k] v = z}

variable {ρ V}

/-- A tensor whose first factor has a weight strictly above `a` lies in the higher part. -/
theorem tmul_mem_higherPart {a β : I → ℤ} (hβ : 0 ≤ β) (hβ0 : β ≠ 0) {u : U}
    (hu : u ∈ weightSpace ρ (a + C.toWeight β)) (v : V) : u ⊗ₜ[k] v ∈ higherPart ρ V a :=
  Submodule.subset_span ⟨β, u, v, hβ, hβ0, hu, rfl⟩

/-- The tensor of an operator that raises the weights by a combination of simple roots with
coefficients `≥ 0` and any operator preserves the higher part. -/
theorem map_mem_higherPart {a β₀ : I → ℤ} (hβ₀ : 0 ≤ β₀) {X : Module.End k U}
    (hX : ∀ (x : I → ℤ) (u : U), u ∈ weightSpace ρ x → X u ∈ weightSpace ρ (x + C.toWeight β₀))
    (Y : Module.End k V) {z : U ⊗[k] V} (hz : z ∈ higherPart ρ V a) :
    TensorProduct.map X Y z ∈ higherPart ρ V a := by
  have h : higherPart ρ V a ≤ (higherPart ρ V a).comap (TensorProduct.map X Y) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨β, u, v, hβ, hβ0, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, TensorProduct.map_tmul]
    refine tmul_mem_higherPart (β := β + β₀) (add_nonneg hβ hβ₀)
      (fun h0 => hβ0 ((add_eq_zero_iff_of_nonneg hβ hβ₀).1 h0).1) ?_ _
    have h1 := hX _ u hu
    rwa [add_assoc, ← C.toWeight_add] at h1
  exact h hz

/-- An endomorphism of `U ⊗ V` is unitriangular above the weight `a` of the first factor: it
preserves the part strictly above `a` and is the identity on the tensors `u ⊗ v`, `u` of weight
`a`, up to that part. -/
structure IsUnitriangularAbove
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k U) (a : I → ℤ)
    (T : Module.End k (U ⊗[k] V)) : Prop where
  /-- The part strictly above `a` is preserved. -/
  map_mem : ∀ z ∈ higherPart ρ V a, T z ∈ higherPart ρ V a
  /-- On the weight `a` the endomorphism is the identity, up to the part strictly above. -/
  sub_mem : ∀ u ∈ weightSpace ρ a, ∀ v : V, T (u ⊗ₜ[k] v) - u ⊗ₜ[k] v ∈ higherPart ρ V a

/-- The identity is unitriangular. -/
theorem isUnitriangularAbove_one (a : I → ℤ) :
    IsUnitriangularAbove ρ a (1 : Module.End k (U ⊗[k] V)) :=
  ⟨fun _ hz => hz, fun u _ v => by
    rw [Module.End.one_apply, sub_self]
    exact Submodule.zero_mem _⟩

/-- The composite of two unitriangular endomorphisms is unitriangular. -/
theorem IsUnitriangularAbove.mul {a : I → ℤ} {T T' : Module.End k (U ⊗[k] V)}
    (h : IsUnitriangularAbove ρ a T) (h' : IsUnitriangularAbove ρ a T') :
    IsUnitriangularAbove ρ a (T * T') := by
  refine ⟨fun z hz => h.map_mem _ (h'.map_mem z hz), fun u hu v => ?_⟩
  have h1 : (T * T') (u ⊗ₜ[k] v) - u ⊗ₜ[k] v =
      T (T' (u ⊗ₜ[k] v) - u ⊗ₜ[k] v) + (T (u ⊗ₜ[k] v) - u ⊗ₜ[k] v) := by
    rw [Module.End.mul_apply, map_sub]
    abel
  rw [h1]
  exact Submodule.add_mem _ (h.map_mem _ (h'.sub_mem u hu v)) (h.sub_mem u hu v)

/-- The action of a product of elements of `End U ⊗ End V` that act by unitriangular
endomorphisms is unitriangular. -/
theorem isUnitriangularAbove_list_prod {a : I → ℤ}
    (l : List (Module.End k U ⊗[k] Module.End k V))
    (hl : ∀ S ∈ l, IsUnitriangularAbove ρ a
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) S)) :
    IsUnitriangularAbove ρ a (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) l.prod) := by
  induction l with
  | nil =>
    rw [List.prod_nil, map_one]
    exact isUnitriangularAbove_one a
  | cons S l ih =>
    rw [List.prod_cons, map_mul]
    exact (hl S List.mem_cons_self).mul (ih fun T hT => hl T (List.mem_cons_of_mem S hT))

/-- The factor of one root in the product formula, a sum `∑ c t • X t ⊗ Y t` with `c 0 = 1`,
`X 0 = 1`, `Y 0 = 1` and finitely many terms, acts by a unitriangular endomorphism when `X t`
raises the weights by `t β`, for a non-zero combination `β` of simple roots with coefficients
`≥ 0`. -/
theorem isUnitriangularAbove_finsum_smul_tmul (a : I → ℤ) (c : ℕ → k) (X : ℕ → Module.End k U)
    (Y : ℕ → Module.End k V) (N : ℕ) (hN : ∀ t, N ≤ t → X t = 0) (hc : c 0 = 1) (hX0 : X 0 = 1)
    (hY0 : Y 0 = 1) {β : I → ℤ} (hβ : 0 ≤ β) (hβ0 : β ≠ 0)
    (hX : ∀ (t : ℕ) (x : I → ℤ) (u : U), u ∈ weightSpace ρ x →
      X t u ∈ weightSpace ρ (x + t • C.toWeight β)) :
    IsUnitriangularAbove ρ a (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (∑ᶠ t : ℕ, c t • (X t ⊗ₜ[k] Y t))) := by
  have hsum : ∑ᶠ t : ℕ, c t • (X t ⊗ₜ[k] Y t) =
      ∑ t ∈ Finset.range (N + 1), c t • (X t ⊗ₜ[k] Y t) :=
    WeightData.finsum_nat_eq_sum_range _ (N + 1)
      (fun t ht => by rw [hN t (by omega), TensorProduct.zero_tmul, smul_zero])
  have hshift : ∀ (t : ℕ) (x : I → ℤ) (u : U), u ∈ weightSpace ρ x →
      X t u ∈ weightSpace ρ (x + C.toWeight (t • β)) := by
    intro t x u hu
    have h1 := hX t x u hu
    rwa [← natCast_zsmul, ← C.toWeight_smul, natCast_zsmul] at h1
  have happly : ∀ z : U ⊗[k] V,
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (∑ t ∈ Finset.range (N + 1), c t • (X t ⊗ₜ[k] Y t)) z =
        ∑ t ∈ Finset.range (N + 1), c t • TensorProduct.map (X t) (Y t) z := by
    intro z
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, LinearMap.smul_apply, Module.endTensorEndAlgHom_apply]
    rfl
  rw [hsum]
  refine ⟨fun z hz => ?_, fun u hu v => ?_⟩
  · rw [happly]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
      (map_mem_higherPart (nsmul_nonneg hβ t) (hshift t) (Y t) hz)
  · rw [happly, Finset.sum_range_succ', hc, hX0, hY0, one_smul, TensorProduct.map_tmul,
      Module.End.one_apply, Module.End.one_apply, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
    rw [TensorProduct.map_tmul]
    refine tmul_mem_higherPart (β := (t + 1) • β) (nsmul_nonneg hβ _) ?_
      (hshift (t + 1) a u hu) _
    intro h0
    exact hβ0 ((smul_eq_zero_iff_right (Nat.succ_ne_zero t)).1 h0)

end Higher

section Triangular

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [Algebra ℚ k] {s : kˣ} {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}

/-- The product over the positions of a reduced word, in the product formula for the R-matrix
of two finite-dimensional modules of type 1, acts by an endomorphism that is unitriangular
above every weight of the first module, when the root vectors `E_r^(t)` raise the weights by
`t` times the root of the position `r`. -/
theorem isUnitriangularAbove_prod_ofFn [Module.Finite k U] [Module.Finite k V]
    (hC : C.IsFiniteType) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {w : List I}
    (hw : C.IsReducedWord w)
    (hE : ∀ (r : Fin w.length) (t : ℕ) (x : I → ℤ) (u : U), u ∈ weightSpace ρ x →
      braidConjugate C s ρ (w.take r)
          (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) (w.get r) t)) u ∈
        weightSpace ρ (x + t • C.toWeight (C.wordRoot w r)))
    (a : I → ℤ) :
    IsUnitriangularAbove ρ a (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (List.ofFn fun r : Fin w.length =>
        ∑ᶠ t : ℕ, (((qRoot C s (w.get r) ^ (t * (t + 1) / 2) : kˣ) : k) *
            (1 - ((qRoot C s (w.get r) ^ (-2 : ℤ) : kˣ) : k)) ^ t *
            qFactorial (qRoot C s (w.get r)) t) •
          (braidConjugate C s ρ (w.take r)
              (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) (w.get r) t)) ⊗ₜ[k]
            braidConjugate C s σ (w.take r)
              (σ (F (RootDatum.rootLattice C) k (s ^ C.index) (w.get r) t)))).prod) := by
  refine isUnitriangularAbove_list_prod _ fun S hS => ?_
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).mp hS
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero_of_fintype
  refine isUnitriangularAbove_finsum_smul_tmul a _ _ _ N (fun t ht => ?_) (coeff_zero _) ?_ ?_
    (β := C.wordRoot w r) (fun i => (CartanDatum.IsReducedWord.wordRoot_nonneg C hw r) i)
    (fun h0 => ?_) (hE r)
  · rw [(hN (w.get r) t ht).1, braidConjugate_zero]
  · rw [E_zero, map_one, braidConjugate_one hC hρ]
  · rw [F_zero, map_one, braidConjugate_one hC hσ]
  · exact C.wordRoot_ne_zero w r (DFunLike.coe_injective h0)

/-- **The R-matrix is triangular.**  For finite-dimensional modules `ρ`, `σ` of type 1, a
reduced word `w`, a vector `u` of weight `a` of `ρ` and a vector `v` of weight `b` of `σ`, the
product formula along `w` sends `u ⊗ v` to `q^(a, b) u ⊗ v` up to tensors whose first factor
has a weight strictly above `a`. -/
theorem endTensorEnd_rMatrixAlong_apply_tmul_sub_mem_higherPart [Module.Finite k U]
    [Module.Finite k V] (hC : C.IsFiniteType) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
    {w : List I} (hw : C.IsReducedWord w)
    (hE : ∀ (r : Fin w.length) (t : ℕ) (x : I → ℤ) (u : U), u ∈ weightSpace ρ x →
      braidConjugate C s ρ (w.take r)
          (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) (w.get r) t)) u ∈
        weightSpace ρ (x + t • C.toWeight (C.wordRoot w r)))
    {a b : I → ℤ} {u : U} {v : V} (hu : u ∈ weightSpace ρ a) (hv : v ∈ weightSpace σ b) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (rMatrixAlong C s ρ σ w)
        (u ⊗ₜ[k] v) - ((s ^ C.scaledWeightForm a b : kˣ) : k) • (u ⊗ₜ[k] v) ∈
      higherPart ρ V a := by
  classical
  have hfρ : (Function.support (weightProj ρ)).Finite := finite_support_weightProj
  have hfσ : (Function.support (weightProj σ)).Finite := finite_support_weightProj
  have key := isUnitriangularAbove_prod_ofFn hC hρ hσ hw hE a
  -- the diagonal factor preserves the higher part
  have hD : ∀ z ∈ higherPart ρ V a,
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (∑ᶠ x : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm x.1 x.2 : kˣ) : k) •
          (weightProj ρ x.1 ⊗ₜ[k] weightProj σ x.2)) z ∈ higherPart ρ V a := by
    intro z hz
    refine finsum_induction
      (fun Z : Module.End k U ⊗[k] Module.End k V =>
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Z z ∈ higherPart ρ V a) ?_ ?_ ?_
    · rw [map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · intro Z Z' hZ hZ'
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ hZ hZ'
    · intro x
      rw [map_smul, LinearMap.smul_apply, Module.endTensorEndAlgHom_apply]
      refine Submodule.smul_mem _ _ (map_mem_higherPart (β₀ := 0) le_rfl (fun y u' hu' => ?_)
        _ hz)
      rw [C.toWeight_zero, add_zero, hρ.weightProj_apply_eq_ite hu']
      split_ifs
      · exact hu'
      · exact Submodule.zero_mem _
  have h1 : Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (rMatrixAlong C s ρ σ w)
        (u ⊗ₜ[k] v) - ((s ^ C.scaledWeightForm a b : kˣ) : k) • (u ⊗ₜ[k] v) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (∑ᶠ x : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm x.1 x.2 : kˣ) : k) •
          (weightProj ρ x.1 ⊗ₜ[k] weightProj σ x.2))
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (List.ofFn fun r : Fin w.length =>
            ∑ᶠ t : ℕ, (((qRoot C s (w.get r) ^ (t * (t + 1) / 2) : kˣ) : k) *
                (1 - ((qRoot C s (w.get r) ^ (-2 : ℤ) : kˣ) : k)) ^ t *
                qFactorial (qRoot C s (w.get r)) t) •
              (braidConjugate C s ρ (w.take r)
                  (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) (w.get r) t)) ⊗ₜ[k]
                braidConjugate C s σ (w.take r)
                  (σ (F (RootDatum.rootLattice C) k (s ^ C.index) (w.get r) t)))).prod
          (u ⊗ₜ[k] v) - u ⊗ₜ[k] v) := by
    rw [map_sub, endTensorEnd_finsum_weightProj_apply_tmul C s hfρ hfσ
      (fun x y => ((s ^ C.scaledWeightForm x y : kˣ) : k)) hu (hρ.isCompl_weightSpace a) hv
      (hσ.isCompl_weightSpace b), rMatrixAlong, map_mul, Module.End.mul_apply]
  rw [h1]
  exact hD _ (key.sub_mem u hu v)

end Triangular

end QuantumGroup.RestrictedUq
