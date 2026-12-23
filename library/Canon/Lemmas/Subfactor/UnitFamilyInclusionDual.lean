import Canon.Lemmas.Subfactor.UnitFamilyInclusion
import Canon.Lemmas.Subfactor.TensorPowerBasis
import Canon.Lemmas.Subfactor.AmplifiedInclusionDual
import Canon.Subfactor.PrincipalGraph
import Canon.Lemmas.Subfactor.FiniteGenerators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.Perm.Sign

/-!
# The dual principal graph of an inclusion of the form `N ⊆ ⊕ N u g`

Let `N` be a subalgebra of a complex algebra `M` and `u` a family of units of `M` that normalise
`N`, indexed by a finite group `G`, with `M` the direct sum of the left `N`-modules `N u g` and
`u g u k` in `N u (g k)`, as for the crossed product of `N` by a finite group of automorphisms.
When `N` is a simple ring with trivial centraliser in `M`, this file finds the irreducible
`M`-`M` and `M`-`N` sub-bimodules of the tensor powers `M ⊗_N ⋯ ⊗_N M`.

The elements `u g⁻¹ ⊗ u g` of `M ⊗_N M` commute with `N` and form a basis of `M ⊗_N M` as a
left module over `M`, on which `u k` acts on the right by a translation of the index. So the
`M`-`M` sub-bimodules of `M ⊗_N M` are given by the spaces `W` of functions on `G` that are
invariant under the translations on the right: the sub-bimodule is irreducible when `W` is, two
of them are isomorphic only when the two spaces are isomorphic representations of `G`, and the
maps of `M`-`N` bimodules from the sub-bimodule to `M` form a space of the dimension of `W`.
Every irreducible `M`-`M` sub-bimodule of a tensor power is isomorphic to one of these, and
every irreducible `M`-`N` sub-bimodule is isomorphic to `M`.

## Main results

* `Subfactor.unitCoord`: the coordinates of `M ⊗_N M` over the elements `u g⁻¹ ⊗ u g`.
* `Subfactor.centralSum`, `Subfactor.exists_eq_centralSum`: the elements of `M ⊗_N M` that
  commute with `N` are the combinations `∑ c g • (u g⁻¹ ⊗ u g)` with scalars `c g`.
* `Subfactor.centralSpan`, `Subfactor.mem_centralSpan_iff`: the `M`-`M` sub-bimodule of
  `M ⊗_N M` given by a space of functions on `G`.
* `Subfactor.isSimpleModule_centralSpan`: it is irreducible when the space is.
* `Subfactor.finrank_linearMap_centralSpan_top`: the dimension of the space of maps of `M`-`N`
  bimodules to `M`.
* `Subfactor.exists_linearMap_of_linearEquiv_centralSpan`: isomorphic sub-bimodules come from
  isomorphic representations.
* `Subfactor.exists_linearEquiv_centralSpan_of_isSimpleModule`: the irreducible `M`-`M`
  sub-bimodules of the tensor powers.
* `Subfactor.isDualPrincipalGraph_of_unitFamily`: the dual principal graph, from a complete
  family of irreducible representations inside the functions on `G`.
* `Subfactor.permThreeRep`: the irreducible representations of the symmetric group on three
  letters, inside the functions on the group.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite TensorPowerSucc

universe u v

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- Multiplication on both sides of the class of `x ⊗ y`. -/
theorem TensorPowerSucc.tmul_smul_pair (a b x y : M) :
    (a ⊗ₜ[ℂ] op b) • pair N x y = pair N (a * x) (y * b) := by
  rw [pair_apply, tmul_smul_mk_tprod, pair_apply]
  congr 2
  ext i
  fin_cases i <;> simp

section Coordinates

variable {G : Type*} [Fintype G] (u : G → Mˣ)

/-- When `M` is the direct sum of the left `N`-modules `N u g`, every element of `M` is in
exactly one way a combination of the `u g` with coefficients in `N`. -/
theorem existsUnique_sum_mul_unit
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hind : ∀ a : G → M, (∀ g, a g ∈ N) → ∑ g, a g * ↑(u g) = 0 → ∀ g, a g = 0) (y : M) :
    ∃! n : G → N, y = ∑ g, (n g : M) * ↑(u g) := by
  obtain ⟨a, ha, hy⟩ := hdec y
  refine ⟨fun g => ⟨a g, ha g⟩, hy, fun n hn => funext fun g => Subtype.ext ?_⟩
  have h0 := hind (fun g => (n g : M) - a g) (fun g => N.sub_mem (n g).2 (ha g)) (by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← hn, ← hy, sub_self])
  exact sub_eq_zero.1 (h0 g)

variable [DecidableEq G] (h : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * ↑(u g))

/-- The coordinates of `M ⊗_N M` over the elements `u g⁻¹ ⊗ u g`, when `M` is the direct sum of
the left `N`-modules `N u g`: every element of `M ⊗_N M` is `∑ x g (u g⁻¹ ⊗ u g)` for exactly
one family `x` of elements of `M`. -/
noncomputable def unitCoord : TensorPowerSucc N 1 ≃ₗ[ℂ] (G → M) :=
  (basisEquiv N (fun g => (↑(u g) : M)) (coordMap N _ h) (coordMap_mem N _ h)
    (coordMap_mul N _ h) (sum_coordMap_mul N _ h) (coordMap_apply_self N _ h)).trans
    (LinearEquiv.piCongrRight fun g => (u g).mulRightLinearEquiv ℂ)

/-- The coordinates of the class of `x ⊗ y`. -/
theorem unitCoord_pair (x y : M) (g : G) :
    unitCoord u h (pair N x y) g =
      x * coordMap N (fun g => (↑(u g) : M)) h g y * ↑(u g) := by
  show (basisEquiv N (fun g => (↑(u g) : M)) (coordMap N _ h) (coordMap_mem N _ h)
    (coordMap_mul N _ h) (sum_coordMap_mul N _ h) (coordMap_apply_self N _ h) (pair N x y)) g *
      ↑(u g) = _
  rw [basisEquiv_pair]

/-- The coordinates respect the left multiplication by `M`. -/
theorem unitCoord_tmul_one_smul (a : M) (z : TensorPowerSucc N 1) (g : G) :
    unitCoord u h ((a ⊗ₜ[ℂ] op (1 : M)) • z) g = a * unitCoord u h z g := by
  show (basisEquiv N (fun g => (↑(u g) : M)) (coordMap N _ h) (coordMap_mem N _ h)
    (coordMap_mul N _ h) (sum_coordMap_mul N _ h) (coordMap_apply_self N _ h)
      ((a ⊗ₜ[ℂ] op (1 : M)) • z)) g * ↑(u g) = a * ((basisEquiv N (fun g => (↑(u g) : M))
        (coordMap N _ h) (coordMap_mem N _ h) (coordMap_mul N _ h) (sum_coordMap_mul N _ h)
        (coordMap_apply_self N _ h) z) g * ↑(u g))
  rw [basisEquiv_tmul_one_smul, mul_assoc]

omit [DecidableEq G] in
/-- The coordinates of a product `y b`, when `u g * b` lies in `N u (σ g)` for a permutation
`σ` of the index set. -/
theorem coordMap_mul_right (b : M) (σ : G ≃ G)
    (hb : ∀ g, (↑(u g) : M) * b * ↑(u (σ g))⁻¹ ∈ N) (y : M) (g : G) :
    coordMap N (fun g => (↑(u g) : M)) h (σ g) (y * b) =
      coordMap N (fun g => (↑(u g) : M)) h g y * (↑(u g) * b * ↑(u (σ g))⁻¹) := by
  have e : y * b = ∑ j, ((⟨coordMap N (fun g => (↑(u g) : M)) h (σ.symm j) y *
      (↑(u (σ.symm j)) * b * ↑(u (σ (σ.symm j)))⁻¹),
        N.mul_mem (coordMap_mem N _ h _ _) (hb _)⟩ : N) : M) * ↑(u j) := by
    conv_lhs => rw [← sum_coordMap_mul N (fun g => (↑(u g) : M)) h y]
    rw [Finset.sum_mul]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (Equiv.sum_comp σ _)
    simp only [Equiv.symm_apply_apply, mul_assoc, Units.inv_mul, mul_one]
  conv_lhs => rw [e]
  rw [coordMap_sum]
  simp only [Equiv.symm_apply_apply]

/-- The coordinates and the right multiplication by an element `b` of `M`, when `u g * b` lies
in `N u (σ g)` for a permutation `σ` of the index set. -/
theorem unitCoord_one_tmul_smul (b : M) (σ : G ≃ G)
    (hb : ∀ g, (↑(u g) : M) * b * ↑(u (σ g))⁻¹ ∈ N) (z : TensorPowerSucc N 1) (g : G) :
    unitCoord u h (((1 : M) ⊗ₜ[ℂ] op b) • z) (σ g) = unitCoord u h z g * b := by
  induction z using induction_pair with
  | pair x y =>
    rw [tmul_smul_pair, one_mul, unitCoord_pair, unitCoord_pair, coordMap_mul_right u h b σ hb]
    simp only [mul_assoc, Units.inv_mul, mul_one]
  | add s t hs ht => rw [smul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hs, ht, add_mul]

/-- The coordinates respect the right multiplication by `N`. -/
theorem unitCoord_one_tmul_smul_of_mem (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    {n : M} (hn : n ∈ N) (z : TensorPowerSucc N 1) (g : G) :
    unitCoord u h (((1 : M) ⊗ₜ[ℂ] op n) • z) g = unitCoord u h z g * n :=
  unitCoord_one_tmul_smul u h n (Equiv.refl G) (fun g => hu g n hn) z g

/-- The coordinates of `u g⁻¹ ⊗ u g`. -/
theorem unitCoord_pair_unit (g k : G) :
    unitCoord u h (pair N ↑(u g)⁻¹ ↑(u g)) k = if k = g then 1 else 0 := by
  rw [unitCoord_pair, coordMap_apply_self]
  by_cases hk : k = g
  · subst hk
    simp
  · simp [hk]

end Coordinates

section Central

variable {G : Type*} [Fintype G] (N) (u : G → Mˣ)

/-- The element `∑ c g • (u g⁻¹ ⊗ u g)` of `M ⊗_N M`, for a family `c` of scalars. When the units
`u g` normalise `N`, it commutes with `N`. -/
noncomputable def centralSum : (G → ℂ) →ₗ[ℂ] TensorPowerSucc N 1 :=
  ∑ g, (LinearMap.proj g : (G → ℂ) →ₗ[ℂ] ℂ).smulRight (pair N (↑(u g)⁻¹ : M) ↑(u g))

/-- The value of `centralSum`. -/
theorem centralSum_apply (c : G → ℂ) :
    centralSum N u c = ∑ g, c g • pair N (↑(u g)⁻¹ : M) ↑(u g) := by
  simp [centralSum, LinearMap.sum_apply]

variable {N}

/-- For a unit `v` and an element `n` with `v n v⁻¹` in `N`, the element `n` commutes with
`v⁻¹ ⊗ v` in `M ⊗_N M`. -/
theorem TensorPowerSucc.tmul_one_smul_pair_unit (v : Mˣ) {n : M} (hv : (↑v : M) * n * ↑v⁻¹ ∈ N) :
    (n ⊗ₜ[ℂ] op (1 : M)) • pair N (↑v⁻¹ : M) ↑v = ((1 : M) ⊗ₜ[ℂ] op n) • pair N (↑v⁻¹ : M) ↑v := by
  rw [tmul_smul_pair, tmul_smul_pair, mul_one, one_mul]
  have h1 := pair_mul N (↑v⁻¹ : M) ↑v ⟨↑v * n * ↑v⁻¹, hv⟩
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] at h1
  exact h1

/-- When the units `u g` normalise `N`, the elements `∑ c g • (u g⁻¹ ⊗ u g)` of `M ⊗_N M` commute
with `N`. -/
theorem tmul_one_smul_centralSum (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N) {n : M}
    (hn : n ∈ N) (c : G → ℂ) :
    (n ⊗ₜ[ℂ] op (1 : M)) • centralSum N u c = ((1 : M) ⊗ₜ[ℂ] op n) • centralSum N u c := by
  rw [centralSum_apply, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [smul_comm, tmul_one_smul_pair_unit (u g) (hu g n hn), smul_comm]

variable [DecidableEq G] (h : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * ↑(u g))

/-- The coordinates of `∑ c g • (u g⁻¹ ⊗ u g)` are the scalars `c g`. -/
theorem unitCoord_centralSum (c : G → ℂ) (g : G) :
    unitCoord u h (centralSum N u c) g = c g • (1 : M) := by
  rw [centralSum_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single g]
  · rw [map_smul, Pi.smul_apply, unitCoord_pair_unit, if_pos rfl]
  · intro k _ hk
    rw [map_smul, Pi.smul_apply, unitCoord_pair_unit, if_neg (Ne.symm hk), smul_zero]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

include h in
/-- The elements `∑ c g • (u g⁻¹ ⊗ u g)` determine the scalars `c g`. -/
theorem centralSum_injective [Nontrivial M] : Function.Injective (centralSum N u) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  funext g
  have h1 := unitCoord_centralSum u h c g
  rw [hc, map_zero, Pi.zero_apply] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_right one_ne_zero

include h in
/-- If the centraliser of `N` in `M` is trivial, the elements of `M ⊗_N M` that commute with `N`
are the elements `∑ c g • (u g⁻¹ ⊗ u g)`. -/
theorem exists_eq_centralSum (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))
    {z : TensorPowerSucc N 1}
    (hz : ∀ n ∈ N, (n ⊗ₜ[ℂ] op (1 : M)) • z = ((1 : M) ⊗ₜ[ℂ] op n) • z) :
    ∃ c : G → ℂ, z = centralSum N u c := by
  have key : ∀ g, ∃ c : ℂ, unitCoord u h z g = c • (1 : M) := fun g =>
    hcent _ fun n hn => by
      rw [← unitCoord_one_tmul_smul_of_mem u h hu hn, ← hz n hn, unitCoord_tmul_one_smul]
  choose c hc using key
  refine ⟨c, (unitCoord u h).injective (funext fun g => ?_)⟩
  rw [hc, unitCoord_centralSum]

end Central

section Group

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (u : G → Mˣ)
  (h : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * ↑(u g))
  (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N)

include hmul in
/-- The coordinates and the right multiplication by the units: `u g⁻¹ ⊗ u g u k` is
`u k (u (g k)⁻¹ ⊗ u (g k))`. -/
theorem unitCoord_one_tmul_unit_smul (k : G) (z : TensorPowerSucc N 1) (g : G) :
    unitCoord u h (((1 : M) ⊗ₜ[ℂ] op (↑(u k) : M)) • z) (g * k) =
      unitCoord u h z g * ↑(u k) :=
  unitCoord_one_tmul_smul u h (↑(u k)) (Equiv.mulRight k) (fun g => hmul g k) z g

include h hmul in
/-- Conjugation by a unit `u k` translates the scalars of `∑ c g • (u g⁻¹ ⊗ u g)`. -/
theorem unit_inv_tmul_unit_smul_centralSum (k : G) (c : G → ℂ) :
    ((↑(u k)⁻¹ : M) ⊗ₜ[ℂ] op (↑(u k) : M)) • centralSum N u c =
      centralSum N u fun g => c (g * k⁻¹) := by
  refine (unitCoord u h).injective (funext fun g => ?_)
  have e1 : (↑(u k)⁻¹ : M) ⊗ₜ[ℂ] op (↑(u k) : M) =
      ((↑(u k)⁻¹ : M) ⊗ₜ[ℂ] op (1 : M)) * ((1 : M) ⊗ₜ[ℂ] op (↑(u k) : M)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, op_one, one_mul]
  have e2 := unitCoord_one_tmul_unit_smul u h hmul k (centralSum N u c) (g * k⁻¹)
  rw [inv_mul_cancel_right] at e2
  rw [e1, mul_smul, unitCoord_tmul_one_smul, e2, unitCoord_centralSum, unitCoord_centralSum,
    smul_mul_assoc, one_mul, mul_smul_comm, Units.inv_mul]

end Group

section Span

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (N) (u : G → Mˣ)

/-- The `M`-`M` sub-bimodule of `M ⊗_N M` generated by the elements `∑ c g • (u g⁻¹ ⊗ u g)` with
`c` in a space `W` of families of scalars. -/
noncomputable def centralSpan (W : Submodule ℂ (G → ℂ)) :
    Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N 1) :=
  Submodule.span _ (centralSum N u '' W)

variable {N}
variable (h : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * ↑(u g))

omit [Group G] in
/-- A combination of the coordinates and the left multiplication by `M`. -/
theorem sum_smul_unitCoord_tmul_one_smul (ψ : G → ℂ) (a : M) (z : TensorPowerSucc N 1) :
    ∑ g, ψ g • unitCoord u h ((a ⊗ₜ[ℂ] op (1 : M)) • z) g = a * ∑ g, ψ g • unitCoord u h z g := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [unitCoord_tmul_one_smul, mul_smul_comm]

omit [Group G] in
/-- A combination of the coordinates and the right multiplication by `N`. -/
theorem sum_smul_unitCoord_one_tmul_smul (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (ψ : G → ℂ) {n : M} (hn : n ∈ N) (z : TensorPowerSucc N 1) :
    ∑ g, ψ g • unitCoord u h (((1 : M) ⊗ₜ[ℂ] op n) • z) g =
      (∑ g, ψ g • unitCoord u h z g) * n := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [unitCoord_one_tmul_smul_of_mem u h hu hn, smul_mul_assoc]

/-- A combination of the coordinates and the right multiplication by a unit `u k`. -/
theorem sum_smul_unitCoord_one_tmul_unit_smul
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) (ψ : G → ℂ) (k : G)
    (z : TensorPowerSucc N 1) :
    ∑ g, ψ g • unitCoord u h (((1 : M) ⊗ₜ[ℂ] op (↑(u k) : M)) • z) g =
      (∑ g, ψ (g * k) • unitCoord u h z g) * ↑(u k) := by
  rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulRight k)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Equiv.coe_mulRight, unitCoord_one_tmul_unit_smul u h hmul, smul_mul_assoc]

omit [DecidableEq G] in
/-- The scalars `ψ (g k)` are orthogonal to a space of families that is invariant under the
translations on the right, when the scalars `ψ g` are. -/
theorem sum_mul_eq_zero_of_invariant {W : Submodule ℂ (G → ℂ)}
    (hW : ∀ c ∈ W, ∀ k : G, (fun g => c (g * k)) ∈ W) {ψ : G → ℂ}
    (hψ : ∀ c ∈ W, ∑ g, ψ g * c g = 0) (k : G) {c : G → ℂ} (hc : c ∈ W) :
    ∑ g, ψ (g * k) * c g = 0 := by
  have h1 := hψ _ (hW c hc k⁻¹)
  rw [← Equiv.sum_comp (Equiv.mulRight k)] at h1
  simpa only [Equiv.coe_mulRight, mul_inv_cancel_right] using h1

include h in
/-- The coordinates of the elements of the sub-bimodule `centralSpan N u W`, for a space `W` of
families of scalars that is invariant under the translations on the right: every combination of
the coordinates with scalars orthogonal to `W` vanishes. -/
theorem sum_smul_unitCoord_eq_zero (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) {W : Submodule ℂ (G → ℂ)}
    (hW : ∀ c ∈ W, ∀ k : G, (fun g => c (g * k)) ∈ W) {z : TensorPowerSucc N 1}
    (hz : z ∈ centralSpan N u W) (ψ : G → ℂ) (hψ : ∀ c ∈ W, ∑ g, ψ g * c g = 0) :
    ∑ g, ψ g • unitCoord u h z g = 0 := by
  induction hz using Submodule.span_induction generalizing ψ with
  | mem z hz =>
    obtain ⟨c, hc, rfl⟩ := hz
    simp only [unitCoord_centralSum, smul_smul]
    rw [← Finset.sum_smul, hψ c hc, zero_smul]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    rw [hx ψ hψ, hy ψ hψ, add_zero]
  | smul e z _ hz =>
    induction e using TensorProduct.induction_on with
    | zero =>
      have h0 : (0 : ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • z = 0 :=
        zero_smul (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) z
      rw [h0]
      simp
    | tmul a b =>
      obtain ⟨n, hn, hb⟩ := hdec ((unop b : (⊤ : Subalgebra ℂ M)) : M)
      have e1 : (a ⊗ₜ[ℂ] b : ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • z =
          ∑ k, ((a : M) ⊗ₜ[ℂ] op (1 : M)) • ((1 : M) ⊗ₜ[ℂ] op (↑(u k) : M)) •
            ((1 : M) ⊗ₜ[ℂ] op (n k)) • z := by
        have e2 : (a ⊗ₜ[ℂ] b : ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • z =
            ((a : M) ⊗ₜ[ℂ] op ((unop b : (⊤ : Subalgebra ℂ M)) : M)) • z := rfl
        rw [e2, hb, Finset.op_sum, TensorProduct.tmul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, smul_smul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, op_one, one_mul, ← op_mul]
      rw [e1]
      simp only [map_sum, Finset.sum_apply, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.smul_sum] at *
      rw [sum_smul_unitCoord_tmul_one_smul, sum_smul_unitCoord_one_tmul_unit_smul u h hmul,
        sum_smul_unitCoord_one_tmul_smul u h hu _ (hn k),
        hz _ fun c hc => sum_mul_eq_zero_of_invariant hW hψ k hc, zero_mul, zero_mul, mul_zero]
    | add e₁ e₂ h₁ h₂ =>
      rw [add_smul]
      simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [h₁, h₂, add_zero]

omit [Group G] in
/-- If every combination of the coordinates of `z` with scalars orthogonal to a space `W` of
families vanishes, then `z` is a combination, with coefficients in `M` on the left, of elements
`∑ c g • (u g⁻¹ ⊗ u g)` with `c` in `W`: the images of the coordinate families under a linear
projection `P` onto `W`. -/
theorem eq_sum_tmul_one_smul_centralSum {W : Submodule ℂ (G → ℂ)} (P : (G → ℂ) →ₗ[ℂ] W)
    (hP : ∀ c : W, P (c : G → ℂ) = c) {z : TensorPowerSucc N 1}
    (hz : ∀ ψ : G → ℂ, (∀ c ∈ W, ∑ g, ψ g * c g = 0) → ∑ g, ψ g • unitCoord u h z g = 0) :
    z = ∑ k, (unitCoord u h z k ⊗ₜ[ℂ] op (1 : M)) •
      centralSum N u (P fun j => if k = j then 1 else 0 : G → ℂ) := by
  refine (unitCoord u h).injective (funext fun g => ?_)
  rw [map_sum, Finset.sum_apply]
  simp only [unitCoord_tmul_one_smul, unitCoord_centralSum, mul_smul_comm, mul_one]
  have h1 := hz (fun k => (P fun j => if k = j then 1 else 0 : G → ℂ) g - if k = g then 1 else 0)
    (fun c hc => by
      have h2 : ((P c : W) : G → ℂ) g = c g := by
        have h3 := hP ⟨c, hc⟩
        exact congrFun (congrArg Subtype.val h3) g
      rw [LinearMap.pi_apply_eq_sum_univ P c, Submodule.coe_sum, Finset.sum_apply] at h2
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← h2, sub_eq_zero]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _)
  simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  exact (sub_eq_zero.1 h1).symm

include h in
/-- The elements of the sub-bimodule `centralSpan N u W`, for a space `W` of families of scalars
that is invariant under the translations on the right, are the elements whose coordinates
vanish in every combination with scalars orthogonal to `W`. -/
theorem mem_centralSpan_iff (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) {W : Submodule ℂ (G → ℂ)}
    (hW : ∀ c ∈ W, ∀ k : G, (fun g => c (g * k)) ∈ W) {z : TensorPowerSucc N 1} :
    z ∈ centralSpan N u W ↔
      ∀ ψ : G → ℂ, (∀ c ∈ W, ∑ g, ψ g * c g = 0) → ∑ g, ψ g • unitCoord u h z g = 0 := by
  refine ⟨fun hz => sum_smul_unitCoord_eq_zero u h hu hdec hmul hW hz, fun hz => ?_⟩
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  rw [eq_sum_tmul_one_smul_centralSum u h P (fun c => LinearMap.congr_fun hP c) hz]
  exact Submodule.sum_mem _ fun k _ => tmul_smul_mem N ⊤ ⊤ _ Algebra.mem_top Algebra.mem_top
    (Submodule.subset_span ⟨_, (P _).2, rfl⟩)

include h in
/-- The element `∑ c g • (u g⁻¹ ⊗ u g)` lies in the sub-bimodule `centralSpan N u W`, for a
space `W` of families of scalars that is invariant under the translations on the right, exactly
when `c` lies in `W`. -/
theorem centralSum_mem_centralSpan_iff [Nontrivial M]
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) {W : Submodule ℂ (G → ℂ)}
    (hW : ∀ c ∈ W, ∀ k : G, (fun g => c (g * k)) ∈ W) {c : G → ℂ} :
    centralSum N u c ∈ centralSpan N u W ↔ c ∈ W := by
  refine ⟨fun hc => ?_, fun hc => Submodule.subset_span ⟨c, hc, rfl⟩⟩
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  have h1 := eq_sum_tmul_one_smul_centralSum u h P (fun c => LinearMap.congr_fun hP c)
    (sum_smul_unitCoord_eq_zero u h hu hdec hmul hW hc)
  have h2 : c = ((P c : W) : G → ℂ) := by
    funext g
    have h3 := congrArg (fun t => unitCoord u h t g) h1
    simp only [map_sum, Finset.sum_apply, unitCoord_tmul_one_smul, unitCoord_centralSum,
      mul_smul_comm, mul_one, smul_smul] at h3
    rw [← Finset.sum_smul] at h3
    have h4 := smul_left_injective ℂ (one_ne_zero : (1 : M) ≠ 0) h3
    rw [h4, LinearMap.pi_apply_eq_sum_univ P c, Submodule.coe_sum, Finset.sum_apply]
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h2]
  exact (P c).2

end Span

section Abstract

variable {R : Type*} [Ring R] {X : Type*} [AddCommGroup X] [Module R X]

/-- A nonzero submodule of a module that is generated by images of simple submodules of a second
module contains a submodule isomorphic to one of them. -/
theorem exists_le_linearEquiv_of_iSup_map_eq_top {Z : Type*} [AddCommGroup Z] [Module R Z]
    {ι : Type*} (Y : ι → Submodule R Z) (hY : ∀ i, IsSimpleModule R (Y i))
    (g : ι → Z →ₗ[R] X) (hg : ⨆ i, (Y i).map (g i) = ⊤) (S : Submodule R X) (hS : S ≠ ⊥) :
    ∃ T : Submodule R X, T ≤ S ∧ ∃ i, Nonempty (T ≃ₗ[R] Y i) := by
  have hss : IsSemisimpleModule R X := by
    refine isSemisimpleModule_of_isSemisimpleModule_submodule'
      (p := fun i => (Y i).map (g i)) (fun i => ?_) hg
    have h1 : LinearMap.range ((g i).comp (Y i).subtype) = (Y i).map (g i) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← h1]
    have := hY i
    exact IsSemisimpleModule.range _
  obtain ⟨T, hT, hTS⟩ := (eq_bot_or_exists_atom_le S).resolve_left hS
  exact ⟨T, hTS, exists_linearEquiv_of_iSup_map_eq_top Y hY g hg T (isSimpleModule_iff_isAtom.2 hT)⟩

end Abstract

section Simple

variable {G : Type*} [Fintype G]

/-- Let `N` be a simple ring with trivial centraliser in `M` and let the units `u g` normalise
`N`, with `M = ∑ N u g`. Then every nonzero `M`-`N` sub-bimodule of `M ⊗_N M` contains a nonzero
element that commutes with `N`. -/
theorem exists_central_mem_of_ne_bot (hN : IsSimpleRing N) (u : G → Mˣ)
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hu' : ∀ g, ∀ n ∈ N, (↑(u g)⁻¹ : M) * n * ↑(u g) ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))
    (Y : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 1)) (hY : Y ≠ ⊥) :
    ∃ v ∈ Y, v ≠ 0 ∧ ∀ n ∈ N, (n ⊗ₜ[ℂ] op (1 : M)) • v = ((1 : M) ⊗ₜ[ℂ] op n) • v := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  have hex : ∀ g : G, ∃ f : TensorPowerSucc N 0 →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      TensorPowerSucc N 1,
      ∀ x, f x = (zeroEquiv N x ⊗ₜ[ℂ] op (1 : M)) • pair N (↑(u g)⁻¹ : M) ↑(u g) := fun g =>
    exists_linearMap_apply_eq_smul (P := ⊤) (Q := N) _
      (fun n hn => tmul_one_smul_pair_unit (u g) (hu g n hn))
  choose f hf using hex
  have hs := isSimpleModule_top_of_unitFamily hN u hu hu' hdec hcent (P := ⊤) (Q := N) le_top
    le_rfl (Or.inl rfl)
  have key : ∀ x : TensorPowerSucc N 1, x ∈ ⨆ g, Submodule.map (f g)
      (⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0)) := by
    intro x
    induction x using induction_pair with
    | pair x y =>
      obtain ⟨a, ha, rfl⟩ := hdec y
      rw [map_sum]
      refine Submodule.sum_mem _ fun g _ => Submodule.mem_iSup_of_mem g
        ⟨incl N 0 (x * a g * ↑(u g)), Submodule.mem_top, ?_⟩
      rw [hf, ← zeroEquiv_symm_apply, LinearEquiv.apply_symm_apply, tmul_smul_pair, mul_one,
        mul_assoc (x * a g), Units.mul_inv, mul_one]
      exact pair_mul N x ↑(u g) ⟨a g, ha g⟩
    | add s t hs ht => exact Submodule.add_mem _ hs ht
  obtain ⟨T, hTY, g, ⟨e⟩⟩ := exists_le_linearEquiv_of_iSup_map_eq_top
    (fun _ : G => (⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0)))
    (fun _ => hs) f (eq_top_iff.2 fun x _ => key x) Y hY
  refine ⟨(e.symm ⟨incl N 0 1, Submodule.mem_top⟩ : T), hTY (Subtype.mem _), fun h0 => ?_,
    fun n hn => ?_⟩
  · have h1 : e.symm ⟨incl N 0 1, Submodule.mem_top⟩ = 0 := Subtype.ext h0
    have h2 := e.symm.injective (h1.trans (map_zero e.symm).symm)
    have h3 : incl N 0 (1 : M) = 0 := congrArg Subtype.val h2
    rw [← map_zero (incl N 0)] at h3
    exact one_ne_zero (incl_zero_injective h3)
  · have h1 : ((⟨n, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ] op (1 : N)) •
        (⟨incl N 0 1, Submodule.mem_top⟩ :
          ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0))) =
        ((1 : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ] op (⟨n, hn⟩ : N)) •
          (⟨incl N 0 1, Submodule.mem_top⟩ :
            ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0))) := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_smul]
      have e1 : ((⟨n, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ] op (1 : N)) •
          incl N 0 (1 : M) = incl N 0 (n * 1 * 1) := by
        rw [incl_zero_mul_mul]
        rfl
      have e2 : ((1 : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ] op (⟨n, hn⟩ : N)) • incl N 0 (1 : M) =
          incl N 0 (1 * 1 * n) := by
        rw [incl_zero_mul_mul]
        rfl
      rw [e1, e2, mul_one, mul_one, one_mul, one_mul]
    have h2 := congrArg (fun z => ((e.symm z : T) : TensorPowerSucc N 1)) h1
    simp only [map_smul, Submodule.coe_smul] at h2
    exact h2

end Simple

section Irreducible

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Let `N` be a simple ring with trivial centraliser in `M` and let the units `u g`, indexed by
a finite group, normalise `N`, with `M = ⊕ N u g` and `u g u k` in `N u (g k)`. If the space `W`
of families of scalars is invariant under the translations on the right and irreducible, then
the `M`-`M` sub-bimodule of `M ⊗_N M` generated by the elements `∑ c g • (u g⁻¹ ⊗ u g)` with `c`
in `W` is irreducible. -/
theorem isSimpleModule_centralSpan (hN : IsSimpleRing N) (u : G → Mˣ)
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hu' : ∀ g, ∀ n ∈ N, (↑(u g)⁻¹ : M) * n * ↑(u g) ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hind : ∀ a : G → M, (∀ g, a g ∈ N) → ∑ g, a g * ↑(u g) = 0 → ∀ g, a g = 0)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) {W : Submodule ℂ (G → ℂ)}
    (hW : ∀ c ∈ W, ∀ k : G, (fun g => c (g * k)) ∈ W) (hW0 : W ≠ ⊥)
    (hirr : ∀ W' : Submodule ℂ (G → ℂ), W' ≤ W →
      (∀ c ∈ W', ∀ k : G, (fun g => c (g * k)) ∈ W') → W' = ⊥ ∨ W' = W) :
    IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (centralSpan N u W) := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  have h := existsUnique_sum_mul_unit u hdec hind
  rw [isSimpleModule_iff_isAtom]
  constructor
  · obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff W).1 hW0
    intro hbot
    have h1 : centralSum N u c ∈ centralSpan N u W := Submodule.subset_span ⟨c, hc, rfl⟩
    rw [hbot, Submodule.mem_bot] at h1
    exact hc0 (centralSum_injective u h (h1.trans (map_zero _).symm))
  · intro Y hlt
    by_contra hne
    obtain ⟨v, hvY, hv0, hvc⟩ := exists_central_mem_of_ne_bot hN u hu hu' hdec hcent
      (restrictRight N ⊤ (k := 2) Y)
      (fun hb => hne ((Submodule.eq_bot_iff Y).2 fun x hx => (Submodule.eq_bot_iff _).1 hb x hx))
    obtain ⟨c₀, rfl⟩ := exists_eq_centralSum u h hu hcent hvc
    let W' : Submodule ℂ (G → ℂ) :=
      { carrier := {c | c ∈ W ∧ centralSum N u c ∈ Y}
        add_mem' := fun {a b} ha hb =>
          ⟨W.add_mem ha.1 hb.1, by rw [map_add]; exact Y.add_mem ha.2 hb.2⟩
        zero_mem' := ⟨W.zero_mem, by rw [map_zero]; exact Y.zero_mem⟩
        smul_mem' := fun a c hc =>
          ⟨W.smul_mem a hc.1, by rw [map_smul]; exact Y.smul_of_tower_mem a hc.2⟩ }
    have hW'inv : ∀ c ∈ W', ∀ k : G, (fun g => c (g * k)) ∈ W' := by
      intro c hc k
      refine ⟨hW c hc.1 k, ?_⟩
      have h1 := unit_inv_tmul_unit_smul_centralSum u h hmul k⁻¹ c
      rw [inv_inv] at h1
      rw [← h1]
      exact tmul_smul_mem N ⊤ ⊤ Y Algebra.mem_top Algebra.mem_top hc.2
    have hc₀ : c₀ ∈ W' :=
      ⟨(centralSum_mem_centralSpan_iff u h hu hdec hmul hW).1 (hlt.le hvY), hvY⟩
    rcases hirr W' (fun c hc => hc.1) hW'inv with h0 | h1
    · rw [h0, Submodule.mem_bot] at hc₀
      exact hv0 (by rw [hc₀, map_zero])
    · apply hlt.ne
      refine le_antisymm hlt.le (Submodule.span_le.2 ?_)
      rintro _ ⟨c, hc, rfl⟩
      have h2 : c ∈ W' := h1 ▸ hc
      exact h2.2

omit [Group G] [DecidableEq G] in
/-- A map of `M`-`N` bimodules from a sub-bimodule of `M ⊗_N M` to `M` sends the elements
`∑ c g • (u g⁻¹ ⊗ u g)` to elements of the centraliser of `N`. -/
theorem mul_eq_mul_of_linearMap_centralSum (u : G → Mˣ)
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 1))
    (f : ↥S →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0)))
    {c : G → ℂ} (hc : centralSum N u c ∈ S) {n : M} (hn : n ∈ N) :
    zeroEquiv N (f ⟨centralSum N u c, hc⟩ : TensorPowerSucc N 0) * n =
      n * zeroEquiv N (f ⟨centralSum N u c, hc⟩ : TensorPowerSucc N 0) := by
  have h1 : ((⟨n, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ] op (1 : N)) •
      (⟨centralSum N u c, hc⟩ : S) =
      ((1 : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ] op (⟨n, hn⟩ : N)) • (⟨centralSum N u c, hc⟩ : S) :=
    Subtype.ext (tmul_one_smul_centralSum u hu hn c)
  have h2 := congrArg (fun z => zeroEquiv N ((f z :
    ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0))) :
      TensorPowerSucc N 0)) h1
  simp only [map_smul, Submodule.coe_smul] at h2
  have h3 := (zeroEquiv_tmul_smul N n 1 _).symm.trans (h2.trans (zeroEquiv_tmul_smul N 1 n _))
  rw [mul_one, one_mul] at h3
  exact h3.symm

/-- Two maps of `M`-`N` bimodules on the sub-bimodule `centralSpan N u W` of `M ⊗_N M` are equal
when they agree on the elements `∑ c g • (u g⁻¹ ⊗ u g)` with `c` in `W`. -/
theorem linearMap_ext_of_centralSum (u : G → Mˣ)
    (h : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * ↑(u g))
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) {W : Submodule ℂ (G → ℂ)}
    (hW : ∀ c ∈ W, ∀ k : G, (fun g => c (g * k)) ∈ W)
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 1))
    (hS : ∀ z, z ∈ S ↔ z ∈ centralSpan N u W) {X : Type*} [AddCommMonoid X]
    [Module (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) X]
    (f f' : ↥S →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] X)
    (hff' : ∀ (c : G → ℂ) (hc : c ∈ W),
      f ⟨centralSum N u c, (hS _).2 (Submodule.subset_span ⟨c, hc, rfl⟩)⟩ =
        f' ⟨centralSum N u c, (hS _).2 (Submodule.subset_span ⟨c, hc, rfl⟩)⟩) : f = f' := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  refine LinearMap.ext fun z => ?_
  have h1 := eq_sum_tmul_one_smul_centralSum u h P (fun c => LinearMap.congr_fun hP c)
    ((mem_centralSpan_iff u h hu hdec hmul hW).1 ((hS _).1 z.2))
  have h2 : z = ∑ k, ((⟨unitCoord u h z.1 k, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ]
      op (1 : N)) • (⟨centralSum N u (P fun j => if k = j then 1 else 0 : G → ℂ),
        (hS _).2 (Submodule.subset_span ⟨_, (P _).2, rfl⟩)⟩ : S) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact h1
  rw [h2, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, hff' _ (P _).2]

omit [Group G] in
/-- Every combination of the coordinates is a map of `M`-`N` bimodules to `M`, on every `M`-`N`
sub-bimodule of `M ⊗_N M`. -/
theorem exists_linearMap_sum_smul_unitCoord (u : G → Mˣ)
    (h : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * ↑(u g))
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 1)) (ψ : G → ℂ) :
    ∃ f : ↥S →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0)),
      ∀ z : S, (f z : TensorPowerSucc N 0) = incl N 0 (∑ k, ψ k • unitCoord u h z.1 k) := by
  let f₀ : ↥S →+ ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)
      (TensorPowerSucc N 0)) :=
    AddMonoidHom.mk' (fun z => ⟨incl N 0 (∑ k, ψ k • unitCoord u h z.1 k), Submodule.mem_top⟩)
      (fun z z' => Subtype.ext (by
        simp only [Submodule.coe_add, map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]))
  have hf₀ : ∀ (a : (⊤ : Subalgebra ℂ M)) (q : N) (z : S),
      f₀ ((a ⊗ₜ[ℂ] op q : ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) • z) =
        (a ⊗ₜ[ℂ] op q : ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) • f₀ z := by
    intro a q z
    apply Subtype.ext
    have e3 : ((f₀ z : ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)
        (TensorPowerSucc N 0))) : TensorPowerSucc N 0) =
        incl N 0 (∑ k, ψ k • unitCoord u h z.1 k) := rfl
    have e4 : ((f₀ ((a ⊗ₜ[ℂ] op q : ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) • z) :
        ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0))) :
          TensorPowerSucc N 0) =
        incl N 0 (∑ k, ψ k • unitCoord u h
          (((a ⊗ₜ[ℂ] op q : ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) • z : S) :
            TensorPowerSucc N 1) k) := rfl
    have e5 : ((a : M) ⊗ₜ[ℂ] op (q : M)) = ((a : M) ⊗ₜ[ℂ] op (1 : M)) *
        ((1 : M) ⊗ₜ[ℂ] op (q : M)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, op_one, one_mul]
    rw [e4, Submodule.coe_smul, Submodule.coe_smul, e3, subalgebra_tmul_smul,
      subalgebra_tmul_smul, ← incl_zero_mul_mul, e5, mul_smul,
      sum_smul_unitCoord_tmul_one_smul, sum_smul_unitCoord_one_tmul_smul u h hu _ q.2,
      mul_assoc]
  refine ⟨{ toFun := f₀
            map_add' := f₀.map_add
            map_smul' := fun e z => by
              induction e using TensorProduct.induction_on with
              | zero =>
                have h1 := zero_smul (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) z
                have h2 := zero_smul (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (f₀ z)
                simp only [RingHom.id_apply]
                rw [h1, h2, map_zero]
              | tmul a b =>
                have h1 := hf₀ a (unop b) z
                rw [op_unop] at h1
                simp only [RingHom.id_apply]
                exact h1
              | add e₁ e₂ h₁ h₂ =>
                have h3 := add_smul e₁ e₂ z
                have h4 := add_smul e₁ e₂ (f₀ z)
                simp only [RingHom.id_apply] at h₁ h₂ ⊢
                rw [h3, h4, map_add, h₁, h₂] }, fun z => rfl⟩

/-- Let `N` have trivial centraliser in `M` and let the units `u g`, indexed by a finite group,
normalise `N`, with `M = ⊕ N u g` and `u g u k` in `N u (g k)`. For a space `W` of families of
scalars that is invariant under the translations on the right, the maps of `M`-`N` bimodules to
`M` from the `M`-`M` sub-bimodule of `M ⊗_N M` generated by the elements
`∑ c g • (u g⁻¹ ⊗ u g)` with `c` in `W` form a space of the dimension of `W`. -/
theorem finrank_linearMap_centralSpan_top [Nontrivial M] (u : G → Mˣ)
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hind : ∀ a : G → M, (∀ g, a g ∈ N) → ∑ g, a g * ↑(u g) = 0 → ∀ g, a g = 0)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) {W : Submodule ℂ (G → ℂ)}
    (hW : ∀ c ∈ W, ∀ k : G, (fun g => c (g * k)) ∈ W)
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 1))
    (hS : (S : Set (TensorPowerSucc N 1)) = (centralSpan N u W : Set (TensorPowerSucc N 1))) :
    Module.finrank ℂ (↥S →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0))) =
      Module.finrank ℂ W := by
  have h := existsUnique_sum_mul_unit u hdec hind
  have hmemS : ∀ z, z ∈ S ↔ z ∈ centralSpan N u W := fun z => by
    rw [← SetLike.mem_coe, hS, SetLike.mem_coe]
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  have hP' : ∀ c : W, P (c : G → ℂ) = c := fun c => LinearMap.congr_fun hP c
  obtain ⟨τ, hτ⟩ : ∃ τ : M →ₗ[ℂ] ℂ, τ 1 = 1 := by
    obtain ⟨τ, hτ⟩ := LinearMap.exists_leftInverse_of_injective
      (LinearMap.toSpanSingleton ℂ M 1) (LinearMap.ker_eq_bot'.2 fun c hc =>
        (smul_eq_zero.1 hc).resolve_right one_ne_zero)
    refine ⟨τ, ?_⟩
    have h1 := LinearMap.congr_fun hτ 1
    simpa using h1
  have hζ : ∀ c : G → ℂ, c ∈ W → centralSum N u c ∈ S := fun c hc =>
    (hmemS _).2 (Submodule.subset_span ⟨c, hc, rfl⟩)
  let Λ : (↥S →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0))) →ₗ[ℂ]
      (W →ₗ[ℂ] ℂ) :=
    { toFun := fun f =>
        { toFun := fun c => τ (zeroEquiv N (f ⟨centralSum N u c, hζ c c.2⟩ : TensorPowerSucc N 0))
          map_add' := fun c c' => by
            have h1 : (⟨centralSum N u ((c + c' : W) : G → ℂ), hζ _ (c + c').2⟩ : S) =
                ⟨centralSum N u c, hζ c c.2⟩ + ⟨centralSum N u c', hζ c' c'.2⟩ :=
              Subtype.ext (map_add _ _ _)
            rw [h1, map_add, Submodule.coe_add, map_add, map_add]
          map_smul' := fun a c => by
            have h1 : (⟨centralSum N u ((a • c : W) : G → ℂ), hζ _ (a • c).2⟩ : S) =
                a • (⟨centralSum N u c, hζ c c.2⟩ : S) :=
              Subtype.ext (map_smul _ _ _)
            rw [h1, LinearMap.map_smul_of_tower, Submodule.coe_smul_of_tower, map_smul, map_smul]
            rfl }
      map_add' := fun f f' => LinearMap.ext fun c => by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
          map_add]
      map_smul' := fun a f => LinearMap.ext fun c => by
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply] }
  have hΛ : ∀ f c, Λ f c =
      τ (zeroEquiv N (f ⟨centralSum N u c, hζ c c.2⟩ : TensorPowerSucc N 0)) := fun _ _ => rfl
  have hinj : Function.Injective Λ := by
    intro f f' hff'
    refine linearMap_ext_of_centralSum u h hu hdec hmul hW S hmemS f f' fun c hc => ?_
    obtain ⟨a, ha⟩ := hcent _ fun n hn => mul_eq_mul_of_linearMap_centralSum u hu S f (hζ c hc) hn
    obtain ⟨a', ha'⟩ := hcent _ fun n hn =>
      mul_eq_mul_of_linearMap_centralSum u hu S f' (hζ c hc) hn
    have h1 := LinearMap.congr_fun hff' ⟨c, hc⟩
    rw [hΛ, hΛ] at h1
    change τ (zeroEquiv N (f ⟨centralSum N u c, hζ c hc⟩ : TensorPowerSucc N 0)) =
      τ (zeroEquiv N (f' ⟨centralSum N u c, hζ c hc⟩ : TensorPowerSucc N 0)) at h1
    rw [ha, ha', map_smul, map_smul, hτ, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    refine Subtype.ext ((zeroEquiv N).injective ?_)
    rw [ha, ha', h1]
  have hsurj : Function.Surjective Λ := by
    intro ℓ
    obtain ⟨f, hf⟩ := exists_linearMap_sum_smul_unitCoord u h hu S
      (fun k => ℓ (P fun j => if k = j then 1 else 0))
    refine ⟨f, LinearMap.ext fun c => ?_⟩
    rw [hΛ, hf, ← zeroEquiv_symm_apply, LinearEquiv.apply_symm_apply, map_sum]
    simp only [unitCoord_centralSum, map_smul, hτ, smul_eq_mul, mul_one]
    have h1 := LinearMap.pi_apply_eq_sum_univ (ℓ.comp P) (c : G → ℂ)
    rw [LinearMap.comp_apply, hP' c] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun k _ => by
      rw [LinearMap.comp_apply, smul_eq_mul, mul_comm]
  rw [(LinearEquiv.ofBijective Λ ⟨hinj, hsurj⟩).finrank_eq]
  exact Subspace.dual_finrank_eq

end Irreducible

section Classes

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- If the scalars `c g` do not depend on `g`, the element `∑ c g • (u g⁻¹ ⊗ u g)` of `M ⊗_N M`
commutes with `M`. -/
theorem tmul_one_smul_centralSum_of_const (u : G → Mˣ)
    (h : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * ↑(u g))
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) {c : G → ℂ}
    (hc : ∀ g k, c (g * k) = c g) (m : M) :
    (m ⊗ₜ[ℂ] op (1 : M)) • centralSum N u c = ((1 : M) ⊗ₜ[ℂ] op m) • centralSum N u c := by
  obtain ⟨a, ha, rfl⟩ := hdec m
  rw [TensorProduct.sum_tmul, Finset.op_sum, TensorProduct.tmul_sum, Finset.sum_smul,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : ((↑(u k) : M) ⊗ₜ[ℂ] op (1 : M)) • centralSum N u c =
      ((1 : M) ⊗ₜ[ℂ] op (↑(u k) : M)) • centralSum N u c := by
    have h1 := unit_inv_tmul_unit_smul_centralSum u h hmul k c
    have h2 : (fun g => c (g * k⁻¹)) = c := funext fun g => hc g k⁻¹
    rw [h2] at h1
    conv_lhs => rw [← h1]
    rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, op_one, one_mul]
  calc ((a k * ↑(u k)) ⊗ₜ[ℂ] op (1 : M)) • centralSum N u c
      = ((a k) ⊗ₜ[ℂ] op (1 : M)) • ((↑(u k) : M) ⊗ₜ[ℂ] op (1 : M)) • centralSum N u c := by
        simp only [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, op_one, mul_one]
    _ = ((1 : M) ⊗ₜ[ℂ] op (↑(u k) : M)) • ((a k) ⊗ₜ[ℂ] op (1 : M)) • centralSum N u c := by
        rw [e1]
        simp only [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, op_one, mul_one, one_mul]
    _ = ((1 : M) ⊗ₜ[ℂ] op (a k * ↑(u k))) • centralSum N u c := by
        rw [tmul_one_smul_centralSum u hu (ha k), smul_smul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul]

/-- Let `N` be a simple ring with trivial centraliser in `M` and let the units `u g`, indexed by
a finite group, normalise `N`, with `M = ⊕ N u g` and `u g u k` in `N u (g k)`. The `M`-`M`
sub-bimodule of `M ⊗_N M` generated by `∑ u g⁻¹ ⊗ u g` is isomorphic to `M`. -/
theorem nonempty_linearEquiv_centralSpan_const (hN : IsSimpleRing N) (u : G → Mˣ)
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hu' : ∀ g, ∀ n ∈ N, (↑(u g)⁻¹ : M) * n * ↑(u g) ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hind : ∀ a : G → M, (∀ g, a g ∈ N) → ∑ g, a g * ↑(u g) = 0 → ∀ g, a g = 0)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) :
    Nonempty (↥(centralSpan N u (ℂ ∙ fun _ : G => (1 : ℂ))) ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ]
      (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ]
        (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N 0))) := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  have h := existsUnique_sum_mul_unit u hdec hind
  obtain ⟨π, hπ⟩ := exists_linearMap_apply_eq_smul (P := ⊤) (Q := ⊤)
    (centralSum N u fun _ => 1)
    (fun m _ => tmul_one_smul_centralSum_of_const u h hu hdec hmul (fun _ _ => rfl) m)
  have hs0 := isSimpleModule_top_of_unitFamily hN u hu hu' hdec hcent (P := ⊤) (Q := ⊤) le_top
    le_top (Or.inl rfl)
  have hs0' : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc N 0) :=
    IsSimpleModule.congr
      (N := ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        (TensorPowerSucc N 0)))
      Submodule.topEquiv.symm
  have hπ1 : π (incl N 0 (1 : M)) = centralSum N u fun _ => 1 := by
    rw [hπ, ← zeroEquiv_symm_apply, LinearEquiv.apply_symm_apply, op_one,
      ← Algebra.TensorProduct.one_def, one_smul]
  have hπinj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot]
    rcases eq_bot_or_eq_top (LinearMap.ker π) with h0 | h0
    · exact h0
    · exfalso
      have h1 : incl N 0 (1 : M) ∈ LinearMap.ker π := by
        rw [h0]
        exact Submodule.mem_top
      rw [LinearMap.mem_ker, hπ1] at h1
      have h2 := centralSum_injective u h (h1.trans (map_zero _).symm)
      exact one_ne_zero (congrFun h2 1)
  have hrange : LinearMap.range π = centralSpan N u (ℂ ∙ fun _ : G => (1 : ℂ)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hπ]
      exact tmul_smul_mem N ⊤ ⊤ _ Algebra.mem_top Algebra.mem_top
        (Submodule.subset_span ⟨_, Submodule.mem_span_singleton_self _, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hc
      refine ⟨incl N 0 (a • (1 : M)), ?_⟩
      rw [hπ, ← zeroEquiv_symm_apply, LinearEquiv.apply_symm_apply, map_smul,
        ← TensorProduct.smul_tmul', smul_assoc, op_one, ← Algebra.TensorProduct.one_def,
        one_smul]
  exact ⟨(LinearEquiv.ofEq _ _ hrange.symm).trans
    ((LinearEquiv.ofInjective π hπinj).symm.trans Submodule.topEquiv.symm)⟩

/-- A map of `M`-`M` bimodules between the sub-bimodules `centralSpan N u W` and
`centralSpan N u W'` of `M ⊗_N M` sends the elements `∑ c g • (u g⁻¹ ⊗ u g)` with `c` in `W` to
elements of the same kind with scalars in `W'`. -/
theorem exists_centralSum_eq_linearMap_centralSum [Nontrivial M] (u : G → Mˣ)
    (h : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * ↑(u g))
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) {W W' : Submodule ℂ (G → ℂ)}
    (hW' : ∀ c ∈ W', ∀ k : G, (fun g => c (g * k)) ∈ W')
    (f : ↥(centralSpan N u W) →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      ↥(centralSpan N u W')) {c : G → ℂ} (hc : c ∈ W) :
    ∃ c' ∈ W', (f ⟨centralSum N u c, Submodule.subset_span ⟨c, hc, rfl⟩⟩ : TensorPowerSucc N 1) =
      centralSum N u c' := by
  obtain ⟨c', hc'⟩ := exists_eq_centralSum u h hu hcent
    (z := (f ⟨centralSum N u c, Submodule.subset_span ⟨c, hc, rfl⟩⟩ : TensorPowerSucc N 1))
    (fun n hn => by
      have h1 : ((⟨n, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ]
          op (1 : (⊤ : Subalgebra ℂ M))) •
          (⟨centralSum N u c, Submodule.subset_span ⟨c, hc, rfl⟩⟩ : centralSpan N u W) =
          ((1 : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ] op (⟨n, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M))) •
            (⟨centralSum N u c, Submodule.subset_span ⟨c, hc, rfl⟩⟩ : centralSpan N u W) :=
        Subtype.ext (tmul_one_smul_centralSum u hu hn c)
      have h2 := congrArg (fun z => ((f z : centralSpan N u W') : TensorPowerSucc N 1)) h1
      simp only [map_smul, Submodule.coe_smul] at h2
      exact h2)
  refine ⟨c', ?_, hc'⟩
  rw [← centralSum_mem_centralSpan_iff u h hu hdec hmul hW', ← hc']
  exact Subtype.mem _

/-- A linear functional on a nonzero complex algebra that takes the value `1` at `1`. -/
theorem exists_linearMap_apply_one_eq_one (M : Type*) [Ring M] [Algebra ℂ M] [Nontrivial M] :
    ∃ τ : M →ₗ[ℂ] ℂ, τ 1 = 1 := by
  obtain ⟨τ, hτ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton ℂ M 1) (LinearMap.ker_eq_bot'.2 fun c hc =>
      (smul_eq_zero.1 hc).resolve_right one_ne_zero)
  refine ⟨τ, ?_⟩
  have h1 := LinearMap.congr_fun hτ 1
  simpa using h1

/-- An isomorphism of `M`-`M` bimodules between the sub-bimodules `centralSpan N u W` and
`centralSpan N u W'` of `M ⊗_N M` gives a linear map that sends `W` bijectively onto `W'` and
commutes with the translations on the right. -/
theorem exists_linearMap_of_linearEquiv_centralSpan [Nontrivial M] (u : G → Mˣ)
    (h : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * ↑(u g))
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) {W W' : Submodule ℂ (G → ℂ)}
    (hW : ∀ c ∈ W, ∀ k : G, (fun g => c (g * k)) ∈ W)
    (hW' : ∀ c ∈ W', ∀ k : G, (fun g => c (g * k)) ∈ W')
    (e : ↥(centralSpan N u W) ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      ↥(centralSpan N u W')) :
    ∃ φ : (G → ℂ) →ₗ[ℂ] (G → ℂ), (∀ c ∈ W, φ c ∈ W') ∧
      (∀ c ∈ W, ∀ k : G, φ (fun g => c (g * k)) = fun g => φ c (g * k)) ∧
      (∀ c ∈ W, φ c = 0 → c = 0) ∧ ∀ c' ∈ W', ∃ c ∈ W, φ c = c' := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  obtain ⟨τ, hτ⟩ := exists_linearMap_apply_one_eq_one M
  have hζ : ∀ c : G → ℂ, c ∈ W → centralSum N u c ∈ centralSpan N u W := fun c hc =>
    Submodule.subset_span ⟨c, hc, rfl⟩
  let F : W →ₗ[ℂ] TensorPowerSucc N 1 :=
    { toFun := fun c => (e ⟨centralSum N u c, hζ c c.2⟩ : TensorPowerSucc N 1)
      map_add' := fun c c' => by
        have h1 : (⟨centralSum N u ((c + c' : W) : G → ℂ), hζ _ (c + c').2⟩ :
            centralSpan N u W) = ⟨centralSum N u c, hζ c c.2⟩ + ⟨centralSum N u c', hζ c' c'.2⟩ :=
          Subtype.ext (map_add _ _ _)
        rw [h1, map_add, Submodule.coe_add]
      map_smul' := fun a c => by
        have h1 : (⟨centralSum N u ((a • c : W) : G → ℂ), hζ _ (a • c).2⟩ :
            centralSpan N u W) = a • (⟨centralSum N u c, hζ c c.2⟩ : centralSpan N u W) :=
          Subtype.ext (map_smul _ _ _)
        have h5 := LinearMap.map_smul_of_tower
          (e : ↥(centralSpan N u W) →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
            ↥(centralSpan N u W')) a ⟨centralSum N u c, hζ c c.2⟩
        simp only [LinearEquiv.coe_coe] at h5
        rw [h1, h5, Submodule.coe_smul_of_tower]
        rfl }
  let φ : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    (LinearMap.pi fun g => τ ∘ₗ LinearMap.proj g ∘ₗ (unitCoord u h).toLinearMap ∘ₗ F) ∘ₗ P
  have hφ : ∀ c g, φ c g = τ (unitCoord u h (F (P c)) g) := fun _ _ => rfl
  have key : ∀ c (hc : c ∈ W), φ c ∈ W' ∧
      (e ⟨centralSum N u c, hζ c hc⟩ : TensorPowerSucc N 1) = centralSum N u (φ c) := by
    intro c hc
    obtain ⟨c', hc', h1⟩ := exists_centralSum_eq_linearMap_centralSum u h hu hdec hcent hmul hW'
      (e : ↥(centralSpan N u W) →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
        ↥(centralSpan N u W')) hc
    have h2 : φ c = c' := by
      funext g
      have h3 : P c = ⟨c, hc⟩ := LinearMap.congr_fun hP ⟨c, hc⟩
      rw [hφ, h3]
      show τ (unitCoord u h (e ⟨centralSum N u c, hζ c hc⟩ : TensorPowerSucc N 1) g) = c' g
      have h4 : (e ⟨centralSum N u c, hζ c hc⟩ : TensorPowerSucc N 1) = centralSum N u c' := h1
      rw [h4, unitCoord_centralSum, map_smul, hτ, smul_eq_mul, mul_one]
    rw [h2]
    exact ⟨hc', h1⟩
  refine ⟨φ, fun c hc => (key c hc).1, fun c hc k => ?_, fun c hc h0 => ?_, fun c' hc' => ?_⟩
  · apply centralSum_injective u h
    rw [← (key _ (hW c hc k)).2]
    have h1 := unit_inv_tmul_unit_smul_centralSum u h hmul k⁻¹ c
    have h2 := unit_inv_tmul_unit_smul_centralSum u h hmul k⁻¹ (φ c)
    rw [inv_inv] at h1 h2
    rw [← h2, ← (key c hc).2]
    have h3 : (⟨centralSum N u fun g => c (g * k), hζ _ (hW c hc k)⟩ : centralSpan N u W) =
        ((⟨(↑(u k⁻¹)⁻¹ : M), Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ]
          op (⟨(↑(u k⁻¹) : M), Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M))) •
            (⟨centralSum N u c, hζ c hc⟩ : centralSpan N u W) :=
      Subtype.ext h1.symm
    rw [h3, map_smul]
    rfl
  · have h1 := (key c hc).2
    rw [h0, map_zero] at h1
    have h2 : e ⟨centralSum N u c, hζ c hc⟩ = 0 := Subtype.ext h1
    have h3 := e.injective (h2.trans (map_zero e).symm)
    exact centralSum_injective u h ((congrArg Subtype.val h3).trans (map_zero _).symm)
  · obtain ⟨c, hc, h1⟩ := exists_centralSum_eq_linearMap_centralSum u h hu hdec hcent hmul hW
      (e.symm : ↥(centralSpan N u W') →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ]
        (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥(centralSpan N u W)) hc'
    refine ⟨c, hc, centralSum_injective u h ?_⟩
    rw [← (key c hc).2]
    have h2 : (⟨centralSum N u c, hζ c hc⟩ : centralSpan N u W) =
        e.symm ⟨centralSum N u c', Submodule.subset_span ⟨c', hc', rfl⟩⟩ := Subtype.ext h1.symm
    rw [h2, LinearEquiv.apply_symm_apply]

/-- For every element `k` of the group there is a map of `M`-`M` bimodules of `M ⊗_N M` that
translates on the left, by `k`, the scalars of the elements `∑ c g • (u g⁻¹ ⊗ u g)`. -/
theorem exists_linearMap_centralSum_mul_left (u : G → Mˣ)
    (h : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * ↑(u g))
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) (k : G) :
    ∃ L : TensorPowerSucc N 1 →ₗ[M ⊗[ℂ] Mᵐᵒᵖ] TensorPowerSucc N 1,
      ∀ c : G → ℂ, L (centralSum N u c) = centralSum N u fun g => c (k * g) := by
  have ht : pair N (↑(u k⁻¹)⁻¹ : M) ↑(u k⁻¹) =
      centralSum N u fun g => if g = k⁻¹ then (1 : ℂ) else 0 := by
    refine (unitCoord u h).injective (funext fun x => ?_)
    rw [unitCoord_pair_unit, unitCoord_centralSum]
    split_ifs <;> simp
  let B : M →ₗ[ℂ] M →ₗ[ℂ] TensorPowerSucc N 1 :=
    LinearMap.mk₂ ℂ (fun x y => (x ⊗ₜ[ℂ] op y) • pair N (↑(u k⁻¹)⁻¹ : M) ↑(u k⁻¹))
      (fun x x' y => by rw [TensorProduct.add_tmul, add_smul])
      (fun c x y => by rw [← TensorProduct.smul_tmul', smul_assoc])
      (fun x y y' => by rw [op_add, TensorProduct.tmul_add, add_smul])
      (fun c x y => by rw [op_smul, TensorProduct.tmul_smul, smul_assoc])
  obtain ⟨f, hf⟩ := TensorPowerSucc.exists_linearMap_one (N := N) B (by
    intro x y n hn
    show ((x * n) ⊗ₜ[ℂ] op y) • pair N (↑(u k⁻¹)⁻¹ : M) ↑(u k⁻¹) =
      (x ⊗ₜ[ℂ] op (n * y)) • pair N (↑(u k⁻¹)⁻¹ : M) ↑(u k⁻¹)
    have e1 : (x * n) ⊗ₜ[ℂ] op y = (x ⊗ₜ[ℂ] op y) * (n ⊗ₜ[ℂ] op (1 : M)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, op_one, mul_one]
    rw [e1, mul_smul, tmul_one_smul_pair_unit (u k⁻¹) (hu k⁻¹ n hn), smul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← op_mul])
  have hfpair : ∀ x y, f (pair N x y) = (x ⊗ₜ[ℂ] op y) • pair N (↑(u k⁻¹)⁻¹ : M) ↑(u k⁻¹) := by
    intro x y
    have h1 := mk_tprod_one (N := N) ![x, y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [pair_apply, h1, hf]
    rfl
  refine ⟨ofTmulSMul N f ?_, fun c => ?_⟩
  · intro a b x
    induction x using TensorPowerSucc.induction_one with
    | tmul c d =>
      rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, hf, hf]
      show ((a * c) ⊗ₜ[ℂ] op (d * b)) • pair N (↑(u k⁻¹)⁻¹ : M) ↑(u k⁻¹) =
        (a ⊗ₜ[ℂ] op b) • (c ⊗ₜ[ℂ] op d) • pair N (↑(u k⁻¹)⁻¹ : M) ↑(u k⁻¹)
      rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  · rw [ofTmulSMul_apply, centralSum_apply, map_sum]
    refine (unitCoord u h).injective (funext fun x => ?_)
    rw [map_sum, Finset.sum_apply, unitCoord_centralSum, Finset.sum_eq_single (k * x)]
    · rw [map_smul, hfpair, ht, unit_inv_tmul_unit_smul_centralSum u h hmul, map_smul,
        Pi.smul_apply, unitCoord_centralSum, if_pos (by group), one_smul]
    · intro g _ hg
      rw [map_smul, hfpair, ht, unit_inv_tmul_unit_smul_centralSum u h hmul, map_smul,
        Pi.smul_apply, unitCoord_centralSum, if_neg, zero_smul, smul_zero]
      intro h1
      apply hg
      rw [eq_mul_of_mul_inv_eq h1, mul_inv_cancel_left]
    · intro hx
      exact absurd (Finset.mem_univ _) hx

/-- When `u 1 u 1` lies in `N u 1`, the element `u 1⁻¹ ⊗ u 1` of `M ⊗_N M` is `1 ⊗ 1`. -/
theorem centralSum_ite_one (u : G → Mˣ)
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) :
    centralSum N u (fun g : G => if g = 1 then (1 : ℂ) else 0) = TensorPowerSucc.mk N 1 1 := by
  have hu1 : (↑(u 1) : M) ∈ N := by
    have h1 := hmul 1 1
    rwa [mul_one, Units.mul_inv_cancel_right] at h1
  have h1 := pair_mul N (↑(u 1)⁻¹ : M) 1 ⟨↑(u 1), hu1⟩
  have h2 := mk_tprod_one (N := N) ![(1 : M), 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, op_one] at h2
  rw [← Algebra.TensorProduct.one_def, one_smul] at h2
  rw [centralSum_apply]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← h2, ← pair_apply]
  simpa only [Units.inv_mul, mul_one] using h1.symm

/-- Let the units `u g`, indexed by a finite group, normalise `N`, with `M = ⊕ N u g` and
`u g u k` in `N u (g k)`, and let `W i` be spaces of families of scalars such that the
sub-bimodules `centralSpan N u (W i)` of `M ⊗_N M` are irreducible and the translates on the
left of the spaces `W i` contain the family with `1` at the unit and `0` elsewhere. Then every
irreducible `M`-`M` sub-bimodule of a tensor power `M ⊗_N ⋯ ⊗_N M` is isomorphic to some
`centralSpan N u (W i)`. -/
theorem exists_linearEquiv_centralSpan_of_isSimpleModule (u : G → Mˣ)
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hu' : ∀ g, ∀ n ∈ N, (↑(u g)⁻¹ : M) * n * ↑(u g) ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hind : ∀ a : G → M, (∀ g, a g ∈ N) → ∑ g, a g * ↑(u g) = 0 → ∀ g, a g = 0)
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) {I : Type*}
    (W : I → Submodule ℂ (G → ℂ))
    (hY : ∀ i, IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (centralSpan N u (W i)))
    (hsup : (fun g : G => if g = 1 then (1 : ℂ) else 0) ∈
      ⨆ i, ⨆ k : G, (W i).map (LinearMap.funLeft ℂ ℂ fun g => k * g)) {j : ℕ}
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPowerSucc N j))
    (hS : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S) :
    ∃ i, Nonempty (S ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      centralSpan N u (W i)) := by
  classical
  have h := existsUnique_sum_mul_unit u hdec hind
  choose L hL using exists_linearMap_centralSum_mul_left u h hu hmul
  have hex : ∀ s : Fin (j + 1) → G,
      ∃ f : TensorPowerSucc N 1 →ₗ[M ⊗[ℂ] Mᵐᵒᵖ] TensorPowerSucc N j,
        TensorPowerSucc.mk N j (FreePower.tprod j fun i => (↑(u (s i)) : M)) ∈
          LinearMap.range f := by
    intro s
    obtain ⟨p, -, -, hp⟩ := exists_unit_smul_mk_tprod_units (N := N) j (fun i => u (s i))
      (fun i => hu (s i)) (fun i => hu' (s i))
    exact exists_linearMap_one_mem_range_of_smul_eq _ p hp
  choose f hf using hex
  have key : ∀ (s : Fin (j + 1) → G) (w : TensorPowerSucc N 1),
      f s w ∈ ⨆ q : (Fin (j + 1) → G) × I × G,
        Submodule.map (restrictEnv N ⊤ ⊤ ((f q.1).comp (L q.2.2))) (centralSpan N u (W q.2.1)) := by
    intro s
    have h1 : ∀ c ∈ ⨆ i, ⨆ k : G, (W i).map (LinearMap.funLeft ℂ ℂ fun g => k * g),
        f s (centralSum N u c) ∈ ⨆ q : (Fin (j + 1) → G) × I × G,
          Submodule.map (restrictEnv N ⊤ ⊤ ((f q.1).comp (L q.2.2)))
            (centralSpan N u (W q.2.1)) := by
      intro c hc
      induction hc using Submodule.iSup_induction' with
      | mem i c hc =>
        induction hc using Submodule.iSup_induction' with
        | mem k c hc =>
          obtain ⟨c₀, hc₀, rfl⟩ := hc
          have h2 : centralSum N u (LinearMap.funLeft ℂ ℂ (fun g => k * g) c₀) =
              L k (centralSum N u c₀) := (hL k c₀).symm
          rw [h2]
          exact Submodule.mem_iSup_of_mem (s, i, k)
            ⟨centralSum N u c₀, Submodule.subset_span ⟨c₀, hc₀, rfl⟩, rfl⟩
        | zero =>
          rw [map_zero, map_zero]
          exact Submodule.zero_mem _
        | add x y _ _ hx hy =>
          rw [map_add, map_add]
          exact Submodule.add_mem _ hx hy
      | zero =>
        rw [map_zero, map_zero]
        exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hx hy
    have h2 := h1 _ hsup
    rw [centralSum_ite_one u hmul] at h2
    intro w
    induction w using TensorPowerSucc.induction_one with
    | tmul a b =>
      rw [map_smul]
      exact tmul_smul_mem N ⊤ ⊤ _ Algebra.mem_top Algebra.mem_top h2
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  have hg : ⨆ q : (Fin (j + 1) → G) × I × G,
      Submodule.map (restrictEnv N ⊤ ⊤ ((f q.1).comp (L q.2.2))) (centralSpan N u (W q.2.1)) =
        ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine TensorPowerSucc.induction_unitFamily u hu hdec x (fun s a ha => ?_)
      (Submodule.zero_mem _) (fun x y hx hy => Submodule.add_mem _ hx hy)
    obtain ⟨w, hw⟩ := hf s
    rw [← hw]
    exact tmul_smul_mem N ⊤ ⊤ _ Algebra.mem_top Algebra.mem_top (key s w)
  obtain ⟨q, hq⟩ := exists_linearEquiv_of_iSup_map_eq_top
    (fun q : (Fin (j + 1) → G) × I × G => centralSpan N u (W q.2.1)) (fun q => hY q.2.1)
    (fun q => restrictEnv N ⊤ ⊤ ((f q.1).comp (L q.2.2))) hg S hS
  exact ⟨q.2.1, hq⟩

end Classes

section Left

variable {G : Type*} [Fintype G]

/-- Let `N` be a simple ring with trivial centraliser in `M` and let the units `u g` normalise
`N`, with `M = ∑ N u g`. Then every irreducible `M`-`N` sub-bimodule of a tensor power
`M ⊗_N ⋯ ⊗_N M` is isomorphic to `M`. -/
theorem nonempty_linearEquiv_top_left_of_isSimpleModule_of_unitFamily (hN : IsSimpleRing N)
    (u : G → Mˣ) (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hu' : ∀ g, ∀ n ∈ N, (↑(u g)⁻¹ : M) * n * ↑(u g) ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) {k : ℕ}
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
    (hS : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) S) :
    Nonempty (S ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0))) := by
  obtain ⟨-, h⟩ := exists_linearEquiv_of_isSimpleModule_top_left u hu hu' hdec
    (fun _ : Unit => (⊤ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0)))
    (fun _ => isSimpleModule_top_of_unitFamily hN u hu hu' hdec hcent le_top le_rfl (Or.inl rfl))
    (by simp) S hS
  exact h

end Left

section Graph

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **The dual principal graph of a crossed product by a finite group**, in algebraic form. Let
`N` be a simple ring with trivial centraliser in `M` and let the units `u g`, indexed by a
finite group `G`, normalise `N`, with `M = ⊕ N u g` and `u g u k` in `N u (g k)`. Let the
spaces `W i` of functions on `G` be invariant under the translations on the right, irreducible
and pairwise not isomorphic as representations of `G`, of dimensions `d i`, with `W i₀` the
constants, and suppose that their translates on the left contain the function that is `1` at
the unit and `0` elsewhere. Then the dual principal graph of `N` in `M` has one `M`-`N`
bimodule, `M`, joined by `d i` edges to the `M`-`M` bimodule of index `i`, the sub-bimodule of
`M ⊗_N M` generated by the elements `∑ c g • (u g⁻¹ ⊗ u g)` with `c` in `W i`; the base vertex
is the one of index `i₀`. -/
theorem isDualPrincipalGraph_of_unitFamily (hN : IsSimpleRing N) (u : G → Mˣ)
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hu' : ∀ g, ∀ n ∈ N, (↑(u g)⁻¹ : M) * n * ↑(u g) ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hind : ∀ a : G → M, (∀ g, a g ∈ N) → ∑ g, a g * ↑(u g) = 0 → ∀ g, a g = 0)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) {I : Type*}
    (W : I → Submodule ℂ (G → ℂ)) (d : I → ℕ) (i₀ : I)
    (hinv : ∀ i, ∀ c ∈ W i, ∀ k : G, (fun g => c (g * k)) ∈ W i) (hne : ∀ i, W i ≠ ⊥)
    (hirr : ∀ i, ∀ W' : Submodule ℂ (G → ℂ), W' ≤ W i →
      (∀ c ∈ W', ∀ k : G, (fun g => c (g * k)) ∈ W') → W' = ⊥ ∨ W' = W i)
    (hiso : ∀ i j, ∀ φ : (G → ℂ) →ₗ[ℂ] (G → ℂ), (∀ c ∈ W i, φ c ∈ W j) →
      (∀ c ∈ W i, ∀ k : G, φ (fun g => c (g * k)) = fun g => φ c (g * k)) →
      (∀ c ∈ W i, φ c = 0 → c = 0) → (∀ c' ∈ W j, ∃ c ∈ W i, φ c = c') → i = j)
    (hsup : (fun g : G => if g = 1 then (1 : ℂ) else 0) ∈
      ⨆ i, ⨆ k : G, (W i).map (LinearMap.funLeft ℂ ℂ fun g => k * g))
    (hd : ∀ i, Module.finrank ℂ (W i) = d i) (h₀ : W i₀ = ℂ ∙ fun _ => 1) :
    IsDualPrincipalGraph N
      (⟨fun v w => if v.isSome = w.isSome then 0 else v.elim 0 d + w.elim 0 d,
        fun v w => by cases v <;> cases w <;> simp, some i₀⟩ : PointedGraph (Option I)) := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  have h := existsUnique_sum_mul_unit u hdec hind
  refine ⟨finite_and_projective_of_free N _ hdec hind, fun v => match v with
    | none => Sum.inl ⟨1, ⊤⟩
    | some i => Sum.inr ⟨2, centralSpan N u (W i)⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (_ | i)
    · exact isSimpleModule_top_of_unitFamily hN u hu hu' hdec hcent le_top le_rfl (Or.inl rfl)
    · exact isSimpleModule_centralSpan hN u hu hu' hdec hind hcent hmul (hinv i) (hne i) (hirr i)
  · rintro (_ | i) (_ | j) hij
    · rfl
    · exact hij.elim
    · exact hij.elim
    · obtain ⟨e⟩ := hij
      obtain ⟨φ, h1, h2, h3, h4⟩ := exists_linearMap_of_linearEquiv_centralSpan u h hu hdec
        hcent hmul (hinv i) (hinv j) e
      exact congrArg some (hiso i j φ h1 h2 h3 h4)
  · rintro (⟨k, S⟩ | ⟨k, S⟩) hL
    · exact ⟨none, nonempty_linearEquiv_top_left_of_isSimpleModule_of_unitFamily hN u hu hu'
        hdec hcent S hL⟩
    · obtain ⟨i, hi⟩ := exists_linearEquiv_centralSpan_of_isSimpleModule u hu hu' hdec hind
        hmul W (fun i => isSimpleModule_centralSpan hN u hu hu' hdec hind hcent hmul (hinv i)
          (hne i) (hirr i)) hsup S hL
      exact ⟨some i, hi⟩
  · rintro (_ | i) (_ | j)
    · rfl
    · show 0 + d j = _
      rw [zero_add]
      exact ((finrank_linearMap_centralSpan_top u hu hdec hind hcent hmul (hinv j) _
        rfl).trans (hd j)).symm
    · exact ((finrank_linearMap_centralSpan_top u hu hdec hind hcent hmul (hinv i) _
        rfl).trans (hd i)).symm
    · rfl
  · obtain ⟨e⟩ := nonempty_linearEquiv_centralSpan_const hN u hu hu' hdec hind hcent hmul
    show Nonempty (↥(centralSpan N u (W i₀)) ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ]
      (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥(unitSubBimodule N ⊤ ⊤).2)
    rw [h₀]
    exact ⟨e.trans (LinearEquiv.ofEq _ _ (Submodule.eq_top_iff'.2 fun x =>
      (TensorPowerSucc.mem_span_mk_one_iff N ⊤ x).2 Algebra.mem_top).symm)⟩

end Graph

section Representations

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A subspace of a line is zero or the line. -/
theorem eq_bot_or_eq_of_le_span_singleton {v : V} {W' : Submodule ℂ V} (h : W' ≤ ℂ ∙ v) :
    W' = ⊥ ∨ W' = ℂ ∙ v := by
  by_cases hbot : W' = ⊥
  · exact Or.inl hbot
  · obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W').1 hbot
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (h hw)
    have ha : a ≠ 0 := fun ha => hw0 (by rw [ha, zero_smul])
    refine Or.inr (le_antisymm h ((Submodule.span_singleton_le_iff_mem v W').2 ?_))
    have h1 := W'.smul_mem a⁻¹ hw
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h1

/-- A linear map that sends a subspace bijectively onto a second one: the two subspaces have the
same dimension. -/
theorem finrank_eq_of_bijOn (φ : V →ₗ[ℂ] V) {W W' : Submodule ℂ V} (h1 : ∀ c ∈ W, φ c ∈ W')
    (h3 : ∀ c ∈ W, φ c = 0 → c = 0) (h4 : ∀ c' ∈ W', ∃ c ∈ W, φ c = c') :
    Module.finrank ℂ W = Module.finrank ℂ W' :=
  (LinearEquiv.ofBijective (φ.restrict h1)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx =>
        Subtype.ext (h3 x x.2 (congrArg Subtype.val hx)),
      fun y => by
        obtain ⟨c, hc, e⟩ := h4 y y.2
        exact ⟨⟨c, hc⟩, Subtype.ext e⟩⟩).finrank_eq

end Representations

section PermThree

open Equiv

/-- The three irreducible representations of the symmetric group on three letters, inside the
functions on the group with the translations on the right: the constants, the multiples of the
signature, and the functions `g ↦ a (g⁻¹ 0)` for the families `a` of three scalars of sum
zero. -/
noncomputable def permThreeRep : Fin 3 → Submodule ℂ (Perm (Fin 3) → ℂ) :=
  ![ℂ ∙ fun _ => 1, ℂ ∙ fun g => ((Perm.sign g : ℤ) : ℂ),
    (LinearMap.ker (∑ i : Fin 3, (LinearMap.proj i : (Fin 3 → ℂ) →ₗ[ℂ] ℂ))).map
      (LinearMap.funLeft ℂ ℂ fun g : Perm (Fin 3) => g⁻¹ 0)]

/-- The third of the spaces `permThreeRep`. -/
theorem mem_permThreeRep_two {c : Perm (Fin 3) → ℂ} :
    c ∈ permThreeRep 2 ↔ ∃ a : Fin 3 → ℂ, a 0 + a 1 + a 2 = 0 ∧ c = fun g => a (g⁻¹ 0) := by
  show c ∈ (LinearMap.ker (∑ i : Fin 3, (LinearMap.proj i : (Fin 3 → ℂ) →ₗ[ℂ] ℂ))).map
      (LinearMap.funLeft ℂ ℂ fun g : Perm (Fin 3) => g⁻¹ 0) ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sum_apply, Fin.sum_univ_three] at ha
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, ?_, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sum_apply, Fin.sum_univ_three]
    exact ha

/-- The spaces `permThreeRep` are invariant under the translations on the right. -/
theorem permThreeRep_invariant (i : Fin 3) {c : Perm (Fin 3) → ℂ} (hc : c ∈ permThreeRep i)
    (k : Perm (Fin 3)) : (fun g => c (g * k)) ∈ permThreeRep i := by
  match i with
  | 0 =>
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hc
    exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩
  | 1 =>
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hc
    refine Submodule.mem_span_singleton.2 ⟨a * ((Perm.sign k : ℤ) : ℂ), funext fun g => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Units.val_mul, Int.cast_mul]
    ring
  | 2 =>
    obtain ⟨a, ha, rfl⟩ := mem_permThreeRep_two.1 hc
    refine mem_permThreeRep_two.2 ⟨fun i => a (k⁻¹ i), ?_, funext fun g => ?_⟩
    · have h1 := Equiv.sum_comp k⁻¹ a
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at h1
      rw [h1]
      exact ha
    · simp only [mul_inv_rev, Perm.mul_apply]

/-- The spaces `permThreeRep` have dimensions `1`, `1` and `2`. -/
theorem finrank_permThreeRep (i : Fin 3) :
    Module.finrank ℂ (permThreeRep i) = ![1, 1, 2] i := by
  match i with
  | 0 =>
    exact finrank_span_singleton fun h => one_ne_zero (congrFun h 1)
  | 1 =>
    refine finrank_span_singleton fun h => ?_
    have h1 := congrFun h 1
    simp at h1
  | 2 =>
    have hinj : Function.Injective (LinearMap.funLeft ℂ ℂ fun g : Perm (Fin 3) => g⁻¹ 0) :=
      LinearMap.funLeft_injective_of_surjective ℂ ℂ _ fun j => ⟨swap 0 j, by simp⟩
    have h1 := (Submodule.equivMapOfInjective _ hinj
      (LinearMap.ker (∑ i : Fin 3, (LinearMap.proj i : (Fin 3 → ℂ) →ₗ[ℂ] ℂ)))).finrank_eq
    have h2 := LinearMap.finrank_range_add_finrank_ker
      (∑ i : Fin 3, (LinearMap.proj i : (Fin 3 → ℂ) →ₗ[ℂ] ℂ))
    have h3 : LinearMap.range (∑ i : Fin 3, (LinearMap.proj i : (Fin 3 → ℂ) →ₗ[ℂ] ℂ)) = ⊤ := by
      refine LinearMap.range_eq_top.2 fun x => ⟨Pi.single 0 x, ?_⟩
      simp [Fin.sum_univ_three]
    rw [h3, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h2
    show Module.finrank ℂ ↥((LinearMap.ker (∑ i : Fin 3,
      (LinearMap.proj i : (Fin 3 → ℂ) →ₗ[ℂ] ℂ))).map
        (LinearMap.funLeft ℂ ℂ fun g : Perm (Fin 3) => g⁻¹ 0)) = 2
    omega

/-- The spaces `permThreeRep` are irreducible. -/
theorem permThreeRep_irreducible (i : Fin 3) (W' : Submodule ℂ (Perm (Fin 3) → ℂ))
    (hle : W' ≤ permThreeRep i)
    (hW' : ∀ c ∈ W', ∀ k : Perm (Fin 3), (fun g => c (g * k)) ∈ W') :
    W' = ⊥ ∨ W' = permThreeRep i := by
  match i with
  | 0 => exact eq_bot_or_eq_of_le_span_singleton hle
  | 1 => exact eq_bot_or_eq_of_le_span_singleton hle
  | 2 =>
    by_cases hbot : W' = ⊥
    · exact Or.inl hbot
    refine Or.inr (le_antisymm hle ?_)
    obtain ⟨c, hcW', hc0⟩ := (Submodule.ne_bot_iff W').1 hbot
    obtain ⟨a, ha, rfl⟩ := mem_permThreeRep_two.1 (hle hcW')
    have hstd : ∀ (b : Fin 3 → ℂ) (σ : Perm (Fin 3)), (fun g : Perm (Fin 3) => b (g⁻¹ 0)) ∈ W' →
        (fun g : Perm (Fin 3) => b (σ (g⁻¹ 0))) ∈ W' := by
      intro b σ hb
      have h1 := hW' _ hb σ⁻¹
      simpa only [mul_inv_rev, inv_inv, Perm.mul_apply] using h1
    have hpq : ∃ p q : Fin 3, p ≠ q ∧ a p ≠ a q := by
      by_contra hcon
      push Not at hcon
      have h01 := hcon 0 1 (by decide)
      have h02 := hcon 0 2 (by decide)
      have ha0 : a 0 = 0 := by
        linear_combination (1 / 3 : ℂ) * ha + (1 / 3 : ℂ) * h01 + (1 / 3 : ℂ) * h02
      have hall : ∀ i, a i = 0 := by
        intro i
        fin_cases i
        · exact ha0
        · exact h01 ▸ ha0
        · exact h02 ▸ ha0
      exact hc0 (funext fun g => hall _)
    obtain ⟨p, q, hpq, hapq⟩ := hpq
    have hdiff : (fun g : Perm (Fin 3) =>
        (Pi.single p (1 : ℂ) - Pi.single q 1 : Fin 3 → ℂ) (g⁻¹ 0)) ∈ W' := by
      have h1 := W'.smul_mem (a p - a q)⁻¹ (W'.sub_mem hcW' (hstd a (swap p q) hcW'))
      convert h1 using 1
      funext g
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      generalize g⁻¹ 0 = x
      have hne : a p - a q ≠ 0 := sub_ne_zero.2 hapq
      rcases eq_or_ne x p with rfl | hxp
      · rw [if_pos rfl, if_neg hpq, swap_apply_left, sub_zero, inv_mul_cancel₀ hne]
      · rcases eq_or_ne x q with rfl | hxq
        · rw [if_neg hxp, if_pos rfl, swap_apply_right]
          field_simp
          ring
        · rw [if_neg hxp, if_neg hxq, swap_apply_of_ne_of_ne hxp hxq, sub_self, sub_self,
            mul_zero]
    have hall : ∀ x y : Fin 3, x ≠ y → (fun g : Perm (Fin 3) =>
        (Pi.single x (1 : ℂ) - Pi.single y 1 : Fin 3 → ℂ) (g⁻¹ 0)) ∈ W' := by
      intro x y hxy
      obtain ⟨σ, hσp, hσq⟩ := (by decide : ∀ p q x y : Fin 3, p ≠ q → x ≠ y →
        ∃ σ : Perm (Fin 3), σ p = x ∧ σ q = y) p q x y hpq hxy
      have h1 := hstd _ σ⁻¹ hdiff
      convert h1 using 1
      funext g
      simp only [Pi.sub_apply, Pi.single_apply, ← hσp, ← hσq, Perm.inv_eq_iff_eq]
    intro c hc
    obtain ⟨b, hb, rfl⟩ := mem_permThreeRep_two.1 hc
    have h1 := W'.add_mem (W'.smul_mem (b 1) (hall 1 0 (by decide)))
      (W'.smul_mem (b 2) (hall 2 0 (by decide)))
    convert h1 using 1
    funext g
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    generalize g⁻¹ 0 = z
    fin_cases z
    · simp
      linear_combination hb
    · simp
    · simp

/-- The spaces `permThreeRep` are pairwise not isomorphic as representations: a linear map that
commutes with the translations on the right and sends one of them bijectively onto a second one
exists only when they are the same. -/
theorem permThreeRep_eq_of_bijOn (i j : Fin 3) (φ : (Perm (Fin 3) → ℂ) →ₗ[ℂ] (Perm (Fin 3) → ℂ))
    (h1 : ∀ c ∈ permThreeRep i, φ c ∈ permThreeRep j)
    (h2 : ∀ c ∈ permThreeRep i, ∀ k : Perm (Fin 3),
      φ (fun g => c (g * k)) = fun g => φ c (g * k))
    (h3 : ∀ c ∈ permThreeRep i, φ c = 0 → c = 0)
    (h4 : ∀ c' ∈ permThreeRep j, ∃ c ∈ permThreeRep i, φ c = c') : i = j := by
  have hfin := finrank_eq_of_bijOn φ h1 h3 h4
  rw [finrank_permThreeRep, finrank_permThreeRep] at hfin
  rcases (by decide : ∀ i j : Fin 3, (![1, 1, 2] : Fin 3 → ℕ) i = ![1, 1, 2] j →
    i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) i j hfin with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exfalso
    have hmem : (fun _ : Perm (Fin 3) => (1 : ℂ)) ∈ permThreeRep 0 :=
      Submodule.mem_span_singleton_self _
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (h1 _ hmem)
    have e := congrFun (h2 _ hmem (swap 0 1)) 1
    rw [← hb] at e
    simp only [Pi.smul_apply, smul_eq_mul, one_mul, Perm.sign_one, Units.val_one, Int.cast_one,
      mul_one, Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), Units.val_neg, Int.cast_neg,
      mul_neg] at e
    have hb0 : b = 0 := by linear_combination (1 / 2 : ℂ) * e
    rw [hb0, zero_smul] at hb
    exact one_ne_zero (congrFun (h3 _ hmem hb.symm) 1)
  · exfalso
    have hmem : (fun g : Perm (Fin 3) => ((Perm.sign g : ℤ) : ℂ)) ∈ permThreeRep 1 :=
      Submodule.mem_span_singleton_self _
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (h1 _ hmem)
    have e := h2 _ hmem (swap 0 1)
    have e1 : (fun g : Perm (Fin 3) => ((Perm.sign (g * swap 0 1) : ℤ) : ℂ)) =
        (-1 : ℂ) • fun g : Perm (Fin 3) => ((Perm.sign g : ℤ) : ℂ) := by
      funext g
      simp [Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    rw [e1, map_smul, ← hb] at e
    have e2 := congrFun e 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at e2
    have hb0 : b = 0 := by linear_combination (-1 / 2 : ℂ) * e2
    rw [hb0, zero_smul] at hb
    have h5 := congrFun (h3 _ hmem hb.symm) 1
    simp at h5

/-- The translates on the left of the spaces `permThreeRep` contain the function that is `1` at
the unit of the group and `0` elsewhere. -/
theorem ite_one_mem_iSup_permThreeRep :
    (fun g : Perm (Fin 3) => if g = 1 then (1 : ℂ) else 0) ∈
      ⨆ i, ⨆ k : Perm (Fin 3), (permThreeRep i).map (LinearMap.funLeft ℂ ℂ fun g => k * g) := by
  have e : (fun g : Perm (Fin 3) => if g = 1 then (1 : ℂ) else 0) =
      (1 / 6 : ℂ) • (fun _ => 1) + (1 / 6 : ℂ) • (fun g => ((Perm.sign g : ℤ) : ℂ)) +
        ∑ j : Fin 3, (1 / 3 : ℂ) • LinearMap.funLeft ℂ ℂ (fun g => swap 0 j * g)
          (fun g : Perm (Fin 3) => (Pi.single j (1 : ℂ) - fun _ => 1 / 3 : Fin 3 → ℂ) (g⁻¹ 0)) := by
    funext g
    have hz := (by decide : ∀ g : Perm (Fin 3), 6 * (if g = 1 then (1 : ℤ) else 0) =
      1 + ((Perm.sign g : ℤˣ) : ℤ) + 2 * (∑ j : Fin 3, if g⁻¹ j = j then (1 : ℤ) else 0) - 2) g
    have hc := congrArg (Int.cast : ℤ → ℂ) hz
    push_cast at hc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.single_apply,
      LinearMap.funLeft_apply, mul_inv_rev, Perm.mul_apply, swap_inv, swap_apply_left,
      Fin.sum_univ_three] at hc ⊢
    linear_combination (1 / 6 : ℂ) * hc
  rw [e]
  refine add_mem (add_mem ?_ ?_) (Submodule.sum_mem _ fun j _ => ?_)
  · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem 1
      ⟨fun _ => 1, Submodule.mem_span_singleton_self _, rfl⟩))
  · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem 1
      ⟨fun g => ((Perm.sign g : ℤ) : ℂ), Submodule.mem_span_singleton_self _,
        funext fun g => by simp [LinearMap.funLeft_apply]⟩))
  · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 2
      (Submodule.mem_iSup_of_mem (swap 0 j) ⟨_, mem_permThreeRep_two.2
        ⟨Pi.single j (1 : ℂ) - fun _ => 1 / 3, by fin_cases j <;> simp <;> norm_num, rfl⟩, rfl⟩))

end PermThree

end Subfactor
