/-
Graded modules over the quantum group of a connected reductive group: characters and, in rank
one, Weyl modules.
-/
import Canon.QuantumGroup.ReductiveDatum
import Canon.Lemmas.QuantumGroup.RestrictedWeightCharacter
import Canon.Lemmas.QuantumGroup.RestrictedWeylKBinomial
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Graded modules over the quantum group of a reductive group

Let `G` be the root datum of a connected reductive group with weight lattice `Λ`, `k` a
commutative ring and `q` a unit of `k`.  This file builds actions of the restricted quantum
group `RestrictedUq G.latticeDatum k q` on `k`-modules, with gradings by `Λ`, and proves for
them the properties that make them objects of `Rep_q(G)`; it does not use the category.

* `QuantumGroup.singleDegree k M x`: the grading of a module `M` that puts all of `M` in the
  degree `x`.
* `QuantumGroup.coordDegree k f`: the grading of `ι → k` in which the `j`-th basis vector has
  the degree `f j`.
* `QuantumGroup.ReductiveDatum.characterRep G k q x hx M`: for a weight `x` that pairs to `0`
  with every simple coroot, a character of `G`, the action on `M` through the weight
  character of `x`.
* `QuantumGroup.ReductiveDatum.weylRep G k q lam n hn`: in rank one, for a weight `lam` with
  `⟨lam, α^∨⟩ = n ≥ 0`, the Weyl module of highest weight `lam`, on `k ^ (n + 1)`.
-/

namespace QuantumGroup

section Gradings

variable {Λ : Type*} (k : Type*) [CommRing k] (M : Type*) [AddCommGroup M] [Module k M]

/-- The grading of the module `M` concentrated in the degree `x`: the piece of degree `x` is
`M` and the others are `0`. -/
def singleDegree (x y : Λ) : Submodule k M :=
  ⨆ _ : y = x, ⊤

/-- The piece of degree `x` of the grading concentrated in `x` is the whole module. -/
theorem singleDegree_self (x : Λ) : singleDegree k M x x = ⊤ :=
  iSup_pos rfl

/-- The pieces of the other degrees of the grading concentrated in `x` are zero. -/
theorem singleDegree_of_ne {x y : Λ} (h : y ≠ x) : singleDegree k M x y = ⊥ :=
  iSup_neg h

/-- A vector of a degree other than `x`, for the grading concentrated in `x`, is zero. -/
theorem eq_zero_of_mem_singleDegree {x y : Λ} (h : y ≠ x) {v : M}
    (hv : v ∈ singleDegree k M x y) : v = 0 := by
  rw [singleDegree_of_ne k M h] at hv
  exact (Submodule.mem_bot k).mp hv

/-- The pieces of the grading concentrated in one degree are independent. -/
theorem iSupIndep_singleDegree (x : Λ) : iSupIndep (singleDegree k M x) := by
  intro y
  by_cases h : y = x
  · have h2 : (⨆ z, ⨆ (_ : z ≠ y), singleDegree k M x z) = ⊥ := by
      simp only [iSup_eq_bot]
      intro z hz
      exact singleDegree_of_ne k M (h ▸ hz)
    rw [h2]
    exact disjoint_bot_right
  · rw [singleDegree_of_ne k M h]
    exact disjoint_bot_left

/-- The pieces of the grading concentrated in one degree span the module. -/
theorem iSup_singleDegree (x : Λ) : ⨆ y, singleDegree k M x y = ⊤ :=
  top_unique (le_iSup_of_le x (singleDegree_self k M x).ge)

variable {ι : Type*} (f : ι → Λ)

/-- The grading of `ι → k` by a function `f : ι → Λ`: the piece of degree `x` consists of the
vectors whose coordinates vanish outside the fibre of `f` over `x`, so that the `j`-th basis
vector has the degree `f j`. -/
def coordDegree (x : Λ) : Submodule k (ι → k) where
  carrier := {v | ∀ j, f j ≠ x → v j = 0}
  add_mem' := fun ha hb j hj => by rw [Pi.add_apply, ha j hj, hb j hj, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c v hv j hj => by rw [Pi.smul_apply, hv j hj, smul_zero]

/-- A vector has the degree `x` when its coordinates vanish outside the fibre over `x`. -/
theorem mem_coordDegree {x : Λ} {v : ι → k} :
    v ∈ coordDegree k f x ↔ ∀ j, f j ≠ x → v j = 0 :=
  Iff.rfl

/-- The `j`-th basis vector, and its multiples, have the degree `f j`. -/
theorem single_mem_coordDegree [DecidableEq ι] (j : ι) (c : k) :
    Pi.single j c ∈ coordDegree k f (f j) := by
  intro l hl
  rw [Pi.single_apply, if_neg fun h => hl (congrArg f h)]

/-- The pieces of the grading by a function are independent. -/
theorem iSupIndep_coordDegree : iSupIndep (coordDegree k f) := by
  intro x
  rw [Submodule.disjoint_def]
  intro v hv hv2
  have h : (⨆ y, ⨆ (_ : y ≠ x), coordDegree k f y) ≤
      (⨅ j, ⨅ (_ : f j = x), LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ : ι => k) j)) := by
    refine iSup₂_le fun y hy => le_iInf₂ fun j hj => ?_
    intro w hw
    exact LinearMap.mem_ker.mpr (hw j (hj ▸ hy.symm))
  have h3 := h hv2
  funext j
  by_cases hj : f j = x
  · have h4 := (Submodule.mem_iInf _).mp h3 j
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp h4 hj)
  · exact hv j hj

/-- The pieces of the grading by a function span the module, for a finite index type. -/
theorem iSup_coordDegree [Fintype ι] : ⨆ x, coordDegree k f x = ⊤ := by
  classical
  refine eq_top_iff.mpr fun v _ => ?_
  rw [← Finset.univ_sum_single v]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.mem_iSup_of_mem (f j) (single_mem_coordDegree k f j (v j))

end Gradings

namespace ReductiveDatum

open RestrictedUq

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type*) [CommRing k] (q : kˣ)

section Character

variable {x : Λ} (hx : ∀ i, G.coroot i x = 0) (M : Type*) [AddCommGroup M] [Module k M]

include hx in
/-- A weight that pairs to `0` with every simple coroot pairs to `0` with the coweights of the
elements `K_i`. -/
theorem eval_latticeDatum_root_eq_zero (i : I) :
    AddMonoidHom.eval x (G.latticeDatum.root i) = 0 := by
  rw [G.latticeDatum_root, AddMonoidHom.eval_apply_apply, AddMonoidHom.smul_apply, hx i,
    smul_zero]

/-- The action of the quantum group of `G` on a module `M` through the character of a weight
`x` that pairs to `0` with every simple coroot: `K_μ` acts by `q ^ ⟨x, μ⟩` and the divided
powers `E_i^(r)`, `F_i^(r)`, `r ≠ 0`, act by zero. -/
noncomputable def characterRep : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k M :=
  weightRep G.latticeDatum k q (AddMonoidHom.eval x) (G.eval_latticeDatum_root_eq_zero hx) M

/-- Through the character of `x`, the element `K_μ` multiplies the vectors of each degree `y`
of the grading concentrated in `x` by `q ^ ⟨y, μ⟩`. -/
theorem characterRep_K_apply (μ : Λ →+ ℤ) (y : Λ) (v : M) (hv : v ∈ singleDegree k M x y) :
    G.characterRep k q hx M (K G.latticeDatum k q μ) v = ((q ^ μ y : kˣ) : k) • v := by
  by_cases h : y = x
  · rw [h, characterRep, weightRep_K, AddMonoidHom.eval_apply_apply]
  · rw [eq_zero_of_mem_singleDegree k M h hv, map_zero, smul_zero]

/-- Through the character of `x`, the binomial element `[K_i; c choose t]` multiplies the
vectors of each degree `y` of the grading concentrated in `x` by the Gaussian binomial
coefficient `[⟨y, α_i^∨⟩ + c choose t]` at `q ^ d i`. -/
theorem characterRep_kBinomial_apply (i : I) (c : ℤ) (t : ℕ) (y : Λ) (v : M)
    (hv : v ∈ singleDegree k M x y) :
    G.characterRep k q hx M (kBinomial G.latticeDatum k q i c t) v =
      qBinomialInt (q ^ G.cartan.d i) (G.coroot i y + c) t • v := by
  by_cases h : y = x
  · rw [h, characterRep, weightRep_kBinomial, hx i, zero_add]
  · rw [eq_zero_of_mem_singleDegree k M h hv, map_zero, smul_zero]

/-- Through a character, `E_i^(r)` sends the vectors of degree `y` of the grading concentrated
in `x` to vectors of degree `y + r α_i`. -/
theorem characterRep_E_mem (i : I) (r : ℕ) (y : Λ) (v : M) (hv : v ∈ singleDegree k M x y) :
    G.characterRep k q hx M (E G.latticeDatum k q i r) v ∈
      singleDegree k M x (y + r • G.root i) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · rw [h, E_zero, map_one, Module.End.one_apply, zero_smul, add_zero]
    exact hv
  · rw [characterRep, weightRep_E _ _ _ _ _ _ i h.ne']
    exact Submodule.zero_mem _

/-- Through a character, `F_i^(r)` sends the vectors of degree `y` of the grading concentrated
in `x` to vectors of degree `y - r α_i`. -/
theorem characterRep_F_mem (i : I) (r : ℕ) (y : Λ) (v : M) (hv : v ∈ singleDegree k M x y) :
    G.characterRep k q hx M (F G.latticeDatum k q i r) v ∈
      singleDegree k M x (y - r • G.root i) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · rw [h, F_zero, map_one, Module.End.one_apply, zero_smul, sub_zero]
    exact hv
  · rw [characterRep, weightRep_F _ _ _ _ _ _ i h.ne']
    exact Submodule.zero_mem _

/-- Through a character, only `E_i^(0)` can fail to kill a vector. -/
theorem characterRep_finite_E (i : I) (v : M) :
    {r : ℕ | G.characterRep k q hx M (E G.latticeDatum k q i r) v ≠ 0}.Finite :=
  (Set.finite_singleton 0).subset fun r hr => by
    by_contra h
    exact hr (weightRep_E _ _ _ _ _ _ i h v)

/-- Through a character, only `F_i^(0)` can fail to kill a vector. -/
theorem characterRep_finite_F (i : I) (v : M) :
    {r : ℕ | G.characterRep k q hx M (F G.latticeDatum k q i r) v ≠ 0}.Finite :=
  (Set.finite_singleton 0).subset fun r hr => by
    by_contra h
    exact hr (weightRep_F _ _ _ _ _ _ i h v)

end Character

section Weyl

variable [Unique I] (lam : Λ) (n : ℕ) (hn : G.coroot default lam = (n : ℤ))

include hn in
/-- In rank one, a weight `lam` with `⟨lam, α^∨⟩ = n` pairs to `d n` with the coweight of the
element `K_i`. -/
theorem eval_latticeDatum_root_default :
    AddMonoidHom.eval lam (G.latticeDatum.root default) =
      (G.cartan.d default : ℤ) * (n : ℤ) := by
  rw [G.latticeDatum_root, AddMonoidHom.eval_apply_apply, AddMonoidHom.smul_apply, hn,
    smul_eq_mul]

/-- For the generic parameter, `q_i - q_i⁻¹` is not zero. -/
theorem genericParameter_pow_d_sub_inv_ne_zero :
    ((genericParameter ℚ ^ G.cartan.d default : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((genericParameter ℚ ^ G.cartan.d default)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 :=
  val_sub_val_inv_ne_zero _
    (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one (G.cartan.d_pos default).ne')

/-- In rank one, the Weyl module of the quantum group of `G` with highest weight `lam`, where
`⟨lam, α^∨⟩ = n`, as an algebra map to the matrices of size `n + 1` over `k`: the base change
of the integral form of the Weyl module of the generic quantum group.  The basis vector `e_j`
has the weight `lam - j α`. -/
noncomputable def weylMatrixRep :
    RestrictedUq G.latticeDatum k q →ₐ[k] Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  letI := specializationAlgebra k q
  Sl2Weyl.baseChangeRep (genericParameter ℚ) G.latticeDatum (AddMonoidHom.eval lam) n
    G.genericParameter_pow_d_sub_inv_ne_zero (G.eval_latticeDatum_root_default lam n hn)
    (laurentSubalgebra ℤ ℚ) genericParameter_mem_laurentSubalgebra
    genericParameter_inv_mem_laurentSubalgebra k

/-- On the Weyl module the divided power `E^(r)` acts by the matrix of Gaussian binomials at
`q ^ d`: `E^(r) e_j = [n - j + r choose r] e_(j - r)`. -/
theorem weylMatrixRep_E (i : I) (r : ℕ) :
    G.weylMatrixRep k q lam n hn (E G.latticeDatum k q i r) =
      Sl2Weyl.EDiv (q ^ G.cartan.d default) n r := by
  let _ := specializationAlgebra k q
  have hr : qFactorial (genericParameter ℚ ^ G.cartan.d default) r ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (G.cartan.d_pos default).ne') r
  have h := Sl2Weyl.baseChangeRep_dividedPower_E (q := genericParameter ℚ)
    (R := G.latticeDatum) (wt := AddMonoidHom.eval lam) (n := n)
    (hv := G.genericParameter_pow_d_sub_inv_ne_zero)
    (hwt := G.eval_latticeDatum_root_default lam n hn) (T := laurentSubalgebra ℤ ℚ)
    (hq := genericParameter_mem_laurentSubalgebra)
    (hq' := genericParameter_inv_mem_laurentSubalgebra) (B := k) i r hr
    (Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, r, rfl⟩)))
  rw [map_unitOfMem_genericParameter k q] at h
  exact h

/-- On the Weyl module the divided power `F^(r)` acts by the matrix of Gaussian binomials at
`q ^ d`: `F^(r) e_j = [j + r choose r] e_(j + r)`. -/
theorem weylMatrixRep_F (i : I) (r : ℕ) :
    G.weylMatrixRep k q lam n hn (F G.latticeDatum k q i r) =
      Sl2Weyl.FDiv (q ^ G.cartan.d default) n r := by
  let _ := specializationAlgebra k q
  have hr : qFactorial (genericParameter ℚ ^ G.cartan.d default) r ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (G.cartan.d_pos default).ne') r
  have h := Sl2Weyl.baseChangeRep_dividedPower_F (q := genericParameter ℚ)
    (R := G.latticeDatum) (wt := AddMonoidHom.eval lam) (n := n)
    (hv := G.genericParameter_pow_d_sub_inv_ne_zero)
    (hwt := G.eval_latticeDatum_root_default lam n hn) (T := laurentSubalgebra ℤ ℚ)
    (hq := genericParameter_mem_laurentSubalgebra)
    (hq' := genericParameter_inv_mem_laurentSubalgebra) (B := k) i r hr
    (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, r, rfl⟩)))
  rw [map_unitOfMem_genericParameter k q] at h
  exact h

/-- On the Weyl module `K_μ` acts diagonally: `K_μ e_j = q ^ ⟨lam - j α, μ⟩ e_j`. -/
theorem weylMatrixRep_K (μ : Λ →+ ℤ) :
    G.weylMatrixRep k q lam n hn (K G.latticeDatum k q μ) =
      Matrix.diagonal fun j : Fin (n + 1) =>
        ((q ^ μ (lam - (j : ℕ) • G.root default) : kˣ) : k) := by
  let _ := specializationAlgebra k q
  have h := Sl2Weyl.baseChangeRep_K (q := genericParameter ℚ)
    (R := G.latticeDatum) (wt := AddMonoidHom.eval lam) (n := n)
    (hv := G.genericParameter_pow_d_sub_inv_ne_zero)
    (hwt := G.eval_latticeDatum_root_default lam n hn) (T := laurentSubalgebra ℤ ℚ)
    (hq := genericParameter_mem_laurentSubalgebra)
    (hq' := genericParameter_inv_mem_laurentSubalgebra) (B := k) μ
    (Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩))
  rw [map_unitOfMem_genericParameter k q] at h
  refine h.trans ?_
  congr 1
  funext j
  rw [AddMonoidHom.eval_apply_apply, G.latticeDatum_pairing, map_sub, map_nsmul, nsmul_eq_mul]

/-- On the Weyl module the binomial element `[K_i; c choose t]` acts diagonally, on `e_j` by
the Gaussian binomial coefficient `[n - 2 j + c choose t]` at `q ^ d`. -/
theorem weylMatrixRep_kBinomial (i : I) (c : ℤ) (t : ℕ) :
    G.weylMatrixRep k q lam n hn (kBinomial G.latticeDatum k q i c t) =
      Matrix.diagonal fun j : Fin (n + 1) =>
        qBinomialInt (q ^ G.cartan.d default) ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c) t := by
  let _ := specializationAlgebra k q
  obtain rfl : i = default := Subsingleton.elim _ _
  have h := Sl2Weyl.baseChangeRep_kBinom (q := genericParameter ℚ)
    (R := G.latticeDatum) (wt := AddMonoidHom.eval lam) (n := n)
    (hv := G.genericParameter_pow_d_sub_inv_ne_zero)
    (hwt := G.eval_latticeDatum_root_default lam n hn) (T := laurentSubalgebra ℤ ℚ)
    (hq := genericParameter_mem_laurentSubalgebra)
    (hq' := genericParameter_inv_mem_laurentSubalgebra) (B := k)
    (fun m hm h1 => hm (Int.natCast_inj.mp (ratFuncX_zpow_eq_one (m : ℤ)
      (by rw [zpow_natCast]; exact h1)))) c t
    (Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) G.latticeDatum ℤ default
      (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (G.cartan.d_pos default).ne') c t)
  rw [map_unitOfMem_genericParameter k q] at h
  exact h

/-- In rank one, the Weyl module of the quantum group of `G` with highest weight `lam`, where
`⟨lam, α^∨⟩ = n`, as an action on `k ^ (n + 1)`. -/
noncomputable def weylRep :
    RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k (Fin (n + 1) → k) :=
  (Matrix.toLinAlgEquiv' :
    Matrix (Fin (n + 1)) (Fin (n + 1)) k ≃ₐ[k] Module.End k (Fin (n + 1) → k)).toAlgHom.comp
      (G.weylMatrixRep k q lam n hn)

/-- The action on the Weyl module is the multiplication by the matrices. -/
theorem weylRep_apply (a : RestrictedUq G.latticeDatum k q) (v : Fin (n + 1) → k) :
    G.weylRep k q lam n hn a v = (G.weylMatrixRep k q lam n hn a).mulVec v :=
  rfl

/-- The grading of the Weyl module of highest weight `lam`: the basis vector `e_j` has the
degree `lam - j α`. -/
def weylDegree (x : Λ) : Submodule k (Fin (n + 1) → k) :=
  coordDegree k (fun j : Fin (n + 1) => lam - (j : ℕ) • G.root default) x

/-- The basis vector `e_j` of the Weyl module has the degree `lam - j α`. -/
theorem single_mem_weylDegree (j : Fin (n + 1)) (c : k) :
    Pi.single j c ∈ G.weylDegree k lam n (lam - (j : ℕ) • G.root default) :=
  single_mem_coordDegree k _ j c

/-- On the Weyl module `K_μ` multiplies the vectors of degree `x` by `q ^ ⟨x, μ⟩`. -/
theorem weylRep_K_apply (μ : Λ →+ ℤ) (x : Λ) (v : Fin (n + 1) → k)
    (hv : v ∈ G.weylDegree k lam n x) :
    G.weylRep k q lam n hn (K G.latticeDatum k q μ) v = ((q ^ μ x : kˣ) : k) • v := by
  rw [weylRep_apply, weylMatrixRep_K]
  funext j
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hj : lam - (j : ℕ) • G.root default = x
  · rw [hj]
  · rw [hv j hj, mul_zero, mul_zero]

/-- On the Weyl module `[K_i; c choose t]` multiplies the vectors of degree `x` by the Gaussian
binomial coefficient `[⟨x, α_i^∨⟩ + c choose t]` at `q ^ d i`. -/
theorem weylRep_kBinomial_apply (i : I) (c : ℤ) (t : ℕ) (x : Λ) (v : Fin (n + 1) → k)
    (hv : v ∈ G.weylDegree k lam n x) :
    G.weylRep k q lam n hn (kBinomial G.latticeDatum k q i c t) v =
      qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • v := by
  obtain rfl : i = default := Subsingleton.elim _ _
  rw [weylRep_apply, weylMatrixRep_kBinomial]
  funext j
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hj : lam - (j : ℕ) • G.root default = x
  · have h : G.coroot default x = (n : ℤ) - 2 * ((j : ℕ) : ℤ) := by
      rw [← hj, map_sub, map_nsmul, hn, G.coroot_root, G.cartan.cartan_diag, nsmul_eq_mul,
        mul_comm]
    rw [h]
  · rw [hv j hj, mul_zero, mul_zero]

/-- On the Weyl module `E_i^(r)` sends the vectors of degree `x` to vectors of degree
`x + r α_i`. -/
theorem weylRep_E_mem (i : I) (r : ℕ) (x : Λ) (v : Fin (n + 1) → k)
    (hv : v ∈ G.weylDegree k lam n x) :
    G.weylRep k q lam n hn (E G.latticeDatum k q i r) v ∈
      G.weylDegree k lam n (x + r • G.root i) := by
  obtain rfl : i = default := Subsingleton.elim _ _
  rw [weylRep_apply, weylMatrixRep_E]
  intro a ha
  change ∑ b, Sl2Weyl.EDiv (q ^ G.cartan.d default) n r a b * v b = 0
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Sl2Weyl.EDiv_apply]
  split_ifs with hab
  · have hb : lam - (b : ℕ) • G.root default ≠ x := by
      intro hb
      have ha' : lam - (a : ℕ) • G.root default ≠ x + r • G.root default := ha
      apply ha'
      rw [← hb, ← hab, add_smul]
      abel
    rw [hv b hb, mul_zero]
  · rw [zero_mul]

/-- On the Weyl module `F_i^(r)` sends the vectors of degree `x` to vectors of degree
`x - r α_i`. -/
theorem weylRep_F_mem (i : I) (r : ℕ) (x : Λ) (v : Fin (n + 1) → k)
    (hv : v ∈ G.weylDegree k lam n x) :
    G.weylRep k q lam n hn (F G.latticeDatum k q i r) v ∈
      G.weylDegree k lam n (x - r • G.root i) := by
  obtain rfl : i = default := Subsingleton.elim _ _
  rw [weylRep_apply, weylMatrixRep_F]
  intro a ha
  change ∑ b, Sl2Weyl.FDiv (q ^ G.cartan.d default) n r a b * v b = 0
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Sl2Weyl.FDiv_apply]
  split_ifs with hab
  · have hb : lam - (b : ℕ) • G.root default ≠ x := by
      intro hb
      have ha' : lam - (a : ℕ) • G.root default ≠ x - r • G.root default := ha
      apply ha'
      rw [← hb, hab, add_smul]
      abel
    rw [hv b hb, mul_zero]
  · rw [zero_mul]

/-- On the Weyl module of highest weight `lam` the divided powers `E_i^(r)` with `r > n`
vanish. -/
theorem weylRep_finite_E (i : I) (v : Fin (n + 1) → k) :
    {r : ℕ | G.weylRep k q lam n hn (E G.latticeDatum k q i r) v ≠ 0}.Finite :=
  (Set.finite_le_nat n).subset fun r hr => by
    by_contra h
    apply hr
    rw [weylRep_apply, weylMatrixRep_E, Sl2Weyl.EDiv_eq_zero_of_lt _ _ (not_le.mp h),
      Matrix.zero_mulVec]

/-- On the Weyl module of highest weight `lam` the divided powers `F_i^(r)` with `r > n`
vanish. -/
theorem weylRep_finite_F (i : I) (v : Fin (n + 1) → k) :
    {r : ℕ | G.weylRep k q lam n hn (F G.latticeDatum k q i r) v ≠ 0}.Finite :=
  (Set.finite_le_nat n).subset fun r hr => by
    by_contra h
    apply hr
    rw [weylRep_apply, weylMatrixRep_F, Sl2Weyl.FDiv_eq_zero_of_lt _ _ (not_le.mp h),
      Matrix.zero_mulVec]

/-- On the Weyl module, `E_i^(r) e_b = [n - b + r choose r] e_(b - r)`: the coordinate at `a`
of the image of `e_b` is `[n - a choose r]` when `a + r = b` and `0` otherwise. -/
theorem weylRep_E_single (i : I) (r : ℕ) (a b : Fin (n + 1)) :
    G.weylRep k q lam n hn (E G.latticeDatum k q i r) (Pi.single b 1) a =
      if (a : ℕ) + r = (b : ℕ) then qBinomial (q ^ G.cartan.d default) (n - (a : ℕ)) r
      else 0 := by
  rw [weylRep_apply, weylMatrixRep_E, Matrix.mulVec_single_one, Matrix.col_apply,
    Sl2Weyl.EDiv_apply]

/-- On the Weyl module, `F_i^(r) e_b = [b + r choose r] e_(b + r)`: the coordinate at `a` of
the image of `e_b` is `[a choose r]` when `a = b + r` and `0` otherwise. -/
theorem weylRep_F_single (i : I) (r : ℕ) (a b : Fin (n + 1)) :
    G.weylRep k q lam n hn (F G.latticeDatum k q i r) (Pi.single b 1) a =
      if (a : ℕ) = (b : ℕ) + r then qBinomial (q ^ G.cartan.d default) (a : ℕ) r else 0 := by
  rw [weylRep_apply, weylMatrixRep_F, Matrix.mulVec_single_one, Matrix.col_apply,
    Sl2Weyl.FDiv_apply]

end Weyl

end ReductiveDatum

end QuantumGroup
