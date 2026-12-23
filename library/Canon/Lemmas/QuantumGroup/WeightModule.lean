/-
First properties of weight spaces of modules over the quantum group `U_q(𝔤)`.
-/
import Canon.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.QuantumGroup.TypeOne
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# Weight spaces of `U_q(𝔤)`-modules: first properties

* `mem_weightSpace_iff`: membership in a weight space, unfolded.
* `E_smul_mem_weightSpace`, `F_smul_mem_weightSpace`, `K_smul_mem_weightSpace`: `E i` raises the
  weight by the `i`-th simple root `R.pairing i`, `F i` lowers it, `K μ` preserves it.
* `weightSpace_inf_eq_bot`: weight spaces whose characters differ meet in `0`.
* `mem_weightSpace_of_closure`: it is enough to test the eigenvalue condition on generators of
  the lattice; `mem_weightSpace_rootLattice_iff` is the case of the root lattice.
* `character_congr`: isomorphic modules have the same character.
* `Sl2Weyl.weightSpace_weylModule`, `Sl2Weyl.character_weylModule`: the weight spaces and the
  character of the Weyl modules of a quantum group of rank one.
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- A vector lies in the weight space of weight `wt` exactly when every `K μ` multiplies it by
`q ^ (wt μ)`. -/
theorem mem_weightSpace_iff {wt : Λ →+ ℤ} {v : V} :
    v ∈ weightSpace q R V wt ↔ ∀ μ : Λ, Uq.K k q R μ • v = ((q ^ wt μ : kˣ) : k) • v :=
  Iff.rfl

/-- `K μ` preserves every weight space. -/
theorem K_smul_mem_weightSpace {wt : Λ →+ ℤ} {v : V} (hv : v ∈ weightSpace q R V wt) (μ : Λ) :
    Uq.K k q R μ • v ∈ weightSpace q R V wt := by
  rw [hv μ]
  exact Submodule.smul_mem _ _ hv

/-- `E i` maps the weight space of weight `wt` into that of weight `wt + α_i`, where the simple
root `α_i` is the additive map `R.pairing i`. -/
theorem E_smul_mem_weightSpace {wt : Λ →+ ℤ} {v : V} (hv : v ∈ weightSpace q R V wt) (i : I) :
    Uq.E k q R i • v ∈ weightSpace q R V (wt + R.pairing i) := by
  intro μ
  rw [← mul_smul, Uq.K_mul_E, smul_assoc, mul_smul, hv μ, smul_comm (Uq.E k q R i), ← mul_smul,
    ← Units.val_mul, ← zpow_add, AddMonoidHom.add_apply, add_comm]

/-- `F i` maps the weight space of weight `wt` into that of weight `wt - α_i`, where the simple
root `α_i` is the additive map `R.pairing i`. -/
theorem F_smul_mem_weightSpace {wt : Λ →+ ℤ} {v : V} (hv : v ∈ weightSpace q R V wt) (i : I) :
    Uq.F k q R i • v ∈ weightSpace q R V (wt - R.pairing i) := by
  intro μ
  rw [← mul_smul, Uq.K_mul_F, smul_assoc, mul_smul, hv μ, smul_comm (Uq.F k q R i), ← mul_smul,
    ← Units.val_mul, ← zpow_add, AddMonoidHom.sub_apply, neg_add_eq_sub]

/-- Two weight spaces meet in `0` as soon as some `K μ` acts on them by different scalars. -/
theorem weightSpace_inf_eq_bot {wt wt' : Λ →+ ℤ} {μ : Λ}
    (h : ((q ^ wt μ : kˣ) : k) ≠ ((q ^ wt' μ : kˣ) : k)) :
    weightSpace q R V wt ⊓ weightSpace q R V wt' = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨h1, h2⟩
  have e : (((q ^ wt μ : kˣ) : k) - ((q ^ wt' μ : kˣ) : k)) • v = 0 := by
    rw [sub_smul, ← h1 μ, ← h2 μ, sub_self]
  rcases smul_eq_zero.mp e with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) h
  · exact h0

/-- If `q` is not a root of unity, the weight spaces of two different weights meet in `0`. -/
theorem weightSpace_inf_eq_bot_of_ne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {wt wt' : Λ →+ ℤ}
    (h : wt ≠ wt') : weightSpace q R V wt ⊓ weightSpace q R V wt' = ⊥ := by
  obtain ⟨μ, hμ⟩ : ∃ μ, wt μ ≠ wt' μ := by
    by_contra hcon
    exact h (AddMonoidHom.ext fun μ => not_not.mp fun hμ => hcon ⟨μ, hμ⟩)
  refine weightSpace_inf_eq_bot (μ := μ) fun hval => ?_
  have h1 : q ^ (wt μ - wt' μ) = 1 := by
    rw [zpow_sub, Units.ext hval, mul_inv_cancel]
  have hne : wt μ - wt' μ ≠ 0 := sub_ne_zero.mpr hμ
  have h2 : q ^ (wt μ - wt' μ).natAbs = 1 := by
    rcases Int.natAbs_eq (wt μ - wt' μ) with e | e
    · rw [← zpow_natCast, ← e, h1]
    · have : q ^ (-(wt μ - wt' μ)) = 1 := by rw [zpow_neg, h1, inv_one]
      rw [← zpow_natCast]
      rw [e, neg_neg] at this
      exact this
  exact hq _ (Int.natAbs_ne_zero.mpr hne) h2

/-- The eigenvalue condition defining a weight space only has to be checked on a set of elements
that generates the lattice `Λ` as a group. -/
theorem mem_weightSpace_of_closure {S : Set Λ} (hS : AddSubgroup.closure S = ⊤) {wt : Λ →+ ℤ}
    {v : V} (h : ∀ μ ∈ S, Uq.K k q R μ • v = ((q ^ wt μ : kˣ) : k) • v) :
    v ∈ weightSpace q R V wt := by
  intro μ
  have hμ : μ ∈ AddSubgroup.closure S := by rw [hS]; trivial
  induction hμ using AddSubgroup.closure_induction with
  | mem x hx => exact h x hx
  | zero => rw [Uq.K_zero, one_smul, map_zero, zpow_zero, Units.val_one, one_smul]
  | add x y _ _ hx hy =>
    rw [← Uq.K_mul_K, mul_smul, hy, smul_comm, hx, ← mul_smul, ← Units.val_mul, ← zpow_add,
      map_add, add_comm]
  | neg x _ hx =>
    have e : Uq.K k q R (-x) • Uq.K k q R x • v = v := by
      rw [← mul_smul, Uq.K_neg_mul_K, one_smul]
    rw [hx, smul_comm] at e
    have e2 : ((q ^ (-wt x) : kˣ) : k) • ((q ^ wt x : kˣ) : k) • Uq.K k q R (-x) • v =
        ((q ^ (-wt x) : kˣ) : k) • v := by rw [e]
    rw [← mul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_smul] at e2
    rw [e2, map_neg]

/-- The basis vectors generate the root lattice `I →₀ ℤ` as a group. -/
theorem closure_range_single_one :
    AddSubgroup.closure (Set.range fun i : I => (Finsupp.single i 1 : I →₀ ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro μ _
  clear * -
  induction μ using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem hf hg
  | single i n =>
    have e : (Finsupp.single i n : I →₀ ℤ) = n • Finsupp.single i 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e]
    exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) n

section RootLattice

variable {W : Type*} [AddCommGroup W] [Module k W] [Module (Uq k q (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) W]

/-- For the root lattice datum, a vector has weight `wt` exactly when each generator
`K_i = K (single i 1)` multiplies it by `q ^ (wt (single i 1))`. -/
theorem mem_weightSpace_rootLattice_iff {wt : (I →₀ ℤ) →+ ℤ} {v : W} :
    v ∈ weightSpace q (RootDatum.rootLattice C) W wt ↔
      ∀ i, Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) • v =
        ((q ^ wt (Finsupp.single i 1) : kˣ) : k) • v := by
  constructor
  · intro h i
    exact h _
  · intro h
    refine mem_weightSpace_of_closure closure_range_single_one ?_
    rintro μ ⟨i, rfl⟩
    exact h i

/-- For the root lattice datum, a module is of type 1 exactly when it is spanned by the vectors
on which every `K_i` acts as multiplication by a power `q_i ^ m_i` of `q_i = q ^ (d i)`, with
integers `m_i`. -/
theorem isTypeOne_rootLattice_iff :
    IsTypeOne q (RootDatum.rootLattice C) W ↔
      Submodule.span k {v : W | ∃ m : I → ℤ, ∀ i,
        Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) • v =
          ((q ^ ((C.d i : ℤ) * m i) : kˣ) : k) • v} = ⊤ := by
  rw [isTypeOne_iff_iSup]
  constructor
  · intro h
    rw [eq_top_iff, ← h]
    refine iSup₂_le fun wt hwt => ?_
    intro v hv
    refine Submodule.subset_span ⟨fun i => wt (Finsupp.single i 1) / (C.d i : ℤ), fun i => ?_⟩
    have e : (C.d i : ℤ) * (wt (Finsupp.single i 1) / (C.d i : ℤ)) = wt (Finsupp.single i 1) :=
      Int.mul_ediv_cancel' (hwt i)
    rw [e]
    exact hv _
  · intro h
    rw [eq_top_iff, ← h, Submodule.span_le]
    rintro v ⟨m, hm⟩
    let wt : (I →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun i => zmultiplesHom ℤ ((C.d i : ℤ) * m i)
    have hwt : ∀ i, wt (Finsupp.single i 1) = (C.d i : ℤ) * m i := by
      intro i
      simp [wt]
    have hv : v ∈ weightSpace q (RootDatum.rootLattice C) W wt := by
      rw [mem_weightSpace_rootLattice_iff]
      intro i
      rw [hwt i]
      exact hm i
    have hint : ∀ i, (C.d i : ℤ) ∣ wt ((RootDatum.rootLattice C).root i) := by
      intro i
      exact ⟨m i, hwt i⟩
    exact Submodule.mem_iSup_of_mem wt (Submodule.mem_iSup_of_mem hint hv)

end RootLattice

section Character

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- Isomorphic modules have the same character. -/
theorem character_congr {W : Type*} [AddCommGroup W] [Module k W] [Module (Uq k q R) W]
    [IsScalarTower k (Uq k q R) W] (e : V ≃ₗ[Uq k q R] W) :
    character q R V = character q R W := by
  unfold character
  refine finsum_congr fun wt => ?_
  have hmap : (weightSpace q R V wt).map (e.restrictScalars k : V →ₗ[k] W) =
      weightSpace q R W wt := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩ μ
      show Uq.K k q R μ • e v = _ • e v
      rw [← map_smul, hv μ]
      exact (e.restrictScalars k).map_smul _ v
    · intro hw
      refine ⟨e.symm w, fun μ => ?_, e.apply_symm_apply w⟩
      rw [← map_smul, hw μ]
      exact (e.symm.restrictScalars k).map_smul _ w
  rw [← hmap, LinearEquiv.finrank_map_eq (e.restrictScalars k)]

end Character

/-! ### The Weyl modules of a quantum group of rank one -/

namespace Sl2Weyl

variable {I : Type*} [Unique I] {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {wt : Λ →+ ℤ} {n : ℕ}
variable (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
  (hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ))

/-- The basis vector `e_j` of the Weyl module of highest weight `wt` has weight `wt - j α`,
where the simple root `α` is the weight `R.pairing default`. -/
theorem basisVec_mem_weightSpace (j : Fin (n + 1)) :
    basisVec q R wt n hv hwt j ∈
      weightSpace q R (WeylModule q R wt n hv hwt) (wt - (j : ℕ) • R.pairing default) := by
  intro μ
  rw [K_smul_basisVec, AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]

/-- The weights `wt - j α` are pairwise different. -/
theorem sub_nsmul_pairing_injective {a b : ℕ}
    (h : wt - a • R.pairing default = wt - b • R.pairing default) : a = b := by
  have h1 := DFunLike.congr_fun h (R.root default)
  rw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply,
    AddMonoidHom.nsmul_apply, R.pairing_root, C.cartan_diag, nsmul_eq_mul, nsmul_eq_mul] at h1
  have hd : (0 : ℤ) < C.d default := by exact_mod_cast C.d_pos default
  have h2 : ((a : ℤ) - b) * ((C.d default : ℤ) * 2) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · omega
  · omega

/-- If `q` is not a root of unity, a vector of the Weyl module has weight `wt'` exactly when all
its non-zero coordinates sit at indices `j` with `wt' = wt - j α`. -/
theorem of_mem_weightSpace_weylModule_iff (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (wt' : Λ →+ ℤ)
    (x : Fin (n + 1) → k) :
    RepModule.of (columnRep (rep q R wt n hv hwt)) x ∈
        weightSpace q R (WeylModule q R wt n hv hwt) wt' ↔
      ∀ j : Fin (n + 1), x j ≠ 0 → wt' = wt - (j : ℕ) • R.pairing default := by
  constructor
  · intro h j hj
    ext μ
    have h1 := (K_smul_of_eq_smul_iff μ _ x).mp (h μ) j hj
    have h2 := val_zpow_injective hq h1
    rw [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    exact h2.symm
  · intro h μ
    refine (K_smul_of_eq_smul_iff μ _ x).mpr fun j hj => ?_
    rw [h j hj, AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]

/-- If `q` is not a root of unity, the weight space of weight `wt - j α` of the Weyl module is
the line spanned by `e_j`. -/
theorem weightSpace_weylModule (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (j : Fin (n + 1)) :
    weightSpace q R (WeylModule q R wt n hv hwt) (wt - (j : ℕ) • R.pairing default) =
      Submodule.span k {basisVec q R wt n hv hwt j} := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := (RepModule.of (columnRep (rep q R wt n hv hwt))).surjective y
    have h1 := (of_mem_weightSpace_weylModule_iff hv hwt hq _ x).mp hy
    have h2 : x = x j • Pi.single j 1 := by
      funext l
      by_cases hl : l = j
      · subst hl
        simp
      · have : x l = 0 := by
          by_contra hne
          exact hl (Fin.ext (sub_nsmul_pairing_injective (h1 l hne)).symm)
        simp [this, Pi.single_eq_of_ne hl]
    rw [h2, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact basisVec_mem_weightSpace hv hwt j

/-- If `q` is not a root of unity, the weight spaces of the Weyl module at weights other than the
`wt - j α`, `0 ≤ j ≤ n`, are zero. -/
theorem weightSpace_weylModule_eq_bot (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) {wt' : Λ →+ ℤ}
    (h : ∀ j : Fin (n + 1), wt' ≠ wt - (j : ℕ) • R.pairing default) :
    weightSpace q R (WeylModule q R wt n hv hwt) wt' = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := (RepModule.of (columnRep (rep q R wt n hv hwt))).surjective y
  have h1 := (of_mem_weightSpace_weylModule_iff hv hwt hq _ x).mp hy
  have h2 : x = 0 := by
    funext l
    by_contra hne
    exact h l (h1 l hne)
  rw [h2, map_zero]
  exact Submodule.zero_mem _

/-- If `q` is not a root of unity, the weight spaces of the Weyl module at the weights
`wt - j α` have dimension one. -/
theorem finrank_weightSpace_weylModule (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (j : Fin (n + 1)) :
    Module.finrank k
      (weightSpace q R (WeylModule q R wt n hv hwt) (wt - (j : ℕ) • R.pairing default)) = 1 := by
  rw [weightSpace_weylModule hv hwt hq j]
  exact finrank_span_singleton (basisVec_ne_zero j)

/-- If `q` is not a root of unity, the character of the Weyl module of highest weight `wt` and
dimension `n + 1` is `e^wt + e^(wt - α) + ⋯ + e^(wt - n α)`. -/
theorem character_weylModule (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    character q R (WeylModule q R wt n hv hwt) =
      ∑ j : Fin (n + 1), AddMonoidAlgebra.single (wt - (j : ℕ) • R.pairing default) (1 : ℤ) := by
  classical
  unfold character
  have hinj : Set.InjOn (fun j : Fin (n + 1) => wt - (j : ℕ) • R.pairing default)
      (Finset.univ : Finset (Fin (n + 1))) := by
    intro a _ b _ hab
    exact Fin.ext (sub_nsmul_pairing_injective hab)
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image
    fun j : Fin (n + 1) => wt - (j : ℕ) • R.pairing default), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [finrank_weightSpace_weylModule hv hwt hq j]
    rfl
  · intro wt' hwt'
    rw [Function.mem_support] at hwt'
    by_contra hmem
    apply hwt'
    rw [weightSpace_weylModule_eq_bot hv hwt hq, finrank_bot]
    · simp
    · intro j hj
      apply hmem
      rw [Finset.coe_image, Set.mem_image]
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), hj.symm⟩

end Sl2Weyl

end QuantumGroup
