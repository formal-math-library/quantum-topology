/-
Transport of the root vectors of a quantum group under its anti-automorphisms.
-/
import Canon.Lemmas.QuantumGroup.LusztigRootVector
import Canon.Lemmas.QuantumGroup.PBW.Braid
import Canon.Lemmas.QuantumGroup.PBW.BraidCompat
import Canon.Lemmas.QuantumGroup.PBW.Chevalley
import Canon.Lemmas.QuantumGroup.PBW.Commute
import Canon.Lemmas.QuantumGroup.PBW.MonomialForm
import Canon.Lemmas.QuantumGroup.RootVectorMap

/-!
# Root vectors under the anti-automorphisms of `U_q(𝔤)`

The quantized enveloping algebra has the anti-automorphism `σ` that fixes the `E_j`, `F_j` and
inverts the `K_μ`, the Chevalley involution `ω` that exchanges `E_j` and `F_j` and inverts the
`K_μ`, and their composite `τ = σ ω`, the anti-automorphism that exchanges `E_j` and `F_j` and
fixes the `K_μ`.  This file computes the images under `τ` and `σ` of the root vectors of a word
formed with the braid operators `T_i` at the parameter `q`: they are multiples of the root
vectors formed with the braid operators at `q⁻¹` and with `K_i⁻¹` in the place of `K_i`, the
root vectors of the product formula for the universal R-matrix.

## Main results

* `rootVectorE_op_swap`, `rootVectorF_op_swap`: for every word and every algebra, the root
  vectors `E_γ`, `F_γ` at `v` computed in the opposite algebra with the elements for `E` and `F`
  exchanged are the root vectors `F_γ`, `E_γ` at `v⁻¹` with the elements for `K` and `K⁻¹`
  exchanged.  This is an identity between the formulas; no relation is used beyond the
  commutativity of the elements for `K`, `K⁻¹`.
* `Uq.sigma_chevalleyHom_rootVectorE`, `Uq.sigma_chevalleyHom_rootVectorF`: `τ (E_r) = F_r'` and
  `τ (F_r) = E_r'`, for every root datum, every `q` and every word, where `E_r'`, `F_r'` are
  the root vectors at `q⁻¹` with `K_i⁻¹` in the place of `K_i`.
* `Uq.rootVectorF_eq_zpow_smul_chevalleyHom_rootVectorE`: in finite type and for `q` not a
  root of unity, `F_r = c_r • ω (E_r)` with `c_r = (-1)^(ht γ_r - 1) q^(h_d (γ_r) - d_(i_r))`,
  where `γ_r` is the root of the position `r`, `i_r` its letter, `ht` the height
  (`Uq.height`) and `h_d (γ) = ∑_j d_j γ_j` (`CartanDatum.dHeight`).
* `Uq.sigma_rootVectorE`: `σ (E_r) = c_r⁻¹ • E_r'`.
* `Uq.sigma_chevalleyHom_prod_reverse_rootVectorE`, `Uq.sigma_prod_reverse_rootVectorE`: `τ` and
  `σ` take the ordered monomials in the `E_r`, in decreasing order of the positions, to ordered
  monomials in the `F_r'` and in the `E_r'`, in increasing order.
-/

namespace QuantumGroup

open MulOpposite

section formulas

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]
  (v : kˣ) (C : CartanDatum I)

/-- The exchange of the symbols for `E_j` and `F_j`, and of the symbols for `K_j` and
`K_j⁻¹`. -/
def swapSymbol : I ⊕ I ⊕ I ⊕ I → I ⊕ I ⊕ I ⊕ I :=
  Sum.elim (fun j => Sum.inr (Sum.inl j))
    (Sum.elim Sum.inl
      (Sum.elim (fun j => Sum.inr (Sum.inr (Sum.inr j))) (fun j => Sum.inr (Sum.inr (Sum.inl j)))))

variable (e f : I → B) {g ginv : I → B}

/-- The value of `T_i` at a symbol, computed in the opposite algebra with the elements for `E`
and `F` exchanged, is the opposite of the value of the operator `T_i` at the parameter `v⁻¹` at
the exchanged symbol, computed with the elements for `K` and `K⁻¹` exchanged. -/
theorem lift_braidSubst_ι_op_swap
    (hs : ∀ a ∈ Set.range g ∪ Set.range ginv, ∀ b ∈ Set.range g ∪ Set.range ginv, Commute a b)
    (i : I) (s : I ⊕ I ⊕ I ⊕ I) :
    FreeAlgebra.lift k (Sum.elim (fun j => op (f j)) (Sum.elim (fun j => op (e j))
        (Sum.elim (fun j => op (g j)) (fun j => op (ginv j)))))
      (braidSubst k v C i (FreeAlgebra.ι k s)) =
    op (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim ginv g)))
      (braidSubst k v⁻¹ C i (FreeAlgebra.ι k (swapSymbol s)))) := by
  have hgg : ∀ a b, Commute (g a) (g b) := fun a b =>
    hs _ (Or.inl ⟨a, rfl⟩) _ (Or.inl ⟨b, rfl⟩)
  have hgk : ∀ a b, Commute (g a) (ginv b) := fun a b =>
    hs _ (Or.inl ⟨a, rfl⟩) _ (Or.inr ⟨b, rfl⟩)
  have hkk : ∀ a b, Commute (ginv a) (ginv b) := fun a b =>
    hs _ (Or.inr ⟨a, rfl⟩) _ (Or.inr ⟨b, rfl⟩)
  rcases s with j | j | j | j
  · by_cases h : j = i
    · subst h
      simp [braidSubst, swapSymbol]
    · simp only [braidSubst, swapSymbol, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
        if_neg h, map_sum, map_smul, map_mul, Finset.op_sum, map_dividedPower, dividedPower_op,
        op_smul, op_mul, mul_assoc, inv_pow, dividedPower_inv, inv_zpow, zpow_neg]
  · by_cases h : j = i
    · subst h
      simp [braidSubst, swapSymbol]
    · simp only [braidSubst, swapSymbol, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
        if_neg h, map_sum, map_smul, map_mul, Finset.op_sum, map_dividedPower, dividedPower_op,
        op_smul, op_mul, mul_assoc, inv_pow, dividedPower_inv, inv_zpow, zpow_neg, inv_inv]
  · simp only [braidSubst, swapSymbol, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
      map_mul, map_pow, op_mul, op_pow]
    have h1 : Commute (op (g j)) (op (g i) ^ (-C.cartan i j).toNat) :=
      (hgg j i).op.pow_right _
    have h2 : Commute (op (g i) ^ (-C.cartan i j).toNat * op (g j))
        (op (ginv i) ^ (C.cartan i j).toNat) :=
      (((hgk i i).op.pow_left _).pow_right _).mul_left ((hgk j i).op.pow_right _)
    rw [h1.eq, h2.eq]
  · simp only [braidSubst, swapSymbol, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
      map_mul, map_pow, op_mul, op_pow]
    have h1 : Commute (op (ginv j)) (op (ginv i) ^ (-C.cartan i j).toNat) :=
      (hkk j i).op.pow_right _
    have h2 : Commute (op (ginv i) ^ (-C.cartan i j).toNat * op (ginv j))
        (op (g i) ^ (C.cartan i j).toNat) :=
      (((hgk i i).symm.op.pow_left _).pow_right _).mul_left ((hgk i j).symm.op.pow_right _)
    rw [h1.eq, h2.eq]

variable (g ginv)

/-- Iterated substitutions in the opposite algebra: the value of `T_(l_1) ⋯ T_(l_n)` at a symbol,
computed in the opposite algebra with the elements for `E` and `F` exchanged, is the opposite of
the value of the same operators at the parameter `v⁻¹` at the exchanged symbol, computed with
the elements for `K` and `K⁻¹` exchanged. -/
theorem lift_foldr_braidSubst_ι_op_swap
    (hs : ∀ a ∈ Set.range g ∪ Set.range ginv, ∀ b ∈ Set.range g ∪ Set.range ginv, Commute a b)
    (l : List I) (s : I ⊕ I ⊕ I ⊕ I) :
    FreeAlgebra.lift k (Sum.elim (fun j => op (f j)) (Sum.elim (fun j => op (e j))
        (Sum.elim (fun j => op (g j)) (fun j => op (ginv j)))))
      (l.foldr (fun i x => braidSubst k v C i x) (FreeAlgebra.ι k s)) =
    op (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim ginv g)))
      (l.foldr (fun i x => braidSubst k v⁻¹ C i x) (FreeAlgebra.ι k (swapSymbol s)))) := by
  induction l generalizing e f g ginv with
  | nil => rcases s with j | j | j | j <;> simp [swapSymbol]
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, lift_braidSubst_eq_lift, lift_braidSubst_eq_lift]
    simp only [lift_braidSubst_ι_op_swap v C e f hs i]
    refine ih _ _ _ _ ?_
    have hmem : ∀ x ∈ Set.range (fun j => FreeAlgebra.lift k
          (Sum.elim e (Sum.elim f (Sum.elim ginv g)))
          (braidSubst k v⁻¹ C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))))) ∪
        Set.range (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim ginv g)))
          (braidSubst k v⁻¹ C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j)))))),
        x ∈ Submonoid.closure (Set.range g ∪ Set.range ginv) := by
      have hg : ∀ j, g j ∈ Submonoid.closure (Set.range g ∪ Set.range ginv) := fun j =>
        Submonoid.subset_closure (Or.inl ⟨j, rfl⟩)
      have hk : ∀ j, ginv j ∈ Submonoid.closure (Set.range g ∪ Set.range ginv) := fun j =>
        Submonoid.subset_closure (Or.inr ⟨j, rfl⟩)
      rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
          map_mul, map_pow]
        exact mul_mem (mul_mem (hg j) (pow_mem (hg i) _)) (pow_mem (hk i) _)
      · simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
          map_mul, map_pow]
        exact mul_mem (mul_mem (hk j) (pow_mem (hk i) _)) (pow_mem (hg i) _)
    exact fun a ha b hb => commute_of_mem_closure hs (hmem a ha) (hmem b hb)

/-- **The root vectors `E_γ` in the opposite algebra.**  For every word, the root vector `E_γ`
of the operators `T_i` at the parameter `v`, evaluated in the opposite algebra at the four
families `f`, `e`, `g`, `ginv`, is the root vector `F_γ` of the operators `T_i` at the parameter
`v⁻¹` evaluated at `e`, `f`, `ginv`, `g`, provided the elements of `g` and `ginv` commute. -/
theorem rootVectorE_op_swap (hgg : ∀ i j, Commute (g i) (g j))
    (hgk : ∀ i j, Commute (g i) (ginv j)) (hkk : ∀ i j, Commute (ginv i) (ginv j))
    (w : List I) (r : Fin w.length) :
    rootVectorE v C (fun j => op (f j)) (fun j => op (e j)) (fun j => op (g j))
        (fun j => op (ginv j)) w r =
      op (rootVectorF v⁻¹ C e f ginv g w r) := by
  refine lift_foldr_braidSubst_ι_op_swap v C e f g ginv ?_ (w.take r) (Sum.inl (w.get r))
  rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩) b (⟨j, rfl⟩ | ⟨j, rfl⟩)
  exacts [hgg i j, hgk i j, (hgk j i).symm, hkk i j]

/-- **The root vectors `F_γ` in the opposite algebra.**  For every word, the root vector `F_γ`
of the operators `T_i` at the parameter `v`, evaluated in the opposite algebra at the four
families `f`, `e`, `g`, `ginv`, is the root vector `E_γ` of the operators `T_i` at the parameter
`v⁻¹` evaluated at `e`, `f`, `ginv`, `g`, provided the elements of `g` and `ginv` commute. -/
theorem rootVectorF_op_swap (hgg : ∀ i j, Commute (g i) (g j))
    (hgk : ∀ i j, Commute (g i) (ginv j)) (hkk : ∀ i j, Commute (ginv i) (ginv j))
    (w : List I) (r : Fin w.length) :
    rootVectorF v C (fun j => op (f j)) (fun j => op (e j)) (fun j => op (g j))
        (fun j => op (ginv j)) w r =
      op (rootVectorE v⁻¹ C e f ginv g w r) := by
  refine lift_foldr_braidSubst_ι_op_swap v C e f g ginv ?_ (w.take r)
    (Sum.inr (Sum.inl (w.get r)))
  rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩) b (⟨j, rfl⟩ | ⟨j, rfl⟩)
  exacts [hgg i j, hgk i j, (hgk j i).symm, hkk i j]

end formulas

namespace Uq

section general

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- `σ` of a product of a list is the product of the images in the reverse order. -/
theorem sigma_list_prod (l : List (Uq k q R)) :
    sigma k q R l.prod = (l.map (sigma k q R)).reverse.prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [sigma_mul, ih]

/-- `σ` commutes with powers. -/
theorem sigma_pow (x : Uq k q R) (n : ℕ) : sigma k q R (x ^ n) = sigma k q R x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, sigma_mul, ih, pow_succ']

variable [DecidableEq I]

/-- **The anti-automorphism `τ = σ ω` on the root vectors `E_γ`.**  The anti-automorphism of
`U_q(𝔤)` that exchanges `E_j` and `F_j` and fixes the `K_μ` takes the root vector `E_γ` of any
word, formed with the braid operators at `q` and elements `K_(μ_i)`, `K_(ν_i)` for the symbols
of `K_i`, `K_i⁻¹`, to the root vector `F_γ` formed with the braid operators at `q⁻¹` and with
the two families of `K`s exchanged. -/
theorem sigma_chevalleyHom_rootVectorE (μ ν : I → Λ) (w : List I) (r : Fin w.length) :
    sigma k q R (chevalleyHom k q R (rootVectorE q C (E k q R) (F k q R)
        (fun i => K k q R (μ i)) (fun i => K k q R (ν i)) w r)) =
      rootVectorF q⁻¹ C (E k q R) (F k q R) (fun i => K k q R (ν i)) (fun i => K k q R (μ i))
        w r := by
  have hE : ∀ i, sigmaHom k q R (F k q R i) = op (F k q R i) := fun i => by
    rw [sigmaHom, lift_F]
  have hF : ∀ i, sigmaHom k q R (E k q R i) = op (E k q R i) := fun i => by
    rw [sigmaHom, lift_E]
  have hK : ∀ μ, sigmaHom k q R (K k q R (-μ)) = op (K k q R μ) := fun μ => by
    rw [sigmaHom, lift_K, neg_neg]
  rw [sigma_apply, ← AlgHom.comp_apply, map_rootVectorE]
  simp only [AlgHom.comp_apply, chevalleyHom_E, chevalleyHom_F, chevalleyHom_K, hE, hF, hK]
  rw [rootVectorE_op_swap q C (E k q R) (F k q R) (fun i => K k q R (μ i))
    (fun i => K k q R (ν i)) (fun i j => K_comm _ _) (fun i j => K_comm _ _)
    (fun i j => K_comm _ _), unop_op]

/-- **The anti-automorphism `τ = σ ω` on the root vectors `F_γ`.**  The anti-automorphism of
`U_q(𝔤)` that exchanges `E_j` and `F_j` and fixes the `K_μ` takes the root vector `F_γ` of any
word, formed with the braid operators at `q` and elements `K_(μ_i)`, `K_(ν_i)` for the symbols
of `K_i`, `K_i⁻¹`, to the root vector `E_γ` formed with the braid operators at `q⁻¹` and with
the two families of `K`s exchanged. -/
theorem sigma_chevalleyHom_rootVectorF (μ ν : I → Λ) (w : List I) (r : Fin w.length) :
    sigma k q R (chevalleyHom k q R (rootVectorF q C (E k q R) (F k q R)
        (fun i => K k q R (μ i)) (fun i => K k q R (ν i)) w r)) =
      rootVectorE q⁻¹ C (E k q R) (F k q R) (fun i => K k q R (ν i)) (fun i => K k q R (μ i))
        w r := by
  have hE : ∀ i, sigmaHom k q R (F k q R i) = op (F k q R i) := fun i => by
    rw [sigmaHom, lift_F]
  have hF : ∀ i, sigmaHom k q R (E k q R i) = op (E k q R i) := fun i => by
    rw [sigmaHom, lift_E]
  have hK : ∀ μ, sigmaHom k q R (K k q R (-μ)) = op (K k q R μ) := fun μ => by
    rw [sigmaHom, lift_K, neg_neg]
  rw [sigma_apply, ← AlgHom.comp_apply, map_rootVectorF]
  simp only [AlgHom.comp_apply, chevalleyHom_E, chevalleyHom_F, chevalleyHom_K, hE, hF, hK]
  rw [rootVectorF_op_swap q C (E k q R) (F k q R) (fun i => K k q R (μ i))
    (fun i => K k q R (ν i)) (fun i j => K_comm _ _) (fun i j => K_comm _ _)
    (fun i j => K_comm _ _), unop_op]

/-- **The anti-automorphism `τ = σ ω` on the ordered monomials.**  It takes the product of
powers of the root vectors `E_γ` of a word, in decreasing order of the positions, to the
product of the same powers of the root vectors `F_γ` at `q⁻¹`, with the two families of `K`s
exchanged, in increasing order. -/
theorem sigma_chevalleyHom_prod_reverse_rootVectorE (μ ν : I → Λ) (w : List I)
    (m : Fin w.length → ℕ) :
    sigma k q R (chevalleyHom k q R (List.ofFn fun r : Fin w.length =>
        rootVectorE q C (E k q R) (F k q R) (fun i => K k q R (μ i)) (fun i => K k q R (ν i))
          w r ^ m r).reverse.prod) =
      (List.ofFn fun r : Fin w.length =>
        rootVectorF q⁻¹ C (E k q R) (F k q R) (fun i => K k q R (ν i))
          (fun i => K k q R (μ i)) w r ^ m r).prod := by
  rw [map_list_prod, sigma_list_prod, List.map_reverse, List.map_reverse, List.reverse_reverse,
    List.map_map, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))
  rw [Function.comp_apply, Function.comp_apply, map_pow, sigma_pow,
    sigma_chevalleyHom_rootVectorE]

end general

section rootLattice

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I}

omit [Fintype I] [DecidableEq I] in
/-- The units `(-1)^(ht γ - 1) q^(h_d (γ) - d_i)` of the later positions of a word, with root
`γ` and letter `i`, are those of its tail times the values of the character of the first letter
at the roots of the tail.  Here `ht` is the height and `h_d (γ) = ∑_j d_j γ_j`. -/
theorem neg_one_zpow_mul_zpow_wordRoot_succ (i : I) (u : List I) (r : Fin u.length) :
    (-1 : kˣ) ^ (height (C.wordRoot (i :: u) r.succ) - 1) *
        q ^ (C.dHeight (C.wordRoot (i :: u) r.succ) - (C.d ((i :: u).get r.succ) : ℤ)) =
      (-1) ^ (height (C.wordRoot u r) - 1) *
        q ^ (C.dHeight (C.wordRoot u r) - (C.d (u.get r) : ℤ)) *
        braidChar q C i (C.wordRoot u r) := by
  have h4 : ∀ n : ℤ, height (single i n) = n := fun n => by simp [height]
  rw [braidChar, C.wordRoot_succ_eq_reflection, C.dHeight_rootLatticeReflection,
    rootLattice_pairing_eq, C.rootLatticeReflection_apply, map_sub, h4, List.get_cons_succ',
    neg_eq_neg_one_mul (q ^ C.d i), mul_zpow, ← zpow_natCast q (C.d i), ← zpow_mul,
    mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  congr 2 <;> ring

/-- In finite type and for `q` not a root of unity, for every word `w` and every position `r`,
with root `γ_r` and letter `i_r`, the root vector `E_r` is homogeneous of degree `γ_r`, and
`F_r = (-1)^(ht γ_r - 1) q^(h_d (γ_r) - d_(i_r)) • ω (E_r)`. -/
theorem rootVectorE_mem_and_rootVectorF_eq_zpow_smul (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∀ (w : List I) (r : Fin w.length),
      rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r ∈
        gradedPart k q (RootDatum.rootLattice C) (C.wordRoot w r) ∧
      rootVectorF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r =
        (((-1) ^ (height (C.wordRoot w r) - 1) *
            q ^ (C.dHeight (C.wordRoot w r) - (C.d (w.get r) : ℤ)) : kˣ) : k) •
          chevalleyHom k q (RootDatum.rootLattice C)
            (rootVectorE q C (E k q (RootDatum.rootLattice C))
              (F k q (RootDatum.rootLattice C))
              (fun j => K k q (RootDatum.rootLattice C) (single j 1))
              (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r) := by
  have hlift := fun i => lift_braidSubst hq i (braidHom k q hC hq i) (braidHom_E hC hq i)
    (braidHom_F hC hq i) (braidHom_K hC hq i)
  intro w
  induction w with
  | nil => exact fun r => r.elim0
  | cons i u ih =>
    intro r
    refine Fin.cases ?_ (fun r => ?_) r
    · have h1 : rootVectorE q C (E k q (RootDatum.rootLattice C))
          (F k q (RootDatum.rootLattice C))
          (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) (i :: u)
          (0 : Fin (u.length + 1)) = E k q (RootDatum.rootLattice C) i :=
        rootVectorE_cons_zero q C _ _ _ _ i u
      have h2 : rootVectorF q C (E k q (RootDatum.rootLattice C))
          (F k q (RootDatum.rootLattice C))
          (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) (i :: u)
          (0 : Fin (u.length + 1)) = F k q (RootDatum.rootLattice C) i :=
        rootVectorF_cons_zero q C _ _ _ _ i u
      have h3 : C.wordRoot (i :: u) (0 : Fin (u.length + 1)) = single i 1 := C.wordRoot_zero i u
      have h4 : height (single i (1 : ℤ)) = 1 := by simp [height]
      refine ⟨?_, ?_⟩
      · rw [h1, h3]
        exact E_mem_gradedPart k q (RootDatum.rootLattice C) i
      · rw [h1, h2, chevalleyHom_E, h3, h4, C.dHeight_single]
        simp
    · obtain ⟨hmem, hc⟩ := ih r
      refine ⟨?_, ?_⟩
      · rw [rootVectorE_cons_succ_of_lift q C _ _ _ _ (braidHom k q hC hq i) i (hlift i),
          C.wordRoot_succ_eq_reflection]
        exact map_mem_gradedPart_of_braid i _ (braidHom_E hC hq i) (braidHom_F hC hq i)
          (braidHom_K hC hq i) hmem
      · rw [rootVectorF_cons_succ_of_lift q C _ _ _ _ (braidHom k q hC hq i) i (hlift i),
          rootVectorE_cons_succ_of_lift q C _ _ _ _ (braidHom k q hC hq i) i (hlift i), hc,
          map_smul, map_chevalleyHom_eq_braidChar_smul (braidHom k q hC hq i) i
            (braidHom_E hC hq i) (braidHom_F hC hq i) (braidHom_K hC hq i) hmem, smul_smul,
          ← Units.val_mul, neg_one_zpow_mul_zpow_wordRoot_succ]

/-- **The root vectors `F_γ` and the Chevalley involution, with the scalar.**  In finite type
and for `q` not a root of unity, for every word `w` and every position `r`, with root `γ_r` and
letter `i_r`, `F_r = (-1)^(ht γ_r - 1) q^(h_d (γ_r) - d_(i_r)) • ω (E_r)`. -/
theorem rootVectorF_eq_zpow_smul_chevalleyHom_rootVectorE (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) (r : Fin w.length) :
    rootVectorF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r =
      (((-1) ^ (height (C.wordRoot w r) - 1) *
          q ^ (C.dHeight (C.wordRoot w r) - (C.d (w.get r) : ℤ)) : kˣ) : k) •
        chevalleyHom k q (RootDatum.rootLattice C)
          (rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r) :=
  (rootVectorE_mem_and_rootVectorF_eq_zpow_smul hC hq w r).2

/-- **The anti-automorphism `σ` on the root vectors `E_γ`.**  In finite type and for `q` not a
root of unity, `σ (E_r) = (-1)^(ht γ_r - 1) q^(d_(i_r) - h_d (γ_r)) • E_r'`, where `E_r'` is
the root vector formed with the braid operators at `q⁻¹` and with `K_i⁻¹` in the place of
`K_i`, `γ_r` is the root of the position `r`, `i_r` its letter, `ht` the height and
`h_d (γ) = ∑_j d_j γ_j`. -/
theorem sigma_rootVectorE (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (w : List I) (r : Fin w.length) :
    sigma k q (RootDatum.rootLattice C)
        (rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun j => K k q (RootDatum.rootLattice C) (single j 1))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r) =
      (((-1) ^ (height (C.wordRoot w r) - 1) *
          q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r)) : kˣ) : k) •
        rootVectorE q⁻¹ C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))
          (fun j => K k q (RootDatum.rootLattice C) (single j 1)) w r := by
  have h := sigma_chevalleyHom_rootVectorF (q := q) (R := RootDatum.rootLattice C)
    (fun j => single j 1) (fun j => single j (-1)) w r
  rw [rootVectorF_eq_zpow_smul_chevalleyHom_rootVectorE hC hq w r, map_smul, map_smul,
    ← AlgHom.comp_apply, chevalleyHom_comp_self, AlgHom.id_apply] at h
  have hinv : (-1 : kˣ) ^ (height (C.wordRoot w r) - 1) *
        q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r)) *
      ((-1) ^ (height (C.wordRoot w r) - 1) *
        q ^ (C.dHeight (C.wordRoot w r) - (C.d (w.get r) : ℤ))) = 1 := by
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, sub_add_sub_cancel, sub_self, zpow_zero,
      mul_one, Even.neg_one_zpow ⟨_, rfl⟩]
  rw [← h, smul_smul, ← Units.val_mul, hinv, Units.val_one, one_smul]

/-- **The anti-automorphism `σ` on the ordered monomials.**  In finite type and for `q` not a
root of unity, `σ` takes the product of powers `E_r ^ m_r` of the root vectors of a word, in
decreasing order of the positions, to the product of the same powers of the root vectors at
`q⁻¹`, with `K_i⁻¹` in the place of `K_i`, in increasing order, times the product of the
scalars `((-1)^(ht γ_r - 1) q^(d_(i_r) - h_d (γ_r))) ^ m_r`. -/
theorem sigma_prod_reverse_rootVectorE (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (w : List I) (m : Fin w.length → ℕ) :
    sigma k q (RootDatum.rootLattice C)
        (List.ofFn fun r : Fin w.length =>
          rootVectorE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun j => K k q (RootDatum.rootLattice C) (single j 1))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1))) w r ^ m r).reverse.prod =
      ((∏ r : Fin w.length, ((-1) ^ (height (C.wordRoot w r) - 1) *
          q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r))) ^ m r : kˣ) : k) •
        (List.ofFn fun r : Fin w.length =>
          rootVectorE q⁻¹ C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
            (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))
            (fun j => K k q (RootDatum.rootLattice C) (single j 1)) w r ^ m r).prod := by
  have h := prod_map_units_smul_map (AlgHom.id k (Uq k q (RootDatum.rootLattice C)))
    (List.ofFn fun r : Fin w.length => (((-1) ^ (height (C.wordRoot w r) - 1) *
        q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r))) ^ m r,
      rootVectorE q⁻¹ C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun j => K k q (RootDatum.rootLattice C) (single j (-1)))
        (fun j => K k q (RootDatum.rootLattice C) (single j 1)) w r ^ m r))
  rw [List.map_ofFn, List.map_ofFn, List.map_ofFn, List.prod_ofFn, AlgHom.id_apply] at h
  rw [sigma_list_prod, List.map_reverse, List.reverse_reverse, List.map_ofFn]
  refine Eq.trans (congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))) h
  rw [Function.comp_apply, Function.comp_apply, AlgHom.id_apply, sigma_pow,
    sigma_rootVectorE hC hq, smul_pow, Units.val_pow_eq_pow_val]

end rootLattice

end Uq

end QuantumGroup
