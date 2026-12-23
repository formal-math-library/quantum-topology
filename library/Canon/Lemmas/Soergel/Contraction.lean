import Canon.Soergel.Hochschild
import Canon.Lemmas.Soergel.RestrictVariables
import Canon.Lemmas.Soergel.Hochschild

/-!
# Contraction of Koszul cochains with the sum of the basis vectors

The Koszul cochains of a complex of graded bimodules over the polynomial ring in `n` variables
are the families of elements indexed by the sets of variables: the alternating forms on the
space with basis `e_1, …, e_n`. This file studies the contraction `ι` of these forms with the
vector `∑ e_i` and the exterior multiplication `ε_p` by a basis vector:

* `ι ι = 0` and `ι ε_p + ε_p ι = 1`;
* `ι δ + δ ι = ∑ θ_i`, where `δ` is the Koszul differential and `θ_i` is the operator
  `m ↦ x_i m - m x_i`.

Hence, when the sum of the variables acts in the same way on both sides, the forms killed by
`ι`, which are the forms on the quotient space `⊕ k e_i / ∑ e_i`, are a subcomplex, and the
restriction to the sets of variables that do not contain the `p`-th one identifies it with the
Koszul complex of the other variables, for every `p`: the inverse is `c ↦ ι (ε_p c)`.  The
whole Koszul complex is the sum of this subcomplex and of its image under `ε_p`.
-/

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- Adding a smaller element to the set changes the Koszul sign. -/
theorem koszulSign_insert_of_lt {J : Finset (Fin n)} {l i : Fin n} (hl : l ∉ J) (h : l < i) :
    koszulSign (insert l J) i = -koszulSign J i := by
  have h1 : (insert l J).filter (fun x => x < i) = insert l (J.filter fun x => x < i) := by
    rw [Finset.filter_insert, if_pos h]
  have h2 : l ∉ J.filter fun x => x < i := fun hmem => hl (Finset.mem_filter.mp hmem).1
  rw [koszulSign, koszulSign, h1, Finset.card_insert_of_notMem h2, pow_succ]
  ring

/-- Adding an element that is not smaller does not change the Koszul sign. -/
theorem koszulSign_insert_of_le {J : Finset (Fin n)} {l i : Fin n} (h : i ≤ l) :
    koszulSign (insert l J) i = koszulSign J i := by
  have h1 : (insert l J).filter (fun x => x < i) = J.filter fun x => x < i := by
    rw [Finset.filter_insert, if_neg (not_lt.mpr h)]
  rw [koszulSign, koszulSign, h1]

/-- A Koszul sign squares to one. -/
theorem koszulSign_mul_self (J : Finset (Fin n)) (i : Fin n) :
    koszulSign J i * koszulSign J i = 1 := by
  rw [koszulSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- The signs of adding two distinct elements in the two possible orders are opposite. -/
theorem koszulSign_mul_insert {J : Finset (Fin n)} {i l : Fin n} (hi : i ∉ J) (hl : l ∉ J)
    (hne : i ≠ l) :
    koszulSign J i * koszulSign (insert i J) l =
      -(koszulSign J l * koszulSign (insert l J) i) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [koszulSign_insert_of_lt hi h, koszulSign_insert_of_le (le_of_lt h)]
    ring
  · rw [koszulSign_insert_of_le (le_of_lt h), koszulSign_insert_of_lt hl h]
    ring

/-- Adding an element and removing another one: the two signs in the two possible orders
cancel. -/
theorem koszulSign_insert_mul_erase {J : Finset (Fin n)} {i l : Fin n} (hi : i ∉ J)
    (hl : l ∈ J) :
    koszulSign J i * koszulSign (insert i J) l +
      koszulSign J l * koszulSign (J.erase l) i = 0 := by
  have hne : i ≠ l := fun h => hi (h ▸ hl)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [koszulSign_insert_of_lt hi h, koszulSign_erase_of_le (le_of_lt h)]
    ring
  · rw [koszulSign_insert_of_le (le_of_lt h), koszulSign_erase_of_lt hl h]
    ring

section Contract

variable {V : Type} [AddCommGroup V] [Module k V]

/-- Contraction of the families indexed by the sets of variables with the sum of the basis
vectors: `(ι φ)(J) = ∑_{i ∉ J} ± φ(J ∪ {i})`, with the sign `koszulSign J i`. In terms of
alternating forms on the space with basis `e_i` it is `φ ↦ φ(∑ e_i, -)`. -/
def contract (k : Type) [CommRing k] (n : ℕ) (V : Type) [AddCommGroup V] [Module k V] :
    (Finset (Fin n) → V) →ₗ[k] (Finset (Fin n) → V) :=
  LinearMap.pi fun J => ∑ i ∈ Jᶜ, koszulSign J i • LinearMap.proj (insert i J)

/-- The value of the contraction on a set `J`: the signed sum of the values on the sets
`J ∪ {i}` over the `i` outside `J`. -/
theorem contract_apply (φ : Finset (Fin n) → V) (J : Finset (Fin n)) :
    contract k n V φ J = ∑ i ∈ Jᶜ, koszulSign J i • φ (insert i J) := by
  simp [contract]

/-- Contracting twice gives zero. -/
theorem contract_contract (φ : Finset (Fin n) → V) :
    contract k n V (contract k n V φ) = 0 := by
  funext J
  rw [contract_apply, Pi.zero_apply]
  have key : ∀ i ∈ Jᶜ, koszulSign J i • contract k n V φ (insert i J) =
      ∑ l ∈ (insert i J)ᶜ, (koszulSign J i * koszulSign (insert i J) l) •
        φ (insert l (insert i J)) := by
    intro i _
    rw [contract_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]
  rw [Finset.sum_congr rfl key, Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, l⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hp
    obtain ⟨hi, hne, hl⟩ := hp
    simp only
    rw [koszulSign_mul_insert hi hl (Ne.symm hne), Finset.insert_comm, neg_smul,
      neg_add_cancel]
  · rintro ⟨i, l⟩ hp _ heq
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hp
    simp only [Sigma.mk.injEq] at heq
    exact hp.2.1 heq.1
  · rintro ⟨i, l⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
  · rintro ⟨i, l⟩ _
    rfl

end Contract

/-- The contraction with the sum of the basis vectors and the Koszul differential anticommute up
to the sum of the operators `m ↦ x_i m - m x_i`. -/
theorem contract_koszulD_add (M : BimoduleComplex k n) (φ : Finset (Fin n) → M.carrier)
    (J : Finset (Fin n)) :
    contract k n M.carrier (M.koszulD φ) J + M.koszulD (contract k n M.carrier φ) J =
      ∑ i, M.theta i (φ J) := by
  have h1 : contract k n M.carrier (M.koszulD φ) J =
      ∑ i ∈ Jᶜ, M.theta i (φ J) +
        ∑ i ∈ Jᶜ, ∑ l ∈ J, (koszulSign J i * koszulSign (insert i J) l) •
          M.theta l (φ (insert i (J.erase l))) := by
    rw [contract_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ∉ J := Finset.mem_compl.mp hi
    rw [koszulD_apply, Finset.sum_insert hi', smul_add, koszulSign_insert_of_le (le_refl i),
      Finset.erase_insert hi', smul_smul, koszulSign_mul_self, one_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hne : i ≠ l := fun h => hi' (h ▸ hl)
    rw [smul_smul, Finset.erase_insert_of_ne hne]
  have h2 : M.koszulD (contract k n M.carrier φ) J =
      ∑ l ∈ J, M.theta l (φ J) +
        ∑ l ∈ J, ∑ i ∈ Jᶜ, (koszulSign J l * koszulSign (J.erase l) i) •
          M.theta l (φ (insert i (J.erase l))) := by
    rw [koszulD_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hc : (J.erase l)ᶜ = insert l Jᶜ := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert, not_and]
      constructor
      · intro h
        by_cases hx : x = l
        · exact Or.inl hx
        · exact Or.inr (h hx)
      · rintro (h | h) hne
        · exact absurd h hne
        · exact h
    have hl' : l ∉ Jᶜ := fun h => (Finset.mem_compl.mp h) hl
    rw [contract_apply, hc, Finset.sum_insert hl', map_add, smul_add,
      koszulSign_erase_of_le (le_refl l), Finset.insert_erase hl, map_zsmul, smul_smul,
      koszulSign_mul_self, one_smul, map_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, smul_smul]
  have h3 : ∑ i ∈ Jᶜ, ∑ l ∈ J, (koszulSign J i * koszulSign (insert i J) l) •
        M.theta l (φ (insert i (J.erase l))) +
      ∑ l ∈ J, ∑ i ∈ Jᶜ, (koszulSign J l * koszulSign (J.erase l) i) •
        M.theta l (φ (insert i (J.erase l))) = 0 := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← add_smul, koszulSign_insert_mul_erase (Finset.mem_compl.mp hi) hl, zero_smul]
  rw [h1, h2, add_add_add_comm, h3, add_zero, Finset.sum_compl_add_sum]


section Wedge

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Exterior multiplication by the `p`-th basis vector on the families indexed by the sets of
variables: `(ε_p φ)(I) = ± φ(I ∖ p)` if `p ∈ I` and zero otherwise, with the sign
`koszulSign I p`. -/
def wedge (k : Type) [CommRing k] (V : Type) [AddCommGroup V] [Module k V] (p : Fin n) :
    (Finset (Fin n) → V) →ₗ[k] (Finset (Fin n) → V) :=
  LinearMap.pi fun I => if p ∈ I then koszulSign I p • LinearMap.proj (I.erase p) else 0

/-- On a set containing `p`, the exterior multiplication by the `p`-th basis vector takes the
value on the set without `p`, with the Koszul sign. -/
theorem wedge_apply_of_mem {p : Fin n} {I : Finset (Fin n)} (h : p ∈ I)
    (φ : Finset (Fin n) → V) : wedge k V p φ I = koszulSign I p • φ (I.erase p) := by
  simp [wedge, h]

/-- On a set not containing `p`, the exterior multiplication by the `p`-th basis vector
vanishes. -/
theorem wedge_apply_of_notMem {p : Fin n} {I : Finset (Fin n)} (h : p ∉ I)
    (φ : Finset (Fin n) → V) : wedge k V p φ I = 0 := by
  simp [wedge, h]

/-- The contraction with the sum of the basis vectors and the exterior multiplication by one of
them anticommute up to the identity. -/
theorem contract_wedge_add (p : Fin n) (φ : Finset (Fin n) → V) (I : Finset (Fin n)) :
    contract k n V (wedge k V p φ) I + wedge k V p (contract k n V φ) I = φ I := by
  by_cases hp : p ∈ I
  · have h1 : contract k n V (wedge k V p φ) I =
        ∑ i ∈ Iᶜ, (koszulSign I i * koszulSign (insert i I) p) •
          φ (insert i (I.erase p)) := by
      rw [contract_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ∉ I := Finset.mem_compl.mp hi
      have hne : i ≠ p := fun h => hi' (h ▸ hp)
      rw [wedge_apply_of_mem (Finset.mem_insert_of_mem hp), smul_smul,
        Finset.erase_insert_of_ne hne]
    have h2 : wedge k V p (contract k n V φ) I =
        φ I + ∑ i ∈ Iᶜ, (koszulSign I p * koszulSign (I.erase p) i) •
          φ (insert i (I.erase p)) := by
      have hp' : p ∉ Iᶜ := fun h => (Finset.mem_compl.mp h) hp
      rw [wedge_apply_of_mem hp, contract_apply, Finset.compl_erase, Finset.sum_insert hp',
        smul_add, koszulSign_erase_of_le (le_refl p), Finset.insert_erase hp, smul_smul,
        koszulSign_mul_self, one_smul, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    rw [h1, h2, add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
    intro i hi
    rw [← add_smul, koszulSign_insert_mul_erase (Finset.mem_compl.mp hi) hp, zero_smul]
  · rw [wedge_apply_of_notMem hp, add_zero, contract_apply, Finset.sum_eq_single p]
    · rw [wedge_apply_of_mem (Finset.mem_insert_self p I),
        koszulSign_insert_of_le (le_refl p), Finset.erase_insert hp, smul_smul,
        koszulSign_mul_self, one_smul]
    · intro i _ hne
      have hp' : p ∉ insert i I := by
        rw [Finset.mem_insert, not_or]
        exact ⟨Ne.symm hne, hp⟩
      rw [wedge_apply_of_notMem hp', smul_zero]
    · intro h
      exact absurd (Finset.mem_compl.mpr hp) h

/-- The contraction commutes with the maps applied to the values of the families. -/
theorem contract_compLeft (g : V →ₗ[k] W) (φ : Finset (Fin n) → V) :
    contract k n W (LinearMap.compLeft g (Finset (Fin n)) φ) =
      LinearMap.compLeft g (Finset (Fin n)) (contract k n V φ) := by
  funext J
  rw [LinearMap.compLeft_apply, Function.comp_apply, contract_apply, contract_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl

/-- The exterior multiplication commutes with the maps applied to the values of the
families. -/
theorem wedge_compLeft (g : V →ₗ[k] W) (p : Fin n) (φ : Finset (Fin n) → V) :
    wedge k W p (LinearMap.compLeft g (Finset (Fin n)) φ) =
      LinearMap.compLeft g (Finset (Fin n)) (wedge k V p φ) := by
  funext I
  by_cases hp : p ∈ I
  · rw [LinearMap.compLeft_apply, Function.comp_apply, wedge_apply_of_mem hp,
      wedge_apply_of_mem hp, map_zsmul]
    rfl
  · rw [LinearMap.compLeft_apply, Function.comp_apply, wedge_apply_of_notMem hp,
      wedge_apply_of_notMem hp, map_zero]

end Wedge

section SuccAbove

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (p : Fin (n + 1))

/-- The indices `i` whose images under the embedding that skips `p` lie in the image of a set
are the elements of the set. -/
theorem filter_succAbove_map (J : Finset (Fin n)) :
    (Finset.univ.filter fun i => p.succAbove i ∈ J.map p.succAboveEmb) = J := by
  ext i
  simp

/-- A set that does not contain `p` is the image, under the embedding that skips `p`, of the
set of the indices that are mapped into it. -/
theorem map_filter_succAbove {I : Finset (Fin (n + 1))} (hp : p ∉ I) :
    (Finset.univ.filter fun i => p.succAbove i ∈ I).map p.succAboveEmb = I := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.succAboveEmb_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    have hne : x ≠ p := fun h => hp (h ▸ hx)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨i, hx, rfl⟩

/-- The Koszul signs are unchanged by the increasing embedding that skips `p`. -/
theorem koszulSign_map_succAbove (J : Finset (Fin n)) (i : Fin n) :
    koszulSign (J.map p.succAboveEmb) (p.succAbove i) = koszulSign J i := by
  have h : (J.map p.succAboveEmb).filter (fun x => x < p.succAbove i) =
      (J.filter fun x => x < i).map p.succAboveEmb := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hlt⟩
      exact ⟨y, ⟨hy, Fin.succAbove_lt_succAbove_iff.mp hlt⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, Fin.succAbove_lt_succAbove_iff.mpr hlt⟩
  rw [koszulSign, koszulSign, h, Finset.card_map]

/-- The restriction of a family indexed by the sets of `n + 1` variables to the sets that do
not contain the `p`-th variable, indexed by the sets of the `n` other variables. -/
def restrictFamily (k : Type) [CommRing k] (V : Type) [AddCommGroup V] [Module k V]
    (p : Fin (n + 1)) : (Finset (Fin (n + 1)) → V) →ₗ[k] (Finset (Fin n) → V) :=
  LinearMap.pi fun J => LinearMap.proj (J.map p.succAboveEmb)

/-- The restricted family takes on a set of the `n` other variables the value of the family on
its image among the `n + 1` variables. -/
theorem restrictFamily_apply (φ : Finset (Fin (n + 1)) → V) (J : Finset (Fin n)) :
    restrictFamily k V p φ J = φ (J.map p.succAboveEmb) :=
  rfl

/-- A family indexed by the sets of the `n` variables other than the `p`-th, read on every set
of the `n + 1` variables through the variables other than the `p`-th that it contains. -/
def liftFamily (k : Type) [CommRing k] (V : Type) [AddCommGroup V] [Module k V]
    (p : Fin (n + 1)) : (Finset (Fin n) → V) →ₗ[k] (Finset (Fin (n + 1)) → V) :=
  LinearMap.pi fun I => LinearMap.proj (Finset.univ.filter fun i => p.succAbove i ∈ I)

/-- The lifted family takes on a set `I` of the `n + 1` variables the value on the set of the
other variables that lie in `I`. -/
theorem liftFamily_apply (c : Finset (Fin n) → V) (I : Finset (Fin (n + 1))) :
    liftFamily k V p c I = c (Finset.univ.filter fun i => p.succAbove i ∈ I) :=
  rfl

/-- The extension of a family indexed by the sets of the `n` variables other than the `p`-th to
the unique family on the sets of all the `n + 1` variables that restricts to it and is killed
by the contraction with the sum of the basis vectors: `c ↦ ι (e_p ∧ c)`. -/
def extendFamily (k : Type) [CommRing k] (V : Type) [AddCommGroup V] [Module k V]
    (p : Fin (n + 1)) : (Finset (Fin n) → V) →ₗ[k] (Finset (Fin (n + 1)) → V) :=
  contract k (n + 1) V ∘ₗ wedge k V p ∘ₗ liftFamily k V p

/-- The extension of a family is the contraction of the exterior product of its lift with the
`p`-th basis vector. -/
theorem extendFamily_apply (c : Finset (Fin n) → V) :
    extendFamily k V p c = contract k (n + 1) V (wedge k V p (liftFamily k V p c)) :=
  rfl

/-- The extension of a family is killed by the contraction with the sum of the basis
vectors. -/
theorem contract_extendFamily (c : Finset (Fin n) → V) :
    contract k (n + 1) V (extendFamily k V p c) = 0 :=
  contract_contract _

/-- The extension of a family restricts to the family. -/
theorem restrictFamily_extendFamily (c : Finset (Fin n) → V) :
    restrictFamily k V p (extendFamily k V p c) = c := by
  funext J
  have hp : p ∉ J.map p.succAboveEmb := by
    rw [Finset.mem_map]
    rintro ⟨i, -, hi⟩
    exact Fin.succAbove_ne p i hi
  have h := contract_wedge_add (k := k) p (liftFamily k V p c) (J.map p.succAboveEmb)
  rw [wedge_apply_of_notMem hp, add_zero] at h
  rw [restrictFamily_apply, extendFamily_apply, h, liftFamily_apply, filter_succAbove_map]

/-- The exterior multiplication by the `p`-th basis vector only depends on the values on the
sets that do not contain the `p`-th variable. -/
theorem wedge_liftFamily_restrictFamily (φ : Finset (Fin (n + 1)) → V) :
    wedge k V p (liftFamily k V p (restrictFamily k V p φ)) = wedge k V p φ := by
  funext I
  by_cases hp : p ∈ I
  · rw [wedge_apply_of_mem hp, wedge_apply_of_mem hp, liftFamily_apply, restrictFamily_apply,
      map_filter_succAbove p (Finset.notMem_erase p I)]
  · rw [wedge_apply_of_notMem hp, wedge_apply_of_notMem hp]

/-- A family killed by the contraction with the sum of the basis vectors is the extension of
its restriction to the sets that do not contain the `p`-th variable. -/
theorem extendFamily_restrictFamily {φ : Finset (Fin (n + 1)) → V}
    (h : contract k (n + 1) V φ = 0) :
    extendFamily k V p (restrictFamily k V p φ) = φ := by
  funext I
  have h1 := contract_wedge_add (k := k) p φ I
  rw [h, map_zero, Pi.zero_apply, add_zero] at h1
  rw [extendFamily_apply, wedge_liftFamily_restrictFamily, h1]

/-- The restriction commutes with the maps applied to the values of the families. -/
theorem restrictFamily_compLeft (g : V →ₗ[k] W) (φ : Finset (Fin (n + 1)) → V) :
    restrictFamily k W p (LinearMap.compLeft g (Finset (Fin (n + 1))) φ) =
      LinearMap.compLeft g (Finset (Fin n)) (restrictFamily k V p φ) :=
  rfl

/-- The extension commutes with the maps applied to the values of the families. -/
theorem extendFamily_compLeft (g : V →ₗ[k] W) (c : Finset (Fin n) → V) :
    extendFamily k W p (LinearMap.compLeft g (Finset (Fin n)) c) =
      LinearMap.compLeft g (Finset (Fin (n + 1))) (extendFamily k V p c) := by
  have h : liftFamily k W p (LinearMap.compLeft g (Finset (Fin n)) c) =
      LinearMap.compLeft g (Finset (Fin (n + 1))) (liftFamily k V p c) := rfl
  rw [extendFamily_apply, h, wedge_compLeft, contract_compLeft]
  rfl

end SuccAbove

/-- If the sum of the operators `m ↦ x_i m - m x_i` is zero, the Koszul differential preserves
the families killed by the contraction with the sum of the basis vectors. -/
theorem contract_koszulD (M : BimoduleComplex k n) (hsum : ∀ m, ∑ i, M.theta i m = 0)
    (φ : Finset (Fin n) → M.carrier) (h : contract k n M.carrier φ = 0) :
    contract k n M.carrier (M.koszulD φ) = 0 := by
  funext J
  have h1 := contract_koszulD_add M φ J
  rw [h, map_zero, Pi.zero_apply, add_zero, hsum] at h1
  exact h1

/-- The restriction to the sets that do not contain the `p`-th variable intertwines the Koszul
differential with the Koszul differential of the other variables. -/
theorem restrictFamily_koszulD (M : BimoduleComplex k (n + 1)) (p : Fin (n + 1))
    (φ : Finset (Fin (n + 1)) → M.carrier) :
    restrictFamily k M.carrier p (M.koszulD φ) =
      (M.restrictVariables p.succAbove).koszulD (restrictFamily k M.carrier p φ) := by
  funext J
  rw [restrictFamily_apply, koszulD_apply, Finset.sum_map]
  refine Eq.trans ?_ (koszulD_apply (M.restrictVariables p.succAbove) _ J).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.map_erase, Fin.succAboveEmb_apply, koszulSign_map_succAbove]
  rfl

/-- If the sum of the operators `m ↦ x_i m - m x_i` is zero, the extension intertwines the
Koszul differential of the variables other than the `p`-th with the Koszul differential. -/
theorem koszulD_extendFamily (M : BimoduleComplex k (n + 1))
    (hsum : ∀ m, ∑ i, M.theta i m = 0) (p : Fin (n + 1)) (c : Finset (Fin n) → M.carrier) :
    M.koszulD (extendFamily k M.carrier p c) =
      extendFamily k M.carrier p ((M.restrictVariables p.succAbove).koszulD c) := by
  have h1 := contract_koszulD M hsum _ (contract_extendFamily p c)
  have h2 := extendFamily_restrictFamily p h1
  rw [restrictFamily_koszulD, restrictFamily_extendFamily] at h2
  exact h2.symm

/-- The restriction to the sets that do not contain the `p`-th variable maps the Koszul
cochains of a tridegree to the Koszul cochains of the other variables of the same tridegree. -/
theorem restrictFamily_mem_hochschildCochain (M : BimoduleComplex k (n + 1)) (p : Fin (n + 1))
    (a j b : ℤ) (φ : Finset (Fin (n + 1)) → M.carrier)
    (hφ : φ ∈ M.hochschildCochain a j b) :
    restrictFamily k M.carrier p φ ∈
      (M.restrictVariables p.succAbove).hochschildCochain a j b := by
  intro J
  refine ⟨(hφ _).1, fun hJ => (hφ _).2 ?_⟩
  rwa [Finset.card_map]

/-- The extension maps the Koszul cochains of the variables other than the `p`-th of a
tridegree to the Koszul cochains of the same tridegree. -/
theorem extendFamily_mem_hochschildCochain (M : BimoduleComplex k (n + 1)) (p : Fin (n + 1))
    (a j b : ℤ) (c : Finset (Fin n) → M.carrier)
    (hc : c ∈ (M.restrictVariables p.succAbove).hochschildCochain a j b) :
    extendFamily k M.carrier p c ∈ M.hochschildCochain a j b := by
  intro I
  have key : ∀ i ∈ Iᶜ,
      wedge k M.carrier p (liftFamily k M.carrier p c) (insert i I) ∈ M.piece (a + 2 * j) b ∧
        ((I.card : ℤ) ≠ j →
          wedge k M.carrier p (liftFamily k M.carrier p c) (insert i I) = 0) := by
    intro i hi
    by_cases hp : p ∈ insert i I
    · have h1 : (Finset.univ.filter fun x => p.succAbove x ∈ (insert i I).erase p).card =
          I.card := by
        rw [← Finset.card_map p.succAboveEmb,
          map_filter_succAbove p (Finset.notMem_erase p _), Finset.card_erase_of_mem hp,
          Finset.card_insert_of_notMem (Finset.mem_compl.mp hi), Nat.add_sub_cancel]
      rw [wedge_apply_of_mem hp, liftFamily_apply]
      refine ⟨zsmul_mem (hc _).1 _, fun hI => ?_⟩
      have hz : c (Finset.univ.filter fun x => p.succAbove x ∈ (insert i I).erase p) =
          (0 : M.carrier) := (hc _).2 (by rwa [h1])
      rw [hz, smul_zero]
    · rw [wedge_apply_of_notMem hp]
      exact ⟨zero_mem _, fun _ => rfl⟩
  rw [extendFamily_apply, contract_apply]
  refine ⟨Submodule.sum_mem _ fun i hi => zsmul_mem (key i hi).1 _, fun hI =>
    Finset.sum_eq_zero fun i hi => ?_⟩
  rw [(key i hi).2 hI, smul_zero]


/-- If the sum of the operators `m ↦ x_i m - m x_i` is zero, the contraction with the sum of
the basis vectors anticommutes with the Koszul differential. -/
theorem koszulD_contract (M : BimoduleComplex k n) (hsum : ∀ m, ∑ i, M.theta i m = 0)
    (φ : Finset (Fin n) → M.carrier) :
    M.koszulD (contract k n M.carrier φ) = -contract k n M.carrier (M.koszulD φ) := by
  funext J
  have h := contract_koszulD_add M φ J
  rw [hsum] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The contraction with the sum of the basis vectors lowers the Hochschild degree of a Koszul
cochain by one and raises its internal degree by two. -/
theorem contract_mem_hochschildCochain (M : BimoduleComplex k n) (a j b : ℤ)
    (φ : Finset (Fin n) → M.carrier) (hφ : φ ∈ M.hochschildCochain a j b) :
    contract k n M.carrier φ ∈ M.hochschildCochain (a + 2) (j - 1) b := by
  intro J
  have ha : a + 2 + 2 * (j - 1) = a + 2 * j := by ring
  rw [contract_apply, ha]
  refine ⟨Submodule.sum_mem _ fun i _ => zsmul_mem (hφ _).1 _, fun hJ =>
    Finset.sum_eq_zero fun i hi => ?_⟩
  have hc : ((insert i J).card : ℤ) ≠ j := by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
    intro h
    apply hJ
    rw [← h]
    push_cast
    ring
  rw [(hφ _).2 hc, smul_zero]

/-- The exterior multiplication by a basis vector raises the Hochschild degree of a Koszul
cochain by one and lowers its internal degree by two. -/
theorem wedge_mem_hochschildCochain (M : BimoduleComplex k n) (p : Fin n) (a j b : ℤ)
    (φ : Finset (Fin n) → M.carrier) (hφ : φ ∈ M.hochschildCochain (a + 2) (j - 1) b) :
    wedge k M.carrier p φ ∈ M.hochschildCochain a j b := by
  intro I
  have ha : a + 2 + 2 * (j - 1) = a + 2 * j := by ring
  by_cases hp : p ∈ I
  · rw [wedge_apply_of_mem hp, ← ha]
    refine ⟨zsmul_mem (hφ _).1 _, fun hI => ?_⟩
    have hc : ((I.erase p).card : ℤ) ≠ j - 1 := by
      rw [Finset.card_erase_of_mem hp, Nat.cast_sub (Finset.card_pos.mpr ⟨p, hp⟩),
        Nat.cast_one]
      intro h
      exact hI (by linarith)
    rw [(hφ _).2 hc, smul_zero]
  · rw [wedge_apply_of_notMem hp]
    exact ⟨zero_mem _, fun _ => rfl⟩

/-- The exterior multiplication by the `p`-th basis vector vanishes on the sets that do not
contain the `p`-th variable. -/
theorem restrictFamily_wedge {V : Type} [AddCommGroup V] [Module k V] (p : Fin (n + 1))
    (φ : Finset (Fin (n + 1)) → V) :
    restrictFamily k V p (wedge k V p φ) = 0 := by
  funext J
  have hp : p ∉ J.map p.succAboveEmb := by
    rw [Finset.mem_map]
    rintro ⟨i, -, hi⟩
    exact Fin.succAbove_ne p i hi
  rw [restrictFamily_apply, wedge_apply_of_notMem hp]
  rfl

end BimoduleComplex

end Soergel
