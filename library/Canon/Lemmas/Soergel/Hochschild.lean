import Canon.Lemmas.Soergel.Basic
import Canon.Soergel.Homotopy
import Canon.Soergel.Hochschild
import Canon.Soergel.HochschildHomology

/-!
# Lemmas on Hochschild cohomology of complexes of bimodules and on triply graded homology

## The Koszul complex

The Koszul differential squares to zero, so that coboundaries are cocycles, and the maps induced
by the differential of the complex compose to zero.

## Symmetric bimodules and the regular bimodule

When the left and the right action of the polynomial ring on a complex of bimodules agree, the
Koszul differential vanishes and the Hochschild cohomology is the module of Koszul cochains. For
the regular bimodule this gives the triply graded homology of the identity braid, whose Poincaré
series is `((1 + a) / (1 - q)) ^ n` in the variables `q = Q²`, `a = A Q⁻²`.

## Hochschild degree zero

The Hochschild cohomology of degree zero of a bimodule is its centre, the elements on which the
left and the right multiplication by every variable agree.

For the polynomial ring in two variables twisted by the transposition the centre vanishes, the
cocycles of Hochschild degree one are the antisymmetric pairs, and the cohomology of degree one
with linear coefficients has rank one.

## Functoriality and homotopy invariance

Homomorphisms of bimodules induce maps on Hochschild cohomology and chain maps induce maps on
triply graded homology; homotopic chain maps induce the same map.

## Hochschild homology

The passage to complements of sets of variables identifies the Koszul complexes of Hochschild
cohomology and of Hochschild homology, `HH^j ≅ HH_{n - j}`, and the two forms of triply graded
homology.
-/

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The operator `theta i` is `m ↦ x_i m - m x_i`. -/
theorem theta_apply (i : Fin n) (m : M.carrier) : M.theta i m = M.xl i m - M.xr i m :=
  rfl

/-- The operators `m ↦ x_i m - m x_i` commute with each other. -/
theorem theta_comm_apply (i j : Fin n) (m : M.carrier) :
    M.theta i (M.theta j m) = M.theta j (M.theta i m) := by
  simp only [theta_apply, map_sub, M.xl_comm_apply i j, M.xr_comm_apply i j,
    M.xl_xr_comm_apply i j, M.xl_xr_comm_apply j i]
  abel

/-- The operators `m ↦ x_i m - m x_i` raise the internal degree by two. -/
theorem theta_mem (i : Fin n) {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) :
    M.theta i m ∈ M.piece (a + 2) b :=
  sub_mem (M.xl_mem i a b m hm) (M.xr_mem i a b m hm)

/-- The Koszul differential at a set `I`: the signed sum over `i ∈ I` of the operators `theta i`
applied to the values at the sets `I \ {i}`. -/
theorem koszulD_apply (φ : Finset (Fin n) → M.carrier) (I : Finset (Fin n)) :
    M.koszulD φ I = ∑ i ∈ I, koszulSign I i • M.theta i (φ (I.erase i)) := by
  simp [koszulD]

/-- Removing a smaller element of the set changes the Koszul sign. -/
theorem koszulSign_erase_of_lt {I : Finset (Fin n)} {i i' : Fin n} (hi : i ∈ I) (h : i < i') :
    koszulSign (I.erase i) i' = -koszulSign I i' := by
  have h1 : (I.erase i).filter (fun x => x < i') = (I.filter fun x => x < i').erase i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have h2 : i ∈ I.filter fun x => x < i' := Finset.mem_filter.mpr ⟨hi, h⟩
  have h3 : ((I.filter fun x => x < i').erase i).card + 1 = (I.filter fun x => x < i').card :=
    Finset.card_erase_add_one h2
  rw [koszulSign, koszulSign, h1, ← h3, pow_succ]
  ring

/-- Removing an element that is not smaller does not change the Koszul sign. -/
theorem koszulSign_erase_of_le {I : Finset (Fin n)} {i i' : Fin n} (h : i' ≤ i) :
    koszulSign (I.erase i) i' = koszulSign I i' := by
  have h1 : (I.erase i).filter (fun x => x < i') = I.filter fun x => x < i' := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨-, hx⟩, hlt⟩
      exact ⟨hx, hlt⟩
    · rintro ⟨hx, hlt⟩
      exact ⟨⟨fun hxi => absurd (hxi ▸ hlt) (not_lt.mpr h), hx⟩, hlt⟩
  rw [koszulSign, koszulSign, h1]

/-- The signs of removing two distinct elements in the two possible orders are opposite. -/
theorem koszulSign_mul_erase {I : Finset (Fin n)} {i i' : Fin n} (hi : i ∈ I) (hi' : i' ∈ I)
    (hne : i ≠ i') :
    koszulSign I i * koszulSign (I.erase i) i' =
      -(koszulSign I i' * koszulSign (I.erase i') i) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [koszulSign_erase_of_lt hi h, koszulSign_erase_of_le (le_of_lt h)]
    ring
  · rw [koszulSign_erase_of_le (le_of_lt h), koszulSign_erase_of_lt hi' h]
    ring

/-- The Koszul differential squares to zero. -/
theorem koszulD_koszulD (φ : Finset (Fin n) → M.carrier) : M.koszulD (M.koszulD φ) = 0 := by
  funext I
  rw [koszulD_apply, Pi.zero_apply]
  have key : ∀ i ∈ I, koszulSign I i • M.theta i (M.koszulD φ (I.erase i)) =
      ∑ i' ∈ I.erase i, (koszulSign I i * koszulSign (I.erase i) i') •
        M.theta i (M.theta i' (φ ((I.erase i).erase i'))) := by
    intro i _
    rw [koszulD_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [map_zsmul, smul_smul]
  rw [Finset.sum_congr rfl key, Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, i'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    obtain ⟨hi, hne, hi'⟩ := hp
    simp only
    rw [koszulSign_mul_erase hi hi' (Ne.symm hne), Finset.erase_right_comm,
      M.theta_comm_apply i i', neg_smul, neg_add_cancel]
  · rintro ⟨i, i'⟩ hp _ heq
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    simp only [Sigma.mk.injEq] at heq
    exact hp.2.1 heq.1
  · rintro ⟨i, i'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
  · rintro ⟨i, i'⟩ _
    rfl

/-- The Koszul differential raises the Hochschild degree by one and preserves the internal and
the homological degree. -/
theorem koszulD_mem_hochschildCochain {a j j' b : ℤ} (hj : j + 1 = j')
    {φ : Finset (Fin n) → M.carrier} (hφ : φ ∈ M.hochschildCochain a j b) :
    M.koszulD φ ∈ M.hochschildCochain a j' b := by
  subst hj
  intro I
  rw [koszulD_apply]
  constructor
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ ?_
    have := M.theta_mem i (hφ (I.erase i)).1
    rwa [show a + 2 * j + 2 = a + 2 * (j + 1) by ring] at this
  · intro hI
    refine Finset.sum_eq_zero fun i hi => ?_
    have hcard : ((I.erase i).card : ℤ) ≠ j := by
      rw [Finset.card_erase_of_mem hi]
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
      intro h
      apply hI
      rw [← h]
      omega
    rw [(hφ (I.erase i)).2 hcard, map_zero, smul_zero]

/-- Coboundaries are cocycles. -/
theorem hochschildCoboundary_le_hochschildCocycle (a j b : ℤ) :
    M.hochschildCoboundary a j b ≤ M.hochschildCocycle a j b := by
  rintro _ ⟨ψ, hψ, rfl⟩
  exact Submodule.mem_inf.mpr ⟨M.koszulD_mem_hochschildCochain (sub_add_cancel j 1) hψ,
    LinearMap.mem_ker.mpr (M.koszulD_koszulD ψ)⟩

end BimoduleComplex

end Soergel

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- A Koszul cochain is the same as a family of homogeneous elements indexed by the `j`-element
sets of variables. -/
def hochschildCochainEquiv (a j b : ℤ) :
    M.hochschildCochain a j b ≃ₗ[k]
      ({I : Finset (Fin n) // (I.card : ℤ) = j} → M.piece (a + 2 * j) b) where
  toFun φ I := ⟨φ.1 I.1, (φ.2 I.1).1⟩
  map_add' := fun φ ψ => by
    funext I
    rfl
  map_smul' := fun c φ => by
    funext I
    rfl
  invFun ψ := ⟨fun I => if h : (I.card : ℤ) = j then (ψ ⟨I, h⟩ : M.carrier) else 0, fun I => by
    by_cases h : (I.card : ℤ) = j
    · exact ⟨by beta_reduce; rw [dif_pos h]; exact (ψ ⟨I, h⟩).2, fun h' => absurd h h'⟩
    · exact ⟨by beta_reduce; rw [dif_neg h]; exact zero_mem _, fun _ => dif_neg h⟩⟩
  left_inv φ := by
    apply Subtype.ext
    funext I
    by_cases h : (I.card : ℤ) = j
    · simp only [dif_pos h]
    · simp only [dif_neg h]
      exact ((φ.2 I).2 h).symm
  right_inv ψ := by
    funext I
    apply Subtype.ext
    simp only [dif_pos I.2]

/-- If the left and the right actions agree then the Koszul differential vanishes. -/
theorem koszulD_eq_zero_of_xl_eq_xr (h : ∀ i, M.xl i = M.xr i) : M.koszulD = 0 := by
  refine LinearMap.ext fun φ => funext fun I => ?_
  rw [koszulD_apply]
  simp [theta, h]

/-- If the Koszul differential vanishes then the Hochschild cohomology is the module of Koszul
cochains. -/
noncomputable def hochschildCohomologyEquivOfKoszulD (h : M.koszulD = 0) (a j b : ℤ) :
    M.hochschildCohomology a j b ≃ₗ[k] M.hochschildCochain a j b :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [hochschildCoboundary, h, Submodule.map_zero, Submodule.submoduleOf,
      Submodule.comap_bot, Submodule.ker_subtype])).trans
    (LinearEquiv.ofEq _ _ (by rw [hochschildCocycle, h, LinearMap.ker_zero, inf_top_eq]))

/-- The class of a Koszul cocycle in Hochschild cohomology. -/
def hochschildClass (a j b : ℤ) : M.hochschildCocycle a j b →ₗ[k] M.hochschildCohomology a j b :=
  Submodule.mkQ _

/-- Every class of Hochschild cohomology is the class of a cocycle. -/
theorem hochschildClass_surjective (a j b : ℤ) :
    Function.Surjective (M.hochschildClass a j b) :=
  Submodule.mkQ_surjective _

/-- The class of a cocycle vanishes exactly when the cocycle is a coboundary. -/
theorem hochschildClass_eq_zero_iff {a j b : ℤ} (φ : M.hochschildCocycle a j b) :
    M.hochschildClass a j b φ = 0 ↔ φ.1 ∈ M.hochschildCoboundary a j b :=
  Submodule.Quotient.mk_eq_zero _

/-- Two cocycles have the same class exactly when they differ by a coboundary. -/
theorem hochschildClass_eq_iff {a j b : ℤ} (φ ψ : M.hochschildCocycle a j b) :
    M.hochschildClass a j b φ = M.hochschildClass a j b ψ ↔
      φ.1 - ψ.1 ∈ M.hochschildCoboundary a j b := by
  rw [← sub_eq_zero, ← map_sub, hochschildClass_eq_zero_iff]
  rfl

/-- The map induced by the differential on Hochschild cohomology, on the class of a cocycle. -/
theorem hochschildMap_hochschildClass (a j b b' : ℤ) (h : b + 1 = b')
    (φ : M.hochschildCocycle a j b) :
    M.hochschildMap a j b b' h (M.hochschildClass a j b φ) =
      M.hochschildClass a j b' ⟨LinearMap.compLeft M.d (Finset (Fin n)) φ.1,
        M.compLeft_d_mem_hochschildCocycle a j b b' h φ.1 φ.2⟩ :=
  rfl

/-- If the differential of the complex vanishes then so do the maps induced on Hochschild
cohomology. -/
theorem hochschildMap_eq_zero_of_d (h : M.d = 0) (a j b b' : ℤ) (hb : b + 1 = b') :
    M.hochschildMap a j b b' hb = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  rw [hochschildMap_hochschildClass, LinearMap.zero_apply, hochschildClass_eq_zero_iff]
  have : LinearMap.compLeft M.d (Finset (Fin n)) φ.1 = 0 := by
    funext I
    simp [h]
  change LinearMap.compLeft M.d (Finset (Fin n)) φ.1 ∈ _
  rw [this]
  exact zero_mem _

/-- The maps induced by the differential on Hochschild cohomology compose to zero. -/
theorem hochschildMap_hochschildMap (a j b b' b'' : ℤ) (h : b + 1 = b') (h' : b' + 1 = b'')
    (x : M.hochschildCohomology a j b) :
    M.hochschildMap a j b' b'' h' (M.hochschildMap a j b b' h x) = 0 := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  rw [hochschildMap_hochschildClass, hochschildMap_hochschildClass, hochschildClass_eq_zero_iff]
  have : LinearMap.compLeft M.d (Finset (Fin n)) (LinearMap.compLeft M.d (Finset (Fin n)) φ.1) =
      0 := by
    funext I
    simp [M.d_d_apply]
  change LinearMap.compLeft M.d (Finset (Fin n)) (LinearMap.compLeft M.d (Finset (Fin n)) φ.1) ∈ _
  rw [this]
  exact zero_mem _

end BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- If the differential of the complex vanishes then the triply graded homology is the Hochschild
cohomology of the terms. -/
noncomputable def HHH.equivOfD (M : BimoduleComplex k n) (h : M.d = 0) (a j b : ℤ) :
    HHH M a j b ≃ₗ[k] M.hochschildCohomology a j b :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [M.hochschildMap_eq_zero_of_d h a j (b - 1) b, LinearMap.range_zero, Submodule.submoduleOf,
      Submodule.comap_bot, Submodule.ker_subtype])).trans
    ((LinearEquiv.ofEq _ _ (by
      rw [M.hochschildMap_eq_zero_of_d h a j b (b + 1), LinearMap.ker_zero])).trans
      Submodule.topEquiv)

/-- If the left and the right actions agree and the differential vanishes, then the triply graded
homology consists of the families of homogeneous elements indexed by the sets of variables. -/
noncomputable def HHH.equivOfSymmetric (M : BimoduleComplex k n) (hx : ∀ i, M.xl i = M.xr i)
    (hd : M.d = 0) (a j b : ℤ) :
    HHH M a j b ≃ₗ[k] ({I : Finset (Fin n) // (I.card : ℤ) = j} → M.piece (a + 2 * j) b) :=
  (HHH.equivOfD M hd a j b).trans
    ((M.hochschildCohomologyEquivOfKoszulD (M.koszulD_eq_zero_of_xl_eq_xr hx) a j b).trans
      (M.hochschildCochainEquiv a j b))

/-- The triply graded homology of the regular bimodule: in homological degree zero it consists
of the families of polynomials of degree `a + 2 j` indexed by the `j`-element sets of
variables. -/
noncomputable def HHH.regularEquiv (k : Type) [CommRing k] (n : ℕ) (a j : ℤ) :
    HHH (regular k n) a j 0 ≃ₗ[k]
      ({I : Finset (Fin n) // (I.card : ℤ) = j} → polyPiece k n (a + 2 * j)) :=
  (HHH.equivOfSymmetric (regular k n) (fun _ => rfl) rfl a j 0).trans
    (LinearEquiv.piCongrRight fun _ => LinearEquiv.ofEq _ _ (regular_piece_zero k n _))

/-- The triply graded homology of the regular bimodule vanishes outside homological degree
zero. -/
theorem HHH.regular_subsingleton (k : Type) [CommRing k] (n : ℕ) (a j : ℤ) {b : ℤ} (hb : b ≠ 0) :
    Subsingleton (HHH (regular k n) a j b) := by
  have e := HHH.equivOfSymmetric (regular k n) (fun _ => rfl) rfl a j b
  have hbot : (regular k n).piece (a + 2 * j) b = ⊥ := regular_piece_of_ne k n _ hb
  have : Subsingleton ({I : Finset (Fin n) // (I.card : ℤ) = j} →
      (regular k n).piece (a + 2 * j) b) := by
    rw [hbot]
    infer_instance
  exact e.toEquiv.subsingleton

/-- The number of `j`-element sets of variables. -/
theorem card_finset_card_eq (n j : ℕ) :
    Fintype.card {I : Finset (Fin n) // (I.card : ℤ) = (j : ℤ)} = n.choose j := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun I => Nat.cast_inj (R := ℤ)),
    Fintype.card_finset_len, Fintype.card_fin]

/-- The ranks of the triply graded homology of the regular bimodule: the part of Hochschild degree
`j` whose polynomial coefficients have ordinary degree `d`, which sits in internal degree
`2 d - 2 j`, is free of rank `C(n, j)` times the number of monomials of degree `d` in `n`
variables. In the variables `q = Q²` and `a = A Q⁻²` this is the coefficient of `a ^ j q ^ d` in
`((1 + a) / (1 - q)) ^ n`. -/
theorem HHH.finrank_regular (k : Type) [CommRing k] [Nontrivial k] (n j d : ℕ) :
    Module.finrank k (HHH (regular k n) (2 * (d : ℤ) - 2 * (j : ℤ)) j 0) =
      n.choose j * Nat.multichoose n d := by
  have := free_polyPiece k n
  have := finite_polyPiece k n
  rw [(HHH.regularEquiv k n _ _).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, card_finset_card_eq, smul_eq_mul,
    show 2 * (d : ℤ) - 2 * (j : ℤ) + 2 * (j : ℤ) = 2 * (d : ℤ) by ring, finrank_polyPiece]

/-- The triply graded homology of the regular bimodule vanishes in negative Hochschild
degrees. -/
theorem HHH.regular_subsingleton_of_neg (k : Type) [CommRing k] (n : ℕ) (a : ℤ) {j : ℤ} (hj : j < 0)
    (b : ℤ) : Subsingleton (HHH (regular k n) a j b) := by
  have e := HHH.equivOfSymmetric (regular k n) (fun _ => rfl) rfl a j b
  have : IsEmpty {I : Finset (Fin n) // (I.card : ℤ) = j} := by
    refine ⟨fun I => ?_⟩
    have h0 : (0 : ℤ) ≤ (I.1.card : ℤ) := Int.natCast_nonneg _
    have := I.2
    omega
  exact e.toEquiv.subsingleton

/-- The triply graded homology of the regular bimodule vanishes unless `a + 2 j` is even and
nonnegative. -/
theorem HHH.regular_subsingleton_of_polyPiece (k : Type) [CommRing k] (n : ℕ) {a j : ℤ}
    (h : polyPiece k n (a + 2 * j) = ⊥) (b : ℤ) : Subsingleton (HHH (regular k n) a j b) := by
  by_cases hb : b = 0
  · subst hb
    have e := HHH.regularEquiv k n a j
    have : Subsingleton ({I : Finset (Fin n) // (I.card : ℤ) = j} → polyPiece k n (a + 2 * j)) := by
      rw [h]
      infer_instance
    exact e.toEquiv.subsingleton
  · exact HHH.regular_subsingleton k n a j hb

/-- The ranks of the triply graded homology of the regular bimodule in all tridegrees: the
homology is concentrated in homological degree zero, in Hochschild degrees `0 ≤ j ≤ n` and in
internal degrees `a` with `a + 2 j` even and nonnegative, where its rank is `C(n, j)` times the
number of monomials of degree `(a + 2 j) / 2` in `n` variables. This is the expansion of
`((1 + a) / (1 - q)) ^ n` in the variables `q = Q²`, `a = A Q⁻²`. -/
theorem HHH.finrank_regular_eq (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) (a j b : ℤ) :
    Module.finrank k (HHH (regular k n) a j b) =
      if b = 0 ∧ 0 ≤ j ∧ 0 ≤ a + 2 * j ∧ Even a then
        n.choose j.toNat * Nat.multichoose n ((a + 2 * j) / 2).toNat
      else 0 := by
  split_ifs with h
  · obtain ⟨rfl, hj, ha, hev⟩ := h
    obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le hj
    obtain ⟨c, hc⟩ := hev
    have hd : 0 ≤ c + (j' : ℤ) := by omega
    obtain ⟨d, hd'⟩ := Int.eq_ofNat_of_zero_le hd
    have ha' : a = 2 * (d : ℤ) - 2 * (j' : ℤ) := by omega
    subst ha'
    have h2 : (2 * (d : ℤ) - 2 * (j' : ℤ) + 2 * (j' : ℤ)) / 2 = (d : ℤ) := by
      rw [show 2 * (d : ℤ) - 2 * (j' : ℤ) + 2 * (j' : ℤ) = 2 * (d : ℤ) by ring]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    rw [HHH.finrank_regular, h2, Int.toNat_natCast, Int.toNat_natCast]
  · have hsub : Subsingleton (HHH (regular k n) a j b) := by
      by_cases hb : b = 0
      · by_cases hj : 0 ≤ j
        · by_cases ha : 0 ≤ a + 2 * j
          · have hodd : Odd (a + 2 * j) := by
              have hne : ¬Even a := fun hev => h ⟨hb, hj, ha, hev⟩
              rw [Int.not_even_iff_odd] at hne
              exact hne.add_even (even_two_mul j)
            exact HHH.regular_subsingleton_of_polyPiece k n (polyPiece_eq_bot_of_odd k n hodd) b
          · exact HHH.regular_subsingleton_of_polyPiece k n
              (polyPiece_eq_bot_of_neg k n (not_le.mp ha)) b
        · exact HHH.regular_subsingleton_of_neg k n a (not_le.mp hj) b
      · exact HHH.regular_subsingleton k n a j hb
    exact Module.finrank_zero_of_subsingleton

end Soergel

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- There are no nonzero cochains of negative Hochschild degree. -/
theorem hochschildCochain_eq_bot_of_neg (a : ℤ) {j : ℤ} (hj : j < 0) (b : ℤ) :
    M.hochschildCochain a j b = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  funext I
  refine (hφ I).2 ?_
  have : (0 : ℤ) ≤ (I.card : ℤ) := Int.natCast_nonneg _
  omega

/-- There are no nonzero cochains of Hochschild degree larger than the number of variables. -/
theorem hochschildCochain_eq_bot_of_gt (a : ℤ) {j : ℤ} (hj : (n : ℤ) < j) (b : ℤ) :
    M.hochschildCochain a j b = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  funext I
  refine (hφ I).2 ?_
  have h1 : I.card ≤ n := by
    have := Finset.card_le_univ I
    rwa [Fintype.card_fin] at this
  have : (I.card : ℤ) ≤ (n : ℤ) := by exact_mod_cast h1
  omega

/-- The Hochschild cohomology vanishes in negative Hochschild degrees. -/
theorem hochschildCohomology_subsingleton_of_neg (a : ℤ) {j : ℤ} (hj : j < 0) (b : ℤ) :
    Subsingleton (M.hochschildCohomology a j b) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  obtain ⟨ψ, rfl⟩ := M.hochschildClass_surjective a j b y
  have hφ : φ.1 ∈ M.hochschildCochain a j b := (Submodule.mem_inf.mp φ.2).1
  have hψ : ψ.1 ∈ M.hochschildCochain a j b := (Submodule.mem_inf.mp ψ.2).1
  rw [M.hochschildCochain_eq_bot_of_neg a hj b, Submodule.mem_bot] at hφ hψ
  have : φ = ψ := Subtype.ext (hφ.trans hψ.symm)
  rw [this]

/-- The Hochschild cohomology vanishes in Hochschild degrees larger than the number of
variables. -/
theorem hochschildCohomology_subsingleton_of_gt (a : ℤ) {j : ℤ} (hj : (n : ℤ) < j) (b : ℤ) :
    Subsingleton (M.hochschildCohomology a j b) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  obtain ⟨ψ, rfl⟩ := M.hochschildClass_surjective a j b y
  have hφ : φ.1 ∈ M.hochschildCochain a j b := (Submodule.mem_inf.mp φ.2).1
  have hψ : ψ.1 ∈ M.hochschildCochain a j b := (Submodule.mem_inf.mp ψ.2).1
  rw [M.hochschildCochain_eq_bot_of_gt a hj b, Submodule.mem_bot] at hφ hψ
  have : φ = ψ := Subtype.ext (hφ.trans hψ.symm)
  rw [this]

/-- The Koszul differential of a family concentrated on the empty set: its value on a
one-element set `{i}` is `x_i m - m x_i`. -/
theorem koszulD_single_empty (m : M.carrier) (i : Fin n) :
    M.koszulD (Pi.single ∅ m) {i} = M.theta i m := by
  have hs : koszulSign ({i} : Finset (Fin n)) i = 1 := by
    have : ({i} : Finset (Fin n)).filter (fun i' => i' < i) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact lt_irrefl _
    rw [koszulSign, this, Finset.card_empty, pow_zero]
  rw [koszulD_apply, Finset.sum_singleton, Finset.erase_singleton, Pi.single_eq_same, hs,
    one_smul]

/-- The Koszul differential of a family concentrated on the empty set vanishes away from the
one-element sets. -/
theorem koszulD_single_empty_of_card_ne (m : M.carrier) {I : Finset (Fin n)} (hI : I.card ≠ 1) :
    M.koszulD (Pi.single ∅ m) I = 0 := by
  rw [koszulD_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hne : I.erase i ≠ ∅ := by
    intro h
    apply hI
    have := Finset.card_erase_of_mem hi
    rw [h, Finset.card_empty] at this
    have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  rw [Pi.single_eq_of_ne hne, map_zero, smul_zero]

/-- The centre of a complex of graded bimodules in a given bidegree: the homogeneous elements on
which the left and the right multiplication by every variable agree. -/
def center (a b : ℤ) : Submodule k M.carrier :=
  M.piece a b ⊓ ⨅ i, LinearMap.ker (M.xl i - M.xr i)

/-- An element lies in the centre in bidegree `(a, b)` exactly when it has that bidegree and the
two actions of every variable agree on it. -/
theorem mem_center {a b : ℤ} {m : M.carrier} :
    m ∈ M.center a b ↔ m ∈ M.piece a b ∧ ∀ i, M.xl i m = M.xr i m := by
  simp only [center, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, sub_eq_zero]

/-- A family concentrated on the empty set, with a central value, is a cocycle of Hochschild
degree zero. -/
theorem single_empty_mem_hochschildCocycle {a b : ℤ} {m : M.carrier}
    (hm : m ∈ M.center a b) :
    (Pi.single ∅ m : Finset (Fin n) → M.carrier) ∈ M.hochschildCocycle a 0 b := by
  rw [mem_center] at hm
  refine Submodule.mem_inf.mpr ⟨fun I => ⟨?_, fun hI => ?_⟩, ?_⟩
  · by_cases hI : I = ∅
    · subst hI
      rw [Pi.single_eq_same]
      simpa using hm.1
    · rw [Pi.single_eq_of_ne hI]
      exact zero_mem _
  · have : I ≠ ∅ := by
      rintro rfl
      exact hI (by simp)
    rw [Pi.single_eq_of_ne this]
  · rw [LinearMap.mem_ker]
    funext I
    by_cases hI : I.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
      rw [koszulD_single_empty, theta_apply, hm.2 i, sub_self, Pi.zero_apply]
    · rw [M.koszulD_single_empty_of_card_ne m hI, Pi.zero_apply]

/-- A cocycle of Hochschild degree zero is concentrated on the empty set. -/
theorem eq_single_empty_of_mem_hochschildCocycle {a b : ℤ} {φ : Finset (Fin n) → M.carrier}
    (hφ : φ ∈ M.hochschildCocycle a 0 b) : φ = Pi.single ∅ (φ ∅) := by
  have h1 := (Submodule.mem_inf.mp hφ).1
  funext I
  by_cases hI : I = ∅
  · subst hI
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hI]
    refine (h1 I).2 ?_
    intro h
    apply hI
    have : I.card = 0 := by exact_mod_cast h
    exact Finset.card_eq_zero.mp this

/-- The value on the empty set of a cocycle of Hochschild degree zero is central. -/
theorem apply_empty_mem_center {a b : ℤ} {φ : Finset (Fin n) → M.carrier}
    (hφ : φ ∈ M.hochschildCocycle a 0 b) : φ ∅ ∈ M.center a b := by
  have h1 := (Submodule.mem_inf.mp hφ).1
  have h2 : M.koszulD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  rw [mem_center]
  refine ⟨by simpa using (h1 ∅).1, fun i => ?_⟩
  have h3 := congrFun h2 {i}
  rw [M.eq_single_empty_of_mem_hochschildCocycle hφ, koszulD_single_empty, theta_apply,
    Pi.zero_apply, sub_eq_zero] at h3
  exact h3

/-- The Hochschild cohomology of degree zero is the centre: the class of a cocycle corresponds
to its value on the empty set of variables. -/
noncomputable def hochschildCohomologyZeroEquiv (a b : ℤ) :
    M.hochschildCohomology a 0 b ≃ₗ[k] M.center a b :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [hochschildCoboundary, M.hochschildCochain_eq_bot_of_neg a (by norm_num) b,
      Submodule.map_bot, Submodule.submoduleOf, Submodule.comap_bot,
      Submodule.ker_subtype])).trans
    { toFun := fun φ => ⟨φ.1 ∅, M.apply_empty_mem_center φ.2⟩
      map_add' := fun φ ψ => rfl
      map_smul' := fun c φ => rfl
      invFun := fun m => ⟨Pi.single ∅ m.1, M.single_empty_mem_hochschildCocycle m.2⟩
      left_inv := fun φ => Subtype.ext (M.eq_single_empty_of_mem_hochschildCocycle φ.2).symm
      right_inv := fun m => by
        apply Subtype.ext
        change (Pi.single ∅ m.1 : Finset (Fin n) → M.carrier) ∅ = m.1
        rw [Pi.single_eq_same] }

end BimoduleComplex

end Soergel

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The class in the triply graded homology of a class of Hochschild cohomology that is killed by
the map induced by the differential. -/
noncomputable def HHH.mk (M : BimoduleComplex k n) (a j b : ℤ) :
    LinearMap.ker (M.hochschildMap a j b (b + 1) rfl) →ₗ[k] HHH M a j b :=
  Submodule.mkQ _

/-- Every class of the triply graded homology has a representative in the kernel of the map
induced by the differential. -/
theorem HHH.mk_surjective (M : BimoduleComplex k n) (a j b : ℤ) :
    Function.Surjective (HHH.mk M a j b) :=
  Submodule.mkQ_surjective _

/-- A class of the triply graded homology vanishes exactly when its representative is in the
image of the map induced by the differential. -/
theorem HHH.mk_eq_zero_iff (M : BimoduleComplex k n) {a j b : ℤ}
    (x : LinearMap.ker (M.hochschildMap a j b (b + 1) rfl)) :
    HHH.mk M a j b x = 0 ↔
      x.1 ∈ LinearMap.range (M.hochschildMap a j (b - 1) b (sub_add_cancel b 1)) :=
  Submodule.Quotient.mk_eq_zero _

/-- There are no nonzero coboundaries of Hochschild degree zero. -/
theorem BimoduleComplex.hochschildCoboundary_zero_eq_bot (a b : ℤ) :
    M.hochschildCoboundary a 0 b = ⊥ := by
  rw [hochschildCoboundary, M.hochschildCochain_eq_bot_of_neg a (by norm_num) b, Submodule.map_bot]

/-- Composition with a linear map sends a family concentrated on the empty set to such a
family. -/
theorem compLeft_single_empty {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) (m : V) :
    LinearMap.compLeft f (Finset (Fin n)) (Pi.single ∅ m) = Pi.single ∅ (f m) := by
  funext I
  by_cases hI : I = ∅
  · subst hI
    simp
  · simp [Pi.single_eq_of_ne hI]

/-- The closed central elements of a given bidegree. -/
def BimoduleComplex.closedCenter (a b : ℤ) : Submodule k M.carrier :=
  M.center a b ⊓ LinearMap.ker M.d

/-- The class in the triply graded homology, in Hochschild degree zero, of a closed central
element. -/
noncomputable def HHH.ofCentral (a b : ℤ) : M.closedCenter a b →ₗ[k] HHH M a 0 b :=
  HHH.mk M a 0 b ∘ₗ
    LinearMap.codRestrict (LinearMap.ker (M.hochschildMap a 0 b (b + 1) rfl))
      (M.hochschildClass a 0 b ∘ₗ
        LinearMap.codRestrict (M.hochschildCocycle a 0 b)
          (LinearMap.single k (fun _ : Finset (Fin n) => M.carrier) ∅ ∘ₗ
            (M.closedCenter a b).subtype)
          (fun m => M.single_empty_mem_hochschildCocycle (Submodule.mem_inf.mp m.2).1))
      (fun m => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, hochschildMap_hochschildClass,
          hochschildClass_eq_zero_iff]
        change LinearMap.compLeft M.d (Finset (Fin n)) (Pi.single ∅ m.1) ∈ _
        rw [compLeft_single_empty, LinearMap.mem_ker.mp (Submodule.mem_inf.mp m.2).2,
          Pi.single_zero]
        exact zero_mem _)

/-- Every class of the triply graded homology in Hochschild degree zero is the class of a closed
central element. -/
theorem HHH.ofCentral_surjective (a b : ℤ) : Function.Surjective (HHH.ofCentral M a b) := by
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := HHH.mk_surjective M a 0 b z
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a 0 b x
  have hφ := M.eq_single_empty_of_mem_hochschildCocycle φ.2
  have hinv := M.apply_empty_mem_center φ.2
  have hd : M.d (φ.1 ∅) = 0 := by
    have h1 := LinearMap.mem_ker.mp hx
    rw [hochschildMap_hochschildClass, hochschildClass_eq_zero_iff,
      M.hochschildCoboundary_zero_eq_bot, Submodule.mem_bot] at h1
    exact congrFun h1 ∅
  refine ⟨⟨φ.1 ∅, Submodule.mem_inf.mpr ⟨hinv, LinearMap.mem_ker.mpr hd⟩⟩, ?_⟩
  change HHH.mk M a 0 b _ = HHH.mk M a 0 b _
  congr 1
  apply Subtype.ext
  change M.hochschildClass a 0 b _ = M.hochschildClass a 0 b φ
  congr 1
  exact Subtype.ext hφ.symm

/-- The class of a closed central element vanishes in the triply graded homology exactly when
the element is the differential of a central element. -/
theorem HHH.ofCentral_eq_zero_iff (a b : ℤ) (m : M.closedCenter a b) :
    HHH.ofCentral M a b m = 0 ↔ ∃ m' ∈ M.center a (b - 1), M.d m' = m.1 := by
  change HHH.mk M a 0 b _ = 0 ↔ _
  rw [HHH.mk_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨ψ, rfl⟩ := M.hochschildClass_surjective a 0 (b - 1) y
    refine ⟨ψ.1 ∅, M.apply_empty_mem_center ψ.2, ?_⟩
    change M.hochschildMap a 0 (b - 1) b _ (M.hochschildClass a 0 (b - 1) ψ) =
      M.hochschildClass a 0 b ⟨Pi.single ∅ m.1, _⟩ at hy
    rw [hochschildMap_hochschildClass, hochschildClass_eq_iff,
      M.hochschildCoboundary_zero_eq_bot, Submodule.mem_bot] at hy
    have := congrFun hy ∅
    simp only [Pi.sub_apply, LinearMap.compLeft_apply, Function.comp_apply, Pi.single_eq_same,
      Pi.zero_apply, sub_eq_zero] at this
    exact this
  · rintro ⟨m', hm', hdm'⟩
    refine ⟨M.hochschildClass a 0 (b - 1) ⟨Pi.single ∅ m',
      M.single_empty_mem_hochschildCocycle hm'⟩, ?_⟩
    change M.hochschildMap a 0 (b - 1) b _ (M.hochschildClass a 0 (b - 1) _) =
      M.hochschildClass a 0 b ⟨Pi.single ∅ m.1, _⟩
    rw [hochschildMap_hochschildClass]
    congr 1
    apply Subtype.ext
    change LinearMap.compLeft M.d (Finset (Fin n)) (Pi.single ∅ m') = Pi.single ∅ m.1
    rw [compLeft_single_empty, hdm']

/-- In Hochschild degree zero, the triply graded homology is the homology of the centre: closed
central elements modulo differentials of central elements. -/
noncomputable def HHH.zeroEquiv (a b : ℤ) :
    HHH M a 0 b ≃ₗ[k]
      (↥(M.closedCenter a b) ⧸
        ((M.center a (b - 1)).map M.d).submoduleOf (M.closedCenter a b)) :=
  ((Submodule.quotEquivOfEq _ _ (by
    ext m
    rw [LinearMap.mem_ker, HHH.ofCentral_eq_zero_iff]
    rfl)).symm.trans
    ((HHH.ofCentral M a b).quotKerEquivOfSurjective (HHH.ofCentral_surjective M a b))).symm

/-- Over a domain, the bimodule twisted by a permutation other than the identity has no nonzero
central elements. -/
theorem center_twistedRegular_eq_bot (k : Type) [CommRing k] [IsDomain k] (n : ℕ)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) (a b : ℤ) :
    (twistedRegular k n σ).center a b = ⊥ := by
  rw [eq_bot_iff]
  intro m hm
  rw [mem_center] at hm
  rw [Submodule.mem_bot]
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra h
    exact hσ (Equiv.ext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
  have key : ∀ f : MvPolynomial (Fin n) k,
      MvPolynomial.X i * f = MvPolynomial.X (σ i) * f → f = 0 := by
    intro f h0
    have h1 : (MvPolynomial.X i - MvPolynomial.X (σ i) : MvPolynomial (Fin n) k) * f = 0 := by
      rw [sub_mul, h0, sub_self]
    have h2 : (MvPolynomial.X i - MvPolynomial.X (σ i) : MvPolynomial (Fin n) k) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      exact hi (MvPolynomial.X_injective h).symm
    exact (mul_eq_zero.mp h1).resolve_left h2
  exact key m (hm.2 i)

/-! ### The bimodule twisted by the transposition of two variables -/

/-- The subsets of a two-element set. -/
theorem finset_fin_two_cases (I : Finset (Fin 2)) : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by
  revert I
  decide

/-- The Koszul differential for two variables, on the two-element set. -/
theorem BimoduleComplex.koszulD_pair {k : Type} [CommRing k] (M : BimoduleComplex k 2)
    (φ : Finset (Fin 2) → M.carrier) :
    M.koszulD φ {0, 1} = M.theta 0 (φ {1}) - M.theta 1 (φ {0}) := by
  have h0 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  have hne : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have s0 : koszulSign ({0, 1} : Finset (Fin 2)) 0 = 1 := by decide
  have s1 : koszulSign ({0, 1} : Finset (Fin 2)) 1 = -1 := by decide
  rw [koszulD_apply, Finset.sum_insert hne, Finset.sum_singleton, h0, h1, s0, s1, one_smul,
    neg_one_smul, sub_eq_add_neg]

section Twisted

open MvPolynomial

variable (k : Type) [CommRing k]

/-- Cocycles of Hochschild degree one of the bimodule twisted by the transposition of two
variables are antisymmetric. -/
theorem twistedRegular_swap_cocycle_add [IsDomain k] {a b : ℤ}
    {φ : Finset (Fin 2) → (twistedRegular k 2 (Equiv.swap 0 1)).carrier}
    (hφ : φ ∈ (twistedRegular k 2 (Equiv.swap 0 1)).hochschildCocycle a 1 b) :
    φ {0} + φ {1} = 0 := by
  have h := congrFun (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2) {0, 1}
  rw [koszulD_pair] at h
  have key : ∀ f g : MvPolynomial (Fin 2) k,
      X 0 * g - X 1 * g - (X 1 * f - X 0 * f) = 0 → f + g = 0 := by
    intro f g h'
    have h1 : (X 0 - X 1 : MvPolynomial (Fin 2) k) * (f + g) = 0 := by
      rw [← h']
      ring
    have h2 : (X 0 - X 1 : MvPolynomial (Fin 2) k) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      exact absurd (X_injective h) (by decide)
    exact (mul_eq_zero.mp h1).resolve_left h2
  exact key (φ {0}) (φ {1}) h

/-- A polynomial of ordinary degree one in two variables is a combination of the variables. -/
theorem eq_C_mul_X_add_of_mem_polyPiece_two {f : MvPolynomial (Fin 2) k}
    (hf : f ∈ polyPiece k 2 2) :
    f = C (f.coeff (Finsupp.single 0 1)) * X 0 + C (f.coeff (Finsupp.single 1 1)) * X 1 := by
  classical
  have h01 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h
    have := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
    simp at this
  ext d
  rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
  by_cases h0 : Finsupp.single 0 1 = d
  · subst h0
    rw [if_pos rfl, if_neg h01, mul_one, mul_zero, add_zero]
  by_cases h1 : Finsupp.single 1 1 = d
  · subst h1
    rw [if_pos rfl, if_neg h0, mul_one, mul_zero, zero_add]
  rw [if_neg h0, if_neg h1, mul_zero, mul_zero, add_zero]
  by_contra hne
  have hd := (mem_polyPiece_iff k 2).mp hf d hne
  have hdeg : d 0 + d 1 = 1 := by
    have h2 : d.degree = 1 := by omega
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h2
    exact h2
  rcases Nat.eq_zero_or_pos (d 0) with hz | hz
  · refine h1 (Finsupp.ext fun i => ?_)
    fin_cases i
    · simp [hz]
    · simp; omega
  · refine h0 (Finsupp.ext fun i => ?_)
    fin_cases i
    · simp; omega
    · simp; omega

/-- A polynomial of ordinary degree one in two variables that vanishes where the variables are
equal is a constant multiple of the difference of the variables. -/
theorem exists_eq_C_mul_sub_of_mem_polyPiece_two {f : MvPolynomial (Fin 2) k}
    (hf : f ∈ polyPiece k 2 2) (h1 : aeval (fun _ : Fin 2 => (1 : k)) f = 0) :
    ∃ c : k, f = C c * (X 0 - X 1) := by
  have h := eq_C_mul_X_add_of_mem_polyPiece_two k hf
  refine ⟨f.coeff (Finsupp.single 0 1), ?_⟩
  rw [h] at h1
  simp only [map_add, map_mul, aeval_C, aeval_X, mul_one, Algebra.algebraMap_self,
    RingHom.id_apply] at h1
  have h2 : f.coeff (Finsupp.single 1 1) = -f.coeff (Finsupp.single 0 1) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h1
  conv_lhs => rw [h, h2]
  rw [map_neg]
  ring

/-- The antisymmetric family with values `x_0` and `-x_0` on the two one-element sets is a
cocycle of Hochschild degree one of the bimodule twisted by the transposition. -/
theorem single_sub_single_mem_hochschildCocycle_twistedRegular_swap :
    (Pi.single ({0} : Finset (Fin 2))
          (show (twistedRegular k 2 (Equiv.swap 0 1)).carrier from X 0) -
        Pi.single ({1} : Finset (Fin 2))
          (show (twistedRegular k 2 (Equiv.swap 0 1)).carrier from X 0)) ∈
      (twistedRegular k 2 (Equiv.swap 0 1)).hochschildCocycle 0 1 0 := by
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have h0e : (∅ : Finset (Fin 2)) ≠ {0} := by decide
  have h1e : (∅ : Finset (Fin 2)) ≠ {1} := by decide
  have h20 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have h21 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  have hX : (X 0 : MvPolynomial (Fin 2) k) ∈
      (twistedRegular k 2 (Equiv.swap 0 1)).piece (0 + 2 * 1) 0 := by
    change X 0 ∈ (if (0 : ℤ) = 0 then polyPiece k 2 (0 + 2 * 1) else ⊥)
    rw [if_pos rfl]
    exact X_mem_polyPiece k 2 0
  refine Submodule.mem_inf.mpr ⟨fun I => ?_, LinearMap.mem_ker.mpr (funext fun I => ?_)⟩
  · rcases finset_fin_two_cases I with rfl | rfl | rfl | rfl
    · rw [Pi.sub_apply, Pi.single_eq_of_ne h0e, Pi.single_eq_of_ne h1e, sub_zero]
      exact ⟨zero_mem _, fun _ => rfl⟩
    · rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, sub_zero]
      exact ⟨hX, fun h => absurd (by simp) h⟩
    · rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, zero_sub]
      exact ⟨neg_mem hX, fun h => absurd (by simp) h⟩
    · rw [Pi.sub_apply, Pi.single_eq_of_ne h20, Pi.single_eq_of_ne h21, sub_zero]
      exact ⟨zero_mem _, fun _ => rfl⟩
  · rcases finset_fin_two_cases I with rfl | rfl | rfl | rfl
    · rw [koszulD_apply, Finset.sum_empty]
      rfl
    · rw [koszulD_apply, Finset.sum_singleton, Finset.erase_singleton, Pi.sub_apply,
        Pi.single_eq_of_ne h0e, Pi.single_eq_of_ne h1e, sub_zero, map_zero, smul_zero]
      rfl
    · rw [koszulD_apply, Finset.sum_singleton, Finset.erase_singleton, Pi.sub_apply,
        Pi.single_eq_of_ne h0e, Pi.single_eq_of_ne h1e, sub_zero, map_zero, smul_zero]
      rfl
    · rw [koszulD_pair, Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_same,
        Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm, sub_zero, zero_sub]
      change (X 0 * -X 0 - X 1 * -X 0 - (X 1 * X 0 - X 0 * X 0) : MvPolynomial (Fin 2) k) = 0
      ring

/-- Hochschild cohomology of degree one of the polynomial ring in two variables twisted by the
transposition, for cochains with coefficients of ordinary degree one: it has rank one, the
class of the cocycle `(x_0, -x_0)`, as the part of degree one of `R / (x_0 - x_1)`. -/
theorem finrank_hochschildCohomology_one_twistedRegular_swap (k : Type) [Field k] :
    Module.finrank k ((twistedRegular k 2 (Equiv.swap 0 1)).hochschildCohomology 0 1 0) = 1 := by
  have hpiece : ∀ m : MvPolynomial (Fin 2) k,
      m ∈ (twistedRegular k 2 (Equiv.swap 0 1)).piece (0 + 2 * 1) 0 → m ∈ polyPiece k 2 2 := by
    intro m hm
    change m ∈ (if (0 : ℤ) = 0 then polyPiece k 2 (0 + 2 * 1) else ⊥) at hm
    rwa [if_pos rfl] at hm
  let ev : MvPolynomial (Fin 2) k →ₗ[k] k := (aeval (fun _ : Fin 2 => (1 : k))).toLinearMap
  have hev : ∀ (i j : Fin 2) (g : MvPolynomial (Fin 2) k), ev (X i * g - X j * g) = 0 := by
    intro i j g
    simp [ev]
  have hev' : ∀ (z : ℤ) (g : MvPolynomial (Fin 2) k), ev (z • (X 0 * g - X 1 * g)) = 0 := by
    intro z g
    rw [map_zsmul, hev, smul_zero]
  let f : (twistedRegular k 2 (Equiv.swap 0 1)).hochschildCocycle 0 1 0 →ₗ[k] k :=
    ev ∘ₗ LinearMap.proj ({0} : Finset (Fin 2)) ∘ₗ
      ((twistedRegular k 2 (Equiv.swap 0 1)).hochschildCocycle 0 1 0).subtype
  have hf : ∀ φ, f φ = ev (φ.1 {0}) := fun _ => rfl
  have hker : LinearMap.ker f = ((twistedRegular k 2 (Equiv.swap 0 1)).hochschildCoboundary 0 1
      0).submoduleOf ((twistedRegular k 2 (Equiv.swap 0 1)).hochschildCocycle 0 1 0) := by
    ext φ
    rw [LinearMap.mem_ker, hf]
    constructor
    · intro h
      have hc := (Submodule.mem_inf.mp φ.2).1
      obtain ⟨c, hc0⟩ := exists_eq_C_mul_sub_of_mem_polyPiece_two k (hpiece _ (hc {0}).1) h
      have hadd := twistedRegular_swap_cocycle_add k φ.2
      refine ⟨Pi.single ∅ (show (twistedRegular k 2 (Equiv.swap 0 1)).carrier from C c),
        fun I => ?_, funext fun I => ?_⟩
      · by_cases hI : I = ∅
        · subst hI
          rw [Pi.single_eq_same]
          refine ⟨?_, fun h => absurd (by simp) h⟩
          change C c ∈ (if (0 : ℤ) = 0 then polyPiece k 2 (0 + 2 * (1 - 1)) else ⊥)
          rw [if_pos rfl]
          exact C_mem_polyPiece k 2 c
        · rw [Pi.single_eq_of_ne hI]
          exact ⟨zero_mem _, fun _ => rfl⟩
      · change (twistedRegular k 2 (Equiv.swap 0 1)).koszulD _ I = φ.1 I
        rcases finset_fin_two_cases I with rfl | rfl | rfl | rfl
        · rw [koszulD_single_empty_of_card_ne _ _ (by simp)]
          exact ((hc ∅).2 (by simp)).symm
        · rw [koszulD_single_empty, hc0]
          change (X 0 * C c - X 1 * C c : MvPolynomial (Fin 2) k) = _
          ring
        · rw [koszulD_single_empty, eq_neg_of_add_eq_zero_right hadd, hc0]
          change (X 1 * C c - X 0 * C c : MvPolynomial (Fin 2) k) = -(C c * (X 0 - X 1))
          ring
        · rw [koszulD_single_empty_of_card_ne _ _ (by decide)]
          exact ((hc {0, 1}).2 (by decide)).symm
    · rintro ⟨ψ, -, hψ⟩
      have h1 : φ.1 {0} = (twistedRegular k 2 (Equiv.swap 0 1)).koszulD ψ {0} :=
        (congrFun hψ {0}).symm
      rw [h1, koszulD_apply, Finset.sum_singleton]
      exact hev' _ _
  have hsurj : Function.Surjective f := by
    intro q
    refine ⟨q • ⟨_, single_sub_single_mem_hochschildCocycle_twistedRegular_swap k⟩, ?_⟩
    have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
    have hval : ev ((Pi.single ({0} : Finset (Fin 2))
          (show (twistedRegular k 2 (Equiv.swap 0 1)).carrier from X 0) -
        Pi.single ({1} : Finset (Fin 2))
          (show (twistedRegular k 2 (Equiv.swap 0 1)).carrier from X 0) :
        Finset (Fin 2) → (twistedRegular k 2 (Equiv.swap 0 1)).carrier) {0}) = 1 := by
      rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h01, sub_zero]
      simp [ev]
    rw [map_smul, hf, smul_eq_mul]
    exact (congrArg (q * ·) hval).trans (mul_one q)
  have e : (twistedRegular k 2 (Equiv.swap 0 1)).hochschildCohomology 0 1 0 ≃ₗ[k] k :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)
  rw [e.finrank_eq, Module.finrank_self]

end Twisted

end Soergel

/-!
## Functoriality and homotopy invariance

A homomorphism of bimodules induces maps on Koszul cochains, on Hochschild cohomology and, if it
is a chain map, on the triply graded homology. Homotopic chain maps induce the same map, so
homotopy equivalent complexes have isomorphic triply graded homology in every tridegree.
-/

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N P : BimoduleComplex k n}

/-- Composition with a homomorphism of bimodules commutes with the Koszul differentials. -/
theorem compLeft_koszulD {e : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : M.IsHom N e f)
    (φ : Finset (Fin n) → M.carrier) :
    LinearMap.compLeft f (Finset (Fin n)) (M.koszulD φ) =
      N.koszulD (LinearMap.compLeft f (Finset (Fin n)) φ) := by
  funext I
  rw [LinearMap.compLeft_apply, Function.comp_apply, koszulD_apply, koszulD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ m, f (M.xl i m) = N.xl i (f m) := fun m => LinearMap.congr_fun (hf.1 i) m
  have h2 : ∀ m, f (M.xr i m) = N.xr i (f m) := fun m => LinearMap.congr_fun (hf.2.1 i) m
  rw [map_zsmul, theta_apply, theta_apply, map_sub, h1, h2]
  rfl

/-- Composition with a homomorphism of bimodules of homological degree `e` maps cochains to
cochains. -/
theorem compLeft_mem_hochschildCochain {e : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : M.IsHom N e f) {a j b b' : ℤ} (hb : b + e = b')
    {φ : Finset (Fin n) → M.carrier} (hφ : φ ∈ M.hochschildCochain a j b) :
    LinearMap.compLeft f (Finset (Fin n)) φ ∈ N.hochschildCochain a j b' := by
  subst hb
  intro I
  refine ⟨hf.2.2 _ _ _ (hφ I).1, fun hI => ?_⟩
  rw [LinearMap.compLeft_apply, Function.comp_apply, (hφ I).2 hI, map_zero]

/-- Composition with a homomorphism of bimodules maps cocycles to cocycles. -/
theorem compLeft_mem_hochschildCocycle {e : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : M.IsHom N e f) {a j b b' : ℤ} (hb : b + e = b')
    (φ : Finset (Fin n) → M.carrier) (hφ : φ ∈ M.hochschildCocycle a j b) :
    LinearMap.compLeft f (Finset (Fin n)) φ ∈ N.hochschildCocycle a j b' := by
  have h1 := (Submodule.mem_inf.mp hφ).1
  have h2 : M.koszulD φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  refine Submodule.mem_inf.mpr ⟨compLeft_mem_hochschildCochain hf hb h1, ?_⟩
  rw [LinearMap.mem_ker, ← compLeft_koszulD hf, h2, map_zero]

/-- Composition with a homomorphism of bimodules maps coboundaries to coboundaries. -/
theorem compLeft_mem_hochschildCoboundary {e : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : M.IsHom N e f) {a j b b' : ℤ} (hb : b + e = b')
    (φ : Finset (Fin n) → M.carrier) (hφ : φ ∈ M.hochschildCoboundary a j b) :
    LinearMap.compLeft f (Finset (Fin n)) φ ∈ N.hochschildCoboundary a j b' := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  exact ⟨LinearMap.compLeft f (Finset (Fin n)) ψ, compLeft_mem_hochschildCochain hf hb hψ,
    (compLeft_koszulD hf ψ).symm⟩

/-- The map induced on Hochschild cohomology by a homomorphism of bimodules of homological
degree `e`. -/
noncomputable def hochschildCohomologyMap {e : ℤ} (f : M.carrier →ₗ[k] N.carrier)
    (hf : M.IsHom N e f) (a j b b' : ℤ) (hb : b + e = b') :
    M.hochschildCohomology a j b →ₗ[k] N.hochschildCohomology a j b' :=
  Submodule.mapQ _ _
    ((LinearMap.compLeft f (Finset (Fin n))).restrict
      (p := M.hochschildCocycle a j b) (q := N.hochschildCocycle a j b')
      (compLeft_mem_hochschildCocycle hf hb))
    (fun φ hφ => compLeft_mem_hochschildCoboundary hf hb φ.1 hφ)

/-- The induced map sends the class of a cocycle to the class of its composite with the
homomorphism. -/
theorem hochschildCohomologyMap_hochschildClass {e : ℤ} (f : M.carrier →ₗ[k] N.carrier)
    (hf : M.IsHom N e f) (a j b b' : ℤ) (hb : b + e = b')
    (φ : M.hochschildCocycle a j b) :
    hochschildCohomologyMap f hf a j b b' hb (M.hochschildClass a j b φ) =
      N.hochschildClass a j b' ⟨LinearMap.compLeft f (Finset (Fin n)) φ.1,
        compLeft_mem_hochschildCocycle hf hb φ.1 φ.2⟩ :=
  rfl

/-- The differential of a complex is a homomorphism of bimodules of homological degree one. -/
theorem isHom_d (M : BimoduleComplex k n) : M.IsHom M 1 M.d :=
  ⟨M.d_xl, M.d_xr, M.d_mem⟩

/-- The map induced by the differential is the map induced by the differential regarded as a
homomorphism of bimodules of homological degree one. -/
theorem hochschildMap_eq (M : BimoduleComplex k n) (a j b b' : ℤ) (h : b + 1 = b') :
    M.hochschildMap a j b b' h = hochschildCohomologyMap M.d M.isHom_d a j b b' h :=
  rfl

/-- A chain map commutes with the maps induced by the differentials on Hochschild cohomology. -/
theorem hochschildCohomologyMap_hochschildMap (f : M.carrier →ₗ[k] N.carrier)
    (hf : M.IsHom N 0 f) (hfd : f ∘ₗ M.d = N.d ∘ₗ f) (a j b b' : ℤ)
    (h : b + 1 = b') (x : M.hochschildCohomology a j b) :
    hochschildCohomologyMap f hf a j b' b' (add_zero b') (M.hochschildMap a j b b' h x) =
      N.hochschildMap a j b b' h (hochschildCohomologyMap f hf a j b b (add_zero b) x) := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  rw [hochschildMap_hochschildClass, hochschildCohomologyMap_hochschildClass,
    hochschildCohomologyMap_hochschildClass, hochschildMap_hochschildClass]
  congr 1
  apply Subtype.ext
  funext I
  exact LinearMap.congr_fun hfd (φ.1 I)

end BimoduleComplex

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N P : BimoduleComplex k n}

/-- The map induced on the triply graded homology by a chain map of complexes of graded
bimodules. -/
noncomputable def HHH.map (f : M.carrier →ₗ[k] N.carrier) (hf : M.IsHom N 0 f)
    (hfd : f ∘ₗ M.d = N.d ∘ₗ f) (a j b : ℤ) : HHH M a j b →ₗ[k] HHH N a j b :=
  Submodule.mapQ _ _
    ((hochschildCohomologyMap f hf a j b b (add_zero b)).restrict
      (p := LinearMap.ker (M.hochschildMap a j b (b + 1) rfl))
      (q := LinearMap.ker (N.hochschildMap a j b (b + 1) rfl)) (by
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        rw [← hochschildCohomologyMap_hochschildMap f hf hfd, hx, map_zero]))
    (by
      rintro ⟨x, hx⟩ ⟨y, rfl⟩
      refine ⟨hochschildCohomologyMap f hf a j (b - 1) (b - 1) (add_zero _) y, ?_⟩
      exact (hochschildCohomologyMap_hochschildMap f hf hfd a j (b - 1) b _ y).symm)

/-- The induced map sends the class of a class of Hochschild cohomology to the class of its
image. -/
theorem HHH.map_mk (f : M.carrier →ₗ[k] N.carrier) (hf : M.IsHom N 0 f)
    (hfd : f ∘ₗ M.d = N.d ∘ₗ f) (a j b : ℤ)
    (x : LinearMap.ker (M.hochschildMap a j b (b + 1) rfl)) :
    (HHH.map f hf hfd a j b (HHH.mk M a j b x) : HHH N a j b) =
      HHH.mk N a j b ⟨hochschildCohomologyMap f hf a j b b (add_zero b) x.1, by
        have hx := LinearMap.mem_ker.mp x.2
        rw [LinearMap.mem_ker, ← hochschildCohomologyMap_hochschildMap f hf hfd, hx, map_zero]⟩ :=
  rfl

/-- If `g ∘ f` is homotopic to the identity, through a homotopy that is a homomorphism of
bimodules, then `g ∘ f` induces the identity on the triply graded homology. -/
theorem HHH.map_map_of_homotopy (f : M.carrier →ₗ[k] N.carrier) (hf : M.IsHom N 0 f)
    (hfd : f ∘ₗ M.d = N.d ∘ₗ f) (g : N.carrier →ₗ[k] M.carrier)
    (hg : N.IsHom M 0 g) (hgd : g ∘ₗ N.d = M.d ∘ₗ g)
    (h : M.carrier →ₗ[k] M.carrier) (hh : M.IsHom M (-1) h)
    (hgf : g ∘ₗ f - LinearMap.id = M.d ∘ₗ h + h ∘ₗ M.d) (a j b : ℤ) (z : HHH M a j b) :
    HHH.map g hg hgd a j b (HHH.map f hf hfd a j b z) = z := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := HHH.mk_surjective M a j b z
  rw [HHH.map_mk, HHH.map_mk, ← sub_eq_zero, ← map_sub, HHH.mk_eq_zero_iff]
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  refine ⟨hochschildCohomologyMap h hh a j b (b - 1) rfl (M.hochschildClass a j b φ), ?_⟩
  have hx' : M.hochschildMap a j b (b + 1) rfl (M.hochschildClass a j b φ) = 0 :=
    LinearMap.mem_ker.mp hx
  rw [hochschildMap_hochschildClass, hochschildClass_eq_zero_iff] at hx'
  obtain ⟨ψ, hψ, hψφ⟩ := hx'
  change M.hochschildMap a j (b - 1) b _ _ =
    hochschildCohomologyMap g hg a j b b _ (hochschildCohomologyMap f hf a j b b _ _) - _
  rw [hochschildCohomologyMap_hochschildClass, hochschildMap_hochschildClass,
    hochschildCohomologyMap_hochschildClass, hochschildCohomologyMap_hochschildClass,
    ← map_sub, hochschildClass_eq_iff]
  refine ⟨-LinearMap.compLeft h (Finset (Fin n)) ψ, ?_, ?_⟩
  · have := compLeft_mem_hochschildCochain hh (show b + 1 + -1 = b by ring) hψ
    exact neg_mem this
  · rw [map_neg, ← compLeft_koszulD hh, hψφ]
    funext I
    have h1 : g (f (φ.1 I)) - φ.1 I = M.d (h (φ.1 I)) + h (M.d (φ.1 I)) :=
      LinearMap.congr_fun hgf (φ.1 I)
    change -h (M.d (φ.1 I)) = M.d (h (φ.1 I)) - (g (f (φ.1 I)) - φ.1 I)
    rw [h1]
    abel

/-- Homotopy equivalent complexes of graded bimodules have isomorphic triply graded homology in
every tridegree. -/
theorem BimoduleComplex.HomotopyEquivalent.nonempty_linearEquiv_HHH
    (e : M.HomotopyEquivalent N) (a j b : ℤ) : Nonempty (HHH M a j b ≃ₗ[k] HHH N a j b) := by
  obtain ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', hgf, hfg⟩ := e
  exact ⟨LinearEquiv.ofLinearMap (HHH.map f hf hfd a j b) (HHH.map g hg hgd a j b)
    (LinearMap.ext fun z => HHH.map_map_of_homotopy g hg hgd f hf hfd h' hh' hfg a j b z)
    (LinearMap.ext fun z => HHH.map_map_of_homotopy f hf hfd g hg hgd h hh hgf a j b z)⟩

/-- Homotopy equivalent complexes of graded bimodules have triply graded homologies of the same
rank in every tridegree. -/
theorem BimoduleComplex.HomotopyEquivalent.rank_HHH_eq (e : M.HomotopyEquivalent N)
    (a j b : ℤ) : Module.rank k (HHH M a j b) = Module.rank k (HHH N a j b) := by
  obtain ⟨φ⟩ := e.nonempty_linearEquiv_HHH a j b
  exact φ.rank_eq

/-- Homotopy equivalent complexes of graded bimodules have triply graded homologies of the same
finite rank in every tridegree. -/
theorem BimoduleComplex.HomotopyEquivalent.finrank_HHH_eq (e : M.HomotopyEquivalent N)
    (a j b : ℤ) : Module.finrank k (HHH M a j b) = Module.finrank k (HHH N a j b) := by
  obtain ⟨φ⟩ := e.nonempty_linearEquiv_HHH a j b
  exact φ.finrank_eq

/-- A complex of graded bimodules whose identity is null-homotopic, through a homotopy that is
a homomorphism of bimodules, has vanishing triply graded homology. -/
theorem HHH.subsingleton_of_contraction (h : M.carrier →ₗ[k] M.carrier)
    (hh : M.IsHom M (-1) h) (hd : M.d ∘ₗ h + h ∘ₗ M.d = LinearMap.id) (a j b : ℤ) :
    Subsingleton (HHH M a j b) := by
  have h0 : M.IsHom M 0 (0 : M.carrier →ₗ[k] M.carrier) :=
    ⟨fun i => by rw [LinearMap.zero_comp, LinearMap.comp_zero],
      fun i => by rw [LinearMap.zero_comp, LinearMap.comp_zero],
      fun a b m _ => by rw [LinearMap.zero_apply]; exact zero_mem _⟩
  have h0d : (0 : M.carrier →ₗ[k] M.carrier) ∘ₗ M.d = M.d ∘ₗ 0 := by
    rw [LinearMap.zero_comp, LinearMap.comp_zero]
  have hneg : M.IsHom M (-1) (-h) :=
    ⟨fun i => by rw [LinearMap.neg_comp, LinearMap.comp_neg, hh.1 i],
      fun i => by rw [LinearMap.neg_comp, LinearMap.comp_neg, hh.2.1 i],
      fun a b m hm => by rw [LinearMap.neg_apply]; exact neg_mem (hh.2.2 a b m hm)⟩
  have hmap : HHH.map (0 : M.carrier →ₗ[k] M.carrier) h0 h0d a j b = 0 := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := HHH.mk_surjective M a j b z
    obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
    have hz : hochschildCohomologyMap 0 h0 a j b b (add_zero b) (M.hochschildClass a j b φ) =
        0 := by
      rw [hochschildCohomologyMap_hochschildClass, hochschildClass_eq_zero_iff]
      have h1 : LinearMap.compLeft (0 : M.carrier →ₗ[k] M.carrier) (Finset (Fin n)) φ.1 = 0 := by
        funext I
        simp
      change LinearMap.compLeft (0 : M.carrier →ₗ[k] M.carrier) (Finset (Fin n)) φ.1 ∈ _
      rw [h1]
      exact zero_mem _
    rw [HHH.map_mk, LinearMap.zero_apply, HHH.mk_eq_zero_iff]
    change hochschildCohomologyMap 0 h0 a j b b (add_zero b) (M.hochschildClass a j b φ) ∈ _
    rw [hz]
    exact zero_mem _
  have key : ∀ z : HHH M a j b, z = 0 := by
    intro z
    have h1 := HHH.map_map_of_homotopy (M := M) (N := M) 0 h0 h0d 0 h0 h0d (-h) hneg (by
      rw [LinearMap.comp_zero, zero_sub, LinearMap.comp_neg, LinearMap.neg_comp, ← neg_add,
        hd]) a j b z
    rw [hmap, LinearMap.zero_apply] at h1
    exact h1.symm
  exact ⟨fun x y => (key x).trans (key y).symm⟩

end Soergel

/-! ### Hochschild homology and cohomology

For a bimodule over the polynomial ring in `n` variables, the Koszul complex computing Hochschild
homology and the one computing Hochschild cohomology differ by the passage from a set of
variables to its complement, up to signs. This gives the isomorphism `HH^j ≅ HH_{n - j}` and the
corresponding isomorphism of the two forms of triply graded homology. -/

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The sign `(-1)^s`, with `s` the sum of the elements of a set of indices. -/
def complSign (J : Finset (Fin n)) : ℤ :=
  (-1) ^ ∑ j ∈ J, (j : ℕ)

/-- The sign of the passage to complements squares to one. -/
theorem complSign_mul_self (J : Finset (Fin n)) : complSign J * complSign J = 1 := by
  rw [complSign, ← mul_pow]
  simp

/-- Adding an element `i` to a set multiplies the sign of the passage to complements by
`(-1) ^ i`. -/
theorem complSign_insert {J : Finset (Fin n)} {i : Fin n} (hi : i ∉ J) :
    complSign (insert i J) = (-1) ^ (i : ℕ) * complSign J := by
  rw [complSign, Finset.sum_insert hi, pow_add, complSign]

/-- A set and its complement have together `i` elements below `i`. -/
theorem card_filter_lt_add_card_compl_filter_lt (J : Finset (Fin n)) (i : Fin n) :
    (J.filter fun j => j < i).card + (Jᶜ.filter fun j => j < i).card = i := by
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_compl]
  · rw [show (Finset.univ.filter fun j : Fin n => j < i) = Finset.Iio i by ext; simp, Fin.card_Iio]
  · exact Finset.disjoint_filter_filter disjoint_compl_right

/-- The sign rule behind the duality: the sign of `i` in the Koszul differential of Hochschild
homology at `J ∪ {i}`, times the complement sign of `J ∪ {i}`, is the complement sign of `J`
times the Koszul sign of `i` in the complement of `J`. -/
theorem neg_one_pow_mul_complSign_insert {J : Finset (Fin n)} {i : Fin n} (hi : i ∉ J) :
    (-1 : ℤ) ^ ((insert i J).filter fun j => j < i).card * complSign (insert i J) =
      complSign J * koszulSign Jᶜ i := by
  have h1 : ((insert i J).filter fun j => j < i) = J.filter fun j => j < i := by
    rw [Finset.filter_insert, if_neg (lt_irrefl i)]
  have h2 := card_filter_lt_add_card_compl_filter_lt J i
  rw [h1, complSign_insert hi, koszulSign, ← h2, pow_add]
  have h3 : ((-1 : ℤ) ^ (J.filter fun j => j < i).card) *
      ((-1 : ℤ) ^ (J.filter fun j => j < i).card) = 1 := by
    rw [← mul_pow]
    simp
  rw [← mul_assoc, ← mul_assoc, h3, one_mul, mul_comm]

/-- The passage to complements on families indexed by the sets of variables: the family `φ` is
sent to `J ↦ ± φ(Jᶜ)`, with the sign `complSign J`. -/
def complEquiv (k : Type) [CommRing k] {n : ℕ} (V : Type) [AddCommGroup V] [Module k V] :
    (Finset (Fin n) → V) ≃ₗ[k] (Finset (Fin n) → V) where
  toFun φ J := complSign J • φ Jᶜ
  map_add' φ ψ := by
    funext J
    simp
  map_smul' c φ := by
    funext J
    simp [smul_comm c]
  invFun f I := complSign Iᶜ • f Iᶜ
  left_inv φ := by
    funext I
    simp only [compl_compl, smul_smul, complSign_mul_self, one_smul]
  right_inv f := by
    funext J
    simp only [compl_compl, smul_smul, complSign_mul_self, one_smul]

/-- The passage to complements sends a family `φ` to the family `J ↦ ± φ Jᶜ`. -/
theorem complEquiv_apply (V : Type) [AddCommGroup V] [Module k V] (φ : Finset (Fin n) → V)
    (J : Finset (Fin n)) : complEquiv k V φ J = complSign J • φ Jᶜ :=
  rfl

/-- Multiplying twice by the sign of the passage to complements changes nothing. -/
theorem complSign_smul_complSign_smul {V : Type} [AddCommGroup V] (J : Finset (Fin n)) (v : V) :
    complSign J • complSign J • v = v := by
  rw [smul_smul, complSign_mul_self, one_smul]

variable (M : BimoduleComplex k n)

/-- The passage to complements carries the Koszul differential of Hochschild cohomology to that
of Hochschild homology. -/
theorem hochschildDiff_complEquiv (φ : Finset (Fin n) → M.carrier) :
    M.hochschildDiff (complEquiv k M.carrier φ) = complEquiv k M.carrier (M.koszulD φ) := by
  funext J
  rw [complEquiv_apply, koszulD_apply, Finset.smul_sum]
  change ∑ i ∈ Jᶜ, ((-1 : ℤ) ^ ((insert i J).filter (fun j => j < i)).card) •
    (M.xl i - M.xr i) (complEquiv k M.carrier φ (insert i J)) = _
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ∉ J := Finset.mem_compl.mp hi
  rw [complEquiv_apply, map_zsmul, smul_smul, neg_one_pow_mul_complSign_insert hi',
    Finset.compl_insert, smul_smul]
  rfl

/-- A set of indices has a complement with `j` elements exactly when it has `n - j`
elements. -/
theorem card_compl_eq_iff (J : Finset (Fin n)) (j : ℤ) :
    ((Jᶜ.card : ℕ) : ℤ) = j ↔ ((J.card : ℕ) : ℤ) = (n : ℤ) - j := by
  have h := Finset.card_add_card_compl J
  rw [Fintype.card_fin] at h
  omega

/-- The passage to complements carries the cochains of Hochschild degree `j` and internal degree
`a` to the chains of Hochschild degree `n - j` with coefficients of internal degree `a + 2 j`. -/
theorem complEquiv_mem_koszulChains_iff {a j b : ℤ} {φ : Finset (Fin n) → M.carrier} :
    complEquiv k M.carrier φ ∈ M.koszulChains ((n : ℤ) - j) (a + 2 * j) b ↔
      φ ∈ M.hochschildCochain a j b := by
  rw [mem_koszulChains]
  constructor
  · intro h I
    have hI := h Iᶜ
    have e := card_compl_eq_iff Iᶜ j
    rw [compl_compl] at e
    rw [complEquiv_apply, compl_compl] at hI
    by_cases hc : ((I.card : ℕ) : ℤ) = j
    · refine ⟨?_, fun hne => absurd hc hne⟩
      have := zsmul_mem (hI.1 (e.mp hc)) (complSign Iᶜ)
      rwa [complSign_smul_complSign_smul] at this
    · have h0 : φ I = 0 := by
        have := congrArg (fun v => complSign Iᶜ • v) (hI.2 fun hc' => hc (e.mpr hc'))
        simpa only [complSign_smul_complSign_smul, smul_zero] using this
      exact ⟨h0 ▸ zero_mem _, fun _ => h0⟩
  · intro h J
    have e := card_compl_eq_iff J j
    rw [complEquiv_apply]
    refine ⟨fun _ => zsmul_mem (h Jᶜ).1 _, fun hne => ?_⟩
    rw [(h Jᶜ).2 fun hc => hne (e.mp hc), smul_zero]

/-- The passage to complements carries the cochains of Hochschild degree `j` and internal degree
`a` onto the chains of Hochschild degree `n - j` with coefficients of internal degree
`a + 2 j`. -/
theorem map_complEquiv_hochschildCochain (a j b : ℤ) :
    (M.hochschildCochain a j b).map (complEquiv k M.carrier).toLinearMap =
      M.koszulChains ((n : ℤ) - j) (a + 2 * j) b := by
  ext f
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact M.complEquiv_mem_koszulChains_iff.mpr hφ
  · intro hf
    refine ⟨(complEquiv k M.carrier).symm f, ?_, LinearEquiv.apply_symm_apply _ f⟩
    rw [SetLike.mem_coe, ← M.complEquiv_mem_koszulChains_iff, LinearEquiv.apply_symm_apply]
    exact hf

/-- The passage to complements carries the cocycles of Hochschild degree `j` onto the cycles of
Hochschild degree `n - j`. -/
theorem map_complEquiv_hochschildCocycle (a j b : ℤ) :
    (M.hochschildCocycle a j b).map (complEquiv k M.carrier).toLinearMap =
      M.hochschildCycles ((n : ℤ) - j) (a + 2 * j) b := by
  ext f
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have h1 := Submodule.mem_inf.mp hφ
    refine Submodule.mem_inf.mpr ⟨M.complEquiv_mem_koszulChains_iff.mpr h1.1, ?_⟩
    rw [LinearMap.mem_ker]
    change M.hochschildDiff (complEquiv k M.carrier φ) = 0
    rw [hochschildDiff_complEquiv, LinearMap.mem_ker.mp h1.2, map_zero]
  · intro hf
    have h1 := Submodule.mem_inf.mp hf
    refine ⟨(complEquiv k M.carrier).symm f, Submodule.mem_inf.mpr ⟨?_, ?_⟩,
      LinearEquiv.apply_symm_apply _ f⟩
    · rw [← M.complEquiv_mem_koszulChains_iff, LinearEquiv.apply_symm_apply]
      exact h1.1
    · rw [LinearMap.mem_ker]
      apply (complEquiv k M.carrier).injective
      rw [← hochschildDiff_complEquiv, LinearEquiv.apply_symm_apply, map_zero]
      exact LinearMap.mem_ker.mp h1.2

/-- The passage to complements carries the coboundaries of Hochschild degree `j` onto the
boundaries of Hochschild degree `n - j`. -/
theorem map_complEquiv_hochschildCoboundary (a j b : ℤ) :
    (M.hochschildCoboundary a j b).map (complEquiv k M.carrier).toLinearMap =
      M.hochschildBoundaries ((n : ℤ) - j) (a + 2 * j) b := by
  rw [hochschildCoboundary, hochschildBoundaries, ← Submodule.map_comp,
    show (n : ℤ) - j + 1 = n - (j - 1) by ring, show a + 2 * j - 2 = a + 2 * (j - 1) by ring,
    ← map_complEquiv_hochschildCochain, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  exact (hochschildDiff_complEquiv M φ).symm

end BimoduleComplex

section Subquotient

variable {k : Type} [CommRing k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- A linear equivalence that carries `p` onto `p'` and `q` onto `q'` induces a linear
equivalence of the subquotients `p ⧸ q` and `p' ⧸ q'`. -/
noncomputable def subquotientEquiv (e : V ≃ₗ[k] W) (p q : Submodule k V) (p' q' : Submodule k W)
    (hp : p.map e.toLinearMap = p') (hq : q.map e.toLinearMap = q') :
    (↥p ⧸ q.submoduleOf p) ≃ₗ[k] (↥p' ⧸ q'.submoduleOf p') :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofSubmodules e p p' hp) (by
    subst hp hq
    ext ⟨w, hw⟩
    constructor
    · rintro ⟨⟨v, hv⟩, hvq, hvw⟩
      have : e v = w := congrArg Subtype.val hvw
      exact ⟨v, hvq, this⟩
    · rintro ⟨v, hvq, hvw⟩
      obtain ⟨v', hv', hv'w⟩ := hw
      have hvv : v = v' := e.injective (hvw.trans hv'w.symm)
      subst hvv
      exact ⟨⟨v, hv'⟩, hvq, Subtype.ext hvw⟩)

/-- Linear equivalences that intertwine two maps carry the kernel of the first onto the kernel
of the second. -/
theorem map_ker_of_comm {V' W' : Type} [AddCommGroup V'] [Module k V'] [AddCommGroup W']
    [Module k W'] (e : V ≃ₗ[k] W) (e' : V' ≃ₗ[k] W') (f : V →ₗ[k] V') (g : W →ₗ[k] W')
    (h : ∀ v, g (e v) = e' (f v)) :
    (LinearMap.ker f).map e.toLinearMap = LinearMap.ker g := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker, LinearEquiv.coe_coe, h, LinearMap.mem_ker.mp hv, map_zero]
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    apply e'.injective
    rw [← h, e.apply_symm_apply, map_zero]
    exact LinearMap.mem_ker.mp hw

/-- Linear equivalences that intertwine two maps carry the range of the first onto the range of
the second. -/
theorem map_range_of_comm {V' W' : Type} [AddCommGroup V'] [Module k V'] [AddCommGroup W']
    [Module k W'] (e : V ≃ₗ[k] W) (e' : V' ≃ₗ[k] W') (f : V →ₗ[k] V') (g : W →ₗ[k] W')
    (h : ∀ v, g (e v) = e' (f v)) :
    (LinearMap.range f).map e'.toLinearMap = LinearMap.range g := by
  ext w
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨e v, h v⟩
  · rintro ⟨v, rfl⟩
    refine ⟨f (e.symm v), ⟨e.symm v, rfl⟩, ?_⟩
    rw [LinearEquiv.coe_coe, ← h, e.apply_symm_apply]

end Subquotient

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- For a bimodule over the polynomial ring in `n` variables, the `j`-th Hochschild cohomology is
isomorphic to the Hochschild homology of degree `n - j`: the part of internal degree `a` of
`HH^j` corresponds to the classes of `HH_{n - j}` whose Koszul coefficients have internal degree
`a + 2 j`. -/
noncomputable def hochschildCohomologyEquivHomology (a j b : ℤ) :
    M.hochschildCohomology a j b ≃ₗ[k] hochschildHomology M ((n : ℤ) - j) (a + 2 * j) b :=
  subquotientEquiv (complEquiv k M.carrier) _ _ _ _ (M.map_complEquiv_hochschildCocycle a j b)
    (M.map_complEquiv_hochschildCoboundary a j b)

/-- The isomorphism between Hochschild cohomology and homology sends the class of a cocycle to
the class of its image under the passage to complements. -/
theorem hochschildCohomologyEquivHomology_hochschildClass (a j b : ℤ)
    (φ : M.hochschildCocycle a j b) :
    M.hochschildCohomologyEquivHomology a j b (M.hochschildClass a j b φ) =
      hochschildHomology.mk M ((n : ℤ) - j) (a + 2 * j) b ⟨complEquiv k M.carrier φ.1,
        M.map_complEquiv_hochschildCocycle a j b ▸ Submodule.mem_map_of_mem φ.2⟩ :=
  rfl

/-- The isomorphism between Hochschild cohomology and homology commutes with the maps induced by
the differential of the complex. -/
theorem hochschildHomologyMap_hochschildCohomologyEquivHomology (a j b b' : ℤ) (hb : b + 1 = b')
    (x : M.hochschildCohomology a j b) :
    hochschildHomologyMap M ((n : ℤ) - j) (a + 2 * j) b b' hb
        (M.hochschildCohomologyEquivHomology a j b x) =
      M.hochschildCohomologyEquivHomology a j b' (M.hochschildMap a j b b' hb x) := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  rw [hochschildMap_hochschildClass, hochschildCohomologyEquivHomology_hochschildClass,
    hochschildCohomologyEquivHomology_hochschildClass, hochschildHomologyMap_mk]
  congr 1
  refine Subtype.ext (funext fun J => ?_)
  simp only [LinearMap.compLeft_apply, Function.comp_apply, complEquiv_apply, map_zsmul]

end BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The triply graded homology defined from Hochschild cohomology is isomorphic to the one
defined from Hochschild homology: the part of internal degree `a`, Hochschild degree `j` and
homological degree `b` of the first is the part of Hochschild degree `n - j`, polynomial degree
`a + 2 j` and homological degree `b` of the second. -/
noncomputable def HHH.equivTripleHomology (M : BimoduleComplex k n) (a j b : ℤ) :
    HHH M a j b ≃ₗ[k] tripleHomology M ((n : ℤ) - j) (a + 2 * j) b :=
  subquotientEquiv (M.hochschildCohomologyEquivHomology a j b) _ _ _ _
    (map_ker_of_comm _ (M.hochschildCohomologyEquivHomology a j (b + 1)) _ _
      (M.hochschildHomologyMap_hochschildCohomologyEquivHomology a j b (b + 1) rfl))
    (map_range_of_comm (M.hochschildCohomologyEquivHomology a j (b - 1)) _ _ _
      (M.hochschildHomologyMap_hochschildCohomologyEquivHomology a j (b - 1) b
        (sub_add_cancel b 1)))

end Soergel
