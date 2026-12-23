import Canon.Soergel.HochschildHomology
import Canon.Lemmas.Soergel.Basic

/-!
# Lemmas on Hochschild homology and triply graded homology

For a complex of graded bimodules whose differential vanishes, the triply graded homology is the
Hochschild homology of the terms, and if moreover the left and the right actions of the variables
agree, the Koszul differential vanishes too, so that the homology consists of the families of
homogeneous elements indexed by the sets of variables.  For the regular bimodule this gives the
ranks of the triply graded homology in all degrees.
-/

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- A Koszul chain is the same as a family of homogeneous elements indexed by the `i`-element
sets of variables. -/
def koszulChainsEquiv (i p b : ℤ) :
    M.koszulChains i p b ≃ₗ[k] ({I : Finset (Fin n) // (I.card : ℤ) = i} → M.piece p b) where
  toFun f I := ⟨f.1 I.1, ((M.mem_koszulChains.mp f.2) I.1).1 I.2⟩
  map_add' := fun f g => by
    funext I
    rfl
  map_smul' := fun c f => by
    funext I
    rfl
  invFun g := ⟨fun I => if h : (I.card : ℤ) = i then (g ⟨I, h⟩ : M.carrier) else 0, by
    rw [mem_koszulChains]
    intro I
    by_cases h : (I.card : ℤ) = i
    · exact ⟨fun _ => by rw [dif_pos h]; exact (g ⟨I, h⟩).2, fun h' => absurd h h'⟩
    · exact ⟨fun h' => absurd h' h, fun _ => dif_neg h⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext I
    by_cases h : (I.card : ℤ) = i
    · simp only [dif_pos h]
    · simp only [dif_neg h]
      exact (((M.mem_koszulChains.mp f.2) I).2 h).symm
  right_inv g := by
    funext I
    apply Subtype.ext
    simp only [dif_pos I.2]

/-- If the left and the right actions agree then the Koszul differential that computes
Hochschild homology vanishes. -/
theorem hochschildDiff_eq_zero_of_xl_eq_xr (h : ∀ i, M.xl i = M.xr i) : M.hochschildDiff = 0 := by
  refine LinearMap.ext fun f => funext fun J => ?_
  simp [hochschildDiff, koszulDiff, h]

end BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- If the Koszul differential vanishes then the Hochschild homology is the module of Koszul
chains. -/
noncomputable def hochschildHomologyEquivOfDiff (M : BimoduleComplex k n)
    (h : M.hochschildDiff = 0) (i p b : ℤ) :
    hochschildHomology M i p b ≃ₗ[k] M.koszulChains i p b :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [BimoduleComplex.hochschildBoundaries, h, Submodule.map_zero, Submodule.submoduleOf,
      Submodule.comap_bot, Submodule.ker_subtype])).trans
    (LinearEquiv.ofEq _ _ (by
      rw [BimoduleComplex.hochschildCycles, h, LinearMap.ker_zero, inf_top_eq]))

/-- If the differential of the complex vanishes then so do the maps induced on Hochschild
homology. -/
theorem hochschildHomologyMap_eq_zero_of_d (M : BimoduleComplex k n) (h : M.d = 0)
    (i p b b' : ℤ) (hb : b + 1 = b') : hochschildHomologyMap M i p b b' hb = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := hochschildHomology.mk_surjective M i p b x
  have h0 : M.d.compLeft (Finset (Fin n)) f.1 = 0 := by
    funext I
    simp [h]
  have h1 : hochschildHomologyMap M i p b b' hb (hochschildHomology.mk M i p b f) =
      hochschildHomology.mk M i p b'
        ⟨M.d.compLeft (Finset (Fin n)) f.1, M.compLeft_d_mem_hochschildCycles hb f.1 f.2⟩ :=
    rfl
  rw [h1, LinearMap.zero_apply, hochschildHomology.mk_eq_zero_iff]
  show M.d.compLeft (Finset (Fin n)) f.1 ∈ _
  rw [h0]
  exact zero_mem _

/-- If the differential of the complex vanishes then the triply graded homology is the
Hochschild homology of the terms. -/
noncomputable def tripleHomologyEquivOfD (M : BimoduleComplex k n) (h : M.d = 0) (i p b : ℤ) :
    tripleHomology M i p b ≃ₗ[k] hochschildHomology M i p b :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [hochschildHomologyMap_eq_zero_of_d M h i p (b - 1) b, LinearMap.range_zero,
      Submodule.submoduleOf, Submodule.comap_bot, Submodule.ker_subtype])).trans
    ((LinearEquiv.ofEq _ _ (by
      rw [hochschildHomologyMap_eq_zero_of_d M h i p b (b + 1), LinearMap.ker_zero])).trans
      Submodule.topEquiv)

/-- If the left and the right actions agree and the differential vanishes, then the triply
graded homology consists of the families of homogeneous elements indexed by the sets of
variables. -/
noncomputable def tripleHomologyEquivOfSymmetric (M : BimoduleComplex k n)
    (hx : ∀ i, M.xl i = M.xr i) (hd : M.d = 0) (i p b : ℤ) :
    tripleHomology M i p b ≃ₗ[k] ({I : Finset (Fin n) // (I.card : ℤ) = i} → M.piece p b) :=
  (tripleHomologyEquivOfD M hd i p b).trans
    ((hochschildHomologyEquivOfDiff M (M.hochschildDiff_eq_zero_of_xl_eq_xr hx) i p b).trans
      (M.koszulChainsEquiv i p b))

/-- The triply graded homology of the regular bimodule in cohomological degree zero: the
families of polynomials of degree `p` indexed by the `i`-element sets of variables. -/
noncomputable def tripleHomologyRegularEquiv (k : Type) [CommRing k] (n : ℕ) (i p : ℤ) :
    tripleHomology (regular k n) i p 0 ≃ₗ[k]
      ({I : Finset (Fin n) // (I.card : ℤ) = i} → polyPiece k n p) :=
  (tripleHomologyEquivOfSymmetric (regular k n) (fun _ => rfl) rfl i p 0).trans
    (LinearEquiv.piCongrRight fun _ => LinearEquiv.ofEq _ _ (regular_piece_zero k n _))

/-- The ranks of the triply graded homology of the regular bimodule, computed from Hochschild
homology: it is concentrated in cohomological degree zero, in Hochschild degrees `0 ≤ i ≤ n`
and in even polynomial degrees `p ≥ 0`, where its rank is `C(n, i)` times the number of
monomials of degree `p / 2` in `n` variables. -/
theorem finrank_tripleHomology_regular (k : Type) [CommRing k] [Nontrivial k] (n : ℕ)
    (i p b : ℤ) :
    Module.finrank k (tripleHomology (regular k n) i p b) =
      if b = 0 ∧ 0 ≤ i ∧ 0 ≤ p ∧ Even p then
        n.choose i.toNat * Nat.multichoose n (p / 2).toNat
      else 0 := by
  split_ifs with h
  · obtain ⟨rfl, hi, hp, c, hc⟩ := h
    obtain ⟨i', rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ c)
    have hp2 : p = 2 * (d : ℤ) := by omega
    subst hp2
    have := free_polyPiece k n
    have := finite_polyPiece k n
    have hcard : Fintype.card {I : Finset (Fin n) // (I.card : ℤ) = ((i' : ℕ) : ℤ)} =
        n.choose i' := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight fun I => Nat.cast_inj (R := ℤ)),
        Fintype.card_finset_len, Fintype.card_fin]
    rw [(tripleHomologyRegularEquiv k n _ _).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, finrank_polyPiece,
      Int.toNat_natCast, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0),
      Int.toNat_natCast]
  · have e := tripleHomologyEquivOfSymmetric (regular k n) (fun _ => rfl) rfl i p b
    have hsub : Subsingleton ({I : Finset (Fin n) // (I.card : ℤ) = i} →
        (regular k n).piece p b) := by
      by_cases hb : b = 0
      · subst hb
        by_cases hi : 0 ≤ i
        · have hbot : (regular k n).piece p 0 = ⊥ := by
            rw [regular_piece_zero]
            by_cases hp : 0 ≤ p
            · have hodd : Odd p := Int.not_even_iff_odd.mp fun hev => h ⟨rfl, hi, hp, hev⟩
              exact polyPiece_eq_bot_of_odd k n hodd
            · exact polyPiece_eq_bot_of_neg k n (not_le.mp hp)
          rw [hbot]
          infer_instance
        · have : IsEmpty {I : Finset (Fin n) // (I.card : ℤ) = i} := by
            refine ⟨fun I => ?_⟩
            have h0 : (0 : ℤ) ≤ (I.1.card : ℤ) := Int.natCast_nonneg _
            have := I.2
            omega
          infer_instance
      · rw [regular_piece_of_ne k n p hb]
        infer_instance
    have := e.toEquiv.subsingleton
    exact Module.finrank_zero_of_subsingleton

/-- The ranks of the triply graded homology of the regular bimodule in one variable: rank one
in cohomological degree zero, Hochschild degrees zero and one and every even polynomial degree
that is not negative, and zero otherwise. -/
theorem finrank_tripleHomology_regular_one (i p b : ℤ) :
    Module.finrank ℚ (tripleHomology (regular ℚ 1) i p b) =
      if b = 0 ∧ (i = 0 ∨ i = 1) ∧ 0 ≤ p ∧ Even p then 1 else 0 := by
  rw [finrank_tripleHomology_regular]
  by_cases hi : i = 0 ∨ i = 1
  · by_cases h : b = 0 ∧ 0 ≤ p ∧ Even p
    · rw [if_pos ⟨h.1, by omega, h.2⟩, if_pos ⟨h.1, hi, h.2⟩, Nat.multichoose_one]
      rcases hi with rfl | rfl <;> simp
    · rw [if_neg fun h' => h ⟨h'.1, h'.2.2⟩, if_neg fun h' => h ⟨h'.1, h'.2.2⟩]
  · rw [if_neg fun h' : b = 0 ∧ (i = 0 ∨ i = 1) ∧ 0 ≤ p ∧ Even p => hi h'.2.1]
    by_cases h : b = 0 ∧ 0 ≤ i ∧ 0 ≤ p ∧ Even p
    · have h2 : 1 < i.toNat := by omega
      rw [if_pos h, Nat.choose_eq_zero_of_lt h2, zero_mul]
    · rw [if_neg h]

end Soergel
