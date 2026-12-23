/-
The basis of the Hecke algebra of type A by the products along reduced words, and the positive
permutation braids as simple elements.
-/
import Canon.Lemmas.Braid.GarsideDivisors
import Canon.Lemmas.Hecke.Rank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Reduced words in the Hecke algebra and in the braid group

A word in the indices of the generators is reduced when no word with the same permutation is
shorter; here the permutation of a word is that of the braid it spells.

## Main results

* `StandardForms.JimboHecke.exists_permBasis`: the products of generators along reduced words form
  a basis of the Hecke algebra indexed by the permutations.
* `StandardForms.JimboHecke.existsUnique_simple`: every permutation is the permutation of exactly
  one simple element of the braid group.
* `StandardForms.JimboHecke.eq_prod_map_σ`: this simple element is spelt by every reduced word.
-/

open Garside.Perm

namespace StandardForms.JimboHecke

variable {m : ℕ}

/-- The permutation of the braid spelt by a word is the product of the adjacent transpositions
of its letters. -/
theorem toPerm_prod_map_σ (w : List (Fin m)) :
    Braid.BraidGroup.toPerm (m + 1) (w.map (Braid.BraidGroup.σ (n := m + 1))).prod =
      wordPerm w := by
  induction w with
  | nil => exact map_one _
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, wordPerm_cons]
    congr 1

/-- A word is reduced, with as many letters as its permutation has inversions, exactly when no
word with the same permutation is shorter. -/
theorem isReduced_iff_forall_le (w : List (Fin m)) :
    IsReduced w ↔ ∀ w', wordPerm w' = wordPerm w → w.length ≤ w'.length := by
  constructor
  · intro h w' hw'
    calc w.length = invCount (wordPerm w') := by rw [hw', h]
      _ ≤ w'.length := invCount_wordPerm_le w'
  · intro h
    obtain ⟨w', hw', hr⟩ := exists_isReduced (wordPerm w)
    refine le_antisymm (invCount_wordPerm_le w) ?_
    calc w.length ≤ w'.length := h w' hw'
      _ = invCount (wordPerm w) := by rw [← hr, hw']

section Hecke

variable {R : Type*} [CommRing R] (a b : R)

/-- The generators of the Hecke algebra satisfy the braid relations. -/
theorem braidRel_T :
    BraidRel (m := m) (fun i => (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1))) where
  comm i j h := HeckeAlgebraB.T_comm (n := m + 1) a b i j h
  braid i j h := HeckeAlgebraB.T_braid (n := m + 1) a b i j h.symm

/-- The products along reduced words span the Hecke algebra. -/
theorem span_permBraid_T :
    Submodule.span R (Set.range (permBraid (m := m)
      (fun i => (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1))))) = ⊤ := by
  set h := permBraid (m := m)
    (fun i => (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1))) with hh
  have hrel := braidRel_T (m := m) a b
  set M := Submodule.span R (Set.range h)
  have hmem : ∀ v, h v ∈ M := fun v => Submodule.subset_span ⟨v, rfl⟩
  have hstep : ∀ (i : Fin m) (v : Equiv.Perm (Fin (m + 1))),
      (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) * h v ∈ M := by
    intro i v
    have hne : v⁻¹ i.castSucc ≠ v⁻¹ i.succ := fun e => i.castSucc_lt_succ.ne (v⁻¹.injective e)
    have hone : ∀ u, invCount (adjSwap i * u) = invCount u + 1 →
        h (adjSwap i * u) = (HeckeAlgebraB.T a b i : HeckeAlgebraB R a b (m + 1)) * h u := by
      intro u hu
      rw [hh, permBraid_mul hrel (by rw [hu, invCount_adjSwap, add_comm]),
        permBraid_adjSwap hrel]
    rcases hne.lt_or_gt with hlt | hgt
    · rw [← hone v (invCount_adjSwap_mul_of_lt hlt)]
      exact hmem _
    · have hv := hone (adjSwap i * v) (by
        rw [← mul_assoc, adjSwap_mul_self, one_mul, invCount_adjSwap_mul_of_gt hgt])
      rw [← mul_assoc, adjSwap_mul_self, one_mul] at hv
      rw [hv, ← mul_assoc, HeckeAlgebraB.T_mul_self, add_mul, smul_mul_assoc, ← hv,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact add_mem (M.smul_mem _ (hmem _)) (M.smul_mem _ (hmem _))
  have hmul : ∀ x : HeckeAlgebraB R a b (m + 1), ∀ y ∈ M, x * y ∈ M := by
    intro x
    induction x using HeckeAlgebraB.induction_on with
    | scalar r =>
      intro y hy
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact M.smul_mem r hy
    | gen i =>
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz => obtain ⟨v, rfl⟩ := hz; exact hstep i v
      | zero => rw [mul_zero]; exact zero_mem M
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul r y _ hy => rw [mul_smul_comm]; exact M.smul_mem r hy
    | add x x' hx hx' => intro y hy; rw [add_mul]; exact add_mem (hx y hy) (hx' y hy)
    | mul x x' hx hx' => intro y hy; rw [mul_assoc]; exact hx _ (hx' y hy)
  refine eq_top_iff.2 fun x _ => ?_
  rw [← mul_one x]
  refine hmul x 1 ?_
  rw [← permBraid_one hrel]
  exact hmem 1

end Hecke

/-- **The standard basis.** Over a nontrivial ring the Hecke algebra on `n` strands has a basis indexed by
the permutations whose value at a permutation is the product of the generators along any of its
reduced words. -/
theorem exists_permBasis {K : Type*} [CommRing K] [Nontrivial K] (a b : K) (n : ℕ) :
    ∃ B : Module.Basis (Equiv.Perm (Fin n)) K (HeckeAlgebraB K a b n),
      ∀ (p : Equiv.Perm (Fin n)) (w : List (Fin (n - 1))),
        Braid.BraidGroup.toPerm n (w.map Braid.BraidGroup.σ).prod = p →
        (∀ w' : List (Fin (n - 1)),
          Braid.BraidGroup.toPerm n (w'.map Braid.BraidGroup.σ).prod = p →
            w.length ≤ w'.length) →
        B p = (w.map (HeckeAlgebraB.T a b)).prod := by
  rcases n with _ | m
  · have hspan : ⊤ ≤ Submodule.span K
        (Set.range fun _ : Equiv.Perm (Fin 0) => (1 : HeckeAlgebraB K a b 0)) := by
      rintro x -
      obtain ⟨r, rfl⟩ := HeckeAlgebraB.Induced.eq_algebraMap_of_le_one (Nat.zero_le 1) x
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, rfl⟩)
    have hcard : Fintype.card (Equiv.Perm (Fin 0)) =
        Module.finrank K (HeckeAlgebraB K a b 0) := by
      rw [HeckeAlgebraB.finrank_eq_factorial, Fintype.card_perm, Fintype.card_fin]
    refine ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan hcard, fun p w _ _ => ?_⟩
    rw [coe_basisOfTopLeSpanOfCardEqFinrank,
      List.eq_nil_iff_forall_not_mem.2 fun i (_ : i ∈ w) => i.elim0]
    rfl
  · have hcard : Fintype.card (Equiv.Perm (Fin (m + 1))) =
        Module.finrank K (HeckeAlgebraB K a b (m + 1)) := by
      rw [HeckeAlgebraB.finrank_eq_factorial, Fintype.card_perm, Fintype.card_fin]
    refine ⟨basisOfTopLeSpanOfCardEqFinrank _ (span_permBraid_T a b).ge hcard,
      fun p w hp hw => ?_⟩
    rw [coe_basisOfTopLeSpanOfCardEqFinrank]
    subst hp
    simp only [toPerm_prod_map_σ] at hw ⊢
    exact permBraid_wordPerm (braidRel_T a b) ((isReduced_iff_forall_le w).2 hw)

/-- Every permutation is the permutation of exactly one simple element of the braid group. -/
theorem existsUnique_simple {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ∃! P : Braid.BraidGroup n,
      P ∈ Garside.simples (Set.range Braid.BraidGroup.σ) (Braid.garside n) ∧
        Braid.BraidGroup.toPerm n P = p := by
  obtain ⟨x, hx, hx', hp⟩ := Braid.exists_toPerm_eq_of_perm p
  exact ⟨x, ⟨⟨hx, hx'⟩, hp⟩, fun y hy =>
    Braid.eq_of_toPerm_eq_of_inv_mul_garside_mem hy.1.1 hy.1.2 hx hx' (hy.2.trans hp.symm)⟩

/-- The simple element with a given permutation is spelt by each of its reduced words. -/
theorem eq_prod_map_σ {n : ℕ} {p : Equiv.Perm (Fin n)} {P : Braid.BraidGroup n}
    (hP : P ∈ Garside.simples (Set.range Braid.BraidGroup.σ) (Braid.garside n))
    (hPp : Braid.BraidGroup.toPerm n P = p) {w : List (Fin (n - 1))}
    (hw : Braid.BraidGroup.toPerm n (w.map Braid.BraidGroup.σ).prod = p)
    (hmin : ∀ w' : List (Fin (n - 1)),
      Braid.BraidGroup.toPerm n (w'.map Braid.BraidGroup.σ).prod = p →
        w.length ≤ w'.length) :
    P = (w.map Braid.BraidGroup.σ).prod := by
  rcases n with _ | m
  · exact (Braid.BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)).elim _ _
  · subst hw
    have hr : IsReduced w := by
      simp only [toPerm_prod_map_σ] at hmin
      exact (isReduced_iff_forall_le w).2 hmin
    have hs := (Braid.garsideSystem_positive m).toBraidSystem
    have hd : (w.map (Braid.posGen m)).prod ∣ fundamental (Braid.posGen m) := by
      rw [← permBraid_wordPerm hs.toBraidRel hr]
      exact hs.dvd_fundamental_iff.2 ⟨_, rfl⟩
    rw [Braid.dvd_fundamental_iff_inv_mul_garside_mem, Braid.coe_prod_map_posGen] at hd
    exact Braid.eq_of_toPerm_eq_of_inv_mul_garside_mem hP.1 hP.2
      (Braid.coe_prod_map_posGen w ▸ ((w.map (Braid.posGen m)).prod).2) hd hPp

end StandardForms.JimboHecke
