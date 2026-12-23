/-
The symbols over spherical triples are read from their groups up to sign.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Classification
import Canon.Lemmas.NormalSurfaces.SeifertClass.BaseTypes
import Canon.Lemmas.NormalSurfaces.SeifertClass.SphericalGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Symbols over the spherical triples

Over the sphere with cones of orders `2, 3, n`, `n = 3, 4, 5`, the abelianised group of a
normalised symbol is cyclic of order `6n` times the absolute value of `b + ∑ β / α`, and this
rational number determines the symbol. So isomorphic groups leave two symbols.

## Main results

* `NormalSurfaces.SeifertClass.eq_of_symbolEuler_eq`: the rational number determines the symbol.
* `NormalSurfaces.SeifertClass.abs_symbolEuler_eq_of_mulEquiv`: it is read from the group up to
  sign.
* `NormalSurfaces.SeifertClass.finite_and_exists_conjugate_of_symbol`: the group of a symbol.
-/

open Manifold3

namespace NormalSurfaces.SeifertClass

/-- The number `b + ∑ β / α` of a symbol. -/
def symbolEuler (I : SeifertSymbol) : ℚ :=
  I.b + (I.pairs.map fun x => (x.2 : ℚ) / x.1).sum

/-- The pairs over a triple of multiplicities. -/
theorem exists_pairs_eq {I : SeifertSymbol} {p q n : ℕ} (h : I.pairs.map Prod.fst = {p, q, n}) :
    ∃ u v w : ℤ, I.pairs = {(p, u), (q, v), (n, w)} := by
  simp only [Multiset.insert_eq_cons, ← Multiset.map_eq_cons, Multiset.map_eq_singleton] at h
  obtain ⟨⟨p', u⟩, hu, rfl, ⟨q', v⟩, hv, rfl, ⟨n', w⟩, hw, rfl⟩ := h
  refine ⟨u, v, w, ?_⟩
  rw [← Multiset.cons_erase hu, ← Multiset.cons_erase hv, hw]
  rfl

/-- **The number determines the symbol over a spherical triple.** -/
theorem eq_of_symbolEuler_eq {I J : SeifertSymbol} (hI : I.IsNormalised) (hJ : J.IsNormalised)
    {n : ℕ} (hn : n = 3 ∨ n = 4 ∨ n = 5) (hIn : I.pairs.map Prod.fst = {2, 3, n})
    (hJn : J.pairs.map Prod.fst = {2, 3, n}) (ho : I.orientableBase = J.orientableBase)
    (hg : I.genus = J.genus) (he : symbolEuler I = symbolEuler J) : I = J := by
  obtain ⟨u, v, w, hp⟩ := exists_pairs_eq hIn
  obtain ⟨u', v', w', hp'⟩ := exists_pairs_eq hJn
  simp only [SeifertSymbol.IsNormalised, hp, hp', Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_ofNat] at hI hJ
  obtain ⟨⟨hu, hu2, -⟩, ⟨hv, hv2, -⟩, hw, hw2, hwn⟩ := hI
  obtain ⟨⟨hu', hu2', -⟩, ⟨hv', hv2', -⟩, hw', hw2', hwn'⟩ := hJ
  obtain rfl : u = 1 := by omega
  obtain rfl : u' = 1 := by omega
  simp only [symbolEuler, hp, hp', Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton, Int.cast_one, Nat.cast_ofNat] at he
  have hnQ : (n : ℚ) ≠ 0 := by rcases hn with rfl | rfl | rfl <;> norm_num
  have key : 6 * n * I.b + 2 * n * v + 6 * w = 6 * n * J.b + 2 * n * v' + 6 * w' := by
    have e : (6 * n * I.b + 2 * n * v + 6 * w : ℚ) = 6 * n * J.b + 2 * n * v' + 6 * w' := by
      field_simp at he
      linarith
    exact_mod_cast e
  have hcase : I.b = J.b ∧ (v = v' ∧ w = w' ∨ n = 3 ∧ v = w' ∧ w = v') := by
    rcases hn with rfl | rfl | rfl
    · omega
    · have : w ≠ 2 ∧ w' ≠ 2 := by
        constructor <;> rintro rfl
        · exact absurd hwn (by rw [Int.isCoprime_iff_gcd_eq_one]; decide)
        · exact absurd hwn' (by rw [Int.isCoprime_iff_gcd_eq_one]; decide)
      omega
    · omega
  obtain ⟨hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := hcase
  · exact SeifertSymbol.ext hb ho hg (hp.trans hp'.symm)
  · refine SeifertSymbol.ext hb ho hg ?_
    rw [hp, hp', Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.insert_eq_cons]
    exact congrArg _ (Multiset.cons_swap _ _ _)

/-- Values at the fibre and three cones satisfying the relations modulo `k`, with one as a
combination, give a map of the group onto the residues modulo `k`. -/
theorem exists_surjective_of_values {α : Fin 3 → ℕ} {β : Fin 3 → ℤ} {b : ℤ} {k : ℕ}
    (σ : Equiv.Perm (Fin 3)) (H : ℤ) (v : Fin 3 → ℤ)
    (hc : ∀ j, (k : ℤ) ∣ α (σ j) * v j + β (σ j) * H) (hs : (k : ℤ) ∣ v 0 + v 1 + v 2 - b * H)
    {u : Fin 3 → ℤ} (hu : ∑ j, u j * v j = 1) :
    ∃ f : SeifertGroup true 0 α β b →* Multiplicative (ZMod k), Function.Surjective f := by
  let val : Fin 3 → ZMod k := fun i => v (σ.symm i)
  let f : Option (Gen true 0 3) → Multiplicative (ZMod k) :=
    fun x => Multiplicative.ofAdd (x.elim (H : ZMod k) (Sum.elim val fun p => p.1.elim0))
  have hz : ∀ {x : ℤ}, (k : ℤ) ∣ x → (x : ZMod k) = 0 := fun hx =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hx
  have hsum : val 0 + val 1 + val 2 = v 0 + v 1 + v 2 := by
    rw [← Fin.sum_univ_three val, ← Equiv.sum_comp σ, Fin.sum_univ_three]
    simp only [val, Equiv.symm_apply_apply]
  have hf : ∀ w ∈ seifertRels true 0 α β b, FreeGroup.lift f w = 1 := by
    rintro w (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩)
    · obtain i | p := a
      · simp [fibreGen, baseSign, mul_comm]
      · exact p.1.elim0
    · have h := hz hs
      push_cast at h
      apply Multiplicative.toAdd.injective
      simp [baseWord, surfaceWord, List.finRange_succ, liftWord, fibreGen, f]
      linear_combination hsum + h
    · have h := hz (hc (σ.symm i))
      rw [Equiv.apply_symm_apply] at h
      push_cast at h
      apply Multiplicative.toAdd.injective
      simp [coneWord, liftWord, fibreGen, f]
      linear_combination h
  refine ⟨PresentedGroup.toGroup hf, fun y => ?_⟩
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective y.toAdd
  refine ⟨PresentedGroup.of (some (cone (σ 0))) ^ (m * u 0) *
    PresentedGroup.of (some (cone (σ 1))) ^ (m * u 1) *
    PresentedGroup.of (some (cone (σ 2))) ^ (m * u 2), Multiplicative.toAdd.injective ?_⟩
  simp only [map_mul, map_zpow, PresentedGroup.toGroup.of, toAdd_mul, toAdd_zpow, f,
    toAdd_ofAdd, Option.elim_some, cone, Sum.elim_inl, val, Equiv.symm_apply_apply,
    zsmul_eq_mul, ← hm]
  have := congrArg (fun t : ℤ => ((m * t : ℤ) : ZMod k)) hu
  rw [Fin.sum_univ_three] at this
  push_cast at this ⊢
  linear_combination this

section Triple

variable {I : SeifertSymbol} {α : Fin 3 → ℕ} {β : Fin 3 → ℤ} {n : ℕ}

/-- The places of the three multiplicities. -/
theorem exists_perm (hpairs : I.pairs = Finset.univ.val.map fun i => (α i, β i))
    (hn : I.pairs.map Prod.fst = {2, 3, n}) :
    ∃ σ : Equiv.Perm (Fin 3), α (σ 0) = 2 ∧ α (σ 1) = 3 ∧ α (σ 2) = n := by
  rw [hpairs, Multiset.map_map] at hn
  obtain ⟨e, he⟩ := Multiset.exists_equiv_of_map_univ_eq (f := ![2, 3, n])
    (g := Prod.fst ∘ fun i => (α i, β i)) (by
      rw [hn]
      simp [Fin.univ_val_map, List.ofFn_succ]
      rfl)
  exact ⟨e, he 0, he 1, he 2⟩

variable (hI : I.IsNormalised) (hn' : n = 3 ∨ n = 4 ∨ n = 5)
  (hn : I.pairs.map Prod.fst = {2, 3, n})
  (hpairs : I.pairs = Finset.univ.val.map fun i => (α i, β i))

include hI hn' hn hpairs

/-- A hom onto the cyclic group of the number, which is not zero. -/
theorem exists_surjective_zmod :
    ∃ k : ℕ, k ≠ 0 ∧ (k : ℚ) = |6 * n * symbolEuler I| ∧ (sphereNumber α β I.b).natAbs = k ∧
      ∃ f : SeifertGroup true 0 α β I.b →* Multiplicative (ZMod k), Function.Surjective f := by
  obtain ⟨σ, h0, h1, h2⟩ := exists_perm hpairs hn
  have hmem : ∀ i, (α i, β i) ∈ I.pairs := fun i =>
    hpairs ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  have hu := hI _ (hmem (σ 0))
  have hv := hI _ (hmem (σ 1))
  have hw := hI _ (hmem (σ 2))
  simp only [h0, h1, h2, Nat.cast_ofNat] at hu hv hw
  have hu1 : β (σ 0) = 1 := by omega
  set N : ℤ := 6 * n * I.b + 3 * n + 2 * n * β (σ 1) + 6 * β (σ 2) with hNdef
  have hsum : symbolEuler I = I.b + ∑ i, (β i : ℚ) / α i := by
    rw [symbolEuler, hpairs, Multiset.map_map]
    rfl
  have hN : (N : ℚ) = 6 * n * symbolEuler I := by
    rw [hsum, ← Equiv.sum_comp σ, Fin.sum_univ_three, h0, h1, h2, hu1, hNdef]
    have : (n : ℚ) ≠ 0 := by rcases hn' with rfl | rfl | rfl <;> norm_num
    push_cast
    field_simp
    ring
  have hS : sphereNumber α β I.b = N := by
    have e : (sphereNumber α β I.b : ℚ) = (∏ i, (α i : ℚ)) * symbolEuler I := by
      have hα : ∀ i, (α i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2
        (show α i ≠ 0 by have := two_le_of_mem hI (hmem i); simp only at this; omega)
      rw [hsum, sphereNumber, Fin.prod_univ_three, Fin.sum_univ_three]
      have := hα 0
      have := hα 1
      have := hα 2
      push_cast
      field_simp
      ring
    rw [← Equiv.prod_comp σ, Fin.prod_univ_three, h0, h1, h2,
      show ((2 : ℕ) : ℚ) * (3 : ℕ) * n = 6 * n by norm_num, ← hN] at e
    exact_mod_cast e
  have hcop : n = 4 → β (σ 2) ≠ 2 := by
    rintro rfl e
    rw [e] at hw
    exact absurd hw.2.2 (by rw [Int.isCoprime_iff_gcd_eq_one]; decide)
  have hN0 : N ≠ 0 := by rcases hn' with rfl | rfl | rfl <;> omega
  obtain ⟨H, A, B, C, hA, hB, hC, hs, hgen⟩ : ∃ H A B C : ℤ, N ∣ 2 * A + β (σ 0) * H ∧
      N ∣ 3 * B + β (σ 1) * H ∧ N ∣ n * C + β (σ 2) * H ∧ N ∣ A + B + C - I.b * H ∧
      ∃ a b c : ℤ, a * A + b * B + c * C = 1 := by
    rw [hu1]
    have hv12 : β (σ 1) = 1 ∨ β (σ 1) = 2 := by omega
    rcases hn' with rfl | rfl | rfl
    · refine ⟨-6, 3, 2 * β (σ 1), (-2 * I.b - 1) * 3 - 2 * β (σ 1), ⟨0, by ring⟩, ⟨0, by ring⟩,
        ⟨-1, by rw [hNdef]; push_cast; ring⟩, ⟨0, by ring⟩, ?_⟩
      rcases hv12 with e | e <;> rw [e]
      · exact ⟨1, -1, 0, by ring⟩
      · exact ⟨-1, 1, 0, by ring⟩
    · refine ⟨12, 12 * I.b + 4 * β (σ 1) + 3 * β (σ 2), -4 * β (σ 1), -3 * β (σ 2),
        ⟨1, by rw [hNdef]; push_cast; ring⟩, ⟨0, by ring⟩, ⟨0, by push_cast; ring⟩,
        ⟨0, by ring⟩, ?_⟩
      have hw13 : β (σ 2) = 1 ∨ β (σ 2) = 3 := by have := hcop rfl; omega
      rcases hv12 with e | e <;> rcases hw13 with e' | e' <;> rw [e, e']
      exacts [⟨0, -1, 1, by ring⟩, ⟨0, 2, -1, by ring⟩, ⟨0, 1, -3, by ring⟩,
        ⟨0, 1, -1, by ring⟩]
    · refine ⟨30, -15, -10 * β (σ 1), -6 * β (σ 2), ⟨0, by ring⟩, ⟨0, by ring⟩,
        ⟨0, by push_cast; ring⟩, ⟨-1, by rw [hNdef]; push_cast; ring⟩, ?_⟩
      have hw4 : β (σ 2) = 1 ∨ β (σ 2) = 2 ∨ β (σ 2) = 3 ∨ β (σ 2) = 4 := by omega
      rcases hv12 with e | e <;> rcases hw4 with e' | e' | e' | e' <;> rw [e, e']
      exacts [⟨1, -1, -1, by ring⟩, ⟨1, -4, 2, by ring⟩, ⟨7, -7, -2, by ring⟩,
        ⟨1, -4, 1, by ring⟩, ⟨1, 1, -6, by ring⟩, ⟨1, 1, -3, by ring⟩, ⟨1, 1, -2, by ring⟩,
        ⟨1, -2, 1, by ring⟩]
  refine ⟨N.natAbs, Int.natAbs_ne_zero.2 hN0, ?_, by rw [hS], ?_⟩
  · rw [← hN, Nat.cast_natAbs, Int.cast_abs]
  have hd : ∀ {x : ℤ}, N ∣ x → (N.natAbs : ℤ) ∣ x := fun hx => Int.natAbs_dvd.2 hx
  obtain ⟨a, c, d, hgen⟩ := hgen
  exact exists_surjective_of_values σ H ![A, B, C]
    (Fin.forall_fin_succ.2 ⟨hd (by simpa [h0] using hA), Fin.forall_fin_succ.2
      ⟨hd (by simpa [h1] using hB), Fin.forall_fin_one.2 (hd (by simpa [h2] using hC))⟩⟩)
    (hd hs) (u := ![a, c, d]) (by simpa [Fin.sum_univ_three] using hgen)

/-- **The group over a spherical triple**: finite, its subgroups of order three conjugate. -/
theorem finite_and_exists_conjugate_of_symbol :
    Finite (SeifertGroup true 0 α β I.b) ∧ ∃ g : SeifertGroup true 0 α β I.b, orderOf g = 3 ∧
      ∀ g', orderOf g' = 3 → ∃ c, c * g' * c⁻¹ ∈ Subgroup.zpowers g := by
  obtain ⟨k, hk, -, hN, -⟩ := exists_surjective_zmod hI hn' hn hpairs
  obtain ⟨σ, h0, h1, h2⟩ := exists_perm hpairs hn
  have := (hI _ (hpairs ▸ Multiset.mem_map_of_mem (fun i => (α i, β i))
    (Finset.mem_univ_val (σ 1)))).2.2
  simp only [h1] at this
  exact finite_and_exists_conjugate_of_spherical σ h0 h1 h2 hn' this
    fun h => hk (hN ▸ by simp [h])

end Triple

/-- **The number is read from the group up to sign.** -/
theorem abs_symbolEuler_eq_of_mulEquiv {I J : SeifertSymbol} (hI : I.IsNormalised)
    (hJ : J.IsNormalised) {n : ℕ} (hn : n = 3 ∨ n = 4 ∨ n = 5)
    (hIn : I.pairs.map Prod.fst = {2, 3, n}) (hJn : J.pairs.map Prod.fst = {2, 3, n})
    {α α' : Fin 3 → ℕ} {β β' : Fin 3 → ℤ}
    (hIp : I.pairs = Finset.univ.val.map fun i => (α i, β i))
    (hJp : J.pairs = Finset.univ.val.map fun i => (α' i, β' i))
    (e : SeifertGroup true 0 α β I.b ≃* SeifertGroup true 0 α' β' J.b) :
    |symbolEuler I| = |symbolEuler J| := by
  obtain ⟨k, -, hk, hN, f, hf⟩ := exists_surjective_zmod hI hn hIn hIp
  obtain ⟨l, -, hl, hN', f', hf'⟩ := exists_surjective_zmod hJ hn hJn hJp
  have h₁ : k ∣ l := by
    obtain ⟨x, hx⟩ := hf (Multiplicative.ofAdd 1)
    have h := congrArg Multiplicative.toAdd
      (map_zpow_sphereNumber (f.comp e.symm.toMonoidHom) (e x))
    simp [hx, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact hN' ▸ Int.natCast_dvd.1 h
  have h₂ : l ∣ k := by
    obtain ⟨x, hx⟩ := hf' (Multiplicative.ofAdd 1)
    have h := congrArg Multiplicative.toAdd
      (map_zpow_sphereNumber (f'.comp e.toMonoidHom) (e.symm x))
    simp [hx, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact hN ▸ Int.natCast_dvd.1 h
  have h6 : (0 : ℚ) < |6 * (n : ℚ)| := by rcases hn with rfl | rfl | rfl <;> norm_num
  have := hk.symm.trans ((congrArg Nat.cast (Nat.dvd_antisymm h₁ h₂)).trans hl)
  rw [abs_mul, abs_mul (6 * (n : ℚ))] at this
  exact mul_left_cancel₀ h6.ne' this

end NormalSurfaces.SeifertClass
