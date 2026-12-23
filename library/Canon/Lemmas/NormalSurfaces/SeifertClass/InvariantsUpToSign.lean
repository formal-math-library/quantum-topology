/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.EulerFunction
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldPresentation
import Canon.Lemmas.NormalSurfaces.SeifertClass.RelatorsData
import Canon.Lemmas.NormalSurfaces.SeifertClass.SymbolSign

/-!
# The invariants from the group, up to one sign

An isomorphism of the groups of two Seifert fibrations, over bases whose orbifold groups have
the expected torsion, that sends the fibre to the fibre to a sign `s` and descends to the
orbifold groups multiplies Euler numbers there by one sign `d`, read on any lift to the free
groups. The two bases have one type, and when `s * d = 1` the normalised invariants are equal.

## Main results

* `NormalSurfaces.SeifertClass.exists_degree_invariants`: the sign and the invariants, from an
  isomorphism known to keep the fibre.

This file contains lemmas and auxiliary definitions only.
-/

open Finset

namespace NormalSurfaces.SeifertClass

variable {ε ε' : Bool} {g g' r r' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ} {b b' : ℤ}

/-- The relators are the words that are trivial in the orbifold group. -/
theorem mem_relators_iff {W : FreeGroup (Gen ε g r)} :
    W ∈ relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r) ↔
      PresentedGroup.mk (orbifoldRels ε g α) W = 1 :=
  PresentedGroup.mk_eq_one_iff.symm

/-- A word without `h` forgets to its class. -/
theorem toOrbifold_mk_liftWord (W : FreeGroup (Gen ε g r)) :
    toOrbifold ε g α β b (PresentedGroup.mk _ (liftWord W)) = PresentedGroup.mk _ W :=
  (DFunLike.congr_fun (FreeGroup.ext_hom
    ((toOrbifold ε g α β b).comp (PresentedGroup.mk (seifertRels ε g α β b)))
    (toOrbifoldWord ε g α) fun a => by
      rw [MonoidHom.comp_apply, ← PresentedGroup.of, toOrbifold, PresentedGroup.toGroup.of,
        toOrbifoldWord, FreeGroup.lift_apply_of]) (liftWord W)).trans (toOrbifoldWord_liftWord W)

/-- **The function of the extension.** It reads the exponent of the fibre on relators, and its
Euler number is `b + ∑ β i / α i`. -/
theorem exists_isEquivariant_fibre
    (hh : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε g α β b)) :
    ∃ χ, IsEquivariant (wordSign ε g r)
        (relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r)) χ ∧
      (∀ n ∈ relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r), ∀ m : ℤ,
        PresentedGroup.mk (seifertRels ε g α β b) (liftWord n) = PresentedGroup.of none ^ m →
          χ n = m) ∧
      eulerNumber (fun i => FreeGroup.of (cone i)) α (baseWord ε g r) χ =
        b + ∑ i, (β i : ℚ) / α i := by
  set Θ := (PresentedGroup.mk (seifertRels ε g α β b)).comp liftWord
  have hR : Θ (baseWord ε g r) = PresentedGroup.of none ^ b := by
    have h1 := PresentedGroup.one_of_mem (rels := seifertRels ε g α β b)
      (Or.inr (Set.mem_insert _ _))
    rw [map_mul, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg, neg_neg] at h1
    exact h1
  have hc : ∀ i, Θ (FreeGroup.of (cone i) ^ α i) = PresentedGroup.of none ^ (-β i) := fun i => by
    have h1 := PresentedGroup.one_of_mem (rels := seifertRels ε g α β b)
      (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    rw [map_mul, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg] at h1
    exact h1
  obtain ⟨χ, hχ, hval⟩ := exists_isEquivariant_of_extension (w := wordSign ε g r) Θ
    (injective_zpow_iff_not_isOfFinOrder.2 hh)
    (fun u => by
      rw [conj_fibre, show toOrbifold ε g α β b (Θ u) = PresentedGroup.mk _ u from
        toOrbifold_mk_liftWord u, orbifoldSign_mk])
    (hR ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) b)
    (fun i => hc i ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) (-β i))
  refine ⟨χ, hχ, hval, ?_⟩
  rw [eulerNumber, hval _ (Subgroup.subset_normalClosure (Set.mem_insert _ _)) b hR,
    sum_congr rfl fun i _ => by
      rw [hval _ (Subgroup.subset_normalClosure (Or.inr ⟨i, rfl⟩)) _ (hc i)]]
  simp [neg_div]

/-- An infinite orbifold group has an equivariant function of Euler number one. -/
theorem exists_isEquivariant_orbifold [Infinite (OrbifoldGroup ε g α)] (hα : ∀ i, α i ≠ 0)
    (hord : ∀ i, orderOf (PresentedGroup.of (cone i) : OrbifoldGroup ε g α) = α i) :
    ∃ χ, IsEquivariant (wordSign ε g r)
        (relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r)) χ ∧
      eulerNumber (fun i => FreeGroup.of (cone i)) α (baseWord ε g r) χ = 1 := by
  obtain ⟨χ, hχ, he⟩ :=
    (isOrbifoldSystem (ε := ε) (g := g) hα).exists_isEquivariant_eulerNumber (orbifoldSign ε g α)
  simp only [orbifoldGen_coneIndex, hord] at hχ he
  let Λ : FreeGroup (Gen ε g r) →* FreeGroup (Fin (genCount ε g r)) :=
    FreeGroup.lift fun a => FreeGroup.of (genIndex ε g r a)
  have hc : ∀ i, Λ (FreeGroup.of (cone i)) = FreeGroup.of (coneIndex ε g r i) := fun i => by
    simp [Λ, coneIndex]
  have hR : Λ (baseWord ε g r) = wordValue FreeGroup.of (baseList ε g r) :=
    (wordValue_baseList FreeGroup.of).symm
  have hle : relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r) ≤
      (relators (fun i => FreeGroup.of (coneIndex ε g r i)) α
        (wordValue FreeGroup.of (baseList ε g r))).comap Λ := by
    have : (relators (fun i => FreeGroup.of (coneIndex ε g r i)) α
        (wordValue FreeGroup.of (baseList ε g r))).Normal := Subgroup.normalClosure_normal
    refine Subgroup.normalClosure_le_normal ?_
    rintro x (rfl | ⟨i, rfl⟩) <;> rw [SetLike.mem_coe, Subgroup.mem_comap]
    · rw [hR]
      exact Subgroup.subset_normalClosure (Set.mem_insert _ _)
    · rw [map_pow, hc]
      exact Subgroup.subset_normalClosure (Or.inr ⟨i, rfl⟩)
  refine ⟨fun u => χ (Λ u), hχ.comp Λ (fun u => ?_) (fun n hn => hle hn), ?_⟩
  · rw [MonoidHom.comp_apply, ← orbifoldSign_mk (α := α), ← lift_orbifoldGen]
    exact congrArg _ (DFunLike.congr_fun
      (FreeGroup.ext_hom ((FreeGroup.lift (orbifoldGen ε g α)).comp Λ) (FreeGroup.lift fun a =>
        orbifoldGen ε g α (genIndex ε g r a)) fun a => by simp [Λ]) u)
  · rw [← he]
    simp [eulerNumber, hR, hc, map_pow]

/-- A homomorphism of orbifold groups lifts to the free groups with the images of the cones
written as given conjugates of powers. -/
theorem exists_coneLift (e : OrbifoldGroup ε g α →* OrbifoldGroup ε' g' α') (σ : Fin r → Fin r')
    (y : Fin r → OrbifoldGroup ε' g' α') (k : Fin r → ℤ)
    (he : ∀ i, e (PresentedGroup.of (cone i)) =
      y i * PresentedGroup.of (cone (σ i)) ^ k i * (y i)⁻¹) :
    ∃ (Φ : FreeGroup (Gen ε g r) →* FreeGroup (Gen ε' g' r'))
      (Y : Fin r → FreeGroup (Gen ε' g' r')),
      (∀ u, PresentedGroup.mk _ (Φ u) = e (PresentedGroup.mk _ u)) ∧
      (∀ i, PresentedGroup.mk _ (Y i) = y i) ∧
      ∀ i, Φ (FreeGroup.of (cone i)) = Y i * FreeGroup.of (cone (σ i)) ^ k i * (Y i)⁻¹ := by
  choose Y hY using fun i => PresentedGroup.mk_surjective (orbifoldRels ε' g' α') (y i)
  choose E hE using fun a : Gen ε g r =>
    PresentedGroup.mk_surjective (orbifoldRels ε' g' α') (e (PresentedGroup.of a))
  let f : Gen ε g r → FreeGroup (Gen ε' g' r') :=
    Sum.elim (fun i => Y i * FreeGroup.of (cone (σ i)) ^ k i * (Y i)⁻¹) fun p => E (Sum.inr p)
  refine ⟨FreeGroup.lift f, Y, fun u => DFunLike.congr_fun (FreeGroup.ext_hom
    ((PresentedGroup.mk (orbifoldRels ε' g' α')).comp (FreeGroup.lift f))
    (e.comp (PresentedGroup.mk (orbifoldRels ε g α))) fun a => ?_) u, hY, fun i => by simp [f]⟩
  rcases a with i | p
  · simpa [f, hY, PresentedGroup.of] using (he i).symm
  · simpa [f, PresentedGroup.of] using hE (Sum.inr p)

variable {φ : SeifertGroup ε g α β b ≃* SeifertGroup ε' g' α' β' b'}
  {eQ : OrbifoldGroup ε g α ≃* OrbifoldGroup ε' g' α'} {s : ℤˣ}

/-- The orbifold isomorphism keeps the orientation characters when the fibre has infinite
order. -/
theorem orbifoldSign_baseEquiv
    (heQ : ∀ x, eQ (toOrbifold ε g α β b x) = toOrbifold ε' g' α' β' b' (φ x))
    (hs : φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ))
    (hh' : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε' g' α' β' b'))
    (q : OrbifoldGroup ε g α) :
    orbifoldSign ε' g' α' (eQ q) = orbifoldSign ε g α q := by
  obtain ⟨x, rfl⟩ := toOrbifold_surjective (β := β) (b := b) q
  have h1 := congrArg φ (conj_fibre x)
  rw [map_mul, map_mul, map_inv, map_zpow, hs, ← conj_zpow, conj_fibre, ← heQ, ← zpow_mul,
    ← zpow_mul, mul_comm (s : ℤ)] at h1
  have h2 := injective_zpow_iff_not_isOfFinOrder.2 hh' h1
  exact Units.ext (mul_right_cancel₀ (Units.ne_zero s) h2)

/-- The congruence of the invariants at one cone. -/
theorem dvd_sub_of_conj
    (heQ : ∀ x, eQ (toOrbifold ε g α β b x) = toOrbifold ε' g' α' β' b' (φ x))
    (hs : φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ))
    (hh' : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε' g' α' β' b'))
    (i : Fin r) (j : Fin r') (hα : α' j = α i) (y : OrbifoldGroup ε' g' α') (k : ℤ)
    (hy : eQ (PresentedGroup.of (cone i)) = y * PresentedGroup.of (cone j) ^ k * y⁻¹) :
    (α i : ℤ) ∣ ((orbifoldSign ε' g' α' y : ℤˣ) : ℤ) * k * β' j - (s : ℤ) * β i := by
  set c := (PresentedGroup.of (some (cone i)) : SeifertGroup ε g α β b) with hcdef
  set c' := (PresentedGroup.of (some (cone j)) : SeifertGroup ε' g' α' β' b') with hc'def
  set h' := (PresentedGroup.of none : SeifertGroup ε' g' α' β' b') with hh'def
  obtain ⟨Y, rfl⟩ := toOrbifold_surjective (β := β') (b := b') y
  have hc : c ^ α i = PresentedGroup.of none ^ (-β i) := by
    have h1 := PresentedGroup.one_of_mem (rels := seifertRels ε g α β b)
      (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    rw [map_mul, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg] at h1
    simpa [coneWord, liftWord, PresentedGroup.of, fibreGen, hcdef] using h1
  have hc' : c' ^ α' j = h' ^ (-β' j) := by
    have h1 := PresentedGroup.one_of_mem (rels := seifertRels ε' g' α' β' b')
      (Or.inr (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
    rw [map_mul, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg] at h1
    simpa [coneWord, liftWord, PresentedGroup.of, fibreGen, hc'def, hh'def] using h1
  have hmem : (Y * c' ^ k * Y⁻¹)⁻¹ * φ c ∈ (toOrbifold ε' g' α' β' b').ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv, map_zpow,
      ← heQ]
    simp only [hcdef, hc'def, toOrbifold, PresentedGroup.toGroup.of] at hy ⊢
    simpa [toOrbifold] using hy.symm
  rw [ker_toOrbifold] at hmem
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hmem
  rw [eq_inv_mul_iff_mul_eq] at hm
  have hcomm : Commute (Y * c' ^ k * Y⁻¹) (h' ^ m) := by
    refine (Commute.zpow_right ?_ m)
    rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, conj_fibre]
    simp [hc'def, toOrbifold, orbifoldSign, baseSign]
    rfl
  have h1 : φ (c ^ α i) = h' ^ (((orbifoldSign ε' g' α' (toOrbifold ε' g' α' β' b' Y) : ℤˣ) : ℤ) *
      (-β' j * k) + m * α i) := by
    rw [map_pow, ← hm, hcomm.mul_pow, zpow_add, conj_pow, ← zpow_natCast, ← zpow_mul, mul_comm k,
      zpow_mul, zpow_natCast, ← hα, hc', ← zpow_mul, ← conj_zpow, conj_fibre, ← zpow_mul,
      ← zpow_natCast, ← zpow_mul]
  rw [hc, map_zpow, hs, ← zpow_mul] at h1
  have h2 := injective_zpow_iff_not_isOfFinOrder.2 hh' h1
  exact ⟨m, by linear_combination h2⟩

/-- Over a lift of the orbifold isomorphism the Euler numbers are those of the invariants, times
the sign of the fibre. -/
theorem eulerNumber_fibre_comp (hα : ∀ i, 0 < α i)
    (heQ : ∀ x, eQ (toOrbifold ε g α β b x) = toOrbifold ε' g' α' β' b' (φ x))
    (hs : φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ))
    (hh : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε g α β b))
    (hh' : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε' g' α' β' b'))
    {Φ : FreeGroup (Gen ε g r) →* FreeGroup (Gen ε' g' r')}
    (hΦ : ∀ u, PresentedGroup.mk _ (Φ u) = eQ (PresentedGroup.mk _ u))
    {χ' : FreeGroup (Gen ε' g' r') → ℚ}
    (hχ' : ∀ n ∈ relators (fun j => FreeGroup.of (cone j)) α' (baseWord ε' g' r'), ∀ m : ℤ,
      PresentedGroup.mk (seifertRels ε' g' α' β' b') (liftWord n) = PresentedGroup.of none ^ m →
        χ' n = m) :
    eulerNumber (fun i => FreeGroup.of (cone i)) α (baseWord ε g r) (fun u => χ' (Φ u)) =
      (s : ℤ) * (b + ∑ i, (β i : ℚ) / α i) := by
  obtain ⟨χ, hχ, hval, he⟩ := exists_isEquivariant_fibre hh
  have hD := isConeData_relators (r := r) (α := α) ε g hα
  set h' := (PresentedGroup.of none : SeifertGroup ε' g' α' β' b')
  have hmem : ∀ u, PresentedGroup.mk (seifertRels ε' g' α' β' b') (liftWord (Φ u)) *
      (φ (PresentedGroup.mk _ (liftWord u)))⁻¹ ∈ (toOrbifold ε' g' α' β' b').ker := fun u => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, ← heQ, toOrbifold_mk_liftWord,
      toOrbifold_mk_liftWord, hΦ]
  simp only [ker_toOrbifold, Subgroup.mem_zpowers_iff] at hmem
  choose d hd using hmem
  simp only [eq_mul_inv_iff_mul_eq] at hd
  have hδ : IsCrossed (wordSign ε g r) fun u => (d u : ℚ) := fun u v => by
    have h1 := hd (u * v)
    simp only [map_mul] at h1
    rw [← hd u, ← hd v] at h1
    set A := φ (PresentedGroup.mk _ (liftWord u))
    have hA : A * h' ^ d v = h' ^ (((wordSign ε g r u : ℤˣ) : ℤ) * d v) * A := by
      rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, conj_fibre, ← heQ, toOrbifold_mk_liftWord,
        orbifoldSign_baseEquiv heQ hs hh', orbifoldSign_mk, ← zpow_mul]
    have h2 : h' ^ d (u * v) * (A * φ (PresentedGroup.mk _ (liftWord v))) =
        h' ^ (d u + ((wordSign ε g r u : ℤˣ) : ℤ) * d v) *
          (A * φ (PresentedGroup.mk _ (liftWord v))) := by
      rw [h1, mul_assoc, ← mul_assoc A, hA, zpow_add]
      simp only [mul_assoc]
      rfl
    have h3 := injective_zpow_iff_not_isOfFinOrder.2 hh' (mul_right_cancel h2)
    simp [h3, charValue]
  have hn : ∀ n ∈ relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r),
      χ' (Φ n) = d n + (s : ℤ) * χ n := fun n hn => by
    have hk : PresentedGroup.mk (seifertRels ε g α β b) (liftWord n) ∈
        (toOrbifold ε g α β b).ker := by
      rw [MonoidHom.mem_ker, toOrbifold_mk_liftWord]
      exact mem_relators_iff.1 hn
    rw [ker_toOrbifold] at hk
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 hk
    have h1 := hd n
    rw [← ha, map_zpow, hs, ← zpow_mul, ← zpow_add] at h1
    have hΦn : Φ n ∈ relators (fun j => FreeGroup.of (cone j)) α' (baseWord ε' g' r') := by
      rw [mem_relators_iff, hΦ, mem_relators_iff.1 hn, map_one]
    rw [hχ' _ hΦn _ h1.symm, hval n hn a ha.symm]
    push_cast
    ring
  have h0 := hD.eulerNumber_of_isCrossed hδ
  rw [eulerNumber] at h0 he
  rw [eulerNumber, hn _ (Subgroup.subset_normalClosure (Set.mem_insert _ _)),
    sum_congr rfl fun i _ => by
      rw [hn _ (Subgroup.subset_normalClosure (Or.inr ⟨i, rfl⟩)), add_div, mul_div_assoc],
    sum_add_distrib, ← mul_sum, ← he]
  linear_combination h0

/-- **The sign and the invariants.** For an isomorphism that sends the fibre to its power `s`
and descends to the orbifold groups by `eQ`, one sign `d` is read on every lift of `eQ`. -/
theorem exists_degree_invariants [Infinite (OrbifoldGroup ε g α)]
    (hT : IsConeTorsion (fun i => (PresentedGroup.of (cone i) : OrbifoldGroup ε g α)) α)
    (hT' : IsConeTorsion (fun j => (PresentedGroup.of (cone j) : OrbifoldGroup ε' g' α')) α')
    (hh' : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε' g' α' β' b'))
    (hg : ε = false → 0 < g) (hg' : ε' = false → 0 < g')
    (hβ : ∀ i, 0 < β i ∧ β i < α i) (hβ' : ∀ j, 0 < β' j ∧ β' j < α' j)
    (heQ : ∀ x, eQ (toOrbifold ε g α β b x) = toOrbifold ε' g' α' β' b' (φ x))
    (hs : φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ)) :
    ∃ d : ℤˣ,
      (∀ Φ : FreeGroup (Gen ε g r) →* FreeGroup (Gen ε' g' r'),
        (∀ u, PresentedGroup.mk _ (Φ u) = eQ (PresentedGroup.mk _ u)) →
        ∀ χ, IsEquivariant (wordSign ε' g' r')
            (relators (fun j => FreeGroup.of (cone j)) α' (baseWord ε' g' r')) χ →
          eulerNumber (fun i => FreeGroup.of (cone i)) α (baseWord ε g r) (fun u => χ (Φ u)) =
            (d : ℤ) * eulerNumber (fun j => FreeGroup.of (cone j)) α' (baseWord ε' g' r') χ) ∧
      ε = ε' ∧ g = g' ∧
      (s * d = 1 → b = b' ∧ univ.val.map (fun i => (α i, β i)) =
          univ.val.map (fun j => (α' j, β' j)) ∧
        ∃ σ : Fin r ≃ Fin r', ∀ i, α' (σ i) = α i ∧ β' (σ i) = β i ∧ ∃ y,
          eQ (PresentedGroup.of (cone i)) = y * PresentedGroup.of (cone (σ i)) ^
            (((orbifoldSign ε' g' α' y : ℤˣ) : ℤ) * s) * y⁻¹) := by
  have hα : ∀ i, 0 < α i := fun i => (zero_lt_two).trans_le (hT.two_le i)
  have hα' : ∀ j, 0 < α' j := fun j => (zero_lt_two).trans_le (hT'.two_le j)
  have hh : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε g α β b) := fun h => by
    have h1 := φ.toMonoidHom.isOfFinOrder h
    rw [MulEquiv.coe_toMonoidHom, hs] at h1
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp_all
  obtain ⟨χ₁, hχ₁, he₀⟩ :=
    exists_isEquivariant_orbifold (fun i => (hα i).ne') hT.orderOf_eq
  obtain ⟨σ, y, k, y', k', hσα, hσ, hσ'⟩ := hT.exists_coneEquiv hT' eQ
  have hsign := orbifoldSign_baseEquiv heQ hs hh'
  obtain ⟨Φ₀, Y, hΦ₀, hY, hΦ₀c⟩ := exists_coneLift eQ.toMonoidHom σ y k hσ
  obtain ⟨Ψ, Y', hΨ, -, hΨc⟩ := exists_coneLift eQ.symm.toMonoidHom σ.symm y' k' hσ'
  simp only [MulEquiv.coe_toMonoidHom] at hΦ₀ hΨ
  have hw : ∀ Φ : FreeGroup (Gen ε g r) →* FreeGroup (Gen ε' g' r'),
      (∀ u, PresentedGroup.mk _ (Φ u) = eQ (PresentedGroup.mk _ u)) →
      ∀ u, wordSign ε' g' r' (Φ u) = wordSign ε g r u := fun Φ hΦ u => by
    rw [← orbifoldSign_mk (α := α'), hΦ, hsign, orbifoldSign_mk]
  have hD := isConeData_relators (r := r) (α := α) ε g hα
  have hD' := isConeData_relators (r := r') (α := α') ε' g' hα'
  obtain ⟨d₀, hd₀, hmod, heul⟩ := hD.exists_sign hD' σ hσα Φ₀ Ψ (hw Φ₀ hΦ₀)
    (fun u => by rw [← orbifoldSign_mk (α := α), hΨ, ← hsign, eQ.apply_symm_apply, orbifoldSign_mk])
    (fun n hn => by rw [mem_relators_iff, hΦ₀, mem_relators_iff.1 hn, map_one])
    (fun n hn => by rw [mem_relators_iff, hΨ, mem_relators_iff.1 hn, map_one])
    (fun u => by rw [mem_relators_iff, map_mul, hΨ, hΦ₀, eQ.symm_apply_apply, map_inv,
      mul_inv_cancel])
    Y k hΦ₀c Y' k' hΨc ⟨χ₁, hχ₁, by rw [he₀]; exact one_ne_zero⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℤˣ, (d : ℤ) = d₀ := by
    rcases hd₀ with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩
  obtain ⟨e, he⟩ := exists_isBaseGroup hg hT
  obtain ⟨e', he'⟩ := exists_isBaseGroup hg' hT'
  obtain ⟨hε, hgg⟩ := he.eq_of_mulEquiv he' eQ
  refine ⟨d, fun Φ hΦ χ hχ => ?_, hε, hgg, fun hsd => ?_⟩
  · rw [hD.eulerNumber_comp_eq (hN := Subgroup.normalClosure_normal) hχ Φ Φ₀ (hw Φ hΦ)
      (fun n hn => mem_relators_iff.2 (by rw [hΦ₀, mem_relators_iff.1 hn, map_one]))
      (fun u => mem_relators_iff.2 (by rw [map_mul, map_inv, hΦ, hΦ₀, mul_inv_cancel])),
      heul χ hχ]
  have hds : d = s := by
    rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at hsd
    exact hsd.symm
  obtain ⟨χ', hχ', hval', he₁⟩ := exists_isEquivariant_fibre hh'
  have h1 := heul χ' hχ'
  rw [eulerNumber_fibre_comp hα heQ hs hh hh' hΦ₀ hval', he₁, hds] at h1
  have h2 : ∀ i, (α i : ℤ) ∣ β' (σ i) - β i := fun i => by
    obtain ⟨z₁, hz₁⟩ := dvd_sub_of_conj heQ hs hh' i (σ i) (hσα i) (y i) (k i) (hσ i)
    obtain ⟨z₂, hz₂⟩ := hmod i
    rw [← orbifoldSign_mk (α := α'), hY, hds] at hz₂
    refine ⟨(s : ℤ) * (z₁ - β' (σ i) * z₂), ?_⟩
    have hss : (s : ℤ) * s = 1 := by
      rw [← Units.val_mul, Int.units_mul_self]
      rfl
    linear_combination (s : ℤ) * hz₁ - (s : ℤ) * β' (σ i) * hz₂ - (β' (σ i) - β i) * hss
  obtain ⟨hb, hpairs⟩ := eq_of_sign_pos σ hσα hβ hβ' h2
    (mul_left_cancel₀ (by simp) h1).symm
  refine ⟨hb.symm, hpairs.symm, σ, fun i => ⟨hσα i, ?_, y i, ?_⟩⟩
  · refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (h2 i) ?_)
    have := hβ i
    have := hσα i ▸ hβ' (σ i)
    rw [abs_lt]
    omega
  · obtain ⟨z, hz⟩ := hmod i
    rw [← orbifoldSign_mk (α := α'), hY, hds] at hz
    rw [hσ i]
    congr 2
    rw [zpow_eq_zpow_iff_modEq, hT'.orderOf_eq, hσα, Int.modEq_iff_dvd]
    refine ⟨-((orbifoldSign ε' g' α' (y i) : ℤˣ) : ℤ) * z, ?_⟩
    rcases Int.units_eq_one_or (orbifoldSign ε' g' α' (y i)) with h | h <;>
      simp only [h, Units.val_one, Units.val_neg] at hz ⊢ <;> linarith

end NormalSurfaces.SeifertClass
