/-
The shapes of vertical vertices and the independence of their circles.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Chain
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Split
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Torsion

/-!
# Shapes of vertical vertices

A vertical vertex has a base with boundary and cones in normal form.  The base is large or
carries a chain, and a solid torus carries at least three reflections around its cone.  Then the
group has no torsion, the circles without a chain are independent of the fibre, and no isomorphism
of the bordered groups misses a circle.

## Main definitions

* `LowDimensionalTopology.Fibred.IsVerticalShape`.

## Main results

* `LowDimensionalTopology.SeifertBordered.surjective_of_map_periph`: no circle is missed.
* `LowDimensionalTopology.Fibred.IsVerticalShape.periph_not_mem`: a circle is no power of the fibre.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.SeifertBordered

variable {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ}

/-- The word of the surface in a commutative group. -/
theorem lift_surfaceWord_comm {A : Type*} [CommGroup A] {l : ℕ} (f : Gen ε g l → A) :
    ∃ w, FreeGroup.lift f (surfaceWord ε g l) = w ^ 2 ∧
      ((∀ p, f (Sum.inr p) = 1) → w = 1) := by
  cases ε
  · refine ⟨∏ j, f (Sum.inr (j, ())), ?_, fun h => Finset.prod_eq_one fun j _ => h _⟩
    rw [surfaceWord_eq, map_list_prod, List.map_ofFn, List.prod_ofFn, ← Finset.prod_pow]
    simp [handleWord]
  · refine ⟨1, ?_, fun _ => rfl⟩
    rw [surfaceWord_eq, map_list_prod, List.map_ofFn, List.prod_ofFn, one_pow]
    exact Finset.prod_eq_one fun j _ => by simp [handleWord]

/-- A homomorphism to a commutative group that kills the fibre, from the values at the cones,
the circles and a crosscap. -/
theorem exists_abelHom {A : Type*} [CommGroup A] (ε : Bool) (g : ℕ) (β : Fin r → ℤ)
    (fc : Fin r → A) (fp : Fin n → A) (w : A) (hc : ∀ i, fc i ^ α i = 1)
    (hb : (∏ i, fc i) * (∏ j, fp j) * (if ε then 1 else (w ^ g) ^ 2) = 1) :
    ∃ F : BorderedGroup ε g n α β →* A, F fibre = 1 ∧ ∀ j, F (periph j) = fp j := by
  let f : Option (Gen ε g (r + n)) → A :=
    fun a => a.elim 1 (Sum.elim (Fin.append fc fp) fun _ => w)
  have hh : FreeGroup.lift f fibreGen = 1 := by simp [fibreGen, f]
  refine ⟨PresentedGroup.toGroup (f := f) (rels := borderedRels ε g n α β) fun W hW => ?_,
    PresentedGroup.toGroup.of _, fun j => (PresentedGroup.toGroup.of _).trans (by simp [f])⟩
  rcases hW with ⟨a, rfl⟩ | rfl | ⟨i, rfl⟩
  · simp [hh]
  · have hsurf : FreeGroup.lift (fun a => f (some a)) (surfaceWord ε g (r + n)) =
        if ε then 1 else (w ^ g) ^ 2 := by
      rw [surfaceWord_eq, map_list_prod, List.map_ofFn, List.prod_ofFn]
      cases ε
      · simp [handleWord, f, ← pow_mul, mul_comm g 2]
      · exact Finset.prod_eq_one fun j _ => by simp [handleWord, f]
    rw [lift_baseWord_bordered, hsurf, List.prod_ofFn, List.prod_ofFn]
    simpa [f] using hb
  · rw [map_mul, map_pow, map_zpow, hh, FreeGroup.lift_apply_of, one_zpow, mul_one]
    simpa [f] using hc i

/-- The relator of the base under a homomorphism to a commutative group. -/
theorem map_baseWord {A : Type*} [CommGroup A] (G : BorderedGroup ε g n α β →* A) :
    ∃ w, (∏ i, G (PresentedGroup.of (some (cone (Fin.castAdd n i))))) *
      (∏ j, G (periph j)) * w ^ 2 = 1 := by
  have e := congrArg G (PresentedGroup.one_of_mem (rels := borderedRels ε g n α β)
    (Or.inr (Set.mem_insert _ _)))
  have e' : FreeGroup.lift (fun a => G (PresentedGroup.of a))
      (liftWord (baseWord ε g (r + n))) = 1 :=
    (DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun a => G (PresentedGroup.of a))
      (G.comp (PresentedGroup.mk _)) fun _ => FreeGroup.lift_apply_of) _).trans
        (e.trans (map_one G))
  obtain ⟨w, hw, -⟩ := lift_surfaceWord_comm (fun a => G (PresentedGroup.of (some a)) :
    Gen ε g (r + n) → A)
  rw [lift_baseWord_bordered, hw, List.prod_ofFn, List.prod_ofFn] at e'
  exact ⟨w, e'⟩

/-- **No circle is missed.** A homomorphism that keeps the fibre and sends different circles to
conjugates of different circles, up to twist, has every circle in its image. -/
theorem surjective_of_map_periph (hα : ∀ i, α i ≠ 0) (hn : 0 < n)
    (φ : BorderedGroup ε g n α β →* BorderedGroup ε' g' n' α' β')
    (hh : ∃ s : ℤ, φ fibre = fibre ^ s)
    {σ : Fin n → Fin n'} (hσ : Function.Injective σ)
    (hφ : ∀ j, ∃ (y : BorderedGroup ε' g' n' α' β') (a : ℤˣ) (k : ℤ),
      φ (periph j) = y * (periph (σ j) ^ (a : ℤ) * fibre ^ k) * y⁻¹) :
    Function.Surjective σ := by
  by_contra hsurj
  rw [Function.Surjective, not_forall] at hsurj
  obtain ⟨l, hl⟩ := hsurj
  rw [not_exists] at hl
  set j₀ : Fin n := ⟨0, hn⟩
  let fp : Fin n' → Multiplicative ℤ := fun x =>
    Multiplicative.ofAdd ((if x = σ j₀ then 1 else 0) - (if x = l then 1 else 0))
  have hfp : ∏ x, fp x = 1 := by
    simp only [fp, ← ofAdd_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, sub_self, ofAdd_zero]
  obtain ⟨F, hF, hFp⟩ := exists_abelHom (A := Multiplicative ℤ) ε' g' (α := α') β' (fun _ => 1)
    fp 1 (fun _ => one_pow _) (by simp [hfp])
  obtain ⟨s, hs⟩ := hh
  let G := F.comp φ
  have hGh : G fibre = 1 := by simp [G, hs, hF]
  have hGc : ∀ i, G (PresentedGroup.of (some (cone (Fin.castAdd n i)))) = 1 := fun i => by
    have e := congrArg G (PresentedGroup.one_of_mem (rels := borderedRels ε g n α β)
      (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
    simp only [map_mul, map_pow, map_zpow, map_one] at e
    rw [show G (PresentedGroup.mk (borderedRels ε g n α β) fibreGen) = 1 from hGh, one_zpow,
      mul_one] at e
    exact (pow_eq_one_iff_left (hα i)).1 e
  have hGp : ∀ j, j ≠ j₀ → G (periph j) = 1 := fun j hj => by
    obtain ⟨y, a, k, h⟩ := hφ j
    simp [G, h, hF, hFp, fp, hσ.ne hj, hl j]
  obtain ⟨w, hw⟩ := map_baseWord G
  rw [Finset.prod_eq_one fun i _ => hGc i, one_mul,
    Finset.prod_eq_single j₀ (fun j _ hj => hGp j hj) fun h => absurd (Finset.mem_univ _) h] at hw
  obtain ⟨y, a, k, h⟩ := hφ j₀
  have h1 : G (periph j₀) = Multiplicative.ofAdd (a : ℤ) := by
    simp [G, h, hF, hFp, fp, hl j₀, ← ofAdd_zsmul]
  rw [h1] at hw
  have h2 := congrArg Multiplicative.toAdd hw
  simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul] at h2
  rcases Int.units_eq_one_or a with e | e <;> simp [e] at h2 <;> omega

/-- In a large group powers of different circles, times powers of the fibre, are not conjugate
to a circle. -/
theorem IsLarge.eq_of_conj_periph (hL : IsLarge ε g n α) {j l : Fin n}
    {w : BorderedGroup ε g n α β} {a k : ℤ}
    (h : periph j = w * (periph l ^ a * fibre ^ k) * w⁻¹) : j = l := by
  have h2 : (2 : ℕ) ≤ 7 := by omega
  have := hL.infinite_fill (P := 7) le_rfl
  have hT := isConeTorsion_orbifoldGroup (two_le_fillOrders (n := n) hL.two_le h2)
    (hL.orderOf_cone h2)
  let π := (toOrbifold ε g (fillOrders α n 7) (Fin.append β fun _ : Fin n => (0 : ℤ)) 0).comp
    (fill (α := α) (β := β) 7 fun _ => 0)
  have hj : π (periph j) = PresentedGroup.of (cone (Fin.natAdd r j)) := by
    have := toOrbifold_fill_periph (ε := ε) (g := g) (α := α) (β := β) 7 j 1 0
    rwa [zpow_one, zpow_zero, mul_one, zpow_one] at this
  have hl : π (periph l ^ a * fibre ^ k) = PresentedGroup.of (cone (Fin.natAdd r l)) ^ a :=
    toOrbifold_fill_periph (ε := ε) (g := g) (α := α) (β := β) 7 l a k
  have e := congrArg π h
  rw [map_mul π, map_mul π, map_inv π, hj, hl] at e
  have h1 := hT.eq_of_conj (Fin.natAdd r l) (Fin.natAdd r j) (π w) a 1
    (by rw [zpow_one]; exact e.symm) (by rw [zpow_one]; exact hT.ne_one _)
  exact Fin.ext (by
    have := congrArg Fin.val h1
    simp at this
    omega)

end LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Fibred

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {full : Fin n → Bool}
  {len : Fin n → ℕ}

/-- **The shape of a vertical vertex.** -/
structure IsVerticalShape (ε : Bool) (g : ℕ) {r n : ℕ} (α : Fin r → ℕ) (β : Fin r → ℤ)
    (full : Fin n → Bool) (len : Fin n → ℕ) : Prop where
  /-- The boundary is not empty. -/
  bordered : 0 < n
  /-- The cones are singular. -/
  two_le : ∀ i, 2 ≤ α i
  /-- The invariants of a cone are coprime. -/
  coprime : ∀ i, IsCoprime (α i : ℤ) (β i)
  /-- A non-orientable base has crosscaps. -/
  crosscap : ε = false → 0 < g
  /-- A mirror has one reflection. -/
  full_len : ∀ j, full j = true → len j = 1
  /-- The base is large or carries a chain. -/
  large_or_chained : IsLarge ε g n α ∨ ∃ j, Chained full len j
  /-- The chain of a solid torus has three reflections, counted around the cone. -/
  solid : ε = true → g = 0 → n = 1 → r ≤ 1 → ∀ j, 3 ≤ (∏ i, α i) * len j

namespace IsVerticalShape

variable (h : IsVerticalShape ε g α β full len)
include h

/-- The orders of the cones are not zero. -/
theorem ne_zero (i : Fin r) : α i ≠ 0 := by have := h.two_le i; omega

/-- The bordered group has no torsion. -/
theorem torsionFree (x : BorderedGroup ε g n α β) (hx : IsOfFinOrder x) : x = 1 :=
  eq_one_of_isOfFinOrder h.bordered h.ne_zero h.coprime hx

/-- The fibre has infinite order. -/
theorem fibre_inf {m : ℤ} (hm : (fibre : BorderedGroup ε g n α β) ^ m = 1) : m = 0 :=
  fibre_zpow_eq_one h.ne_zero h.bordered hm

omit h in
/-- Three circles make a base large. -/
theorem isLarge_of_three (hα : ∀ i, 2 ≤ α i) (hε : ε = false → 0 < g) (hn : 3 ≤ n) :
    IsLarge ε g n α :=
  ⟨by omega, hα, hε, fun _ _ => by omega, fun _ _ => by omega, fun _ _ e => by omega⟩

/-- Two circles without chains make the base large. -/
theorem isLarge_of_not_chained {j l : Fin n} (hne : j ≠ l) (hj : ¬ Chained full len j)
    (hl : ¬ Chained full len l) : IsLarge ε g n α := by
  rcases h.large_or_chained with hL | ⟨p, hp⟩
  · exact hL
  refine isLarge_of_three h.two_le h.crosscap ?_
  have : ({j, l, p} : Finset (Fin n)).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne, fun e => hj (e.symm ▸ hp)⟩),
    Finset.card_pair (show l ≠ p from fun e => hl (e.symm ▸ hp)), Fintype.card_fin] at this
  exact this

/-- Conjugates of different circles without chains are different. -/
theorem circle_eq {j l : Fin n} (hj : ¬ Chained full len j) (hl : ¬ Chained full len l)
    {w : BorderedGroup ε g n α β} {a k : ℤ}
    (he : periph j = w * (periph l ^ a * fibre ^ k) * w⁻¹) : j = l := by
  by_contra hne
  exact hne ((h.isLarge_of_not_chained hne hj hl).eq_of_conj_periph he)

/-- A circle without a chain is independent of the fibre. -/
theorem periph_fibre_indep {j : Fin n} (hj : ¬ Chained full len j) {p q : ℤ}
    (he : (periph j : BorderedGroup ε g n α β) ^ p * fibre ^ q = 1) : p = 0 ∧ q = 0 := by
  refine periph_fibre_zpow_eq_one h.ne_zero ?_ he
  rcases h.large_or_chained with hL | ⟨l, hl⟩
  · exact Or.inr hL
  · refine Or.inl ?_
    have hne : j ≠ l := fun e => hj (e ▸ hl)
    have := j.isLt
    have := l.isLt
    rw [Ne, Fin.ext_iff] at hne
    omega

/-- A solid torus apart, a circle is no power of the fibre. -/
theorem periph_not_mem (hs : ¬ (ε = true ∧ g = 0 ∧ n = 1 ∧ r = 0)) (j : Fin n) :
    (periph j : BorderedGroup ε g n α β) ∉ Subgroup.zpowers fibre := fun hmem => by
  by_cases hbig : 2 ≤ n ∨ IsLarge ε g n α
  · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hmem
    exact absurd (periph_fibre_zpow_eq_one h.ne_zero hbig (j := j) (p := 1) (q := -m)
      (by rw [zpow_one, zpow_neg, hm, mul_inv_cancel])).1 one_ne_zero
  push Not at hbig
  obtain ⟨hn, hL⟩ := hbig
  obtain rfl : n = 1 := by have := h.bordered; omega
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hε : ε = false := by
      by_contra hε
      rw [Bool.not_eq_false] at hε
      have hg : g ≠ 0 := fun e => hs ⟨hε, e, rfl, rfl⟩
      exact hL ⟨h.bordered, h.two_le, h.crosscap, fun e => by simp [hε] at e,
        fun _ e => absurd e hg, fun _ e => absurd e hg⟩
    have hg : g = 1 := by
      by_contra hg
      exact hL ⟨h.bordered, h.two_le, h.crosscap, fun _ e => absurd e hg,
        fun e => by simp [hε] at e, fun e => by simp [hε] at e⟩
    obtain ⟨F, hF, hFp⟩ := exists_abelHom (A := Multiplicative (ZMod 3)) ε g (α := α) β
      (fun _ => 1) (fun _ : Fin 1 => Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (fun i => i.elim0) (by subst hε hg; decide)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hmem
    have h1 := hFp 0
    rw [← hm, map_zpow, hF, one_zpow] at h1
    exact absurd h1 (by decide)
  · let i₀ : Fin r := ⟨0, hr⟩

    obtain ⟨F, hF, hFp⟩ := exists_abelHom (A := Multiplicative (ZMod (α i₀))) ε g (α := α) β
      (fun i => if i = i₀ then Multiplicative.ofAdd 1 else 1)
      (fun _ : Fin 1 => Multiplicative.ofAdd (-1)) 1
      (fun i => by
        split_ifs with e
        · subst e
          exact Multiplicative.toAdd.injective (by simp)
        · exact one_pow _)
      (by simp)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hmem
    have h1 := hFp 0
    rw [← hm, map_zpow, hF, one_zpow] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    simp only [toAdd_one, toAdd_ofAdd, zero_eq_neg] at h2
    have : Nontrivial (ZMod (α i₀)) := ZMod.nontrivial_iff.2 (by have := h.two_le i₀; omega)
    exact one_ne_zero h2

end IsVerticalShape

end LowDimensionalTopology.Fibred
