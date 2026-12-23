/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Verlinde.AlcoveComplex.Product
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Normal form of a cellular complex on a product of simplices

The cells of a polytope are indexed by the sets `P` of walls through them; a cell with one wall
more is a facet.  Let every cell carry a group, with a bijective component of a differential for
every facet, such that the differential squares to zero, and identify the groups of the vertices
with a fixed group so that the two ends of an edge cancel.  Then all groups are identified with
the fixed one so that each component is a sign, the signs being any given system that squares to
zero and is compatible with the orientations of the edges.  For the product of simplices the
signs of the lexicographic order are such a system.

## Main results

* `Verlinde.AlcoveComplex.exists_normalForm`: the normal form.
* `Verlinde.AlcoveComplex.isFaceSystem_product`: the faces of a product of simplices.
* `Verlinde.AlcoveComplex.exists_sign_product`: the signs for a product of simplices.
-/

namespace Verlinde.AlcoveComplex

variable {ι : Type*} [DecidableEq ι]

/-- The combinatorial properties of the wall sets of the cells of a polytope of dimension `N`
that are used: every cell has at most `N` walls, a facet of a cell is a cell, a cell that is no
vertex has a facet, and two facets of a cell that is no edge are joined through common facets. -/
structure IsFaceSystem (V : Finset ι → Prop) (N : ℕ) : Prop where
  /-- A cell of lower dimension lies on a cell with one wall less. -/
  antitone : ∀ {P : Finset ι} {a : ι}, V (insert a P) → V P
  /-- No cell has more walls than a vertex. -/
  card_le : ∀ {P : Finset ι}, V P → P.card ≤ N
  /-- A cell that is no vertex has a facet. -/
  exists_facet : ∀ {P : Finset ι}, V P → P.card < N → ∃ a ∉ P, V (insert a P)
  /-- Two facets of a cell that is no edge are joined through common facets. -/
  adjacent : ∀ {P : Finset ι} {a b : ι}, a ∉ P → b ∉ P → a ≠ b → V (insert a P) →
    V (insert b P) → P.card + 1 < N → V (insert a (insert b P)) ∨
      ∃ c ∉ P, c ≠ a ∧ c ≠ b ∧ V (insert a (insert c P)) ∧ V (insert c (insert b P))

variable {V : Finset ι → Prop} {N : ℕ} {M : Type*} [AddCommGroup M] {S : Finset ι → Type*}
  [∀ P, AddCommGroup (S P)] {D : ∀ R P, S R →+ S P} {s : Finset ι → ι → ℤ}

/-- Multiplying twice by a sign is the identity. -/
theorem smul_smul_sign {A : Type*} [AddCommGroup A] (hs : IsSign s) (P : Finset ι) (i : ι)
    (x : A) : s P i • s P i • x = x := by
  rw [smul_smul, hs.mul_self, one_smul]

/-- Across a common facet of two facets, the signed components agree. -/
theorem smul_component_eq (hs : IsSign s)
    (square : ∀ {P : Finset ι} {i j : ι}, i ∉ P → j ∉ P → i ≠ j → V (insert i (insert j P)) →
      ∀ x, D (insert i P) P (D (insert i (insert j P)) (insert i P) x) +
        D (insert j P) P (D (insert i (insert j P)) (insert j P) x) = 0)
    {e : ∀ P, M →+ S P} {P : Finset ι} {a b : ι} (ha : a ∉ P) (hb : b ∉ P) (hab : a ≠ b)
    (hV : V (insert a (insert b P)))
    (hea : ∀ x, D (insert a (insert b P)) (insert a P) (e (insert a (insert b P)) x) =
      s (insert a P) b • e (insert a P) x)
    (heb : ∀ x, D (insert a (insert b P)) (insert b P) (e (insert a (insert b P)) x) =
      s (insert b P) a • e (insert b P) x) (x : M) :
    s P a • D (insert a P) P (e (insert a P) x) = s P b • D (insert b P) P (e (insert b P) x) := by
  have h := square ha hb hab hV (e (insert a (insert b P)) x)
  rw [hea, heb, map_zsmul, map_zsmul] at h
  have h' := congrArg (fun y => (s P b * s (insert b P) a) • y) h
  simp only [smul_zero, smul_add, smul_smul] at h'
  have k₁ : s P b * s (insert b P) a * s (insert b P) a = s P b := by
    linear_combination s P b * hs.mul_self (insert b P) a
  have k₂ : s P b * s (insert b P) a * s (insert a P) b = -s P a := by
    linear_combination s (insert a P) b * hs.anticomm P a b hab ha hb -
      s P a * hs.mul_self (insert a P) b
  rw [k₁, k₂, neg_smul, neg_add_eq_zero] at h'
  exact h'

/-- **Normal form.**  For bijective components of a differential that squares to zero, with
cancelling edges, all groups are identified with `M` so that the components are the signs. -/
theorem exists_normalForm (hV : IsFaceSystem V N) (hs : IsSign s) {ε : Finset ι → ℤ}
    (hε : ∀ P, ε P * ε P = 1)
    (sign_edge : ∀ {P : Finset ι} {a b : ι}, a ∉ P → b ∉ P → a ≠ b → V (insert a P) →
      V (insert b P) → P.card + 1 = N → s P a * ε (insert a P) = -(s P b * ε (insert b P)))
    {t : ∀ P, M →+ S P} (ht : ∀ P, V P → P.card = N → Function.Bijective (t P))
    (bijective : ∀ {P : Finset ι} {a : ι}, a ∉ P → V (insert a P) →
      Function.Bijective (D (insert a P) P))
    (square : ∀ {P : Finset ι} {i j : ι}, i ∉ P → j ∉ P → i ≠ j → V (insert i (insert j P)) →
      ∀ x, D (insert i P) P (D (insert i (insert j P)) (insert i P) x) +
        D (insert j P) P (D (insert i (insert j P)) (insert j P) x) = 0)
    (edge : ∀ {P : Finset ι} {a b : ι}, a ∉ P → b ∉ P → a ≠ b → V (insert a P) →
      V (insert b P) → P.card + 1 = N → ∀ x,
        D (insert a P) P (t (insert a P) x) + D (insert b P) P (t (insert b P) x) = 0) :
    ∃ e : ∀ P, M →+ S P, (∀ P, V P → Function.Bijective (e P)) ∧
      (∀ P, V P → P.card = N → ∀ x, e P x = ε P • t P x) ∧
      ∀ P a, a ∉ P → V (insert a P) → ∀ x,
        D (insert a P) P (e (insert a P) x) = s P a • e P x := by
  classical
  suffices H : ∀ k, ∃ e : ∀ P, M →+ S P,
      (∀ P, V P → N ≤ P.card + k → Function.Bijective (e P)) ∧
      (∀ P, V P → P.card = N → ∀ x, e P x = ε P • t P x) ∧
      ∀ P a, a ∉ P → V (insert a P) → N ≤ P.card + k → ∀ x,
        D (insert a P) P (e (insert a P) x) = s P a • e P x by
    obtain ⟨e, he₁, he₂, he₃⟩ := H N
    exact ⟨e, fun P hP => he₁ P hP (by omega), he₂,
      fun P a ha hP => he₃ P a ha hP (by omega)⟩
  intro k
  induction k with
  | zero =>
    refine ⟨fun P => ε P • t P, fun P hP hN => ?_, fun P _ _ x => rfl, fun P a ha hP hN => ?_⟩
    · have hcard : P.card = N := le_antisymm (hV.card_le hP) (by omega)
      exact (Function.Involutive.bijective (f := fun y : S P => ε P • y) fun y => by
        show ε P • ε P • y = y
        rw [smul_smul, hε, one_smul]).comp (ht P hP hcard)
    · have := hV.card_le hP
      rw [Finset.card_insert_of_notMem ha] at this
      omega
  | succ k ih =>
    obtain ⟨e, he₁, he₂, he₃⟩ := ih
    let pick : Finset ι → Option ι := fun P =>
      if h : P.card + (k + 1) = N ∧ ∃ a ∉ P, V (insert a P) then some h.2.choose else none
    let e' : ∀ P, M →+ S P := fun P => match pick P with
      | some a => s P a • (D (insert a P) P).comp (e (insert a P))
      | none => e P
    have hold : ∀ P, P.card + (k + 1) ≠ N → e' P = e P := fun P h => by
      have hp : pick P = none := dif_neg fun h' => h h'.1
      simp only [e', hp]
    have hnew : ∀ P, V P → P.card + (k + 1) = N → ∃ a ∉ P, V (insert a P) ∧
        ∀ x, e' P x = s P a • D (insert a P) P (e (insert a P) x) := fun P hP h => by
      have hex : ∃ a ∉ P, V (insert a P) := hV.exists_facet hP (by omega)
      have hp : pick P = some hex.choose := dif_pos ⟨h, hex⟩
      exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, fun x => by
        simp only [e', hp]
        rfl⟩
    refine ⟨e', fun P hP hN => ?_, fun P hP hN x => ?_, fun P b hb hPb hN x => ?_⟩
    · rcases eq_or_ne (P.card + (k + 1)) N with h | h
      · obtain ⟨a, ha, hPa, hea⟩ := hnew P hP h
        have hbij : Function.Bijective (e (insert a P)) := he₁ _ hPa (by
          rw [Finset.card_insert_of_notMem ha]
          omega)
        rw [show ⇑(e' P) = fun x => s P a • D (insert a P) P (e (insert a P) x) from funext hea]
        exact (Function.Involutive.bijective (f := fun y : S P => s P a • y)
          (smul_smul_sign hs P a)).comp ((bijective ha hPa).comp hbij)
      · rw [hold P h]
        exact he₁ P hP (by omega)
    · rw [hold P (by omega)]
      exact he₂ P hP hN x
    · have hcb := Finset.card_insert_of_notMem hb
      rw [hold (insert b P) (by omega)]
      rcases ne_or_eq (P.card + (k + 1)) N with h | h
      · rw [hold P h]
        exact he₃ P b hb hPb (by omega) x
      · obtain ⟨a, ha, hPa, hea⟩ := hnew P (hV.antitone hPb) h
        have key : s P a • D (insert a P) P (e (insert a P) x) =
            s P b • D (insert b P) P (e (insert b P) x) := by
          rcases eq_or_ne a b with rfl | hab
          · rfl
          have hca := Finset.card_insert_of_notMem ha
          rcases eq_or_ne (P.card + 1) N with h1 | h1
          · rw [he₂ _ hPa (by omega), he₂ _ hPb (by omega), map_zsmul, map_zsmul, smul_smul,
              smul_smul, sign_edge ha hb hab hPa hPb h1, neg_smul, ← smul_neg,
              eq_neg_of_add_eq_zero_left (edge ha hb hab hPa hPb h1 x), neg_neg]
          · have hlink : ∀ {a b : ι}, a ∉ P → b ∉ P → a ≠ b → V (insert a (insert b P)) →
                s P a • D (insert a P) P (e (insert a P) x) =
                  s P b • D (insert b P) P (e (insert b P) x) := by
              intro a b ha hb hab hR
              have hR' : V (insert b (insert a P)) := by rwa [Finset.insert_comm]
              refine smul_component_eq hs square ha hb hab hR (fun y => ?_) (fun y => ?_) x
              · rw [Finset.insert_comm a b P]
                exact he₃ (insert a P) b (by simp [hb, hab.symm]) hR'
                  (by rw [Finset.card_insert_of_notMem ha]; omega) y
              · exact he₃ (insert b P) a (by simp [ha, hab]) hR
                  (by rw [Finset.card_insert_of_notMem hb]; omega) y
            rcases hV.adjacent ha hb hab hPa hPb (by omega) with h2 | ⟨c, hc, hca, hcb, h3, h4⟩
            · exact hlink ha hb hab h2
            · exact (hlink ha hc hca.symm h3).trans (hlink hc hb hcb h4)
        rw [hea, key, smul_smul_sign hs]

section Product

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)]

/-- A set of walls of a product of simplices cuts out a cell when it misses a wall of each
factor. -/
def IsCell (P : Finset (Σ j, Option (I j))) : Prop :=
  ∀ j, factorWalls P j ≠ Finset.univ

omit [Fintype J] in
/-- A cell misses a wall of every factor. -/
theorem isCell_iff {P : Finset (Σ j, Option (I j))} :
    IsCell P ↔ ∀ j, ∃ i, (⟨j, i⟩ : Σ j, Option (I j)) ∉ P := by
  simp [IsCell, factorWalls, Finset.eq_univ_iff_forall]

/-- The walls missed by a cell, one in each factor at least. -/
theorem card_add_card_le {P : Finset (Σ j, Option (I j))} (hP : IsCell P) :
    P.card + Fintype.card J ≤ Fintype.card (Σ j, Option (I j)) := by
  choose i hi using isCell_iff.1 hP
  have hd : Disjoint P (Finset.univ.image fun j => (⟨j, i j⟩ : Σ j, Option (I j))) :=
    Finset.disjoint_right.2 fun w hw => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
      exact hi j
  calc P.card + Fintype.card J
      = (P ∪ Finset.univ.image fun j => (⟨j, i j⟩ : Σ j, Option (I j))).card := by
        rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _
          (fun a b h => congrArg Sigma.fst h), Finset.card_univ]
    _ ≤ _ := Finset.card_le_univ _

/-- A cell that is no vertex misses two walls of some factor. -/
theorem exists_pair_of_card_lt {P : Finset (Σ j, Option (I j))} (hP : IsCell P)
    (h : P.card + Fintype.card J < Fintype.card (Σ j, Option (I j))) :
    ∃ j x y, x ≠ y ∧ (⟨j, x⟩ : Σ j, Option (I j)) ∉ P ∧ (⟨j, y⟩ : Σ j, Option (I j)) ∉ P := by
  by_contra hne
  push Not at hne
  choose i hi using isCell_iff.1 hP
  have hsub : Pᶜ ⊆ Finset.univ.image fun j => (⟨j, i j⟩ : Σ j, Option (I j)) := by
    rintro ⟨j, x⟩ hx
    rw [Finset.mem_compl] at hx
    refine Finset.mem_image.2 ⟨j, Finset.mem_univ _, ?_⟩
    by_contra hij
    exact hi j (hne j x (i j) (fun e => hij (by rw [e])) hx)
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_compl, Finset.card_univ] at h1
  omega

omit [Fintype J] in
/-- A cell stays one with one wall more when that factor misses another wall. -/
theorem isCell_insert {P : Finset (Σ j, Option (I j))} (hP : IsCell P) {j : J}
    {x y : Option (I j)} (hxy : y ≠ x) (hy : (⟨j, y⟩ : Σ j, Option (I j)) ∉ P) :
    IsCell (insert ⟨j, x⟩ P) := by
  refine isCell_iff.2 fun j' => ?_
  rcases eq_or_ne j' j with rfl | hj
  · exact ⟨y, by simp [hxy, hy]⟩
  · obtain ⟨z, hz⟩ := isCell_iff.1 hP j'
    exact ⟨z, by simp [hj, hz]⟩

/-- **The cells of a product of simplices form a face system** of dimension the number of the
simple walls. -/
theorem isFaceSystem_product :
    IsFaceSystem (IsCell (I := I)) (∑ j, Fintype.card (I j)) := by
  have htot : Fintype.card (Σ j, Option (I j)) = ∑ j, Fintype.card (I j) + Fintype.card J := by
    simp [Fintype.card_sigma, Finset.sum_add_distrib]
  have hanti : ∀ {P : Finset (Σ j, Option (I j))} {a}, IsCell (insert a P) → IsCell P := by
    intro P a h
    refine isCell_iff.2 fun j => ?_
    obtain ⟨i, hi⟩ := isCell_iff.1 h j
    exact ⟨i, fun h' => hi (Finset.mem_insert_of_mem h')⟩
  refine ⟨hanti, fun hP => ?_, fun {P} hP h => ?_, fun {P a b} ha hb hab hPa hPb h => ?_⟩
  · have := card_add_card_le hP
    omega
  · obtain ⟨j, x, y, hxy, hx, hy⟩ := exists_pair_of_card_lt hP (by omega)
    exact ⟨⟨j, x⟩, hx, isCell_insert hP hxy.symm hy⟩
  · by_cases hboth : IsCell (insert a (insert b P))
    · exact Or.inl hboth
    obtain ⟨j₀, x⟩ := a
    obtain ⟨j₁, y⟩ := b
    have hj : j₁ = j₀ := by
      by_contra hne
      refine hboth (isCell_iff.2 fun j => ?_)
      rcases eq_or_ne j j₀ with rfl | hj0
      · obtain ⟨i, hi⟩ := isCell_iff.1 hPa j
        refine ⟨i, ?_⟩
        simp only [Finset.mem_insert, not_or] at hi ⊢
        exact ⟨hi.1, fun e => hne (congrArg Sigma.fst e).symm, hi.2⟩
      · obtain ⟨i, hi⟩ := isCell_iff.1 hPb j
        refine ⟨i, ?_⟩
        simp only [Finset.mem_insert, not_or] at hi ⊢
        exact ⟨fun e => hj0 (congrArg Sigma.fst e), hi.1, hi.2⟩
    subst hj
    obtain ⟨k, u, v, huv, hu, hv⟩ := exists_pair_of_card_lt hPa (by
      rw [Finset.card_insert_of_notMem ha]
      omega)
    simp only [Finset.mem_insert, not_or] at hu hv
    have hk : k ≠ j₁ := fun e => by
      subst e
      refine hboth (isCell_iff.2 fun j => ?_)
      rcases eq_or_ne j k with rfl | hjk
      · rcases eq_or_ne u y with rfl | huy
        · exact ⟨v, by simpa [huv.symm, hv.2] using hv.1⟩
        · exact ⟨u, by simpa [huy, hu.2] using hu.1⟩
      · obtain ⟨i, hi⟩ := isCell_iff.1 hPa j
        exact ⟨i, by
          simp only [Finset.mem_insert, not_or] at hi ⊢
          exact ⟨hi.1, fun e => hjk (congrArg Sigma.fst e), hi.2⟩⟩
    have hc : IsCell (insert ⟨j₁, x⟩ (insert (⟨k, u⟩ : Σ j, Option (I j)) P)) := by
      rw [Finset.insert_comm]
      exact isCell_insert hPa huv.symm (by simp [hv.1, hv.2])
    refine Or.inr ⟨⟨k, u⟩, hu.2, fun e => hk (congrArg Sigma.fst e),
      fun e => hk (congrArg Sigma.fst e), hc, ?_⟩
    exact isCell_insert hPb huv.symm (by simp [hv.2, hk])

/-- **Signs for a product of simplices**: those of the lexicographic order, with signs of the
vertices by which the two ends of every edge are opposite. -/
theorem exists_sign_product :
    ∃ (s : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ)
      (ε : Finset (Σ j, Option (I j)) → ℤ), IsSign s ∧ (∀ P, ε P * ε P = 1) ∧
      ∀ {P : Finset (Σ j, Option (I j))} {a b : Σ j, Option (I j)}, a ∉ P → b ∉ P → a ≠ b →
        IsCell (insert a P) → IsCell (insert b P) → P.card + 1 = ∑ j, Fintype.card (I j) →
        s P a * ε (insert a P) = -(s P b * ε (insert b P)) := by
  classical
  let key : (Σ j, Option (I j)) → Lex (Fin (Fintype.card J) × ℕ) := fun w =>
    toLex (Fintype.equivFin J w.1, (Fintype.equivFin (Option (I w.1)) w.2).val)
  have hkey : Function.Injective key := by
    rintro ⟨j, x⟩ ⟨j', x'⟩ h
    have h' := congrArg ofLex h
    simp only [key, ofLex_toLex, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h'
    obtain ⟨rfl, h2⟩ := h'
    rw [(Fintype.equivFin (Option (I j))).injective (Fin.val_injective h2)]
  let _ : LinearOrder (Σ j, Option (I j)) := LinearOrder.lift' key hkey
  let pos : (Σ j, Option (I j)) → ℕ := fun w => (Finset.univ.filter (· < w)).card
  refine ⟨orderSign, fun Q => (-1) ^ ∑ w ∈ Q, pos w, isSign_orderSign, fun P => ?_, ?_⟩
  · rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  intro P a b ha hb hab hPa hPb hN
  have htot : Fintype.card (Σ j, Option (I j)) = ∑ j, Fintype.card (I j) + Fintype.card J := by
    simp [Fintype.card_sigma, Finset.sum_add_distrib]
  wlog hlt : a < b generalizing a b
  · have := this hb ha hab.symm hPb hPa (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
    linarith
  have hfac : ∀ w : Σ j, Option (I j), w ∉ P → a ≤ w → w < b → w = a := by
    intro w hw haw hwb
    by_contra hwa
    have hcol : ∀ w₁ w₂ w₃ : Σ j, Option (I j), w₁ ∉ P → w₂ ∉ P → w₃ ∉ P → w₁ ≠ w₂ →
        w₁ ≠ w₃ → w₂ ≠ w₃ → IsCell (insert w₁ P) → ¬IsCell (insert w₂ (insert w₁ P)) := by
      intro w₁ w₂ w₃ h1 h2 h3 h12 h13 h23 hc1 hc2
      have := card_add_card_le hc2
      rw [Finset.card_insert_of_notMem (by simp [h2, h12.symm]),
        Finset.card_insert_of_notMem h1] at this
      omega
    have hsame : w.1 = a.1 := by
      have h1 : key a ≤ key w := haw
      have h2 : key w < key b := hwb
      have hb1 : b.1 = a.1 := by
        by_contra hne
        refine hcol a b w ha hb hw hab (Ne.symm hwa) hwb.ne' hPa (isCell_iff.2 fun j => ?_)
        rcases eq_or_ne j a.1 with rfl | hja
        · obtain ⟨i, hi⟩ := isCell_iff.1 hPa a.1
          exact ⟨i, by
            simp only [Finset.mem_insert, not_or] at hi ⊢
            exact ⟨fun e => hne (congrArg Sigma.fst e).symm, hi.1, hi.2⟩⟩
        · obtain ⟨i, hi⟩ := isCell_iff.1 hPb j
          exact ⟨i, by
            simp only [Finset.mem_insert, not_or] at hi ⊢
            exact ⟨hi.1, fun e => hja (congrArg Sigma.fst e), hi.2⟩⟩
      simp only [key, Prod.Lex.le_iff, Prod.Lex.lt_iff, ofLex_toLex, hb1] at h1 h2
      refine (Fintype.equivFin J).injective (le_antisymm ?_ ?_)
      · rcases h2 with h | ⟨h, -⟩ <;> omega
      · rcases h1 with h | ⟨h, -⟩ <;> omega
    obtain ⟨j, x⟩ := a
    obtain ⟨j', z⟩ := w
    subst hsame
    refine hcol ⟨j', x⟩ b ⟨j', z⟩ ha hb hw hab (fun e => hwa e.symm) hwb.ne' hPa
      (isCell_iff.2 fun k => ?_)
    rcases eq_or_ne k j' with rfl | hk
    · exact ⟨z, by simp [hwa, hwb.ne, hw]⟩
    · obtain ⟨i, hi⟩ := isCell_iff.1 hPb k
      exact ⟨i, by
        simp only [Finset.mem_insert, not_or] at hi ⊢
        exact ⟨hi.1, fun e => hk (congrArg Sigma.fst e), hi.2⟩⟩
  have hsplit : ∀ v, pos v = (P.filter (· < v)).card + (Pᶜ.filter (· < v)).card := fun v => by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      disjoint_compl_right), ← Finset.filter_union, Finset.union_compl]
  have hmid : Pᶜ.filter (· < b) = insert a (Pᶜ.filter (· < a)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_insert]
    constructor
    · rintro ⟨hw, hwb⟩
      rcases lt_or_ge w a with h | h
      · exact Or.inr ⟨hw, h⟩
      · exact Or.inl (hfac w hw h hwb)
    · rintro (rfl | ⟨hw, hwa⟩)
      · exact ⟨ha, hlt⟩
      · exact ⟨hw, hwa.trans hlt⟩
  show orderSign P a * _ = -(orderSign P b * _)
  simp only [orderSign, Finset.sum_insert ha, Finset.sum_insert hb, hsplit a, hsplit b, hmid,
    Finset.card_insert_of_notMem (show a ∉ Pᶜ.filter (· < a) by simp), pow_add, pow_one]
  ring_nf
  simp

end Product

end Verlinde.AlcoveComplex
