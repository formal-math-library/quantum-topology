/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.CollaredManifold.Cells
import Canon.Lemmas.SimplicialComplex.StellarMove
import Mathlib.Data.Fintype.Perm

/-!
# The triangles of a collared complex

The collared orderings on the cells of a cone cylinder, and the two tetrahedra on each triangle
off the bottom, which have opposite signs.

## Main definitions

* `PreAbstractSimplicialComplex.collaredOrderings`: the orientation of the collared complex.

## Main results

* `PreAbstractSimplicialComplex.collarCell_comp_mem_iff`: the sign of an ordering of a cell.
* `PreAbstractSimplicialComplex.hasOpposite_of_mem`: the two tetrahedra on a triangle.
-/

open Finset Function

namespace PreAbstractSimplicialComplex

open CollarVertex

variable {U V : Type*} [DecidableEq U] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex U} {ι : U → V}

/-! ### The orderings -/

/-- The positive orderings of the collared complex: those of `P` at the top and those of the
cone cylinder. -/
def collaredOrderings (L : PreAbstractSimplicialComplex U) (ι : U → V) (P : Set (Fin 4 → V)) :
    Set (Fin 4 → CollarVertex U V) :=
  (top ∘ ·) '' P ∪ collarOrderings ι (boundaryTriples L ι P)

/-- Whether a cell over a positive triangle is positive in its standard order. -/
def CellSign (s : Bool) (k : Fin 3) : Prop :=
  s = false ↔ k ≠ 1

/-- The number of vertices of the simplex under a vertex of a cone cylinder, zero at the ends. -/
def CollarVertex.rank : CollarVertex U V → ℕ
  | centre σ => σ.1.card
  | _ => 0

/-- The ranks of the vertices of a cell. -/
def cellRank : Fin 3 → Fin 4 → ℕ
  | 0 => ![0, 0, 0, 3]
  | 1 => ![0, 0, 2, 3]
  | 2 => ![0, 1, 2, 3]

omit [DecidableEq V] in
theorem rank_collarCell {a b c : U} (ht : IsTriple L a b c) (s : Bool) (k : Fin 3) (i : Fin 4) :
    (collarCell ι s k a b c i).rank = cellRank k i := by
  fin_cases k <;> cases s <;> fin_cases i <;>
    simp [collarCell, sideVertex, centre₁, centre₂, centre₃, CollarVertex.rank, cellRank, ht.1,
      ht.card]

/-- The permutations that keep the ranks of a cell. -/
theorem cellRank_comp : ∀ (k k' : Fin 3) (ρ : Equiv.Perm (Fin 4)),
    (∀ i, cellRank k' i = cellRank k (ρ i)) →
      k' = k ∧ (k = 2 → ρ = 1) ∧ (k = 1 → ρ = 1 ∨ ρ = Equiv.swap 0 1) ∧ (k = 0 → ρ 3 = 3) := by
  decide

/-- The permutations of the first three of four points. -/
theorem perm_cases_of_apply_three : ∀ ρ : Equiv.Perm (Fin 4), ρ 3 = 3 →
    ρ = 1 ∨ ρ = Equiv.swap 0 1 ∨ ρ = Equiv.swap 1 2 ∨ ρ = Equiv.swap 0 2 ∨
      ρ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ ρ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide

section Orderings

variable (hι : Injective ι) (h : IsManifoldPair K (L.map ι))
  {P : Set (Fin 4 → V)} (hP : K.IsOrientation P)
include hι h hP

/-- How the standard orders of a cell that belong to two orders of its triangle compare. -/
theorem sign_of_collarCell_eq {a b c a' b' c' : U} (ht : IsTriple L a b c)
    (ht' : IsTriple L a' b' c') {s s' : Bool} {k k' : Fin 3} {ρ : Equiv.Perm (Fin 4)}
    (e : collarCell ι s' k' a' b' c' = collarCell ι s k a b c ∘ ρ) :
    s' = s ∧ k' = k ∧ ((![a, b, c] ∈ boundaryTriples L ι P ↔
      ![a', b', c'] ∈ boundaryTriples L ι P) ↔ Equiv.Perm.sign ρ = 1) := by
  obtain ⟨rfl, h2, h1, h0⟩ := cellRank_comp k k' ρ fun i => by
    rw [← rank_collarCell ht' s' k' i, e, Function.comp_apply, rank_collarCell ht]
  have hside : ∀ {t t' : Bool} {x y : U}, sideVertex ι t x = sideVertex ι t' y → t = t' ∧ x = y :=
      by
    intro t t' x y e
    cases t <;> cases t' <;> simp_all [sideVertex, hι.eq_iff]
  have hlast : ∀ {x y z x' y' : U}, ({x', y', z} : Finset U) = {x, y, c} → z ≠ x → z ≠ y →
      z = c := fun {x y z x' y'} e h1 h2 => by
    have hm : z ∈ ({x, y, c} : Finset U) := e ▸ by simp
    simpa [h1, h2] using hm
  have p0 := congrFun e 0
  have p1 := congrFun e 1
  have p2 := congrFun e 2
  have p3 := congrFun e 3
  have e1 := swap12_mem_boundaryTriples hι h hP ht
  fin_cases k'
  · have e2 := swap23_mem_boundaryTriples hι h hP ht
    have e3 := swap23_mem_boundaryTriples hι h hP ht.swap12
    have e4 := swap12_mem_boundaryTriples hι h hP ht.swap23
    have e5 := swap12_mem_boundaryTriples hι h hP ht.swap12.swap23
    rcases perm_cases_of_apply_three ρ (h0 rfl) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [collarCell, Equiv.swap_apply_of_ne_of_ne] at p0 p1 p2 <;>
      obtain ⟨rfl, rfl⟩ := hside p0 <;> obtain ⟨-, rfl⟩ := hside p1 <;>
      obtain ⟨-, rfl⟩ := hside p2 <;> refine ⟨rfl, rfl, ?_⟩ <;>
      simp [e1, e2, e3, e4, e5]
  · rcases h1 rfl with rfl | rfl <;>
      simp [collarCell, centre₃, Equiv.swap_apply_of_ne_of_ne] at p0 p1 p3 <;>
      obtain ⟨rfl, rfl⟩ := hside p0 <;> obtain ⟨-, rfl⟩ := hside p1
    · obtain rfl := hlast p3 ht'.2.1.symm ht'.2.2.1.symm
      simp
    · obtain rfl := hlast p3 ht'.2.2.1.symm ht'.2.1.symm
      simp [e1]
  · obtain rfl := h2 rfl
    simp [collarCell, centre₁, centre₂, centre₃] at p0 p2 p3
    obtain ⟨rfl, rfl⟩ := hside p0
    obtain rfl : b' = b := by
      have hm : b' ∈ ({a', b} : Finset U) := p2 ▸ by simp
      simpa [ht'.1.symm] using hm
    obtain rfl := hlast p3 ht'.2.1.symm ht'.2.2.1.symm
    simp

/-- The cylinder's orderings are those of the cells with the right sign. -/
theorem mem_collarOrderings_iff {w : Fin 4 → CollarVertex U V} :
    w ∈ collarOrderings ι (boundaryTriples L ι P) ↔
      ∃ (s : Bool) (k : Fin 3) (a b c : U) (π : Equiv.Perm (Fin 4)), IsTriple L a b c ∧
        ((![a, b, c] ∈ boundaryTriples L ι P ↔ CellSign s k) ↔ Equiv.Perm.sign π = 1) ∧
        w = collarCell ι s k a b c ∘ π := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hσ : ∀ π : Equiv.Perm (Fin 4), Equiv.Perm.sign (σ * π) = -Equiv.Perm.sign π := fun π => by
    simp [σ]
  have hswap : ∀ (p q r t : CollarVertex U V) (π : Equiv.Perm (Fin 4)),
      ![p, q, r, t] ∘ π = ![q, p, r, t] ∘ ⇑(σ * π) := fun p q r t π => by
    funext i
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    generalize π i = j
    fin_cases j <;> simp [σ, Equiv.swap_apply_of_ne_of_ne]
  have hd : ∀ x y z : U, ({y, x, z} : Finset U) = {x, y, z} := fun x y z =>
    Finset.insert_comm _ _ _
  constructor
  · rintro ⟨a, b, c, π, hr, hπ, ⟨Z, hZne⟩, ⟨Zab, hZab⟩, ⟨Za, hZa⟩, ⟨Zb, hZb⟩, e1, e2, e3, e4, hw⟩
    simp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    have ht := isTriple_of_mem hP hr
    have hr' : ![b, a, c] ∉ boundaryTriples L ι P := fun hm =>
      (swap12_mem_boundaryTriples hι h hP ht).1 hm hr
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨false, 0, a, b, c, π, ht, by simp [CellSign, hr, hπ], rfl⟩
    · refine ⟨false, 1, b, a, c, π, ht.swap12, by simp [CellSign, hr', hπ], ?_⟩
      simp [collarCell, sideVertex, centre₂, centre₃, hd a b c, Finset.pair_comm b a]
    · exact ⟨false, 2, a, b, c, π, ht, by simp [CellSign, hr, hπ], rfl⟩
    · refine ⟨false, 2, b, a, c, σ * π, ht.swap12, by simp [CellSign, hr', hπ, hσ],
        (hswap _ _ _ _ π).trans ?_⟩
      simp [collarCell, sideVertex, centre₁, centre₂, centre₃, hd a b c, Finset.pair_comm b a]
    · refine ⟨true, 0, b, a, c, π, ht.swap12, by simp [CellSign, hr', hπ], ?_⟩
      simp [collarCell, sideVertex, centre₃, hd a b c]
    · exact ⟨true, 1, a, b, c, π, ht, by simp [CellSign, hr, hπ], rfl⟩
    · exact ⟨true, 2, a, b, c, σ * π, ht, by simp [CellSign, hr, hπ, hσ], hswap _ _ _ _ π⟩
    · refine ⟨true, 2, b, a, c, π, ht.swap12, by simp [CellSign, hr', hπ], ?_⟩
      simp [collarCell, sideVertex, centre₁, centre₂, centre₃, hd a b c, Finset.pair_comm b a]
  · rintro ⟨s, k, a, b, c, π, ht, hc, rfl⟩
    have hsw := swap12_mem_boundaryTriples hι h hP ht
    have mk : ∀ {x y z : U} {w : Fin 4 → CollarVertex U V} (π : Equiv.Perm (Fin 4)),
        ![x, y, z] ∈ boundaryTriples L ι P → Equiv.Perm.sign π = 1 →
        (w = ![bottom x, bottom y, bottom z, centre₃ x y z] ∘ π ∨
          w = ![bottom y, bottom x, centre₂ x y, centre₃ x y z] ∘ π ∨
          w = ![bottom x, centre₁ x, centre₂ x y, centre₃ x y z] ∘ π ∨
          w = ![centre₁ y, bottom y, centre₂ x y, centre₃ x y z] ∘ π ∨
          w = ![top (ι y), top (ι x), top (ι z), centre₃ x y z] ∘ π ∨
          w = ![top (ι x), top (ι y), centre₂ x y, centre₃ x y z] ∘ π ∨
          w = ![centre₁ x, top (ι x), centre₂ x y, centre₃ x y z] ∘ π ∨
          w = ![top (ι y), centre₁ y, centre₂ x y, centre₃ x y z] ∘ π) →
        w ∈ collarOrderings ι (boundaryTriples L ι P) :=
      fun π hx hp hw => ⟨_, _, _, π, hx, hp, _, _, _, _, rfl, rfl, rfl, rfl, hw⟩
    have h2' : centre₂ b a = (centre₂ a b : CollarVertex U V) := by
      simp [centre₂, Finset.pair_comm]
    have h3' : centre₃ b a c = (centre₃ a b c : CollarVertex U V) := by simp [centre₃, hd]
    have hπ' := hσ π
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ <;> rw [hπ] at hc hπ' <;>
      by_cases hr : ![a, b, c] ∈ boundaryTriples L ι P <;>
      fin_cases k <;> cases s <;> simp [CellSign, hr] at hc <;>
      first
      | (refine mk π hr hπ ?_; simp [collarCell, sideVertex])
      | (refine mk π (hsw.2 hr) hπ ?_; simp [collarCell, sideVertex, h2', h3'])
      | (refine mk (σ * π) hr hπ' ?_; simp [collarCell, sideVertex, hswap _ _ _ _ π])
      | (refine mk (σ * π) (hsw.2 hr) hπ' ?_
         simp [collarCell, sideVertex, h2', h3', hswap _ _ _ _ π])

/-- The sign of an ordering of a cell. -/
theorem collarCell_comp_mem_iff {a b c : U} (ht : IsTriple L a b c) (s : Bool) (k : Fin 3)
    (π : Equiv.Perm (Fin 4)) :
    collarCell ι s k a b c ∘ π ∈ collaredOrderings L ι P ↔
      ((![a, b, c] ∈ boundaryTriples L ι P ↔ CellSign s k) ↔ Equiv.Perm.sign π = 1) := by
  refine ⟨?_, fun hc => Or.inr ((mem_collarOrderings_iff hι h hP).2
    ⟨s, k, a, b, c, π, ht, hc, rfl⟩)⟩
  rintro (⟨v, -, e⟩ | hw)
  · have h3 := congrFun e (π.symm 3)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h3
    fin_cases k <;> simp [collarCell, centre₃] at h3
  · obtain ⟨s', k', a', b', c', π', ht', hc, e⟩ := (mem_collarOrderings_iff hι h hP).1 hw
    have e' : collarCell ι s' k' a' b' c' = collarCell ι s k a b c ∘ ⇑(π * π'⁻¹) := by
      funext i
      have := congrFun e (π'⁻¹ i)
      simpa using this.symm
    obtain ⟨rfl, rfl, hsgn⟩ := sign_of_collarCell_eq hι h hP ht ht' e'
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv] at hsgn
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign π') with h2 | h2 <;>
      simp [h1, h2] at hsgn hc ⊢ <;>
      tauto

end Orderings

/-! ### The two tetrahedra on a triangle -/

omit [DecidableEq V] in
/-- The faces of a triangle at a corner. -/
theorem eq_of_mem_of_subset_triple {a b c : U} {σ : Finset U} (ha : a ∈ σ)
    (hσ : σ ⊆ {a, b, c}) : σ = {a} ∨ σ = {a, b} ∨ σ = {a, c} ∨ σ = {a, b, c} := by
  have key : ∀ x ∈ σ, x = a ∨ x = b ∨ x = c := fun x hx => by simpa using hσ hx
  by_cases hb : b ∈ σ <;> by_cases hc : c ∈ σ
  · exact Or.inr (Or.inr (Or.inr (Finset.ext fun x => by grind)))
  · exact Or.inr (Or.inl (Finset.ext fun x => by grind))
  · exact Or.inr (Or.inr (Or.inl (Finset.ext fun x => by grind)))
  · exact Or.inl (Finset.ext fun x => by grind)

omit [DecidableEq U] in
theorem collarCompat_centre_sideVertex (hι : Injective ι) {σ : {σ : Finset U // σ.Nonempty}}
    {s : Bool} {u : U} : CollarCompat ι (centre σ) (sideVertex ι s u) ↔ u ∈ σ.1 := by
  cases s <;> simp [sideVertex, CollarCompat, hι.mem_finset_image]

omit [DecidableEq U] in
theorem eq_of_collarCompat_sideVertex {s s' : Bool} {u u' : U}
    (h : CollarCompat ι (sideVertex ι s u) (sideVertex ι s' u')) : s = s' := by
  cases s <;> cases s' <;> simp_all [sideVertex, CollarCompat]

omit [DecidableEq U] in
/-- A vertex compatible with a centre is a centre or lies over a vertex of its simplex. -/
theorem exists_of_collarCompat_centre {x : CollarVertex U V} {σ : {σ : Finset U // σ.Nonempty}}
    (h : CollarCompat ι x (centre σ)) :
    (∃ τ, x = centre τ) ∨ ∃ (s : Bool) (u : U), x = sideVertex ι s u ∧ u ∈ σ.1 := by
  rcases x with v | u | τ
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
    exact Or.inr ⟨true, u, rfl, hu⟩
  · exact Or.inr ⟨false, u, rfl, h⟩
  · exact Or.inl ⟨τ, rfl⟩

/-- A triangle off the bottom of the collared complex with the tetrahedra on its two sides,
which have opposite signs. -/
def HasOpposite (L : PreAbstractSimplicialComplex U) (K : PreAbstractSimplicialComplex V)
    (ι : U → V) (t : Finset (CollarVertex U V)) : Prop :=
  ∃ (v w : Fin 4 → CollarVertex U V) (i : Fin 4), Injective v ∧ Injective w ∧
    univ.image v ∈ (collared L K (singleton : V → Finset V) ι).faces ∧
    univ.image w ∈ (collared L K (singleton : V → Finset V) ι).faces ∧
    (∀ j, j ≠ i → v j = w j) ∧ v i ≠ w i ∧ t = (univ.image v).erase (v i) ∧
    (∀ x, x ∉ t → insert x t ∈ (collared L K (singleton : V → Finset V) ι).faces →
      x = v i ∨ x = w i) ∧
    ∀ P, K.IsOrientation P → (v ∈ collaredOrderings L ι P ↔ w ∉ collaredOrderings L ι P)

section Triangles

variable (hι : Injective ι) (h : IsManifoldPair K (L.map ι))
include hι h

/-- A simplex of the surface on an edge lies in one of its two triangles. -/
theorem eq_or_eq_of_pair_subset {a b c d : U} (ht : IsTriple L a b c) (htd : IsTriple L a b d)
    (hcd : c ≠ d) {σ : Finset U} (hσ : σ ∈ L.faces) (ha : a ∈ σ) (hb : b ∈ σ) :
    σ = {a, b} ∨ σ = {a, b, c} ∨ σ = {a, b, d} := by
  have hsub : ({a, b} : Finset U) ⊆ σ := by simp [Finset.insert_subset_iff, ha, hb]
  by_cases hx : ∃ x ∈ σ, x ≠ a ∧ x ≠ b
  · obtain ⟨x, hxσ, hxa, hxb⟩ := hx
    have hsub' : ({a, b, x} : Finset U) ⊆ σ := by
      simp [Finset.insert_subset_iff, ha, hb, hxσ]
    have hcard : ({a, b, x} : Finset U).card = 3 :=
      card_eq_three.2 ⟨a, b, x, ht.1, hxa.symm, hxb.symm, rfl⟩
    obtain rfl := eq_of_subset_of_card_le hsub' (hcard ▸ boundary_card_le hι h hσ)
    obtain ⟨p, q, hpq, hiff⟩ := exists_two_triples hι h ht.1 (ht.mem_faces (by simp) (by simp))
    have hc := (hiff c).1 ht
    have hd := (hiff d).1 htd
    have hx' := (hiff x).1 ⟨ht.1, hxa.symm, hxb.symm, hσ⟩
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> rcases hx' with rfl | rfl <;>
      simp_all
  · push Not at hx
    refine Or.inl (hsub.antisymm' fun x hx' => ?_)
    rcases eq_or_ne x a with rfl | hxa
    · simp
    · simp [hx x hx' hxa]

/-- A centre compatible with that of a triangle is that of one of its faces. -/
theorem subset_triple_of_collarCompat {a b c : U} (ht : IsTriple L a b c)
    {σ : {σ : Finset U // σ.Nonempty}} (hσ : σ.1 ∈ L.faces)
    (hc : CollarCompat ι (centre σ : CollarVertex U V) (centre₃ a b c)) :
    σ.1 ⊆ {a, b, c} := by
  rcases hc with h' | h'
  · exact h'
  · exact (eq_of_subset_of_card_le h' (ht.card.symm ▸ boundary_card_le hι h hσ)).ge

/-- Two cells with one triangle in common. -/
theorem hasOpposite_of_cells {a b c a' b' c' : U} {s s' : Bool} {k k' : Fin 3} {i : Fin 4}
    (ht : IsTriple L a b c) (ht' : IsTriple L a' b' c')
    (hcentre : ∃ j, j ≠ i ∧ ∃ σ, collarCell ι s k a b c j = centre σ)
    (hoff : ∀ j, j ≠ i → collarCell ι s k a b c j = collarCell ι s' k' a' b' c' j)
    (hne : collarCell ι s k a b c i ≠ collarCell ι s' k' a' b' c' i)
    (hapex : ∀ x, (∀ j, j ≠ i → x ≠ collarCell ι s k a b c j) →
      (∀ j, j ≠ i → CollarCompat ι x (collarCell ι s k a b c j)) →
      (∀ σ, x = centre σ → σ.1 ∈ L.faces) →
      x = collarCell ι s k a b c i ∨ x = collarCell ι s' k' a' b' c' i)
    (hsign : ∀ P, K.IsOrientation P → ((![a, b, c] ∈ boundaryTriples L ι P ↔ CellSign s k) ↔
      ¬ (![a', b', c'] ∈ boundaryTriples L ι P ↔ CellSign s' k'))) :
    HasOpposite L K ι ((univ.image (collarCell ι s k a b c)).erase (collarCell ι s k a b c i)) := by
  refine ⟨_, _, i, collarCell_injective hι ht s k, collarCell_injective hι ht' s' k',
    collarCell_mem hι h ht s k, collarCell_mem hι h ht' s' k', hoff, hne, rfl, fun x hx hxt => ?_,
    fun P hP => ?_⟩
  · obtain ⟨j₀, hj₀, σ₀, hσ₀⟩ := hcentre
    have hmem : ∀ j, j ≠ i → collarCell ι s k a b c j ∈
        (univ.image (collarCell ι s k a b c)).erase (collarCell ι s k a b c i) := fun j hj =>
      mem_erase.2 ⟨(collarCell_injective hι ht s k).ne hj, mem_image_of_mem _ (mem_univ j)⟩
    have h₀ : centre σ₀ ∈ insert x
        ((univ.image (collarCell ι s k a b c)).erase (collarCell ι s k a b c i)) :=
      hσ₀ ▸ mem_insert_of_mem (hmem j₀ hj₀)
    obtain ⟨hL, hcomp⟩ := (mem_collared_iff_of_centre hι h h₀).1 hxt
    exact hapex x (fun j hj e => hx (e ▸ hmem j hj))
      (fun j hj => hcomp _ (mem_insert_self _ _) _ (mem_insert_of_mem (hmem j hj)))
      fun σ e => hL σ (e ▸ mem_insert_self _ _)
  · have h1 := collarCell_comp_mem_iff hι h hP ht s k 1
    have h2 := collarCell_comp_mem_iff hι h hP ht' s' k' 1
    simp only [Equiv.Perm.coe_one, Function.comp_id, Equiv.Perm.sign_one, iff_true] at h1 h2
    rw [h1, h2]
    exact hsign P hP

variable {a b c : U}

/-- The triangle on an edge of an end and its centre. -/
theorem hasOpposite_edge (ht : IsTriple L a b c) (s : Bool) :
    HasOpposite L K ι ((univ.image (collarCell ι s 1 a b c)).erase (centre₃ a b c)) := by
  obtain ⟨d, htd, hcd⟩ : ∃ d, IsTriple L a b d ∧ c ≠ d := by
    obtain ⟨p, q, hpq, hiff⟩ := exists_two_triples hι h ht.1 (ht.mem_faces (by simp) (by simp))
    rcases (hiff c).1 ht with rfl | rfl
    · exact ⟨q, (hiff q).2 (Or.inr rfl), hpq⟩
    · exact ⟨p, (hiff p).2 (Or.inl rfl), hpq.symm⟩
  refine hasOpposite_of_cells hι h (i := 3) ht htd (s := s) (k := 1) (s' := s) (k' := 1)
    ⟨2, by decide, _, rfl⟩ (fun j hj => by fin_cases j <;> simp_all [collarCell])
    (fun e => hcd ?_) (fun x hx hc hL => ?_)
    fun P hP => by rw [mem_boundaryTriples_iff_notMem hι h hP ht htd hcd]; tauto
  · have e' : ({a, b, c} : Finset U) = {a, b, d} := congrArg Subtype.val (centre.inj e)
    have hm : c ∈ ({a, b, d} : Finset U) := e' ▸ by simp
    simpa [ht.2.1.symm, ht.2.2.1.symm] using hm
  have hxa : x ≠ sideVertex ι s a := hx 0 (by decide)
  have hxb : x ≠ sideVertex ι s b := hx 1 (by decide)
  have hxab : x ≠ centre₂ a b := hx 2 (by decide)
  have ca : CollarCompat ι x (sideVertex ι s a) := hc 0 (by decide)
  have cb : CollarCompat ι x (sideVertex ι s b) := hc 1 (by decide)
  have cab : CollarCompat ι x (centre₂ a b) := hc 2 (by decide)
  rcases exists_of_collarCompat_centre cab with ⟨σ, rfl⟩ | ⟨s', u, rfl, hu⟩
  · rw [collarCompat_centre_sideVertex hι] at ca cb
    obtain ⟨σ, hne⟩ := σ
    rcases eq_or_eq_of_pair_subset hι h ht htd hcd (hL _ rfl) ca cb with rfl | rfl | rfl
    · exact absurd rfl hxab
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain rfl := eq_of_collarCompat_sideVertex ca
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact absurd rfl hxa
    · exact absurd rfl hxb

/-- The triangle on an edge of an end and the centre of a triangle. -/
theorem hasOpposite_apex (ht : IsTriple L a b c) (s : Bool) :
    HasOpposite L K ι ((univ.image (collarCell ι s 0 a b c)).erase (sideVertex ι s c)) := by
  refine hasOpposite_of_cells hι h (i := 2) ht ht (s := s) (k := 0) (s' := s) (k' := 1)
    ⟨3, by decide, _, rfl⟩ (fun j hj => by fin_cases j <;> simp_all [collarCell])
    (by cases s <;> simp [collarCell, sideVertex, centre₂]) (fun x hx hc hL => ?_)
    fun P hP => by cases s <;> simp [CellSign]
  have hxa : x ≠ sideVertex ι s a := hx 0 (by decide)
  have hxb : x ≠ sideVertex ι s b := hx 1 (by decide)
  have hxz : x ≠ centre₃ a b c := hx 3 (by decide)
  have ca : CollarCompat ι x (sideVertex ι s a) := hc 0 (by decide)
  have cb : CollarCompat ι x (sideVertex ι s b) := hc 1 (by decide)
  have cz : CollarCompat ι x (centre₃ a b c) := hc 3 (by decide)
  rcases exists_of_collarCompat_centre cz with ⟨σ, rfl⟩ | ⟨s', u, rfl, hu⟩
  · have hsub := subset_triple_of_collarCompat hι h ht (hL σ rfl) cz
    rw [collarCompat_centre_sideVertex hι] at ca cb
    obtain ⟨σ, hne⟩ := σ
    rcases eq_of_mem_of_subset_triple ca hsub with rfl | rfl | rfl | rfl
    · exact absurd cb (by simp [ht.1.symm])
    · exact Or.inr rfl
    · exact absurd cb (by simp [ht.1.symm, ht.2.2.1])
    · exact absurd rfl hxz
  · obtain rfl := eq_of_collarCompat_sideVertex ca
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact absurd rfl hxa
    · exact absurd rfl hxb
    · exact Or.inl rfl

/-- The triangle on a vertex of an end and the centres of it and an edge. -/
theorem hasOpposite_vertex_edge (ht : IsTriple L a b c) (s : Bool) :
    HasOpposite L K ι ((univ.image (collarCell ι s 2 a b c)).erase (centre₃ a b c)) := by
  obtain ⟨d, htd, hcd⟩ : ∃ d, IsTriple L a b d ∧ c ≠ d := by
    obtain ⟨p, q, hpq, hiff⟩ := exists_two_triples hι h ht.1 (ht.mem_faces (by simp) (by simp))
    rcases (hiff c).1 ht with rfl | rfl
    · exact ⟨q, (hiff q).2 (Or.inr rfl), hpq⟩
    · exact ⟨p, (hiff p).2 (Or.inl rfl), hpq.symm⟩
  refine hasOpposite_of_cells hι h (i := 3) ht htd (s := s) (k := 2) (s' := s) (k' := 2)
    ⟨2, by decide, _, rfl⟩ (fun j hj => by fin_cases j <;> simp_all [collarCell])
    (fun e => hcd ?_) (fun x hx hc hL => ?_)
    fun P hP => by rw [mem_boundaryTriples_iff_notMem hι h hP ht htd hcd]; tauto
  · have e' : ({a, b, c} : Finset U) = {a, b, d} := congrArg Subtype.val (centre.inj e)
    have hm : c ∈ ({a, b, d} : Finset U) := e' ▸ by simp
    simpa [ht.2.1.symm, ht.2.2.1.symm] using hm
  have hxa : x ≠ sideVertex ι s a := hx 0 (by decide)
  have hxza : x ≠ centre₁ a := hx 1 (by decide)
  have hxab : x ≠ centre₂ a b := hx 2 (by decide)
  have ca : CollarCompat ι x (sideVertex ι s a) := hc 0 (by decide)
  have cza : CollarCompat ι x (centre₁ a) := hc 1 (by decide)
  have cab : CollarCompat ι x (centre₂ a b) := hc 2 (by decide)
  rcases exists_of_collarCompat_centre cza with ⟨σ, rfl⟩ | ⟨s', u, rfl, hu⟩
  · rw [collarCompat_centre_sideVertex hι] at ca
    obtain ⟨σ, hne⟩ := σ
    by_cases hb : b ∈ σ
    · rcases eq_or_eq_of_pair_subset hι h ht htd hcd (hL _ rfl) ca hb with rfl | rfl | rfl
      · exact absurd rfl hxab
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases cab with h' | h'
      · have h'' : σ ⊆ {a, b, c} := h'.trans (by simp [Finset.insert_subset_iff])
        rcases eq_of_mem_of_subset_triple ca h'' with rfl | rfl | rfl | rfl
        · exact absurd rfl hxza
        · simp at hb
        · exact absurd (h' (show c ∈ ({a, c} : Finset U) by simp))
            (by simp [ht.2.1.symm, ht.2.2.1.symm])
        · simp at hb
      · exact absurd (h' (show b ∈ ({a, b} : Finset U) by simp)) hb
  · obtain rfl := eq_of_collarCompat_sideVertex ca
    obtain rfl := mem_singleton.1 hu
    exact absurd rfl hxa

/-- The triangle on a vertex of an end and the centres of it and a triangle. -/
theorem hasOpposite_vertex_apex (ht : IsTriple L a b c) (s : Bool) :
    HasOpposite L K ι ((univ.image (collarCell ι s 2 a b c)).erase (centre₂ a b)) := by
  refine hasOpposite_of_cells hι h (i := 2) ht ht.swap23 (s := s) (k := 2) (s' := s) (k' := 2)
    ⟨3, by decide, _, rfl⟩
    (fun j hj => by fin_cases j <;> simp_all [collarCell, centre₃, Finset.pair_comm c b])
    (fun e => ht.2.2.1 ?_) (fun x hx hc hL => ?_)
    fun P hP => by rw [swap23_mem_boundaryTriples hι h hP ht]; tauto
  · have e' : ({a, b} : Finset U) = {a, c} := congrArg Subtype.val (centre.inj e)
    have hm : b ∈ ({a, c} : Finset U) := e' ▸ by simp
    simpa [ht.1.symm] using hm
  have hxa : x ≠ sideVertex ι s a := hx 0 (by decide)
  have hxza : x ≠ centre₁ a := hx 1 (by decide)
  have hxz : x ≠ centre₃ a b c := hx 3 (by decide)
  have ca : CollarCompat ι x (sideVertex ι s a) := hc 0 (by decide)
  have cza : CollarCompat ι x (centre₁ a) := hc 1 (by decide)
  have cz : CollarCompat ι x (centre₃ a b c) := hc 3 (by decide)
  rcases exists_of_collarCompat_centre cza with ⟨σ, rfl⟩ | ⟨s', u, rfl, hu⟩
  · have hsub := subset_triple_of_collarCompat hι h ht (hL σ rfl) cz
    rw [collarCompat_centre_sideVertex hι] at ca
    obtain ⟨σ, hne⟩ := σ
    rcases eq_of_mem_of_subset_triple ca hsub with rfl | rfl | rfl | rfl
    · exact absurd rfl hxza
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hxz
  · obtain rfl := eq_of_collarCompat_sideVertex ca
    obtain rfl := mem_singleton.1 hu
    exact absurd rfl hxa

/-- The triangle on a vertex of an end and the centres of an edge and a triangle. -/
theorem hasOpposite_edge_apex (ht : IsTriple L a b c) (s : Bool) :
    HasOpposite L K ι ((univ.image (collarCell ι s 1 a b c)).erase (sideVertex ι s b)) := by
  refine hasOpposite_of_cells hι h (i := 1) ht ht (s := s) (k := 1) (s' := s) (k' := 2)
    ⟨3, by decide, _, rfl⟩ (fun j hj => by fin_cases j <;> simp_all [collarCell])
    (by cases s <;> simp [collarCell, sideVertex, centre₁]) (fun x hx hc hL => ?_)
    fun P hP => by cases s <;> simp [CellSign]
  have hxa : x ≠ sideVertex ι s a := hx 0 (by decide)
  have hxab : x ≠ centre₂ a b := hx 2 (by decide)
  have hxz : x ≠ centre₃ a b c := hx 3 (by decide)
  have ca : CollarCompat ι x (sideVertex ι s a) := hc 0 (by decide)
  have cab : CollarCompat ι x (centre₂ a b) := hc 2 (by decide)
  have cz : CollarCompat ι x (centre₃ a b c) := hc 3 (by decide)
  rcases exists_of_collarCompat_centre cab with ⟨σ, rfl⟩ | ⟨s', u, rfl, hu⟩
  · have hsub := subset_triple_of_collarCompat hι h ht (hL σ rfl) cz
    rw [collarCompat_centre_sideVertex hι] at ca
    obtain ⟨σ, hne⟩ := σ
    rcases eq_of_mem_of_subset_triple ca hsub with rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · exact absurd rfl hxab
    · rcases cab with h' | h'
      · exact absurd (h' (show c ∈ ({a, c} : Finset U) by simp))
          (by simp [ht.2.1.symm, ht.2.2.1.symm])
      · exact absurd (h' (show b ∈ ({a, b} : Finset U) by simp))
          (by simp [ht.1.symm, ht.2.2.1])
    · exact absurd rfl hxz
  · obtain rfl := eq_of_collarCompat_sideVertex ca
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact absurd rfl hxa
    · exact Or.inl rfl

/-- The triangle on the centres of a vertex, an edge and a triangle. -/
theorem hasOpposite_centres (ht : IsTriple L a b c) :
    HasOpposite L K ι
      ((univ.image (collarCell ι false 2 a b c)).erase (sideVertex ι false a)) := by
  refine hasOpposite_of_cells hι h (i := 0) ht ht (s := false) (k := 2) (s' := true) (k' := 2)
    ⟨3, by decide, _, rfl⟩ (fun j hj => by fin_cases j <;> simp_all [collarCell])
    (by simp [collarCell, sideVertex]) (fun x hx hc hL => ?_)
    fun P hP => by simp [CellSign]
  have hxza : x ≠ centre₁ a := hx 1 (by decide)
  have hxab : x ≠ centre₂ a b := hx 2 (by decide)
  have hxz : x ≠ centre₃ a b c := hx 3 (by decide)
  have cza : CollarCompat ι x (centre₁ a) := hc 1 (by decide)
  have cab : CollarCompat ι x (centre₂ a b) := hc 2 (by decide)
  have cz : CollarCompat ι x (centre₃ a b c) := hc 3 (by decide)
  rcases exists_of_collarCompat_centre cza with ⟨σ, rfl⟩ | ⟨s', u, rfl, hu⟩
  · have hsub := subset_triple_of_collarCompat hι h ht (hL σ rfl) cz
    obtain ⟨σ, hne⟩ := σ
    have ha : a ∈ σ := by
      rcases cza with h' | h'
      · rcases subset_singleton_iff.1 h' with e | e
        · exact absurd e hne.ne_empty
        · exact (show σ = {a} from e) ▸ mem_singleton_self a
      · exact singleton_subset_iff.1 h'
    rcases eq_of_mem_of_subset_triple ha hsub with rfl | rfl | rfl | rfl
    · exact absurd rfl hxza
    · exact absurd rfl hxab
    · rcases cab with h' | h'
      · exact absurd (h' (show c ∈ ({a, c} : Finset U) by simp))
          (by simp [ht.2.1.symm, ht.2.2.1.symm])
      · exact absurd (h' (show b ∈ ({a, b} : Finset U) by simp))
          (by simp [ht.1.symm, ht.2.2.1])
    · exact absurd rfl hxz
  · obtain rfl := mem_singleton.1 hu
    cases s'
    · exact Or.inl rfl
    · exact Or.inr rfl

omit hι h in
/-- A set of tops is a simplex only if it is one of the complex. -/
theorem mem_of_image_top_mem {a : Finset V}
    (ha : a.image top ∈ (collared L K (singleton : V → Finset V) ι).faces) : a ∈ K.faces := by
  obtain ⟨hne, htop, -⟩ := mem_collared.1 ha
  rw [topPart_eq_of_forall (a := a) fun v => by simp] at htop
  exact htop.resolve_left (Finset.image_nonempty.1 hne).ne_empty

omit hι h in
/-- A further vertex over a set of tops is a top, or a centre over it. -/
theorem exists_of_insert_image_top {a : Finset V} (hne : a.Nonempty) {x : CollarVertex U V}
    (hx : insert x (a.image top) ∈ (collared L K (singleton : V → Finset V) ι).faces) :
    (∃ v, x = top v ∧ insert v a ∈ K.faces) ∨
      ∃ σ, x = centre σ ∧ σ.1 ∈ L.faces ∧ a ⊆ σ.1.image ι := by
  rcases x with v | u | σ
  · exact Or.inl ⟨v, rfl, mem_of_image_top_mem (L := L) (ι := ι) (by rwa [image_insert])⟩
  · obtain ⟨-, -, hcond⟩ := mem_collared.1 hx
    have hu : u ∈ bottomPart (insert (bottom u) (a.image (top (U := U)))) := by simp
    rcases hcond with ⟨h', -⟩ | ⟨-, hB, -, -⟩
    · exact absurd (h' ▸ hu) (Finset.notMem_empty u)
    · obtain ⟨v, hv⟩ := hne
      rcases hB with hB | ⟨hB, -⟩
      · exact absurd (hB ▸ hu) (Finset.notMem_empty u)
      · exact absurd ⟨v, by simp [hv]⟩ hB
  · obtain ⟨-, -, hcond⟩ := mem_collared.1 hx
    have hσ : σ ∈ centrePart (insert (centre σ) (a.image (top (U := U)))) := by simp
    rcases hcond with ⟨-, h'⟩ | ⟨hch, -, -, hle⟩
    · exact absurd (h' ▸ hσ) (Finset.notMem_empty σ)
    · refine Or.inr ⟨σ, rfl, (hch σ hσ).1, ?_⟩
      have := (hle σ hσ).2
      rw [Finset.biUnion_singleton_eq_self] at this
      exact fun v hv => this (by simp [hv])

omit hι h in
/-- The list of a face over a triangle of the top. -/
theorem erase_image_top {x y z d : V} (hv : Injective ![x, y, z, d]) :
    (univ.image (top ∘ ![x, y, z, d] : Fin 4 → CollarVertex U V)).erase (top d) =
      ({x, y, z} : Finset V).image top := by
  rw [← image_image, image_univ_vec4, ← Finset.image_erase top_injective]
  congr 1
  have h0 : d ≠ x := fun e => absurd (hv (a₁ := 3) (a₂ := 0) e) (by decide)
  have h1 : d ≠ y := fun e => absurd (hv (a₁ := 3) (a₂ := 1) e) (by decide)
  have h2 : d ≠ z := fun e => absurd (hv (a₁ := 3) (a₂ := 2) e) (by decide)
  ext w; simp; grind

omit hι h [DecidableEq V] in
theorem top_comp_notMem_collarOrderings {P : Set (Fin 4 → V)} {v : Fin 4 → V} :
    (top ∘ v : Fin 4 → CollarVertex U V) ∉ collarOrderings ι (boundaryTriples L ι P) := by
  rintro ⟨a, b, c, π, -, -, Z, Zab, Za, Zb, -, -, -, -, hw⟩
  rcases hw with e | e | e | e | e | e | e | e <;>
    simpa using congrFun e (π.symm 3)

omit hι h [DecidableEq V] in
theorem top_comp_mem_iff {P : Set (Fin 4 → V)} {v : Fin 4 → V} :
    (top ∘ v : Fin 4 → CollarVertex U V) ∈ collaredOrderings L ι P ↔ v ∈ P := by
  refine ⟨?_, fun hv => Or.inl ⟨v, hv, rfl⟩⟩
  rintro (⟨v', hv', e⟩ | hw)
  · exact (top_injective.comp_left e : v' = v) ▸ hv'
  · exact absurd hw top_comp_notMem_collarOrderings

/-- A triangle of the top. -/
theorem hasOpposite_top {t : Finset V} (htK : t ∈ K.faces) (h3 : t.card = 3) :
    HasOpposite L K ι (t.image top) := by
  have hne : t.Nonempty := card_pos.1 (by omega)
  by_cases hb : t ∈ (L.map ι).faces
  · obtain ⟨σ, hσ, rfl⟩ := mem_faces_map.1 hb
    rw [card_image_of_injective _ hι] at h3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
    have ht : IsTriple L a b c := ⟨hab, hac, hbc, hσ⟩
    obtain ⟨d, hd⟩ := exists_apex hι h ht
    obtain ⟨hd₁, hd₂⟩ := (hd d).2 rfl
    obtain ⟨hinj, himg⟩ := injective_and_image_apex hι ht hd₁
    have hoff : ∀ j : Fin 4, j ≠ 3 →
        (top ∘ ![ι a, ι b, ι c, d] : Fin 4 → CollarVertex U V) j = collarCell ι true 0 a b c j :=
      fun j hj => by fin_cases j <;> simp_all [collarCell, sideVertex]
    refine ⟨top ∘ ![ι a, ι b, ι c, d], collarCell ι true 0 a b c, 3, top_injective.comp hinj,
      collarCell_injective hι ht true 0, ?_, collarCell_mem hι h ht true 0, hoff,
      by simp [collarCell, centre₃], ?_, fun x hx hxt => ?_, fun P hP => ?_⟩
    · rw [← image_image, himg]
      exact image_top_mem_collared hd₂
    · simpa [image_insert] using (erase_image_top hinj).symm
    · rcases exists_of_insert_image_top hne hxt with ⟨v, rfl, hv⟩ | ⟨τ, rfl, hτ, hsub⟩
      · left
        simp only [image_insert, image_singleton] at hv hx
        simp [(hd v).1 ⟨fun hm => hx (by simpa using hm), hv⟩]
      · right
        rw [Finset.image_subset_image_iff hι] at hsub
        obtain ⟨τ, hτne⟩ := τ
        obtain rfl := eq_of_subset_of_card_le hsub (ht.card ▸ boundary_card_le hι h hτ)
        rfl
    · have h2 := collarCell_comp_mem_iff hι h hP ht true 0 1
      simp only [Equiv.Perm.coe_one, Function.comp_id, Equiv.Perm.sign_one, iff_true] at h2
      rw [top_comp_mem_iff, h2, ← mem_boundaryTriples_iff hι h hP ht hd₁ hd₂]
      simp [CellSign]
  · obtain ⟨p, q, hpq, hiff⟩ := h.two_apexes t htK h3 hb
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 h3
    have hlist : ∀ r, r ∉ ({x, y, z} : Finset V) ∧ insert r ({x, y, z} : Finset V) ∈ K.faces →
        Injective ![x, y, z, r] ∧ univ.image ![x, y, z, r] ∈ K.faces := fun r ⟨hr, hrK⟩ => by
      simp only [mem_insert, mem_singleton, not_or] at hr
      refine ⟨fun i j e => ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;>
          simp_all [hxy.symm, hxz.symm, hyz.symm, Ne.symm hr.1, Ne.symm hr.2.1, Ne.symm hr.2.2]
      · convert hrK using 1
        rw [image_univ_vec4]
        ext w; simp; tauto
    obtain ⟨hip, hfp⟩ := hlist p ((hiff p).2 (Or.inl rfl))
    obtain ⟨hiq, hfq⟩ := hlist q ((hiff q).2 (Or.inr rfl))
    refine ⟨top ∘ ![x, y, z, p], top ∘ ![x, y, z, q], 3, top_injective.comp hip,
      top_injective.comp hiq, ?_, ?_, fun j hj => by fin_cases j <;> simp_all,
      by simpa using hpq, ?_, fun w hw hwt => ?_, fun P hP => ?_⟩
    · rw [← image_image]; exact image_top_mem_collared hfp
    · rw [← image_image]; exact image_top_mem_collared hfq
    · simpa using (erase_image_top hip).symm
    · rcases exists_of_insert_image_top hne hwt with ⟨v, rfl, hv⟩ | ⟨τ, rfl, hτ, hsub⟩
      · simpa using (hiff v).1 ⟨fun hm => hw (mem_image_of_mem top hm), hv⟩
      · exact absurd (mem_faces_of_subset ((image_mem_faces_map hι).2 hτ) hsub hne) hb
    · rw [top_comp_mem_iff, top_comp_mem_iff]
      exact hP.mem_iff_notMem_of_eq_off hip hfp hiq hfq 3 (by simpa using hpq)
        fun j hj => by fin_cases j <;> simp_all

omit hι h in
/-- Two injective lists that match off one place have the same triangle there. -/
theorem erase_image_eq {α : Type*} [DecidableEq α] {v w : Fin 4 → α} (hv : Injective v)
    (hw : Injective w) (π : Equiv.Perm (Fin 4)) (i : Fin 4)
    (hoff : ∀ j, j ≠ i → w j = v (π j)) :
    (univ.image w).erase (w i) = (univ.image v).erase (v (π i)) := by
  rw [← Finset.image_erase hw, ← Finset.image_erase hv,
    show (univ : Finset (Fin 4)).erase (π i) = (univ.erase i).image π by
      rw [Finset.image_erase π.injective, image_univ_equiv],
    image_image]
  exact image_congr fun j hj => hoff j (mem_erase.1 hj).1

/-- The faces of a cell with a centre have two tetrahedra of opposite signs. -/
theorem hasOpposite_cell {a b c : U} (hT : IsTriple L a b c) (s : Bool) :
    ∀ (k : Fin 3) (i : Fin 4), ¬ (k = 0 ∧ i = 3) → HasOpposite L K ι
      ((univ.image (collarCell ι s k a b c)).erase (collarCell ι s k a b c i)) := by
  have i0 := fun {x y z} (hx : IsTriple L x y z) s k => collarCell_injective hι hx s k
  have e0 : ({b, c, a} : Finset U) = {a, b, c} := by ext x; simp; tauto
  intro k i
  match k, i with
  | 0, 0 =>
    intro _
    have e := erase_image_eq (i0 hT s 0) (i0 hT.swap12.swap23 s 0)
      (Equiv.swap 0 1 * Equiv.swap 1 2) 2
      (fun j hj => by
        fin_cases j <;> simp_all [collarCell, centre₃, Equiv.swap_apply_of_ne_of_ne])
    exact e ▸ hasOpposite_apex hι h hT.swap12.swap23 s
  | 0, 1 =>
    intro _
    have e := erase_image_eq (i0 hT s 0) (i0 hT.swap23 s 0) (Equiv.swap 1 2) 2
      (fun j hj => by
        fin_cases j <;>
          simp_all [collarCell, centre₃, Equiv.swap_apply_of_ne_of_ne, Finset.pair_comm c b])
    exact e ▸ hasOpposite_apex hι h hT.swap23 s
  | 0, 2 => exact fun _ => hasOpposite_apex hι h hT s
  | 0, 3 => exact fun hn => absurd ⟨rfl, rfl⟩ hn
  | 1, 0 =>
    intro _
    have e := erase_image_eq (i0 hT s 1) (i0 hT.swap12 s 1) (Equiv.swap 0 1) 1
      (fun j hj => by
        fin_cases j <;> simp_all [collarCell, centre₂, centre₃, Equiv.swap_apply_of_ne_of_ne,
          Finset.pair_comm b a, Finset.insert_comm b a])
    exact e ▸ hasOpposite_edge_apex hι h hT.swap12 s
  | 1, 1 => exact fun _ => hasOpposite_edge_apex hι h hT s
  | 1, 2 =>
    intro _
    have e := erase_image_eq (i0 hT s 1) (i0 hT s 0) 1 2
      (fun j hj => by fin_cases j <;> simp_all [collarCell])
    exact e ▸ hasOpposite_apex hι h hT s
  | 1, 3 => exact fun _ => hasOpposite_edge hι h hT s
  | 2, 0 =>
    intro _
    have e := erase_image_eq (i0 hT s 2) (i0 hT false 2) 1 0
      (fun j hj => by fin_cases j <;> simp_all [collarCell])
    exact e ▸ hasOpposite_centres hι h hT
  | 2, 1 =>
    intro _
    have e := erase_image_eq (i0 hT s 2) (i0 hT s 1) 1 1
      (fun j hj => by fin_cases j <;> simp_all [collarCell])
    exact e ▸ hasOpposite_edge_apex hι h hT s
  | 2, 2 => exact fun _ => hasOpposite_vertex_apex hι h hT s
  | 2, 3 => exact fun _ => hasOpposite_vertex_edge hι h hT s

/-- Every triangle off the bottom has two tetrahedra of opposite signs. -/
theorem hasOpposite_of_mem {t : Finset (CollarVertex U V)}
    (ht : t ∈ (collared L K (singleton : V → Finset V) ι).faces) (h3 : t.card = 3)
    (hB : t ∉ (L.map (bottom (V := V))).faces) : HasOpposite L K ι t := by
  by_cases hoff : ∃ x ∈ t, ∀ v, x ≠ top v
  swap
  · push Not at hoff
    obtain ⟨a, rfl⟩ : ∃ a : Finset V, t = a.image top := ⟨topPart t, Finset.ext fun x =>
      ⟨fun hx => by obtain ⟨v, rfl⟩ := hoff x hx; simpa using hx, fun hx => by
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
        simpa using hv⟩⟩
    rw [card_image_of_injective _ top_injective] at h3
    exact hasOpposite_top hι h (mem_of_image_top_mem ht) h3
  obtain ⟨s, k, a, b, c, hT, hsub⟩ := exists_collarCell hι h ht hoff
  have hinj := collarCell_injective hι hT s k
  obtain ⟨y, hy⟩ := card_eq_one.1 (show (univ.image (collarCell ι s k a b c) \ t).card = 1 by
    rw [card_sdiff_of_subset hsub, card_image_of_injective _ hinj, h3, card_univ,
      Fintype.card_fin])
  obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_sdiff.1 (hy ▸ mem_singleton_self y :
    y ∈ univ.image (collarCell ι s k a b c) \ t)).1
  obtain rfl : t = (univ.image (collarCell ι s k a b c)).erase (collarCell ι s k a b c i) := by
    rw [← Finset.sdiff_singleton_eq_erase, ← hy]
    exact (Finset.sdiff_sdiff_eq_self hsub).symm
  refine hasOpposite_cell hι h hT s k i ?_
  rintro ⟨rfl, rfl⟩
  cases s
  · refine hB (mem_faces_map.2 ⟨{a, b, c}, hT.2.2.2, ?_⟩)
    rw [← Finset.image_erase (collarCell_injective hι hT false 0)]
    ext x; simp [collarCell, sideVertex, Fin.exists_fin_succ, eq_comm]
  · obtain ⟨x, hx, hxv⟩ := hoff
    simp [collarCell, sideVertex, image_univ_vec4, centre₃] at hx
    rcases hx.2 with rfl | rfl | rfl | rfl
    all_goals first | exact hxv _ rfl | exact hx.1 rfl

/-- The only further vertex over a triangle of the bottom is its centre. -/
theorem apex_bottom (ht : IsTriple L a b c) (x : CollarVertex U V) :
    (x ∉ ({a, b, c} : Finset U).image bottom ∧ insert x (({a, b, c} : Finset U).image bottom) ∈
        (collared L K (singleton : V → Finset V) ι).faces) ↔ x = centre₃ a b c := by
  constructor
  · rintro ⟨hx, hxt⟩
    rcases x with v | u | σ
    · obtain ⟨-, -, ⟨h', -⟩ | ⟨-, hB, -, -⟩⟩ := mem_collared.1 hxt
      · exact absurd (h' ▸ (by simp : a ∈ bottomPart (insert (top v)
          (({a, b, c} : Finset U).image (bottom (V := V)))))) (Finset.notMem_empty a)
      · rcases hB with hB | ⟨hB, -⟩
        · exact absurd (hB ▸ (by simp : a ∈ bottomPart (insert (top v)
            (({a, b, c} : Finset U).image (bottom (V := V)))))) (Finset.notMem_empty a)
        · exact absurd ⟨v, by simp⟩ hB
    · rw [← image_insert] at hxt
      rcases eq_image_of_forall_not_centre hxt (by simp) with ⟨w, -, e⟩ | ⟨σ, hσ, e⟩
      · have hm : bottom u ∈ w.image (top (U := U)) := e ▸ by simp
        simp at hm
      · obtain rfl := Finset.image_injective bottom_injective e
        have hu : u ∉ ({a, b, c} : Finset U) := by simpa using hx
        have := boundary_card_le hι h hσ
        rw [card_insert_of_notMem hu, ht.card] at this
        omega
    · obtain ⟨hL, hcomp⟩ := (mem_collared_iff_of_centre hι h (mem_insert_self _ _)).1 hxt
      have hsub : ({a, b, c} : Finset U) ⊆ σ.1 := fun u hu =>
        hcomp _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_image_of_mem bottom hu))
      obtain ⟨σ, hne⟩ := σ
      obtain rfl := eq_of_subset_of_card_le hsub
        (ht.card ▸ boundary_card_le hι h (hL _ (mem_insert_self _ _)))
      rfl
  · rintro rfl
    refine ⟨by simp [centre₃], ?_⟩
    convert collarCell_mem hι h ht false 0 using 1
    ext x; simp [collarCell, sideVertex, Fin.exists_fin_succ, eq_comm]; tauto

end Triangles

end PreAbstractSimplicialComplex
