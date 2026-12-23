/-
The orbifold groups over spherical triangles off the exceptional list.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.Relators
import Canon.Lemmas.NormalSurfaces.SeifertClass.SphericalTriangle
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The orbifold groups over spherical triangles

Over the sphere with cone points of orders `2`, `3`, `n` for `n` three, four or five the orbifold
group has `12`, `24` or `60` elements and trivial centre: it has no more by the bound for such a
pair of generators, and permutations of four or five points realise as many.

## Main results

* `NormalSurfaces.SeifertClass.sphericalTriangle_facts`: finite, of that order, centre trivial.
-/

open Equiv Subgroup

namespace NormalSurfaces.SeifertClass

/-- A group no larger than a list on which a homomorphism is injective has the order of the list,
and its centre is trivial when only one element of the target commutes with the images of the
generators. -/
theorem card_and_center_of_list {G P : Type*} [Group G] [Group P] (φ : G →* P) {x y : G}
    (hgen : closure {x, y} = ⊤) {N : ℕ}
    (hbound : Finite (closure {x, y}) ∧ Nat.card (closure {x, y}) ≤ N) (L : List G)
    (hlen : L.length = N) (hL : (L.map φ).Nodup)
    (hc : ∀ p, p * φ x = φ x * p → p * φ y = φ y * p → p = 1) :
    Finite G ∧ Nat.card G = N ∧ ∀ z ∈ center G, z = 1 := by
  classical
  rw [hgen, Subgroup.card_top] at hbound
  obtain ⟨hfin', hle⟩ := hbound
  have hfin : Finite G := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
  have := Fintype.ofFinite G
  have hcard : L.toFinset.card = N := by rw [List.toFinset_card_of_nodup hL.of_map, hlen]
  have hall : L.toFinset = Finset.univ := Finset.eq_univ_of_card _
    (le_antisymm (Finset.card_le_univ _) (by rw [hcard, ← Nat.card_eq_fintype_card]; exact hle))
  have hinj : Function.Injective φ := fun a b e =>
    List.inj_on_of_nodup_map hL (List.mem_toFinset.1 (hall ▸ Finset.mem_univ a))
      (List.mem_toFinset.1 (hall ▸ Finset.mem_univ b)) e
  refine ⟨hfin, ?_, fun z hz => hinj ?_⟩
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hall, hcard]
  · rw [map_one]
    exact hc _ (by rw [← map_mul, ← map_mul, (mem_center_iff.1 hz x)])
      (by rw [← map_mul, ← map_mul, (mem_center_iff.1 hz y)])

/-- The twelve products of a tetrahedral pair moved by representatives of cosets. -/
def cosetList {G : Type*} [Monoid G] (u y : G) (t : List G) : List G :=
  t.flatMap fun s => ([1, y, y * y] ++
    [1, y, y * y].flatMap fun a => [1, y, y * y].map fun b => a * u * b).map (· * s)

/-- A homomorphism carries the list to the list. -/
theorem map_cosetList {G P : Type*} [Group G] [Group P] (φ : G →* P) (u y : G) (t : List G) :
    (cosetList u y t).map φ = cosetList (φ u) (φ y) (t.map φ) := by
  simp [cosetList, List.map_flatMap, List.flatMap_map, map_mul]

/-- A group on two such generators with a homomorphism onto the permutations. -/
theorem card_and_center_of_triangle {G : Type*} [Group G] {x y : G} (hgen : closure {x, y} = ⊤)
    (hx : x * x = 1) (hy : y * y * y = 1) {n : ℕ} (h : (x * y) ^ n = 1)
    (hφ : ∀ {P : Type} [Group P] (X Y : P), X * X = 1 → Y * Y * Y = 1 → (X * Y) ^ n = 1 →
      ∃ φ : G →* P, φ x = X ∧ φ y = Y) (hn : n = 3 ∨ n = 4 ∨ n = 5) :
    Finite G ∧ Nat.card G * (6 - n) = 12 * n ∧ ∀ z ∈ center G, z = 1 := by
  have hbound := finite_closure_pair_of_triangle hn (by rwa [pow_two]) (by rwa [pow_three']) h
  rcases hn with rfl | rfl | rfl
  · obtain ⟨φ, hX, hY⟩ := hφ (swap (0 : Fin 4) 1 * swap 2 3) (swap 0 1 * swap 1 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨h₁, h₂, h₃⟩ := card_and_center_of_list φ hgen hbound
      (cosetList x y [1]) rfl
      (by simp only [map_cosetList, List.map_cons, List.map_nil, map_one, hX, hY]; decide +kernel)
      (by rw [hX, hY]; decide +kernel)
    exact ⟨h₁, by rw [h₂]; decide, h₃⟩
  · obtain ⟨φ, hX, hY⟩ := hφ (swap (0 : Fin 4) 1) (swap 1 2 * swap 2 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨h₁, h₂, h₃⟩ := card_and_center_of_list φ hgen hbound
      (cosetList (x * y * x * y) y [1, x]) rfl
      (by simp only [map_cosetList, List.map_cons, List.map_nil, map_one, map_mul, hX, hY]
          decide +kernel)
      (by rw [hX, hY]; decide +kernel)
    exact ⟨h₁, by rw [h₂]; decide, h₃⟩
  · obtain ⟨φ, hX, hY⟩ := hφ (swap (0 : Fin 5) 1 * swap 2 3) (swap 0 2 * swap 2 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨h₁, h₂, h₃⟩ := card_and_center_of_list φ hgen hbound
      (cosetList (x * y * x * y⁻¹ * x) y ((List.range 5).map fun i => (x * y) ^ i)) rfl
      (by simp only [map_cosetList, List.map_map, Function.comp_def, map_pow, map_mul, map_inv,
            hX, hY]
          decide +kernel)
      (by rw [hX, hY]; decide +kernel)
    exact ⟨h₁, by rw [h₂]; decide, h₃⟩

/-- The relator of the sphere with three cone points. -/
theorem lift_baseWord_sphere_three {H : Type*} [Group H] (f : Gen true 0 3 → H) :
    FreeGroup.lift f (baseWord true 0 3) = f (cone 0) * f (cone 1) * f (cone 2) := by
  simp [baseWord, surfaceWord, List.finRange_succ, mul_assoc]

/-- The facts, given the places of the three cones and the cyclic order at them. -/
theorem sphericalTriangle_facts_of_places {α : Fin 3 → ℕ} {n : ℕ} (hn : n = 3 ∨ n = 4 ∨ n = 5)
    {i j k a b : Fin 3} (hcover : ∀ t, t = i ∨ t = j ∨ t = k) (hij : j ≠ i) (hki : k ≠ i)
    (hkj : k ≠ j) (hab : a = i ∧ b = j ∨ a = j ∧ b = i) (hi : α i = 2) (hj : α j = 3)
    (hk : α k = n)
    (hrot : ∀ {P : Type} [Group P] (f : Fin 3 → P), f 0 * f 1 * f 2 = 1 ↔ f a * f b * f k = 1) :
    Finite (OrbifoldGroup true 0 α) ∧ Nat.card (OrbifoldGroup true 0 α) * (6 - n) = 12 * n ∧
      ∀ z ∈ center (OrbifoldGroup true 0 α), z = 1 := by
  set Q := OrbifoldGroup true 0 α
  let c : Fin 3 → Q := fun t => PresentedGroup.of (cone t)
  have hrel : c a * c b * c k = 1 := (hrot c).1 <| by
    have h := PresentedGroup.one_of_mem (rels := orbifoldRels true 0 α) (Set.mem_insert _ _)
    rw [show PresentedGroup.mk (orbifoldRels true 0 α) = FreeGroup.lift PresentedGroup.of from
      FreeGroup.ext_hom _ _ fun a => by simp [PresentedGroup.of], lift_baseWord_sphere_three] at h
    exact h
  have hpow : ∀ t, c t ^ α t = 1 := fun t =>
    PresentedGroup.one_of_mem (rels := orbifoldRels true 0 α) (Set.mem_insert_of_mem _ ⟨t, rfl⟩)
  have hswap : ∀ {P : Type} [Group P] (f : Fin 3 → P) (m : ℕ),
      (f i * f j) ^ m = 1 ↔ (f a * f b) ^ m = 1 := fun f m => by
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
    · rw [show f i * f j = f i * (f j * f i) * (f i)⁻¹ by simp [mul_assoc], conj_pow,
      conj_eq_one_iff]
  have hgen : closure {c i, c j} = ⊤ := by
    have hci : c i ∈ closure {c i, c j} := subset_closure (by simp)
    have hcj : c j ∈ closure {c i, c j} := subset_closure (by simp)
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, closure_le]
    rintro _ ⟨t | ⟨t, -⟩, rfl⟩
    · rcases hcover t with rfl | rfl | rfl
      · exact hci
      · exact hcj
      · show c t ∈ closure {c i, c j}
        rw [eq_inv_of_mul_eq_one_right hrel]
        rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
        · exact inv_mem (mul_mem hci hcj)
        · exact inv_mem (mul_mem hcj hci)
    · exact t.elim0
  have hi' := hi ▸ hpow i
  have hj' := hj ▸ hpow j
  refine card_and_center_of_triangle hgen (by rwa [← pow_two]) (by rwa [← pow_three']) (n := n)
    ((hswap c n).2 (by rw [eq_inv_of_mul_eq_one_left hrel, inv_pow, ← hk, hpow, inv_one]))
    (fun {P} _ X Y hX hY hXY => ?_) hn
  let F : Fin 3 → P := fun t => if t = i then X else Y
  let f : Fin 3 → P := fun t => if t = k then (F a * F b)⁻¹ else F t
  have hF : F a * F b = f a * f b := by
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [f, ha, hb, hki.symm, hkj.symm]
  refine ⟨PresentedGroup.toGroup (rels := orbifoldRels true 0 α)
    (f := Sum.elim f fun p => p.1.elim0) ?_, ?_, ?_⟩
  · rintro w (rfl | ⟨t, rfl⟩)
    · rw [lift_baseWord_sphere_three]
      refine (hrot f).2 ?_
      rw [← hF]
      simp [f]
    · simp only [coneWord, map_pow, FreeGroup.lift_apply_of, Sum.elim_inl]
      rcases hcover t with rfl | rfl | rfl
      · simp [f, F, hki.symm, hi, pow_two, hX]
      · simp [f, F, hkj.symm, hij, hj, pow_three', hY]
      · rw [show f t = (F a * F b)⁻¹ from if_pos rfl, hk, inv_pow, (hswap F n).1 ?_, inv_one]
        simp [F, hij, hXY]
  · exact (PresentedGroup.toGroup.of _).trans (by simp [f, F, hki.symm])
  · exact (PresentedGroup.toGroup.of _).trans (by simp [f, F, hkj.symm, hij])

/-- **The orbifold group over a spherical triangle**: its order and its centre. -/
theorem sphericalTriangle_facts {α : Fin 3 → ℕ} {n : ℕ} (hn : n = 3 ∨ n = 4 ∨ n = 5)
    (hα : Finset.univ.val.map α = {2, 3, n}) :
    Finite (OrbifoldGroup true 0 α) ∧ Nat.card (OrbifoldGroup true 0 α) * (6 - n) = 12 * n ∧
      ∀ z ∈ center (OrbifoldGroup true 0 α), z = 1 := by
  have hp : [α 0, α 1, α 2].Perm [2, 3, n] := Multiset.coe_eq_coe.1 hα
  have h01 : ∀ {P : Type} [Group P] (f : Fin 3 → P),
      f 0 * f 1 * f 2 = 1 ↔ f 1 * f 2 * f 0 = 1 := fun f => by
    rw [mul_assoc, mul_eq_one_comm]
  have h02 : ∀ {P : Type} [Group P] (f : Fin 3 → P),
      f 0 * f 1 * f 2 = 1 ↔ f 2 * f 0 * f 1 = 1 := fun f => by
    rw [mul_eq_one_comm, ← mul_assoc]
  rw [← List.mem_permutations] at hp
  simp [List.permutations, List.permutationsAux, List.permutationsAux.rec,
    List.permutationsAux2] at hp
  rcases hp with h | h | h | h | h | h <;> obtain ⟨h0, h1, h2⟩ := h
  all_goals first
    | exact sphericalTriangle_facts_of_places (i := 0) (j := 1) (k := 2) (a := 0) (b := 1) hn
        (by decide) (by decide) (by decide) (by decide) (by decide) h0 h1 h2 fun f => Iff.rfl
    | exact sphericalTriangle_facts_of_places (i := 0) (j := 2) (k := 1) (a := 2) (b := 0) hn
        (by decide) (by decide) (by decide) (by decide) (by decide) h0 h2 h1 h02
    | exact sphericalTriangle_facts_of_places (i := 1) (j := 2) (k := 0) (a := 1) (b := 2) hn
        (by decide) (by decide) (by decide) (by decide) (by decide) h1 h2 h0 h01
    | exact sphericalTriangle_facts_of_places (i := 1) (j := 0) (k := 2) (a := 0) (b := 1) hn
        (by decide) (by decide) (by decide) (by decide) (by decide) h1 h0 h2 fun f => Iff.rfl
    | exact sphericalTriangle_facts_of_places (i := 2) (j := 0) (k := 1) (a := 2) (b := 0) hn
        (by decide) (by decide) (by decide) (by decide) (by decide) h2 h0 h1 h02
    | exact sphericalTriangle_facts_of_places (i := 2) (j := 1) (k := 0) (a := 1) (b := 2) hn
        (by decide) (by decide) (by decide) (by decide) (by decide) h2 h1 h0 h01

end NormalSurfaces.SeifertClass
