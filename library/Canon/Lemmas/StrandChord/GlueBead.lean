/-
Gluing strands end to end: factors on the two strands of a cap or of a cup.
-/
import Canon.Lemmas.StrandChord.GlueCabling
import Canon.Lemmas.StrandChord.GlueCap
import Canon.Lemmas.StrandChord.GluePush
import Canon.Lemmas.StrandChord.GlueSlide
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# Gluing strands: beads at caps and cups

Under a gluing of strands end to end in which the strands `u` and `y` form a cap, an upper
factor that lives on these two strands is glued to a block on one strand, in the middle of the
glued strand.  So it may be replaced by any other upper factor on the strands `u` and `y` that
the cap alone glues to the same element (`ChordAlgebra.glue_mul_of_isCap`).  In particular an
element `G` on two strands, placed on `u` and `y`, may be replaced by the element `capGlue G` on
one strand, the two strands of `G` joined by a cap, placed on `u`
(`ChordAlgebra.glue_pull_pairOn_mul_of_isCap`): a bead on the strand `u`.  The same holds for
lower factors and cups, with the same bead (`ChordAlgebra.glue_mul_pull_pairOn_of_isCup`), since
the two strands of `G` joined by a cup give the same element on one strand
(`ChordAlgebra.cupGlue_eq_capGlue`).

The two rules for a cap, for upper factors cabled along its strands and for upper factors placed
on its strands, are collected in `ChordAlgebra.HasCap`, a property of a linear map on the algebra
of chord diagrams; `ChordAlgebra.HasCup` is its mirror image.  A linear map that factors through
a gluing with a cap, or a cup, on two strands has the property (`ChordAlgebra.hasCap_comp_glue`,
`ChordAlgebra.hasCup_comp_glue`).

On formal sums the rules hold term by term.  There the beads of a product are the product of the
beads in the other order (`CompletedChordAlgebra.capGlue_mul`), so the beads of a unit and of
its inverse are inverse to each other (`CompletedChordAlgebra.capGlue_mul_capGlue_inv`), and
the term of each degree, followed by a linear map with a cap, is a linear map on the formal sums
with a cap (`CompletedChordAlgebra.hasCap_comp_component`).
-/

namespace StrandChord

open Diagram

section Maps

variable {ι κ : Type*} [DecidableEq ι]

/-- The strand `u` lies over the strand `0` and the strand `y` over the strand `1`. -/
def pairOn (u y : ι) : ι → Option (Fin 2) := fun a =>
  if a = u then some 0 else if a = y then some 1 else none

/-- The strand `u` lies over the one strand. -/
def beadOn (u : ι) : ι → Option (Fin 1) := fun a => if a = u then some 0 else none

/-- The gluing that joins the tops of `u` and `y` by a cap and leaves the other strands alone:
`y`, turned, becomes the second piece of `u`. -/
def capAt (u y : ι) : ι → ι × ℕ := fun a => if a = y then (u, 1) else (a, 0)

/-- The gluing that joins the bottoms of `y` and `u` by a cup and leaves the other strands
alone: `y`, turned, becomes the first piece of `u`. -/
def cupAt (u y : ι) : ι → ι × ℕ := fun a =>
  if a = y then (u, 0) else if a = u then (u, 1) else (a, 0)

/-- Only the strand `y` is turned. -/
def turnAt (y : ι) : ι → Bool := fun a => decide (a = y)

omit [DecidableEq ι] in
/-- The two strands of a cap are different. -/
theorem Diagram.IsCap.ne {p : ι → κ × ℕ} {r : ι → Bool} {u y : ι} (hc : IsCap p r u y) :
    u ≠ y := by
  rintro rfl
  exact lt_irrefl _ hc.snd_lt

omit [DecidableEq ι] in
/-- The two strands of a cup are different. -/
theorem Diagram.IsCup.ne {p : ι → κ × ℕ} {r : ι → Bool} {u y : ι} (hc : IsCup p r u y) :
    u ≠ y := by
  rintro rfl
  exact lt_irrefl _ hc.snd_lt

/-- The gluing `capAt u y` is one-to-one. -/
theorem capAt_injective (u y : ι) : Function.Injective (capAt u y) := by
  intro a b h
  unfold capAt at h
  split_ifs at h with ha hb hb
  · rw [ha, hb]
  · exact absurd (Prod.mk.inj h).2 (by omega)
  · exact absurd (Prod.mk.inj h).2 (by omega)
  · exact (Prod.mk.inj h).1

/-- The gluing `cupAt u y` is one-to-one. -/
theorem cupAt_injective {u y : ι} (huy : u ≠ y) : Function.Injective (cupAt u y) := by
  intro a b h
  unfold cupAt at h
  by_cases ha : a = y <;> by_cases hb : b = y <;> by_cases ha' : a = u <;>
    by_cases hb' : b = u <;> simp_all [Prod.ext_iff]

/-- The gluing of the two strands of an element by a cap is one-to-one. -/
theorem capGlue_injective : Function.Injective ![((0 : Fin 1), 0), (0, 1)] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

/-- The gluing of the two strands of an element by a cup is one-to-one. -/
theorem cupGlue_injective : Function.Injective ![((0 : Fin 1), 1), (0, 0)] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

/-- In the gluing of the two strands of an element by a cap, the two strands form a cap. -/
theorem isCap_capGlue : IsCap ![((0 : Fin 1), 0), (0, 1)] ![false, true] (0 : Fin 2) 1 where
  fst_eq := rfl
  snd_lt := Nat.zero_lt_one
  up := rfl
  down := rfl
  between a := by fin_cases a <;> simp

end Maps

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The two strands of an element joined by a cap: the second strand, turned, is glued on top of
the first. -/
noncomputable def capGlue : ChordAlgebra R (Fin 2) →ₗ[R] ChordAlgebra R (Fin 1) :=
  glue R ![((0 : Fin 1), 0), (0, 1)] ![false, true]

/-- The two strands of an element joined by a cup: the second strand, turned, is glued below
the first. -/
noncomputable def cupGlue : ChordAlgebra R (Fin 2) →ₗ[R] ChordAlgebra R (Fin 1) :=
  glue R ![((0 : Fin 1), 1), (0, 0)] ![false, true]

variable {R}

section Cap

variable [Fintype ι]

/-- Every element of the algebra of chord diagrams commutes with the elements supported on one
strand. -/
theorem commute_of_mem_supportedOn_singleton (u : ι) (X : ChordAlgebra R ι)
    {B : ChordAlgebra R ι} (hB : B ∈ supportedOn R {u}) : Commute X B := by
  have e : {a : ι | some a = some u} = {u} := by
    ext a
    simp
  have h := commute_pull_of_mem_supportedOn (some : ι → Option ι) u X (B := B)
    (by rw [e]; exact hB)
  rwa [pull_some] at h

omit [Fintype ι] in
/-- A gluing with a cap on `u` and `y` is the gluing of the cap followed by itself. -/
theorem glue_glue_capAt {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {u y : ι}
    (hc : IsCap p r u y) (x : ChordAlgebra R ι) :
    glue R p r (glue R (capAt u y) (turnAt y) x) = glue R p r x := by
  refine glue_glue R (capAt_injective u y) hp (turnAt y) r hp ?_ ?_ ?_ x
  · intro a
    unfold capAt
    split_ifs with ha
    · rw [ha, hc.fst_eq]
    · rfl
  · intro a b hab hlt
    unfold capAt
    by_cases ha : a = y
    · by_cases hb : b = y
      · rw [ha, hb] at hlt
        exact absurd hlt (lt_irrefl _)
      · rw [if_pos ha, if_neg hb]
        rw [ha] at hlt
        exact Or.inl (hc.snd_lt.trans hlt)
    · by_cases hb : b = y
      · rw [if_neg ha, if_pos hb]
        rw [hb] at hab hlt
        rcases hc.between a (hab.trans hc.fst_eq) with h | h
        · rcases h.lt_or_eq with h | h
          · exact Or.inl h
          · have hau : a = u := hp (Prod.ext (hab.trans hc.fst_eq) h)
            refine Or.inr ⟨hau, ?_⟩
            show if r a = true then 1 < 0 else 0 < 1
            rw [hau, hc.up]
            simp
        · exact absurd hlt (not_lt.mpr h)
      · rw [if_neg ha, if_neg hb]
        exact Or.inl hlt
  · intro a
    unfold capAt turnAt
    by_cases ha : a = y
    · rw [if_pos ha, ha, hc.down, hc.up]
      simp
    · rw [if_neg ha]
      simp [ha]

/-- Under the gluing of the cap on `u` and `y` alone, an upper factor supported on these two
strands comes out as a lower factor. -/
theorem glue_capAt_mul {u y : ι} (huy : u ≠ y) {T : ChordAlgebra R ι}
    (hT : T ∈ supportedOn R {u, y}) (X : ChordAlgebra R ι) :
    glue R (capAt u y) (turnAt y) (T * X) =
      glue R (capAt u y) (turnAt y) X * glue R (capAt u y) (turnAt y) T := by
  refine glue_mul_of_cable_first (capAt_injective u y) (C := {u}) (S := {u, y}) (U := Set.univ)
    ?_ ?_ ?_ ?_ hT (supportedOn_mono (Set.subset_union_right) (mem_supportedOn_univ _))
    (fun B hB => commute_of_mem_supportedOn_singleton u X hB)
  · rintro c rfl
    refine ⟨by simp [turnAt, huy], fun a ha h => ?_⟩
    unfold capAt at h ⊢
    rw [if_neg huy] at h ⊢
    split_ifs at h ⊢ with hay
    · exact Nat.zero_lt_one
    · exact absurd h ha
  · rintro s (rfl | rfl)
    · exact ⟨s, rfl, rfl⟩
    · exact ⟨u, rfl, by simp [capAt, huy]⟩
  · rintro s (rfl | rfl) hs a - ha has h
    · exact absurd rfl hs
    · unfold capAt at h
      rw [if_pos rfl, if_neg has] at h
      exact absurd h ha
  · rintro s (rfl | rfl) hs -
    · exact absurd rfl hs
    · simp [turnAt]

/-- **Upper factors on the two strands of a cap.**  Under a gluing in which the strands `u` and
`y` form a cap, an upper factor supported on `u` and `y` may be replaced by any other such
factor that the cap alone glues to the same element. -/
theorem glue_mul_of_isCap {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {u y : ι}
    (hc : IsCap p r u y) {T T' : ChordAlgebra R ι} (hT : T ∈ supportedOn R {u, y})
    (hT' : T' ∈ supportedOn R {u, y})
    (h : glue R (capAt u y) (turnAt y) T = glue R (capAt u y) (turnAt y) T')
    (X : ChordAlgebra R ι) : glue R p r (T * X) = glue R p r (T' * X) := by
  rw [← glue_glue_capAt hp hc (T * X), ← glue_glue_capAt hp hc (T' * X),
    glue_capAt_mul hc.ne hT, glue_capAt_mul hc.ne hT', h]

/-- An element on two strands placed on `u` and `y` is supported on these strands. -/
theorem pull_pairOn_mem_supportedOn (u y : ι) (G : ChordAlgebra R (Fin 2)) :
    pull R (pairOn u y) G ∈ supportedOn R {u, y} := by
  refine supportedOn_mono (fun a ha => ?_) (pull_mem_supportedOn (pairOn u y) G)
  by_contra h
  apply ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  simp [pairOn, h.1, h.2]

/-- An element on one strand placed on `u` is supported on `u`. -/
theorem pull_beadOn_mem_supportedOn (u : ι) (b : ChordAlgebra R (Fin 1)) :
    pull R (beadOn u) b ∈ supportedOn R {u} := by
  refine supportedOn_mono (fun a ha => ?_) (pull_mem_supportedOn (beadOn u) b)
  by_contra h
  apply ha
  simp only [Set.mem_singleton_iff] at h
  simp [beadOn, h]

/-- The gluing of the cap on `u` and `y` sends an element on two strands placed on `u` and `y`
to its bead on `u`. -/
theorem glue_capAt_pull_pairOn {u y : ι} (huy : u ≠ y) (G : ChordAlgebra R (Fin 2)) :
    glue R (capAt u y) (turnAt y) (pull R (pairOn u y) G) =
      pull R (beadOn u) (capGlue R G) := by
  refine (pull_glue R (p := ![((0 : Fin 1), 0), (0, 1)]) (r := ![false, true])
    capGlue_injective (capAt_injective u y) ?_ ?_ G).symm
  · intro a s hs
    unfold pairOn at hs
    split_ifs at hs with h1 h2
    · obtain rfl := Option.some.inj hs
      subst h1
      simp [capAt, turnAt, beadOn, huy]
    · obtain rfl := Option.some.inj hs
      subst h2
      simp [capAt, turnAt, beadOn]
  · intro s k hk
    unfold beadOn at hk
    split_ifs at hk with h1
    subst h1
    fin_cases s
    · exact ⟨k, by simp [pairOn], by simp [capAt, huy]⟩
    · exact ⟨y, by simp [pairOn, huy.symm], by simp [capAt]⟩

/-- The gluing of the cap on `u` and `y` does not change an element on one strand placed on
`u`. -/
theorem glue_capAt_pull_beadOn {u y : ι} (huy : u ≠ y) (b : ChordAlgebra R (Fin 1)) :
    glue R (capAt u y) (turnAt y) (pull R (beadOn u) b) = pull R (beadOn u) b := by
  have h := pull_glue R (p := fun s : Fin 1 => (s, 0)) (r := fun _ => false)
    (p' := capAt u y) (r' := turnAt y) (f := beadOn u) (g := beadOn u)
    (fun a b h => (Prod.mk.inj h).1) (capAt_injective u y) ?_ ?_ b
  · rw [← h, glue_self]
  · intro a s hs
    unfold beadOn at hs
    split_ifs at hs with h1
    subst h1
    obtain rfl := Option.some.inj hs
    simp [capAt, turnAt, beadOn, huy]
  · intro s k hk
    unfold beadOn at hk
    split_ifs at hk with h1
    subst h1
    exact ⟨k, by simp [beadOn, Subsingleton.elim s 0], by simp [capAt, huy]⟩

/-- **The bead of a cap.**  Under a gluing in which the strands `u` and `y` form a cap, an upper
factor `G` on two strands, placed on `u` and `y`, may be replaced by the element on one strand
that the cap makes of `G`, placed on `u`. -/
theorem glue_pull_pairOn_mul_of_isCap {p : ι → κ × ℕ} (hp : Function.Injective p)
    {r : ι → Bool} {u y : ι} (hc : IsCap p r u y) (G : ChordAlgebra R (Fin 2))
    (X : ChordAlgebra R ι) :
    glue R p r (pull R (pairOn u y) G * X) =
      glue R p r (pull R (beadOn u) (capGlue R G) * X) :=
  glue_mul_of_isCap hp hc (pull_pairOn_mem_supportedOn u y G)
    (supportedOn_mono (Set.singleton_subset_iff.mpr (Set.mem_insert u {y}))
      (pull_beadOn_mem_supportedOn u _))
    ((glue_capAt_pull_pairOn hc.ne G).trans (glue_capAt_pull_beadOn hc.ne _).symm) X

end Cap

section Cup

variable [Fintype ι]

omit [Fintype ι] in
/-- A gluing with a cup on `u` and `y` is the gluing of the cup followed by itself. -/
theorem glue_glue_cupAt {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {u y : ι}
    (hc : IsCup p r u y) (x : ChordAlgebra R ι) :
    glue R p r (glue R (cupAt u y) (turnAt y) x) = glue R p r x := by
  have huy := hc.ne
  refine glue_glue R (cupAt_injective huy) hp (turnAt y) r hp ?_ ?_ ?_ x
  · intro a
    unfold cupAt
    split_ifs with ha ha'
    · rw [ha, hc.fst_eq]
    · rw [ha']
    · rfl
  · intro a b hab hlt
    unfold cupAt
    by_cases ha : a = y
    · subst ha
      by_cases hb : b = a
      · rw [hb] at hlt
        exact absurd hlt (lt_irrefl _)
      · rw [if_pos rfl, if_neg hb]
        by_cases hbu : b = u
        · rw [if_pos hbu]
          refine Or.inr ⟨rfl, ?_⟩
          show if r u = true then 1 < 0 else 0 < 1
          rw [hc.up]
          simp
        · rw [if_neg hbu]
          rcases hc.between b (hab.symm.trans hc.fst_eq) with h | h
          · exact absurd hlt (not_lt.mpr h)
          · rcases h.lt_or_eq with h | h
            · exact Or.inl h
            · exact absurd (hp (Prod.ext (hab.symm.trans hc.fst_eq) h.symm)) hbu
    · rw [if_neg ha]
      by_cases hau : a = u
      · subst hau
        rw [if_pos rfl]
        by_cases hb : b = y
        · rw [hb] at hlt
          exact absurd hlt (not_lt.mpr hc.snd_lt.le)
        · rw [if_neg hb]
          by_cases hba : b = a
          · rw [hba] at hlt
            exact absurd hlt (lt_irrefl _)
          · rw [if_neg hba]
            exact Or.inl hlt
      · rw [if_neg hau]
        by_cases hb : b = y
        · rw [if_pos hb]
          rw [hb] at hlt
          exact Or.inl (hlt.trans hc.snd_lt)
        · rw [if_neg hb]
          by_cases hbu : b = u
          · rw [if_pos hbu]
            rw [hbu] at hlt
            exact Or.inl hlt
          · rw [if_neg hbu]
            exact Or.inl hlt
  · intro a
    unfold cupAt turnAt
    by_cases ha : a = y
    · rw [if_pos ha, ha, hc.down, hc.up]
      simp
    · rw [if_neg ha]
      by_cases hau : a = u
      · rw [if_pos hau]
        simp [hau, huy]
      · rw [if_neg hau]
        simp [ha]

/-- Under the gluing of the cup on `u` and `y` alone, a lower factor supported on these two
strands comes out as an upper factor. -/
theorem glue_cupAt_mul {u y : ι} (huy : u ≠ y) {T : ChordAlgebra R ι}
    (hT : T ∈ supportedOn R {u, y}) (X : ChordAlgebra R ι) :
    glue R (cupAt u y) (turnAt y) (X * T) =
      glue R (cupAt u y) (turnAt y) T * glue R (cupAt u y) (turnAt y) X := by
  refine glue_mul_of_cable_last (cupAt_injective huy) (C := {u}) (S := {u, y}) (U := Set.univ)
    ?_ ?_ ?_ ?_ hT (supportedOn_mono (Set.subset_union_right) (mem_supportedOn_univ _))
    (fun B hB => commute_of_mem_supportedOn_singleton u X hB)
  · rintro c rfl
    refine ⟨by simp [turnAt, huy], fun a ha h => ?_⟩
    unfold cupAt at h ⊢
    rw [if_neg huy, if_pos rfl] at h ⊢
    rw [if_neg ha] at h ⊢
    split_ifs at h ⊢ with hay
    · exact Nat.zero_lt_one
    · exact absurd h ha
  · rintro s (rfl | rfl)
    · exact ⟨s, rfl, rfl⟩
    · exact ⟨u, rfl, by simp [cupAt, huy]⟩
  · rintro s (rfl | rfl) hs a - ha has h
    · exact absurd rfl hs
    · unfold cupAt at h
      rw [if_pos rfl, if_neg has] at h
      split_ifs at h with hau
      · exact absurd hau ha
      · exact absurd h ha
  · rintro s (rfl | rfl) hs -
    · exact absurd rfl hs
    · simp [turnAt]

/-- **Lower factors on the two strands of a cup.**  Under a gluing in which the strands `u` and
`y` form a cup, a lower factor supported on `u` and `y` may be replaced by any other such factor
that the cup alone glues to the same element. -/
theorem glue_mul_of_isCup {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {u y : ι}
    (hc : IsCup p r u y) {T T' : ChordAlgebra R ι} (hT : T ∈ supportedOn R {u, y})
    (hT' : T' ∈ supportedOn R {u, y})
    (h : glue R (cupAt u y) (turnAt y) T = glue R (cupAt u y) (turnAt y) T')
    (X : ChordAlgebra R ι) : glue R p r (X * T) = glue R p r (X * T') := by
  rw [← glue_glue_cupAt hp hc (X * T), ← glue_glue_cupAt hp hc (X * T'),
    glue_cupAt_mul hc.ne hT, glue_cupAt_mul hc.ne hT', h]

/-- The gluing of the cup on `u` and `y` sends an element on two strands placed on `u` and `y`
to the element on one strand that the cup makes of it, placed on `u`. -/
theorem glue_cupAt_pull_pairOn {u y : ι} (huy : u ≠ y) (G : ChordAlgebra R (Fin 2)) :
    glue R (cupAt u y) (turnAt y) (pull R (pairOn u y) G) =
      pull R (beadOn u) (cupGlue R G) := by
  refine (pull_glue R (p := ![((0 : Fin 1), 1), (0, 0)]) (r := ![false, true])
    cupGlue_injective (cupAt_injective huy) ?_ ?_ G).symm
  · intro a s hs
    unfold pairOn at hs
    split_ifs at hs with h1 h2
    · obtain rfl := Option.some.inj hs
      subst h1
      simp [cupAt, turnAt, beadOn, huy]
    · obtain rfl := Option.some.inj hs
      subst h2
      simp [cupAt, turnAt, beadOn]
  · intro s k hk
    unfold beadOn at hk
    split_ifs at hk with h1
    subst h1
    fin_cases s
    · exact ⟨k, by simp [pairOn], by simp [cupAt, huy]⟩
    · exact ⟨y, by simp [pairOn, huy.symm], by simp [cupAt]⟩

/-- The gluing of the cup on `u` and `y` does not change an element on one strand placed on
`u`. -/
theorem glue_cupAt_pull_beadOn {u y : ι} (huy : u ≠ y) (b : ChordAlgebra R (Fin 1)) :
    glue R (cupAt u y) (turnAt y) (pull R (beadOn u) b) = pull R (beadOn u) b := by
  have h := pull_glue R (p := fun s : Fin 1 => (s, 1)) (r := fun _ => false)
    (p' := cupAt u y) (r' := turnAt y) (f := beadOn u) (g := beadOn u)
    (fun a b h => (Prod.mk.inj h).1) (cupAt_injective huy) ?_ ?_ b
  · rw [← h, glue_self R (fun _ : Fin 1 => 1)]
  · intro a s hs
    unfold beadOn at hs
    split_ifs at hs with h1
    subst h1
    obtain rfl := Option.some.inj hs
    simp [cupAt, turnAt, beadOn, huy]
  · intro s k hk
    unfold beadOn at hk
    split_ifs at hk with h1
    subst h1
    exact ⟨k, by simp [beadOn, Subsingleton.elim s 0], by simp [cupAt, huy]⟩

end Cup

/-- Joining the two strands of an element by a cup or by a cap gives the same element on one
strand: the first strand is pushed from the top of the glued strand to its bottom. -/
theorem cupGlue_eq_capGlue (G : ChordAlgebra R (Fin 2)) : cupGlue R G = capGlue R G := by
  have h := glue_pull_eq_of_first_of_last R (p := ![((0 : Fin 1), 0), (0, 1)])
    (p' := ![((0 : Fin 1), 1), (0, 0)]) (r := ![false, true]) (f := (some : Fin 2 → _))
    (j := (0 : Fin 2)) capGlue_injective cupGlue_injective ?_ ?_ ?_ ?_ ?_ ?_ ?_ G
  · rw [pull_some] at h
    exact h.symm
  · intro a ha
    obtain rfl := Option.some.inj ha
    rfl
  · intro a b ha hb _
    rw [Option.some.inj ha, Option.some.inj hb]
  · intro a
    exact ⟨0, rfl, by fin_cases a <;> rfl⟩
  · intro a
    fin_cases a <;> rfl
  · intro c a hc hac _
    obtain rfl := Option.some.inj hc
    fin_cases a
    · exact absurd rfl hac
    · exact Nat.zero_lt_one
  · intro c a hc hac _
    obtain rfl := Option.some.inj hc
    fin_cases a
    · exact absurd rfl hac
    · exact Nat.zero_lt_one
  · intro a b ha hb _ hlt
    fin_cases a
    · exact absurd rfl ha
    · fin_cases b
      · exact absurd rfl hb
      · exact absurd hlt (lt_irrefl _)

/-- **The bead of a cup.**  Under a gluing in which the strands `u` and `y` form a cup, a lower
factor `G` on two strands, placed on `u` and `y`, may be replaced by the element on one strand
that a cap makes of `G`, placed on `u`. -/
theorem glue_mul_pull_pairOn_of_isCup [Fintype ι] {p : ι → κ × ℕ} (hp : Function.Injective p)
    {r : ι → Bool} {u y : ι} (hc : IsCup p r u y) (X : ChordAlgebra R ι)
    (G : ChordAlgebra R (Fin 2)) :
    glue R p r (X * pull R (pairOn u y) G) =
      glue R p r (X * pull R (beadOn u) (capGlue R G)) := by
  rw [← cupGlue_eq_capGlue]
  exact glue_mul_of_isCup hp hc (pull_pairOn_mem_supportedOn u y G)
    (supportedOn_mono (Set.singleton_subset_iff.mpr (Set.mem_insert u {y}))
      (pull_beadOn_mem_supportedOn u _))
    ((glue_cupAt_pull_pairOn hc.ne G).trans (glue_cupAt_pull_beadOn hc.ne _).symm) X

section Functional

variable [Fintype ι] {V : Type*} [AddCommGroup V] [Module R V]

variable (R) in
/-- A linear map `K` on the algebra of chord diagrams on the strands `ι` has a cap on the
strands `u` and `y`: under `K`, an upper factor that is cabled along `u` and `y` may lose these
two strands, and an upper factor on two strands, placed on `u` and `y`, may be replaced by its
bead on `u`. -/
structure HasCap (K : ChordAlgebra R ι →ₗ[R] V) (u y : ι) : Prop where
  /-- An upper factor cabled along `u` and `y` may lose these two strands. -/
  pull_mul : ∀ f : ι → Option (Fin 2), f u = f y → ∀ (C : ChordAlgebra R (Fin 2))
    (X : ChordAlgebra R ι),
    K (pull R f C * X) = K (pull R (fun a => if a = u ∨ a = y then none else f a) C * X)
  /-- An upper factor placed on `u` and `y` may be replaced by its bead on `u`. -/
  pairOn_mul : ∀ (G : ChordAlgebra R (Fin 2)) (X : ChordAlgebra R ι),
    K (pull R (pairOn u y) G * X) = K (pull R (beadOn u) (capGlue R G) * X)

variable (R) in
/-- A linear map `K` on the algebra of chord diagrams on the strands `ι` has a cup on the
strands `u` and `y`: under `K`, a lower factor that is cabled along `u` and `y` may lose these
two strands, and a lower factor on two strands, placed on `u` and `y`, may be replaced by its
bead on `u`. -/
structure HasCup (K : ChordAlgebra R ι →ₗ[R] V) (u y : ι) : Prop where
  /-- A lower factor cabled along `u` and `y` may lose these two strands. -/
  mul_pull : ∀ f : ι → Option (Fin 2), f u = f y → ∀ (X : ChordAlgebra R ι)
    (C : ChordAlgebra R (Fin 2)),
    K (X * pull R f C) = K (X * pull R (fun a => if a = u ∨ a = y then none else f a) C)
  /-- A lower factor placed on `u` and `y` may be replaced by its bead on `u`. -/
  mul_pairOn : ∀ (X : ChordAlgebra R ι) (G : ChordAlgebra R (Fin 2)),
    K (X * pull R (pairOn u y) G) = K (X * pull R (beadOn u) (capGlue R G))

/-- A linear map that factors through a gluing in which `u` and `y` form a cap has a cap on
`u` and `y`. -/
theorem hasCap_comp_glue {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {u y : ι}
    (hc : IsCap p r u y) (L : ChordAlgebra R κ →ₗ[R] V) : HasCap R (L ∘ₗ glue R p r) u y where
  pull_mul _ hf C X := congrArg L (glue_pull_mul_of_isCap R hp hc hf C X)
  pairOn_mul G X := congrArg L (glue_pull_pairOn_mul_of_isCap hp hc G X)

/-- A linear map that factors through a gluing in which `u` and `y` form a cup has a cup on
`u` and `y`. -/
theorem hasCup_comp_glue {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {u y : ι}
    (hc : IsCup p r u y) (L : ChordAlgebra R κ →ₗ[R] V) : HasCup R (L ∘ₗ glue R p r) u y where
  mul_pull _ hf X C := congrArg L (glue_mul_pull_of_isCup R hp hc hf X C)
  mul_pairOn X G := congrArg L (glue_mul_pull_pairOn_of_isCup hp hc X G)

end Functional

end ChordAlgebra

namespace CompletedChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The two strands of a formal sum joined by a cap, term by term: the second strand, turned,
is glued on top of the first. -/
noncomputable def capGlue :
    CompletedChordAlgebra R (Fin 2) →ₗ[R] CompletedChordAlgebra R (Fin 1) :=
  glue R ![((0 : Fin 1), 0), (0, 1)] ![false, true]

variable {R}

/-- The term of degree `d` of the bead of a formal sum is the bead of its term of degree `d`. -/
theorem component_capGlue (d : ℕ) (G : CompletedChordAlgebra R (Fin 2)) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) d (capGlue R G) =
      ChordAlgebra.capGlue R
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) d G) :=
  component_glue R _ _ d G

section Bead

variable [Fintype ι]

/-- The bead of a cap, on formal sums: under a gluing in which the strands `u` and `y` form a
cap, an upper factor `G` on two strands, placed on `u` and `y`, may be replaced by its bead,
placed on `u`. -/
theorem glue_pull_pairOn_mul_of_isCap {p : ι → κ × ℕ} (hp : Function.Injective p)
    {r : ι → Bool} {u y : ι} (hc : IsCap p r u y) (G : CompletedChordAlgebra R (Fin 2))
    (X : CompletedChordAlgebra R ι) :
    glue R p r (pull R (pairOn u y) G * X) =
      glue R p r (pull R (beadOn u) (capGlue R G) * X) := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, component_glue, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [component_pull, component_pull, component_capGlue]
  exact ChordAlgebra.glue_pull_pairOn_mul_of_isCap hp hc _ _

/-- The bead of a cup, on formal sums: under a gluing in which the strands `u` and `y` form a
cup, a lower factor `G` on two strands, placed on `u` and `y`, may be replaced by its bead,
placed on `u`. -/
theorem glue_mul_pull_pairOn_of_isCup {p : ι → κ × ℕ} (hp : Function.Injective p)
    {r : ι → Bool} {u y : ι} (hc : IsCup p r u y) (X : CompletedChordAlgebra R ι)
    (G : CompletedChordAlgebra R (Fin 2)) :
    glue R p r (X * pull R (pairOn u y) G) =
      glue R p r (X * pull R (beadOn u) (capGlue R G)) := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, component_glue, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [component_pull, component_pull, component_capGlue]
  exact ChordAlgebra.glue_mul_pull_pairOn_of_isCup hp hc _ _

/-- A formal sum on one strand, placed on `u`, is supported on `u`. -/
theorem supportedOn_pull_beadOn (u : ι) (b : CompletedChordAlgebra R (Fin 1)) :
    SupportedOn R {u} (pull R (beadOn u) b) := fun d => by
  rw [component_pull]
  exact ChordAlgebra.pull_beadOn_mem_supportedOn u _

/-- A formal sum on one strand, placed on the strand `u`, commutes with every formal sum of
chord diagrams. -/
theorem commute_pull_beadOn (u : ι) (b : CompletedChordAlgebra R (Fin 1))
    (X : CompletedChordAlgebra R ι) : Commute X (pull R (beadOn u) b) :=
  GradedCompletion.commute_of_forall_component fun _ k =>
    ChordAlgebra.commute_of_mem_supportedOn_singleton u _ (supportedOn_pull_beadOn u b k)

end Bead

/-- Joining the two strands of the unit by a cap gives the unit. -/
theorem capGlue_one : capGlue R (1 : CompletedChordAlgebra R (Fin 2)) = 1 :=
  glue_one capGlue_injective _

/-- The cap glues a formal sum on one strand, placed on the first of two strands, to itself. -/
theorem capGlue_pull_beadOn (b : CompletedChordAlgebra R (Fin 1)) :
    capGlue R (pull R (beadOn (0 : Fin 2)) b) = b := by
  have h := pull_glue R (p := fun s : Fin 1 => (s, 0)) (r := fun _ => false)
    (p' := ![((0 : Fin 1), 0), (0, 1)]) (r' := ![false, true]) (f := beadOn (0 : Fin 2))
    (g := (some : Fin 1 → _)) (fun a b h => (Prod.mk.inj h).1) capGlue_injective ?_ ?_ b
  · rw [pull_some, glue_self] at h
    exact h.symm
  · intro a s hs
    unfold beadOn at hs
    split_ifs at hs with h1
    subst h1
    obtain rfl := Option.some.inj hs
    exact ⟨rfl, rfl, rfl⟩
  · intro s k _
    exact ⟨0, by simp [beadOn, Subsingleton.elim s 0], Subsingleton.elim _ _⟩

/-- The bead of a product is the product of the beads, in the other order: the bead of the
upper factor is central and comes out below. -/
theorem capGlue_mul (G H : CompletedChordAlgebra R (Fin 2)) :
    capGlue R (G * H) = capGlue R H * capGlue R G := by
  have e : pull R (pairOn (0 : Fin 2) 1) G = G := by
    rw [show pairOn (0 : Fin 2) 1 = some from by decide, pull_some]
  calc capGlue R (G * H) = capGlue R (pull R (pairOn (0 : Fin 2) 1) G * H) := by rw [e]
    _ = capGlue R (pull R (beadOn (0 : Fin 2)) (capGlue R G) * H) :=
      glue_pull_pairOn_mul_of_isCap capGlue_injective isCap_capGlue G H
    _ = capGlue R (H * pull R (beadOn (0 : Fin 2)) (capGlue R G)) := by
      rw [(commute_pull_beadOn (0 : Fin 2) (capGlue R G) H).eq]
    _ = capGlue R H * capGlue R (pull R (beadOn (0 : Fin 2)) (capGlue R G)) :=
      glue_mul_of_first capGlue_injective (S := {0}) (by
        rintro b rfl
        refine ⟨rfl, fun a ha _ => ?_⟩
        fin_cases a
        · exact absurd rfl ha
        · exact Nat.zero_lt_one) H (supportedOn_pull_beadOn (0 : Fin 2) (capGlue R G))
    _ = capGlue R H * capGlue R G := by rw [capGlue_pull_beadOn]

/-- The bead of a unit times the bead of its inverse is `1`. -/
theorem capGlue_mul_capGlue_inv (F : (CompletedChordAlgebra R (Fin 2))ˣ) :
    capGlue R F.val * capGlue R F⁻¹.val = 1 := by
  rw [← capGlue_mul, Units.inv_mul, capGlue_one]

/-- The bead of the inverse of a unit times the bead of the unit is `1`. -/
theorem capGlue_inv_mul_capGlue (F : (CompletedChordAlgebra R (Fin 2))ˣ) :
    capGlue R F⁻¹.val * capGlue R F.val = 1 := by
  rw [← capGlue_mul, Units.mul_inv, capGlue_one]

section Functional

variable [Fintype ι] {V : Type*} [AddCommGroup V] [Module R V]

variable (R) in
/-- A linear map `K` on the formal sums of chord diagrams on the strands `ι` has a cap on the
strands `u` and `y`: under `K`, an upper factor that is cabled along `u` and `y` may lose these
two strands, and an upper factor on two strands, placed on `u` and `y`, may be replaced by its
bead on `u`. -/
structure HasCap (K : CompletedChordAlgebra R ι →ₗ[R] V) (u y : ι) : Prop where
  /-- An upper factor cabled along `u` and `y` may lose these two strands. -/
  pull_mul : ∀ f : ι → Option (Fin 2), f u = f y → ∀ (C : CompletedChordAlgebra R (Fin 2))
    (X : CompletedChordAlgebra R ι),
    K (pull R f C * X) = K (pull R (fun a => if a = u ∨ a = y then none else f a) C * X)
  /-- An upper factor placed on `u` and `y` may be replaced by its bead on `u`. -/
  pairOn_mul : ∀ (G : CompletedChordAlgebra R (Fin 2)) (X : CompletedChordAlgebra R ι),
    K (pull R (pairOn u y) G * X) = K (pull R (beadOn u) (capGlue R G) * X)

variable (R) in
/-- A linear map `K` on the formal sums of chord diagrams on the strands `ι` has a cup on the
strands `u` and `y`: under `K`, a lower factor that is cabled along `u` and `y` may lose these
two strands, and a lower factor on two strands, placed on `u` and `y`, may be replaced by its
bead on `u`. -/
structure HasCup (K : CompletedChordAlgebra R ι →ₗ[R] V) (u y : ι) : Prop where
  /-- A lower factor cabled along `u` and `y` may lose these two strands. -/
  mul_pull : ∀ f : ι → Option (Fin 2), f u = f y → ∀ (X : CompletedChordAlgebra R ι)
    (C : CompletedChordAlgebra R (Fin 2)),
    K (X * pull R f C) = K (X * pull R (fun a => if a = u ∨ a = y then none else f a) C)
  /-- A lower factor placed on `u` and `y` may be replaced by its bead on `u`. -/
  mul_pairOn : ∀ (X : CompletedChordAlgebra R ι) (G : CompletedChordAlgebra R (Fin 2)),
    K (X * pull R (pairOn u y) G) = K (X * pull R (beadOn u) (capGlue R G))

/-- A linear map on the formal sums that factors through a gluing in which `u` and `y` form a
cap has a cap on `u` and `y`. -/
theorem hasCap_comp_glue {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {u y : ι}
    (hc : IsCap p r u y) (L : CompletedChordAlgebra R κ →ₗ[R] V) :
    HasCap R (L ∘ₗ glue R p r) u y where
  pull_mul _ hf C X := congrArg L (glue_pull_mul_of_isCap R hp hc hf C X)
  pairOn_mul G X := congrArg L (glue_pull_pairOn_mul_of_isCap hp hc G X)

/-- A linear map on the formal sums that factors through a gluing in which `u` and `y` form a
cup has a cup on `u` and `y`. -/
theorem hasCup_comp_glue {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool} {u y : ι}
    (hc : IsCup p r u y) (L : CompletedChordAlgebra R κ →ₗ[R] V) :
    HasCup R (L ∘ₗ glue R p r) u y where
  mul_pull _ hf X C := congrArg L (glue_mul_pull_of_isCup R hp hc hf X C)
  mul_pairOn X G := congrArg L (glue_mul_pull_pairOn_of_isCup hp hc X G)

/-- The term of degree `d` of a formal sum, followed by a linear map with a cap on `u` and `y`,
has a cap on `u` and `y`. -/
theorem hasCap_comp_component {K : ChordAlgebra R ι →ₗ[R] V} {u y : ι}
    (h : ChordAlgebra.HasCap R K u y) (d : ℕ) :
    HasCap R (K ∘ₗ GradedCompletion.component (ChordAlgebra.degreePart R ι) d) u y where
  pull_mul f hf C X := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, GradedCompletion.component_mul,
      GradedCompletion.component_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [component_pull, component_pull]
    exact h.pull_mul f hf _ _
  pairOn_mul G X := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, GradedCompletion.component_mul,
      GradedCompletion.component_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [component_pull, component_pull, component_capGlue]
    exact h.pairOn_mul _ _

/-- The term of degree `d` of a formal sum, followed by a linear map with a cup on `u` and `y`,
has a cup on `u` and `y`. -/
theorem hasCup_comp_component {K : ChordAlgebra R ι →ₗ[R] V} {u y : ι}
    (h : ChordAlgebra.HasCup R K u y) (d : ℕ) :
    HasCup R (K ∘ₗ GradedCompletion.component (ChordAlgebra.degreePart R ι) d) u y where
  mul_pull f hf X C := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, GradedCompletion.component_mul,
      GradedCompletion.component_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [component_pull, component_pull]
    exact h.mul_pull f hf _ _
  mul_pairOn X G := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, GradedCompletion.component_mul,
      GradedCompletion.component_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [component_pull, component_pull, component_capGlue]
    exact h.mul_pairOn _ _

end Functional

end CompletedChordAlgebra

end StrandChord
