/-
The labels of the vertices in a 2–3 move and the sides that correspond under it.
-/
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.ThreeDIndex.Moves
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Vertices and sides in a 2–3 move

In each tetrahedron of the bipyramid a vertex is found from its name.  The map of vertices at an
outer side of the bipyramid exchanges the names of the two apexes, and it is even.  A side of the
old triangulation is inner exactly if its apex is a pole; all others correspond to exactly one side
of the new one, and these are all the sides of the new one that are not at the new edge.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- The place of `v` among the names other than `p`, with value `0` at `p` itself. -/
def placeBeside (p v : Fin 5) : Fin 4 :=
  (finSuccEquiv' p v).getD 0

theorem succAbove_placeBeside : ∀ p v : Fin 5, v ≠ p → p.succAbove (placeBeside p v) = v := by
  decide

/-- The map of places that exchanges the two missed names of an old and a new tetrahedron. -/
def apexExchange (p q : Fin 5) : Perm (Fin 4) :=
  Equiv.removeNone
    ((finSuccEquiv' p).symm.trans ((Equiv.swap p q).trans (finSuccEquiv' q)))

theorem succAbove_apexExchange : ∀ (j : Fin 2) (k : Fin 3) (i : Fin 4),
    (missedNew k).succAbove (apexExchange (missedOld j) (missedNew k) i) =
      Equiv.swap (missedOld j) (missedNew k) ((missedOld j).succAbove i) := by
  decide +kernel

theorem sign_apexExchange : ∀ (j : Fin 2) (k : Fin 3),
    Perm.sign (apexExchange (missedOld j) (missedNew k)) = if k = 1 then -1 else 1 := by
  decide +kernel

theorem missedNew_injective : Function.Injective missedNew := by decide

theorem isPole_or_eq_missedNew : ∀ v, IsPole v ∨ ∃ k, v = missedNew k := by
  unfold IsPole
  decide

theorem missedNew_not_isPole : ∀ k, ¬IsPole (missedNew k) := by
  unfold IsPole
  decide

theorem isPole_missedOld : ∀ j, IsPole (missedOld j) := by
  unfold IsPole
  decide

theorem missedOld_ne_missedNew : ∀ j k, missedOld j ≠ missedNew k := by decide

namespace TwoThreeMove

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')

/-- The vertex of `T₄` or `T₀` with the name `v`. -/
def oldVertex (j : Fin 2) (v : Fin 5) : Fin 4 :=
  (m.oldOrder j).symm (placeBeside (missedOld j) v)

/-- The vertex of a new tetrahedron with the name `v`. -/
def newVertex (k : Fin 3) (v : Fin 5) : Fin 4 :=
  (m.newOrder k).symm (placeBeside (missedNew k) v)

theorem oldLabel_oldVertex {j : Fin 2} {v : Fin 5} (h : v ≠ missedOld j) :
    m.oldLabel j (m.oldVertex j v) = v := by
  rw [oldLabel, oldVertex, Equiv.apply_symm_apply, succAbove_placeBeside _ _ h]

theorem newLabel_newVertex {k : Fin 3} {v : Fin 5} (h : v ≠ missedNew k) :
    m.newLabel k (m.newVertex k v) = v := by
  rw [newLabel, newVertex, Equiv.apply_symm_apply, succAbove_placeBeside _ _ h]

theorem oldLabel_injective (j : Fin 2) : Function.Injective (m.oldLabel j) :=
  Fin.succAbove_right_injective.comp (m.oldOrder j).injective

theorem newLabel_injective (k : Fin 3) : Function.Injective (m.newLabel k) :=
  Fin.succAbove_right_injective.comp (m.newOrder k).injective

theorem oldLabel_ne (j : Fin 2) (a : Fin 4) : m.oldLabel j a ≠ missedOld j :=
  Fin.succAbove_ne _ _

theorem newLabel_ne (k : Fin 3) (a : Fin 4) : m.newLabel k a ≠ missedNew k :=
  Fin.succAbove_ne _ _

theorem oldVertex_oldLabel (j : Fin 2) (a : Fin 4) : m.oldVertex j (m.oldLabel j a) = a :=
  m.oldLabel_injective j (m.oldLabel_oldVertex (m.oldLabel_ne j a))

theorem newVertex_newLabel (k : Fin 3) (a : Fin 4) : m.newVertex k (m.newLabel k a) = a :=
  m.newLabel_injective k (m.newLabel_newVertex (m.newLabel_ne k a))

/-- The map of vertices at the outer side of the old tetrahedron `j` opposite to the equatorial
vertex missed by the new tetrahedron `k`. -/
def outerMap (j : Fin 2) (k : Fin 3) : Perm (Fin 4) :=
  (m.newOrder k)⁻¹ * apexExchange (missedOld j) (missedNew k) * m.oldOrder j

theorem newLabel_outerMap (j : Fin 2) (k : Fin 3) (a : Fin 4) :
    m.newLabel k (m.outerMap j k a) =
      Equiv.swap (missedOld j) (missedNew k) (m.oldLabel j a) := by
  simp [newLabel, oldLabel, outerMap, Perm.mul_apply, succAbove_apexExchange]

theorem newLabel_outerMap_of_ne {j : Fin 2} {k : Fin 3} {a v : Fin 4}
    (h : m.oldLabel j a = missedNew k) (hv : v ≠ a) :
    m.newLabel k (m.outerMap j k v) = m.oldLabel j v := by
  rw [newLabel_outerMap, Equiv.swap_apply_of_ne_of_ne (m.oldLabel_ne j v)
    fun e => hv (m.oldLabel_injective j (e.trans h.symm))]

theorem sign_outerMap (j : Fin 2) (k : Fin 3) : Perm.sign (m.outerMap j k) = 1 := by
  simp only [outerMap, Perm.sign_mul, Perm.sign_inv, m.sign_newOrder, m.sign_oldOrder,
    sign_apexExchange, mul_one]
  split_ifs <;> rfl

theorem sideCorr_keep {t : T.Tet} (h : t ∉ Set.range m.oldTet) (a : Fin 4) :
    m.SideCorr (t, a) ((m.keep ⟨t, h⟩).1, a) 1 :=
  Or.inl ⟨h, rfl, rfl⟩

theorem sideCorr_outer {j : Fin 2} {k : Fin 3} {a : Fin 4} (h : m.oldLabel j a = missedNew k) :
    m.SideCorr (m.oldTet j, a) (m.newTet k, m.outerMap j k a) (m.outerMap j k) :=
  Or.inr ⟨j, k, rfl, h, rfl, show m.newLabel k (m.outerMap j k a) = missedOld j by
    rw [newLabel_outerMap, h, Equiv.swap_apply_right], rfl,
    fun _ hv => m.newLabel_outerMap_of_ne h hv⟩

variable {m} in
/-- A pair of corresponding sides is one of the two kinds, with that map of vertices. -/
theorem SideCorr.cases {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Perm (Fin 4)}
    (h : m.SideCorr x x' φ) :
    (∃ (hx : x.1 ∉ Set.range m.oldTet), x' = ((m.keep ⟨x.1, hx⟩).1, x.2) ∧ φ = 1) ∨
      ∃ j k, x.1 = m.oldTet j ∧ m.oldLabel j x.2 = missedNew k ∧
        x' = (m.newTet k, φ x.2) ∧ φ = m.outerMap j k := by
  refine h.imp_right ?_
  rintro ⟨j, k, hx, (hl : m.oldLabel j x.2 = _), hx', (hl' : m.newLabel k x'.2 = _), hφ,
    (hv : ∀ v, v ≠ x.2 → m.newLabel k (φ v) = m.oldLabel j v)⟩
  refine ⟨j, k, hx, hl, Prod.ext hx' hφ.symm, Equiv.ext fun v => m.newLabel_injective k ?_⟩
  by_cases h : v = x.2
  · rw [h, hφ, hl', newLabel_outerMap, hl, Equiv.swap_apply_right]
  · rw [hv v h, m.newLabel_outerMap_of_ne hl h]

variable {m} in
theorem SideCorr.sign {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Perm (Fin 4)}
    (h : m.SideCorr x x' φ) : Perm.sign φ = 1 := by
  obtain ⟨_, _, rfl⟩ | ⟨j, k, -, -, -, rfl⟩ := h.cases
  · exact map_one _
  · exact m.sign_outerMap j k

variable {m} in
theorem SideCorr.apply {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Perm (Fin 4)}
    (h : m.SideCorr x x' φ) : φ x.2 = x'.2 := by
  obtain ⟨_, rfl, rfl⟩ | ⟨j, k, -, -, rfl, -⟩ := h.cases <;> rfl

/-- A side that is not at the old inner triangle has a corresponding side. -/
theorem exists_sideCorr {x : T.Tet × Fin 4}
    (h : ∀ j, x.1 = m.oldTet j → ¬IsPole (m.oldLabel j x.2)) :
    ∃ x' φ, m.SideCorr x x' φ := by
  obtain ⟨t, a⟩ := x
  by_cases ht : t ∈ Set.range m.oldTet
  · obtain ⟨j, rfl⟩ := ht
    obtain ⟨k, hk⟩ := (isPole_or_eq_missedNew (m.oldLabel j a)).resolve_left (h j rfl)
    exact ⟨_, _, m.sideCorr_outer hk⟩
  · exact ⟨_, _, m.sideCorr_keep ht a⟩

variable {m} in
theorem SideCorr.not_isPole {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Perm (Fin 4)}
    (h : m.SideCorr x x' φ) {j : Fin 2} (hj : x.1 = m.oldTet j) :
    ¬IsPole (m.oldLabel j x.2) := by
  obtain ⟨hx, -, -⟩ | ⟨j', k, hj', hl, -, -⟩ := h.cases
  · exact absurd ⟨j, hj.symm⟩ hx
  · rw [m.oldTet_injective (hj.symm.trans hj'), hl]
    exact missedNew_not_isPole k

/-- A side of the new triangulation is at the new edge or corresponds to an old side. -/
theorem inner_or_sideCorr (x' : T'.Tet × Fin 4) :
    (∃ k l, k ≠ l ∧ x'.1 = m.newTet k ∧ m.newLabel k x'.2 = missedNew l) ∨
      ∃ x φ, m.SideCorr x x' φ := by
  obtain ⟨t, a⟩ := x'
  by_cases ht : t ∈ Set.range m.newTet
  · obtain ⟨k, rfl⟩ := ht
    obtain hp | ⟨l, hl⟩ := isPole_or_eq_missedNew (m.newLabel k a)
    · obtain ⟨j, hj⟩ : ∃ j, m.newLabel k a = missedOld j := by
        obtain hp | hp := hp
        · exact ⟨1, hp⟩
        · exact ⟨0, hp⟩
      refine Or.inr ⟨(m.oldTet j, m.oldVertex j (missedNew k)), m.outerMap j k, ?_⟩
      have hl := m.oldLabel_oldVertex (missedOld_ne_missedNew j k).symm
      convert m.sideCorr_outer hl using 2
      exact m.newLabel_injective k (by rw [hj, newLabel_outerMap, hl, Equiv.swap_apply_right])
    · exact Or.inl ⟨k, l, fun h => m.newLabel_ne k a (h ▸ hl), rfl, hl⟩
  · obtain ⟨⟨s, hs⟩, he⟩ := m.keep.surjective ⟨t, ht⟩
    refine Or.inr ⟨(s, a), 1, ?_⟩
    have := m.sideCorr_keep hs a
    rwa [he] at this

/-- The inner side of `T₄` is glued to that of `T₀`. -/
theorem neighbourSide_inner {a : Fin 4} (h : m.oldLabel 0 a = 0) :
    T.neighbourSide (m.oldTet 0) a = (m.oldTet 1, m.oldVertex 1 4) ∧
      ∀ v, v ≠ a → m.oldLabel 1 (T.gluingPerm (m.oldTet 0) a v) = m.oldLabel 0 v := by
  obtain ⟨h1, h2⟩ := m.glue_old a h
  refine ⟨Prod.ext h1 ?_, h2⟩
  rw [← gluingPerm_apply_self]
  set g := T.gluingPerm (m.oldTet 0) a
  refine m.oldLabel_injective 1 ?_
  rw [m.oldLabel_oldVertex (by decide)]
  obtain hp | ⟨k, hk⟩ := isPole_or_eq_missedNew (m.oldLabel 1 (g a))
  · obtain hp | hp := hp
    · exact absurd hp (m.oldLabel_ne 1 (g a))
    · exact hp
  · have hv := m.oldLabel_oldVertex (missedOld_ne_missedNew 0 k).symm
    have hne : m.oldVertex 0 (missedNew k) ≠ a := fun e => by
      rw [e, h] at hv
      exact missedOld_ne_missedNew 1 k hv
    exact absurd (g.injective (m.oldLabel_injective 1 (((h2 _ hne).trans hv).trans hk.symm))) hne

/-- The neighbour of a side that corresponds to a new side corresponds to a new side. -/
theorem exists_sideCorr_neighbourSide {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Perm (Fin 4)}
    (h : m.SideCorr x x' φ) :
    ∃ y' ψ, m.SideCorr (T.neighbourSide x.1 x.2) y' ψ := by
  refine m.exists_sideCorr fun j hj hp => ?_
  set y := T.neighbourSide x.1 x.2 with hy
  have hxy : T.neighbourSide y.1 y.2 = x := T.neighbourSide_neighbourSide x.1 x.2
  have h0 := m.neighbourSide_inner (m.oldLabel_oldVertex (show (0 : Fin 5) ≠ missedOld 0 by decide))
  obtain hp | hp := hp
  · obtain rfl : j = 0 := by
      revert hp
      fin_cases j
      · exact fun _ => rfl
      · exact fun e => absurd e (m.oldLabel_ne 1 y.2)
    rw [hj, ← m.oldVertex_oldLabel 0 y.2, hp, h0.1] at hxy
    subst hxy
    exact h.not_isPole (x := (m.oldTet 1, _)) rfl
      (Or.inr (m.oldLabel_oldVertex (by decide)))
  · obtain rfl : j = 1 := by
      revert hp
      fin_cases j
      · exact fun e => absurd e (m.oldLabel_ne 0 y.2)
      · exact fun _ => rfl
    have : T.neighbourSide (m.oldTet 1) (m.oldVertex 1 4) = (m.oldTet 0, m.oldVertex 0 0) := by
      have := T.neighbourSide_neighbourSide (m.oldTet 0) (m.oldVertex 0 0)
      rwa [h0.1] at this
    rw [hj, ← m.oldVertex_oldLabel 1 y.2, hp, this] at hxy
    subst hxy
    exact h.not_isPole (x := (m.oldTet 0, _)) rfl
      (Or.inl (m.oldLabel_oldVertex (by decide)))

/-- Two new tetrahedra are glued along their common triangle at the new edge. -/
theorem neighbourSide_newTet {k l : Fin 3} (hkl : k ≠ l) {a : Fin 4}
    (h : m.newLabel k a = missedNew l) :
    T'.neighbourSide (m.newTet k) a = (m.newTet l, T'.gluingPerm (m.newTet k) a a) ∧
      ∀ v, v ≠ a → m.newLabel l (T'.gluingPerm (m.newTet k) a v) = m.newLabel k v := by
  obtain ⟨h1, h2⟩ := m.glue_new k l hkl a h
  exact ⟨Prod.ext h1 (T'.gluingPerm_apply_self _ _).symm, h2⟩

end TwoThreeMove

end TuraevViro.GluedTetrahedra

end
