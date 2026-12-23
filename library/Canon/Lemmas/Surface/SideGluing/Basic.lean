/-
Closed triangles glued along their sides by any homeomorphisms.
-/
import Canon.Lemmas.Surface.SideGluing.Triangle

/-!
# Triangles glued along their sides by any homeomorphisms

## Main definitions

* `Surface.SideGluing F`: a gluing of some sides of triangles indexed by `F` in pairs.
* `Surface.SideGluing.Space`, `Surface.SideGluing.Edge`: the glued space and its edges.

## Main results

* `Surface.SideGluing.point_eq_point`: off the corners only glued points are equal in the glued
  space.
-/

open Set Topology unitInterval

namespace Surface

open Published2.IdealTriangulation (flap)

variable {F : Type*}

/-- A *gluing of the sides* of closed triangles indexed by `F`: some of them are glued in pairs, by
any homeomorphisms.  The side `k` of a triangle runs from the corner `k` to the corner `k + 1`; its
point at the time `t` is `flap k t 0`.  A side that is its own partner is glued to no other one. -/
structure SideGluing (F : Type*) where
  /-- The side to which a side is glued. -/
  partner : F × Fin 3 → F × Fin 3
  /-- The sides are glued in pairs. -/
  partner_partner : ∀ p, partner (partner p) = p
  /-- The homeomorphism by which a side is glued to its partner. -/
  map : F × Fin 3 → I ≃ₜ I
  /-- The partner is glued to the side by the inverse homeomorphism. -/
  map_map : ∀ p t, map (partner p) (map p t) = t
  /-- A side that is its own partner is not folded. -/
  map_of_partner_eq : ∀ p, partner p = p → ∀ t, map p t = t

namespace SideGluing

/-- A homeomorphism of the unit interval keeps its ends or exchanges them. -/
theorem map_ends (u : I ≃ₜ I) : (u 0 = 0 ∧ u 1 = 1) ∨ (u 0 = 1 ∧ u 1 = 0) := by
  refine (u.continuous.strictMono_of_inj u.injective).imp (fun h => ⟨?_, ?_⟩) fun h => ⟨?_, ?_⟩
  · exact le_antisymm ((h.monotone nonneg').trans_eq (u.apply_symm_apply 0)) nonneg'
  · exact le_antisymm le_one' ((u.apply_symm_apply 1).symm.trans_le (h.monotone le_one'))
  · exact le_antisymm le_one' ((u.apply_symm_apply 1).symm.trans_le (h.antitone nonneg'))
  · exact le_antisymm ((h.antitone le_one').trans_eq (u.apply_symm_apply 0)) nonneg'

variable (G : SideGluing F)

/-- The relation that glues the point at the time `t` of a side to the point at the time `map t` of
its partner. -/
def Glued (a b : (_ : F) × stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ p t, a = ⟨p.1, flap p.2 t 0⟩ ∧ b = ⟨(G.partner p).1, flap (G.partner p).2 (G.map p t) 0⟩

/-- The glued space. -/
def Space : Type _ :=
  Quot G.Glued

instance : TopologicalSpace G.Space :=
  inferInstanceAs (TopologicalSpace (Quot G.Glued))

/-- The point of the glued space given by a point of a triangle. -/
def point (f : F) (x : stdSimplex ℝ (Fin 3)) : G.Space :=
  Quot.mk _ ⟨f, x⟩

/-- The edges of the glued space: a side and its partner are the two sides of one edge. -/
def Edge : Type _ :=
  Quot fun p q => q = G.partner p

/-- The edge on which a side lies. -/
def edge (p : F × Fin 3) : G.Edge :=
  Quot.mk _ p

variable {G}

/-- Only a side and its partner lie on one edge. -/
theorem edge_eq_edge_iff {p q : F × Fin 3} : G.edge p = G.edge q ↔ q = p ∨ q = G.partner p := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab => exact Or.inr hab
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | rfl
      exacts [Or.inl rfl, Or.inr (G.partner_partner a).symm]
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | rfl
      · exact ih2
      · rcases ih2 with rfl | rfl
        exacts [Or.inr rfl, Or.inl (G.partner_partner a)]
  · rintro (rfl | rfl)
    exacts [rfl, Quot.sound rfl]

/-- The relation is symmetric. -/
theorem Glued.symm {a b : (_ : F) × stdSimplex ℝ (Fin 3)} (h : G.Glued a b) : G.Glued b a := by
  obtain ⟨p, t, rfl, rfl⟩ := h
  refine ⟨G.partner p, G.map p t, rfl, ?_⟩
  rw [G.map_map, G.partner_partner]

/-- Corners are glued to corners only. -/
theorem Glued.exists_eq_one {a b : (_ : F) × stdSimplex ℝ (Fin 3)} (h : G.Glued a b)
    (ha : ∃ i, a.2 i = 1) : ∃ i, b.2 i = 1 := by
  obtain ⟨p, t, rfl, rfl⟩ := h
  rw [exists_flap_eq_one_iff] at ha ⊢
  rcases map_ends (G.map p) with h | h <;> rcases ha with rfl | rfl
  exacts [Or.inl h.1, Or.inr h.2, Or.inr h.1, Or.inl h.2]

/-- A point that is no corner is glued to one point only. -/
theorem Glued.eq {a b c : (_ : F) × stdSimplex ℝ (Fin 3)} (hab : G.Glued a b) (hbc : G.Glued b c)
    (hb : ¬ ∃ i, b.2 i = 1) : a = c := by
  obtain ⟨p, t, rfl, rfl⟩ := hab
  obtain ⟨q, s, hb', rfl⟩ := hbc
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hb'
  obtain ⟨h3, rfl⟩ := eq_of_flap_eq (eq_of_heq h2) hb
  obtain rfl : G.partner p = q := Prod.ext h1 h3
  rw [G.map_map, G.partner_partner]

/-- **The points of the glued space.**  Off the corners only glued points are equal there. -/
theorem point_eq_point {f g : F} {x y : stdSimplex ℝ (Fin 3)} (h : G.point f x = G.point g y) :
    (f = g ∧ x = y) ∨ G.Glued ⟨f, x⟩ ⟨g, y⟩ ∨ (∃ i, x i = 1) ∧ ∃ i, y i = 1 := by
  suffices H : ∀ a b : (_ : F) × stdSimplex ℝ (Fin 3), Relation.EqvGen G.Glued a b →
      a = b ∨ G.Glued a b ∨ (∃ i, a.2 i = 1) ∧ ∃ i, b.2 i = 1 by
    refine (H _ _ (Quot.eqvGen_exact h)).imp_left fun h => ?_
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    exact ⟨h1, eq_of_heq h2⟩
  intro a b hab
  induction hab with
  | rel a b hab => exact Or.inr (Or.inl hab)
  | refl a => exact Or.inl rfl
  | symm a b _ ih => exact ih.imp Eq.symm fun h => h.imp Glued.symm And.symm
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with rfl | h1 | h1
    · exact ih2
    · rcases ih2 with rfl | h2 | h2
      · exact Or.inr (Or.inl h1)
      · by_cases hb : ∃ i, b.2 i = 1
        · exact Or.inr (Or.inr ⟨h1.symm.exists_eq_one hb, h2.exists_eq_one hb⟩)
        · exact Or.inl (h1.eq h2 hb)
      · exact Or.inr (Or.inr ⟨h1.symm.exists_eq_one h2.1, h2.2⟩)
    · rcases ih2 with rfl | h2 | h2
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inr ⟨h1.1, h2.exists_eq_one h1.2⟩)
      · exact Or.inr (Or.inr ⟨h1.1, h2.2⟩)

end SideGluing

end Surface
