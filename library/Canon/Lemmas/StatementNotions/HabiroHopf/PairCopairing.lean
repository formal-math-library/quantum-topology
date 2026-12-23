/-
Copairings of the pairs over a group.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedSetRelation.BPHopf

/-!
# Copairings of the pairs over a group

The relations from which a copairing of the pairs over a group is made, and those which it must
satisfy, pair by pair.

* `StatementNotions.ribbonInv_rel`: the inverse of the element of the pairs `(h, h⁻¹)`.
* `StatementNotions.ribbon_copairing_eq`: the copairing made from the two.
* `StatementNotions.copairing_comul_rel`, `StatementNotions.copairing_insert_rel`: the two sides of the
  axiom on the coproduct of a copairing.
-/

open CategoryTheory MonoidalCategory CategoryTheory.CrossedSetRel

namespace StatementNotions

variable {G : Type} [Group G]

/-- The inverse of the element of the pairs `(h, h⁻¹)` consists of the pairs `(h, h)`. -/
theorem ribbonInv_rel {v v' : 𝟙_ (CrossedSetRel G) ⟶ pairs G}
    (hv : ∀ h g : G, v.rel PUnit.unit (h, g) ↔ g = h⁻¹)
    (h : (λ_ (𝟙_ (CrossedSetRel G))).inv ≫ (v ⊗ₘ v') ≫ pairMul = pairOne) (a b : G) :
    v'.rel PUnit.unit (a, b) ↔ b = a := by
  have e : ∀ a b : G, _ := fun a b => congrArg (fun q => q.rel PUnit.unit (a, b)) h
  simp [hv] at e
  constructor
  · intro k
    exact mul_inv_eq_one.1 ((e a (b * a⁻¹)).1 ⟨b, k, by group⟩)
  · rintro rfl
    obtain ⟨x, hx, k⟩ := (e b 1).2 rfl
    have : x = b := by simpa [mul_assoc] using (congrArg (· * b) k).symm
    exact this ▸ hx

/-- The copairing made from the element of the pairs `(h, h⁻¹)` and its inverse. -/
theorem ribbon_copairing_eq {v v' : 𝟙_ (CrossedSetRel G) ⟶ pairs G}
    (hv : ∀ h g : G, v.rel PUnit.unit (h, g) ↔ g = h⁻¹)
    (hv' : ∀ h g : G, v'.rel PUnit.unit (h, g) ↔ g = h) :
    v ≫ pairComul ≫ (((λ_ (pairs G)).inv ≫ v' ▷ pairs G ≫ pairMul) ⊗ₘ
      ((ρ_ (pairs G)).inv ≫ pairs G ◁ v' ≫ pairMul)) = pairCopairing := by
  ext ⟨⟩ ⟨⟨a, b⟩, c, d⟩
  simp [hv, hv', CrossedSetRel.commutator]
  constructor
  · rintro ⟨x, ⟨rfl, rfl⟩, rfl⟩
    constructor <;> group
  · rintro ⟨rfl, rfl⟩
    refine ⟨c * d⁻¹, ⟨?_, ?_⟩, ?_⟩ <;> group

/-- The coproduct of the second part of a copairing. -/
theorem copairing_comul_rel (w : 𝟙_ (CrossedSetRel G) ⟶ pairs G ⊗ pairs G) (x y z : G × G) :
    (w ≫ pairs G ◁ pairComul).rel PUnit.unit (x, (y, z)) ↔
      ∃ t : G × G, w.rel PUnit.unit (x, t) ∧ (pairComul (G := G)).rel t (y, z) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  obtain ⟨e, f⟩ := z
  simp

/-- A copairing inserted in itself, the first parts multiplied. -/
theorem copairing_insert_rel (w : 𝟙_ (CrossedSetRel G) ⟶ pairs G ⊗ pairs G) (x y z : G × G) :
    (w ≫ BPHopfObj.insertCopairing w ≫ pairMul ▷ (pairs G ⊗ pairs G)).rel PUnit.unit (x, (y, z)) ↔
      ∃ s t : G × G, w.rel PUnit.unit (s, z) ∧ w.rel PUnit.unit (t, y) ∧
        (pairMul (G := G)).rel (s, t) x := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  obtain ⟨e, f⟩ := z
  simp [BPHopfObj.insertCopairing]
  constructor
  · rintro ⟨b₁, a₁, b₂, b₃, h, x, x₁, h', rfl, k⟩
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ : (c = x ∧ d = x₁) ∧ e = a₁ ∧ f = b₂ :=
      ⟨⟨congrArg (fun z => z.1.1) k, congrArg (fun z => z.1.2) k⟩,
        congrArg (fun z => z.2.1) k, congrArg (fun z => z.2.2) k⟩
    exact ⟨b₁, b₃, h, h', rfl⟩
  · rintro ⟨b₁, b₂, h, h', rfl⟩
    exact ⟨b₁, e, f, b₂, h, c, d, h', rfl, rfl⟩

end StatementNotions
