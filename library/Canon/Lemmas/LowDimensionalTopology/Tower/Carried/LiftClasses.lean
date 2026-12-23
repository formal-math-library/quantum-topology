/-
Surfaces whose lifted classes lie along the translates of one group.
-/
import Canon.Lemmas.Combinatorics.FlagSurface
import Canon.Lemmas.NormalSurfaces.Haken.SummandCandidate

/-!
# Carried surfaces

The flags of a surface in a space with a covering are lifted to the pairs of a flag and a
translation, and changing the polygon moves the translation by the shift of the flag.  A surface
is carried by a group `Λ` of translations when the translations of each lifted class lie in
finitely many right cosets of `Λ`, moved by one translation.  A surface that refines another
through an equivariant map of the lifted flags is carried with it.  In a carried surface each class
lies in finitely many cosets of the translations in a conjugate of `Λ` that keep it.

## Main definitions

* `LowDimensionalTopology.Tower.Carried.liftSetoid`: the classes of the lifted flags.
* `LowDimensionalTopology.Tower.Carried.IsCarried`.

## Main results

* `LowDimensionalTopology.Tower.Carried.IsCarried.of_map`: refinements are carried.
* `LowDimensionalTopology.Tower.Carried.IsCarried.exists_stabiliser`: the translations that keep a class.
* `LowDimensionalTopology.Tower.Carried.liftSetoid_iff`: the classes in lifted coordinates.
-/

open Equiv FlagSurface NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower.Carried

variable {Φ Ψ G : Type*} [Group G] {r₀ r₁ r₂ : Perm Φ} {s₀ s₁ s₂ : Perm Ψ} {shift : Φ → G}
  {shift' : Ψ → G} {Λ : Subgroup G}

/-- The classes of the lifted flags. -/
def liftSetoid (r₀ r₁ r₂ : Perm Φ) (shift : Φ → G) : Setoid (Φ × G) :=
  Relation.EqvGen.setoid fun p q =>
    q = (r₀ p.1, p.2) ∨ q = (r₁ p.1, p.2) ∨ q = (r₂ p.1, p.2 * shift p.1)

/-- The translations of each lifted class lie in finitely many cosets of one conjugate of `Λ`. -/
def IsCarried (r₀ r₁ r₂ : Perm Φ) (shift : Φ → G) (Λ : Subgroup G) : Prop :=
  ∀ p, ∃ (k : G) (F : Set G), F.Finite ∧
    ∀ q, liftSetoid r₀ r₁ r₂ shift p q → ∃ l ∈ Λ, ∃ f ∈ F, q.2 = k * l * f

/-- Changing the end keeps the class. -/
theorem liftSetoid_apply₀ (p : Φ × G) : liftSetoid r₀ r₁ r₂ shift p (r₀ p.1, p.2) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- Changing the side keeps the class. -/
theorem liftSetoid_apply₁ (p : Φ × G) : liftSetoid r₀ r₁ r₂ shift p (r₁ p.1, p.2) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))

/-- Changing the polygon moves the translation by the shift. -/
theorem liftSetoid_apply₂ (p : Φ × G) :
    liftSetoid r₀ r₁ r₂ shift p (r₂ p.1, p.2 * shift p.1) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))

/-- A relation with the three changes contains the classes. -/
theorem liftSetoid_le {S : Setoid (Φ × G)} (h₀ : ∀ p, S p (r₀ p.1, p.2))
    (h₁ : ∀ p, S p (r₁ p.1, p.2)) (h₂ : ∀ p, S p (r₂ p.1, p.2 * shift p.1)) :
    liftSetoid r₀ r₁ r₂ shift ≤ S :=
  Setoid.eqvGen_le fun p q h => by
    rcases h with rfl | rfl | rfl
    exacts [h₀ p, h₁ p, h₂ p]

/-- Translations keep the classes. -/
theorem liftSetoid_translate {p q : Φ × G} (h : liftSetoid r₀ r₁ r₂ shift p q) (k : G) :
    liftSetoid r₀ r₁ r₂ shift (p.1, k * p.2) (q.1, k * q.2) := by
  have hle : liftSetoid r₀ r₁ r₂ shift ≤ (liftSetoid r₀ r₁ r₂ shift).comap
      fun p => (p.1, k * p.2) :=
    liftSetoid_le (fun p => liftSetoid_apply₀ _) (fun p => liftSetoid_apply₁ _) fun p => by
      show liftSetoid r₀ r₁ r₂ shift (p.1, k * p.2) (r₂ p.1, k * (p.2 * shift p.1))
      rw [← mul_assoc]
      exact liftSetoid_apply₂ (p.1, k * p.2)
  exact hle h

/-- **A refinement of a carried surface is carried**: a map of the flags, with a translation for
each, that sends every change into the class. -/
theorem IsCarried.of_map [Finite Ψ] (h : IsCarried r₀ r₁ r₂ shift Λ) (f : Ψ → Φ) (u : Ψ → G)
    (h₀ : ∀ ψ t, liftSetoid r₀ r₁ r₂ shift (f ψ, t * u ψ) (f (s₀ ψ), t * u (s₀ ψ)))
    (h₁ : ∀ ψ t, liftSetoid r₀ r₁ r₂ shift (f ψ, t * u ψ) (f (s₁ ψ), t * u (s₁ ψ)))
    (h₂ : ∀ ψ t, liftSetoid r₀ r₁ r₂ shift (f ψ, t * u ψ)
      (f (s₂ ψ), t * shift' ψ * u (s₂ ψ))) :
    IsCarried s₀ s₁ s₂ shift' Λ := by
  intro p
  obtain ⟨k, F, hF, hp⟩ := h (f p.1, p.2 * u p.1)
  refine ⟨k, Set.image2 (fun a b => a * b⁻¹) F (Set.range u),
    hF.image2 _ (Set.finite_range u), fun q hq => ?_⟩
  have hle : liftSetoid s₀ s₁ s₂ shift' ≤
      (liftSetoid r₀ r₁ r₂ shift).comap fun p => (f p.1, p.2 * u p.1) :=
    liftSetoid_le (fun p => h₀ p.1 p.2) (fun p => h₁ p.1 p.2) fun p => h₂ p.1 p.2
  obtain ⟨l, hl, a, ha, e⟩ := hp _ (hle hq)
  exact ⟨l, hl, a * (u q.1)⁻¹, Set.mem_image2_of_mem ha ⟨q.1, rfl⟩,
    by rw [← mul_assoc, eq_mul_inv_iff_mul_eq]; exact e⟩

/-- **The translations of a class that keep it**: a class lies in finitely many cosets of those
in a conjugate of `Λ`. -/
theorem IsCarried.exists_stabiliser [Finite Φ] (h : IsCarried r₀ r₁ r₂ shift Λ) (p : Φ × G) :
    ∃ (k : G) (S : Subgroup G) (F : Set G), F.Finite ∧ (∀ s ∈ S, k⁻¹ * s * k ∈ Λ) ∧
      (∀ s ∈ S, liftSetoid r₀ r₁ r₂ shift p (p.1, s * p.2)) ∧
      ∀ q, liftSetoid r₀ r₁ r₂ shift p q → ∃ s ∈ S, ∃ f ∈ F, q.2 = s * f := by
  classical
  obtain ⟨k, F, hF, hp⟩ := h p
  set L := liftSetoid r₀ r₁ r₂ shift
  let S : Subgroup G :=
    { carrier := {s | k⁻¹ * s * k ∈ Λ ∧ L p (p.1, s * p.2)}
      one_mem' := ⟨by simp, by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨by
        rw [show k⁻¹ * (a * b) * k = k⁻¹ * a * k * (k⁻¹ * b * k) by group]
        exact mul_mem ha.1 hb.1, Setoid.trans' L ha.2 (by
          simpa [mul_assoc] using liftSetoid_translate hb.2 a)⟩
      inv_mem' := fun {a} ha => ⟨by
        rw [show k⁻¹ * a⁻¹ * k = (k⁻¹ * a * k)⁻¹ by group]
        exact inv_mem ha.1, Setoid.symm' L (by
          simpa [mul_assoc] using liftSetoid_translate ha.2 a⁻¹)⟩ }
  let P : Φ × G → Prop := fun r =>
    ∃ q, L p q ∧ q.1 = r.1 ∧ ∃ l ∈ Λ, q.2 = k * l * r.2
  let rep : Φ × G → G := fun r => if hr : P r then hr.choose.2 else 1
  refine ⟨k, S, rep '' (Set.univ ×ˢ F), (Set.finite_univ.prod hF).image _, fun s hs => hs.1,
    fun s hs => hs.2, fun q hq => ?_⟩
  obtain ⟨l, hl, f, hf, e⟩ := hp q hq
  have hr : P (q.1, f) := ⟨q, hq, rfl, l, hl, e⟩
  obtain ⟨h₁, h₂, l', hl', e'⟩ := hr.choose_spec
  refine ⟨q.2 * hr.choose.2⁻¹, ⟨?_, ?_⟩, rep (q.1, f), ⟨(q.1, f), ⟨trivial, hf⟩, rfl⟩, ?_⟩
  · rw [e, e', show k⁻¹ * (k * l * f * (k * l' * f)⁻¹) * k = l * l'⁻¹ by group]
    exact mul_mem hl (inv_mem hl')
  · refine Setoid.trans' L hq (Setoid.symm' L ?_)
    have := liftSetoid_translate h₁ (q.2 * hr.choose.2⁻¹)
    rw [h₂] at this
    simpa [mul_assoc] using this
  · simp [rep, dif_pos hr, mul_assoc]

section Coordinates

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} (hκ : ∀ f, κ f * κ (g.partner f) = 1)
  (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))

/-- **The classes in lifted coordinates.** -/
theorem liftSetoid_iff (φ χ : CellFlag x) (a b : G) :
    liftSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx)
        (fun φ => κ (φ.tetrahedron, φ.face)) (φ, a) (χ, b) ↔
      flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
        ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (liftFlag φ a) (liftFlag χ b) := by
  set S := flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))
  constructor
  · intro h
    have hle : liftSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx)
        (fun φ => κ (φ.tetrahedron, φ.face)) ≤ S.comap fun p => liftFlag p.1 p.2 :=
      liftSetoid_le
        (fun p => by
          show S _ (liftFlag (endPerm x p.1) p.2)
          rw [← endPerm_liftFlag]
          exact flagSetoid_apply₀ _ _ _ _)
        (fun p => by
          show S _ (liftFlag (sidePerm x p.1) p.2)
          rw [← sidePerm_liftFlag]
          exact flagSetoid_apply₁ _ _ _ _)
        (fun p => by
          show S _ (liftFlag (g.sheetPerm hx p.1) _)
          rw [← sheetPerm_liftFlag hκ hx]
          exact flagSetoid_apply₂ _ _ _ _)
    exact hle h
  · intro h
    set L := liftSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx)
      fun φ => κ (φ.tetrahedron, φ.face)
    have hle : S ≤ L.comap flagAndCopy :=
      flagSetoid_le
        (fun ψ => by
          obtain ⟨φ, a, rfl⟩ := exists_liftFlag ψ
          show L _ _
          rw [endPerm_liftFlag, flagAndCopy_liftFlag, flagAndCopy_liftFlag]
          exact liftSetoid_apply₀ (φ, a))
        (fun ψ => by
          obtain ⟨φ, a, rfl⟩ := exists_liftFlag ψ
          show L _ _
          rw [sidePerm_liftFlag, flagAndCopy_liftFlag, flagAndCopy_liftFlag]
          exact liftSetoid_apply₁ (φ, a))
        (fun ψ => by
          obtain ⟨φ, a, rfl⟩ := exists_liftFlag ψ
          show L _ _
          rw [sheetPerm_liftFlag hκ hx, flagAndCopy_liftFlag, flagAndCopy_liftFlag]
          exact liftSetoid_apply₂ (shift := fun φ : CellFlag x => κ (φ.tetrahedron, φ.face))
            (φ, a))
    simpa only [Setoid.comap_rel, flagAndCopy_liftFlag] using hle h

end Coordinates

end LowDimensionalTopology.Tower.Carried
