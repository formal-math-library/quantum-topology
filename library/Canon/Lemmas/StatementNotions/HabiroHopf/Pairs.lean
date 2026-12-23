/-
The pairs over a group as a Habiro Hopf algebra.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedSetRelation.BPHopf
import Canon.Lemmas.StatementNotions.HabiroHopf.PairAdjoint
import Canon.Lemmas.StatementNotions.HabiroHopf.PairCopairing
import Canon.StatementNotions.HabiroHopf

/-!
# The pairs over a group as a Habiro Hopf algebra

Among relations between crossed sets of a group the pairs are a Habiro Hopf algebra.  Its ribbon
element consists of the pairs `(h, h⁻¹)` and its pairing is the converse of the copairing.

* `StatementNotions.pairHabiro`: the structure.
-/

open CategoryTheory MonoidalCategory CategoryTheory.CrossedSetRel
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

variable {G : Type} [Group G]

/-- The pairing of the pairs. -/
def pairPairing : pairs G ⊗ pairs G ⟶ 𝟙_ (CrossedSetRel G) :=
  ⟨fun (q : (G × G) × G × G) _ => q.2.1 = q.1.2 * q.1.1 * q.1.2⁻¹ * q.1.1⁻¹ * q.1.2⁻¹ ∧
      q.2.2 = q.1.2 * q.1.1⁻¹ * q.1.2⁻¹,
    fun k (q : (G × G) × G × G) _ ⟨e, e'⟩ =>
      show k * q.2.1 * k⁻¹ = k * q.1.2 * k⁻¹ * (k * q.1.1 * k⁻¹) * (k * q.1.2 * k⁻¹)⁻¹ *
          (k * q.1.1 * k⁻¹)⁻¹ * (k * q.1.2 * k⁻¹)⁻¹ ∧
        k * q.2.2 * k⁻¹ = k * q.1.2 * k⁻¹ * (k * q.1.1 * k⁻¹)⁻¹ * (k * q.1.2 * k⁻¹)⁻¹ by
        rw [e, e']; refine ⟨?_, ?_⟩ <;> group,
    fun (q : (G × G) × G × G) _ ⟨e, e'⟩ =>
      show 1 = q.1.2 * q.1.1 * q.1.2⁻¹ * q.1.1⁻¹ * (q.2.2 * q.2.1 * q.2.2⁻¹ * q.2.1⁻¹) by
        rw [e, e']; group⟩

@[simp]
theorem pairPairing_rel (q : (G × G) × G × G) (u : PUnit) :
    (pairPairing (G := G)).rel q u ↔
      q.2.1 = q.1.2 * q.1.1 * q.1.2⁻¹ * q.1.1⁻¹ * q.1.2⁻¹ ∧
        q.2.2 = q.1.2 * q.1.1⁻¹ * q.1.2⁻¹ :=
  Iff.rfl

/-- The adjoint action of `(h, g)` conjugates by `g` the pairs of degree `h`. -/
theorem adjointAction_rel (p : (pairs G ⊗ pairs G).carrier) (q : (pairs G).carrier) :
    letI := pairHopf (G := G)
    (adjointAction (pairs G)).rel p q ↔ p.1.1 = p.2.2 * p.2.1 * p.2.2⁻¹ * p.2.1⁻¹ ∧
      q.1 = p.1.2 * p.2.1 * p.1.2⁻¹ ∧ q.2 = p.1.2 * p.2.2 * p.1.2⁻¹ :=
  pairAdjoint_rel p q

/-- The adjoint action of the pairs is braided cocommutative. -/
theorem pair_isBraidedCocommutative :
    letI := pairHopf (G := G)
    IsBraidedCocommutative (pairs G) := by
  let := pairHopf (G := G)
  rw [IsBraidedCocommutative]
  ext ⟨⟨a, b⟩, c, d⟩ ⟨⟨e, f⟩, r, t⟩
  simp only [comul_eq]
  simp [smul_pairs, CrossedSetRel.commutator, adjointAction_rel]
  constructor
  · rintro ⟨⟨h, rfl⟩, rfl, rfl⟩
    obtain rfl : r = c * d * c⁻¹ * d⁻¹ * a := by
      have := congrArg (fun z => c * d * c⁻¹ * d⁻¹ * ((t * r * t⁻¹ * r⁻¹)⁻¹ * z *
        (t * r * t⁻¹ * r⁻¹) * r)) h
      group at this
      exact this.trans (by group)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> group
  · rintro ⟨⟨hr, ht⟩, rfl, rfl⟩
    obtain rfl : r = c * d * c⁻¹ * d⁻¹ * a := by rw [hr]; group
    obtain rfl : t = b := by rw [ht]; group
    refine ⟨⟨?_, rfl⟩, ?_, ?_⟩ <;> group

/-- **The pairs are a Habiro Hopf algebra.** -/
def pairHabiro (G : Type) [Group G] : HabiroHopfObj (pairs G) :=
  letI := pairHopf (G := G)
  { hopf := pairHopf
    antipodeInv := pairAntipodeInv
    antipode_antipodeInv := (pairBP G).antipode_antipodeInv
    antipodeInv_antipode := (pairBP G).antipodeInv_antipode
    copairing := pairCopairing
    pairing := pairPairing
    ribbon := pairOne ≫ pairRibbon.inv
    ribbonInv := pairOne ≫ pairRibbon.hom
    isBraidedCocommutative := pair_isBraidedCocommutative
    ribbon_central := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [mul_eq]
      rintro rfl
      group
    ribbon_ribbonInv := by
      ext ⟨⟩ ⟨c, d⟩
      simp [mul_eq, one_eq]
    ribbon_counit := by
      ext ⟨⟩ ⟨⟩
      simp [counit_eq]
    ribbon_antipode := by
      ext ⟨⟩ ⟨c, d⟩
      simp [antipode_eq, CrossedSetRel.commutator]
      exact ⟨fun h => by rw [h, inv_inv], fun h => by rw [h, inv_inv]⟩
    copairing_eq := (ribbon_copairing_eq (by simp) (by simp)).symm
    copairing_comul := pair_copairing_comul
    copairing_pairing := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp
      constructor
      · rintro ⟨x, y, ⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨d * c * d⁻¹ * c⁻¹ * d⁻¹, d * c⁻¹ * d⁻¹, ⟨?_, ?_⟩, ?_, ?_⟩ <;> group
    pairing_copairing := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp
      constructor
      · rintro ⟨h, h'⟩
        have e := congrArg₂ (fun u v : G => v * u * v⁻¹ * u⁻¹ * v⁻¹) h h'
        have e' := congrArg₂ (fun u v : G => v * u⁻¹ * v⁻¹) h h'
        group at e e'
        simpa using ⟨e.symm, e'.symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    ribbon_pairing := by
      ext ⟨⟩ ⟨⟩
      simp [mul_eq]
    antipode_antipode := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [antipode_eq, CrossedSetRel.commutator, smul_pairs]
      refine and_congr ?_ ?_ <;> group }

end StatementNotions
