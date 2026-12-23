/-
Finite Kauffman quotients at the parameters of an orthogonal or a symplectic group.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.SecondBound
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symplectic.Associated

/-!
# Finite quotients at the parameters of a group

* `StatementNotions.isAssociatedFusionCategory_of_bound`: a semisimple Kauffman quotient with finitely
  many classes of simple objects is a fusion category associated with the group at whose parameters
  it is taken.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl TubaWenzl

namespace StatementNotions

universe v u

/-- A semisimple quotient with finitely many classes of simple objects, at the parameters of an
orthogonal (`o = true`) or a symplectic group, is associated with this group. -/
theorem isAssociatedFusionCategory_of_bound {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D]
    [IsSemisimple D] {o : Bool} {V : D} {q r : ℂ} {l N : ℕ} (hN : 1 ≤ N)
    (hl : IsPrimitiveRoot (q ^ 2) l) (hb : Bound o l N q r) (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0)
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hfin : (GrothendieckRing.simpleClasses D).Finite) :
    IsAssociatedFusionCategory (!o) N q V := by
  have hl1 : 1 < l := lt_of_le_of_lt hb.eq_pow.1 hb.eq_pow.2.1
  have hq : q ≠ 0 := fun h0 => hl.ne_zero (by omega) (by simp [h0])
  have := hK.isTensor hq hd
  have : IsFusion ℂ D :=
    { isMultifusion_of_finite_simpleClasses ℂ D hfin with unit_end := IsTensor.unit_end }
  refine isAssociatedFusionCategory_iff.2 ⟨this, hN, r, l, hl, hl1, hd, ?_, hK⟩
  cases o
  · exact Or.inr ⟨rfl, Nat.lt_of_succ_lt hb.1, hb.2⟩
  · exact Or.inl ⟨rfl, hb.2⟩

end StatementNotions
