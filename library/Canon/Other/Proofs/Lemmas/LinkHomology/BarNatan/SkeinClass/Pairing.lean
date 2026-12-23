import Canon.Other.Proofs.Category.TraceGroup
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CurveDiscsFactor
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The pairings of the trace group with the crossingless tangles

The morphisms from a crossingless tangle into an object of the graded category are free on the
dotted discs of their curves, so an endomorphism of the object has a graded trace on them. This
gives for each crossingless tangle a trace with values in Laurent polynomials. On the identity of
an object it is a shift of the power of `q + q⁻¹` by the number of curves.
-/

namespace Canon.BarNatan

open CategoryTheory LaurentPolynomial LinkHomology

variable {n : ℕ} {k : Type*} [CommRing k]

variable (R : PlanarMatching 0 n)

/-- The labellings of the curves between a crossingless tangle and an object. -/
abbrev PairingLabel (X : GradedDottedCob k n) : Type :=
  BoundaryCurve (Smoothing.bare R) X.toDottedCob.smoothing → KhovanovLabel

/-- The degree of a labelling, the shift counted. -/
def pairingWeight (X : GradedDottedCob k n) (x : PairingLabel R X) : ℤ :=
  X.shift + (-∑ c, (x c).degree - (Smoothing.bare R).numArcs)

/-- The matrix entries of composition with a morphism. -/
noncomputable def pairingEntry {X Y : GradedDottedCob k n} (f : X ⟶ Y) (x : PairingLabel R X)
    (y : PairingLabel R Y) : k :=
  (curveBasis k (⟨Smoothing.bare R⟩ : DottedCob k n) Y.toDottedCob).repr
    (curveBasis k (⟨Smoothing.bare R⟩ : DottedCob k n) X.toDottedCob x ≫ f.1) y

theorem pairingEntry_add {X Y : GradedDottedCob k n} (f g : X ⟶ Y) (x : PairingLabel R X)
    (y : PairingLabel R Y) :
    pairingEntry R (f + g) x y = pairingEntry R f x y + pairingEntry R g x y := by
  simp only [pairingEntry, show (f + g).1 = f.1 + g.1 from rfl, Preadditive.comp_add, map_add,
    Finsupp.add_apply]

theorem pairingEntry_comp {X Y Z : GradedDottedCob k n} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : PairingLabel R X) (z : PairingLabel R Z) :
    pairingEntry R (f ≫ g) x z = ∑ y, pairingEntry R f x y * pairingEntry R g y z := by
  show (curveBasis k _ Z.toDottedCob).repr (_ ≫ f.1 ≫ g.1) z = _
  rw [← Category.assoc]
  conv_lhs => rw [← (curveBasis k (⟨Smoothing.bare R⟩ : DottedCob k n) Y.toDottedCob).sum_repr
    (curveBasis k _ X.toDottedCob x ≫ f.1)]
  simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  rfl

theorem pairingEntry_eq_zero {X Y : GradedDottedCob k n} (f : X ⟶ Y) {x : PairingLabel R X}
    {y : PairingLabel R Y} (h : pairingWeight R X x ≠ pairingWeight R Y y) :
    pairingEntry R f x y = 0 := by
  refine curveBasis_repr_eq_zero
    (DottedCob.comp_mem_homogeneous (curveBasis_mem_homogeneous _ _ x) f.2) fun he => h ?_
  simp only [pairingWeight]
  linarith [he]

theorem pairingEntry_smul_id (X : GradedDottedCob k n) (c : k) (x : PairingLabel R X) :
    pairingEntry R (c • 𝟙 X) x x = c := by
  have h : (c • 𝟙 X : X ⟶ X).1 = c • 𝟙 X.toDottedCob := rfl
  rw [pairingEntry, h, Linear.comp_smul, Category.comp_id, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- The graded trace of an endomorphism on the morphisms out of a crossingless tangle. -/
noncomputable def pairingTrace (X : GradedDottedCob k n) : (X ⟶ X) →+ k[T;T⁻¹] :=
  AddMonoidHom.mk' (fun f => ∑ x, C (pairingEntry R f x x) * T (pairingWeight R X x)) fun f g => by
    simp only [pairingEntry_add, map_add, add_mul, Finset.sum_add_distrib]

theorem pairingTrace_comm {X Y : GradedDottedCob k n} (f : X ⟶ Y) (g : Y ⟶ X) :
    pairingTrace R X (f ≫ g) = pairingTrace R Y (g ≫ f) := by
  simp only [pairingTrace, AddMonoidHom.mk'_apply, pairingEntry_comp, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : pairingWeight R X x = pairingWeight R Y y
  · rw [h, mul_comm (pairingEntry R f x y)]
  · simp [pairingEntry_eq_zero R f h]

variable (k) in
open scoped Classical in
/-- The trace that a crossingless tangle gives on the trace group. -/
noncomputable def pairing : TraceGroup (GradedDottedCob k n) →+ k[T;T⁻¹] :=
  QuotientAddGroup.lift _ (DirectSum.toAddMonoid fun X => pairingTrace R X) <|
    (AddSubgroup.closure_le _).2 <| by
      rintro _ ⟨⟨X, Y, f, g⟩, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, DirectSum.toAddMonoid_of]
      exact sub_eq_zero.2 (pairingTrace_comm R f g)

open scoped Classical in
theorem pairing_universalTrace (X : GradedDottedCob k n) (f : X ⟶ X) :
    pairing k R (TraceGroup.universalTrace X f) = pairingTrace R X f := by
  simp only [pairing, TraceGroup.universalTrace]
  exact (QuotientAddGroup.lift_mk' _ _ _).trans (DirectSum.toAddMonoid_of _ _ _)

/-- On a multiple of an identity the pairing counts the curves. -/
theorem pairing_smul_id (X : GradedDottedCob k n) (c : k) :
    pairing k R (TraceGroup.universalTrace X (c • 𝟙 X)) =
      C c * T (X.shift - (Smoothing.bare R).numArcs) *
        (T 1 + T (-1)) ^ Fintype.card
            (BoundaryCurve (Smoothing.bare R) X.toDottedCob.smoothing) := by
  rw [pairing_universalTrace]
  simp only [pairingTrace, AddMonoidHom.mk'_apply, pairingEntry_smul_id, mul_assoc,
      ← Finset.mul_sum]
  congr 1
  have h : (T 1 + T (-1) : k[T;T⁻¹]) = ∑ l : KhovanovLabel, T (-l.degree) := by
    rw [show (Finset.univ : Finset KhovanovLabel) = {.x, .one} from by decide,
      Finset.sum_pair (by decide)]
    rfl
  have hprod : ∀ (s : Finset (BoundaryCurve (Smoothing.bare R) X.toDottedCob.smoothing))
      (e : BoundaryCurve (Smoothing.bare R) X.toDottedCob.smoothing → ℤ),
      ∏ c ∈ s, (T (e c) : k[T;T⁻¹]) = T (∑ c ∈ s, e c) := by
    classical
    intro s e
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, T_add]
  rw [h, ← Finset.card_univ, ← Finset.prod_const, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hprod, ← T_add, pairingWeight, Finset.sum_neg_distrib]
  congr 1
  ring

end Canon.BarNatan
