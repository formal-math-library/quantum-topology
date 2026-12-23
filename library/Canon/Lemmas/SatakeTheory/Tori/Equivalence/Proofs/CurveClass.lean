import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ProjectiveLineAdjointable
import Canon.Lemmas.LanglandsStatement.Proofs.TuplesAdjointable
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.TupleProducts

/-!
# A class of degree two on a curve and its sums on the powers

A class of degree two on the de Rham prestack of a proper scheme `X` is pulled back along all
projections of the power `X^J` and summed.  If for one `n` the `n`-th powers of these sums vanish
for all finite `J`, the class is zero.

See more: Laumon, *Transformation de Fourier généralisée*, Section 6.

## Main results

* `SatakeTheory.Tori.eq_zero_of_classPower_powerClass`: the vanishing.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
open AlgebraicGeometry LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditiveColours RK1.preadditive_hoSheaves

variable {k : Type u} [Field k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k)))
  {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
  (c : unitSheaf (tuplesDeRham X PUnit.{u + 1}) ⟶
    (hoPullback (toPoint (tuplesDeRham X PUnit.{u + 1}))).obj L)

/-- The sum of the pullbacks of a class along the projections of a power. -/
def powerClass (J : Type u) [Fintype J] : unitSheaf (tuplesDeRham X J) ⟶
    (hoPullback (toPoint (tuplesDeRham X J))).obj L :=
  ∑ j, RK1.pointClassPullback (tuplesDiagonal X fun _ => j) c

/-- Pullback of classes as an additive map. -/
def pullbackHom {V W : Prestack k} (f : W ⟶ V) :
    (unitSheaf V ⟶ (hoPullback (toPoint V)).obj L) →+
      (unitSheaf W ⟶ (hoPullback (toPoint W)).obj L) where
  toFun := RK1.pointClassPullback f
  map_zero' := RK1.pointClassPullback_zero f
  map_add' := RK1.pointClassPullback_add f

/-- Pullback along a map of labels. -/
theorem pullback_powerClass {J K : Type u} [Fintype J] (φ : J → K) :
    RK1.pointClassPullback (tuplesDiagonal X φ) (powerClass X c J) =
      ∑ j, RK1.pointClassPullback (tuplesDiagonal X fun _ => φ j) c := by
  refine (map_sum (pullbackHom (tuplesDiagonal X φ)) _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  have h : tuplesDiagonal X φ ≫ tuplesDiagonal X (fun _ => j) =
      tuplesDiagonal X fun _ : PUnit.{u + 1} => φ j :=
    (tuplesDiagonal_comp X (fun _ => j) φ).symm
  have h' := RK1.pointClassPullback_comp (tuplesDiagonal X φ) (tuplesDiagonal X fun _ => j) c
  rw [h] at h'
  exact h'

/-- The class of a disjoint union of labels. -/
theorem powerClass_sum (J K : Type u) [Fintype J] [Fintype K] :
    powerClass X c (J ⊕ K) =
      RK1.pointClassPullback (tuplesDiagonal X Sum.inl) (powerClass X c J) +
        RK1.pointClassPullback (tuplesDiagonal X Sum.inr) (powerClass X c K) := by
  rw [pullback_powerClass, pullback_powerClass]
  exact Fintype.sum_sum_type _

/-- The class of one label. -/
theorem powerClass_punit : powerClass X c PUnit.{u + 1} = c := by
  have h : tuplesDiagonal X (fun _ : PUnit.{u + 1} => PUnit.unit.{u + 1}) = 𝟙 _ :=
    tuplesDiagonal_id X
  refine (Fintype.sum_unique _).trans ?_
  have h' := RK1.pointClassPullback_id c
  rw [← h] at h'
  exact h'

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- The zero class is zero in the monoidal homotopy category. -/
theorem colourClass_eq_zero_iff {Y : Prestack k}
    {e : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L} : colourClass hm e = 0 ↔ e = 0 := by
  have h0 : colourClass hm (0 : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) = 0 := by
    have h := colourClass_add hm (0 : unitSheaf Y ⟶ (hoPullback (toPoint Y)).obj L) 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  exact ⟨fun h => (colourClass_bijective hm).1 (h.trans h0.symm), fun h => h ▸ h0⟩

/-- **The sums of a non-zero class on the powers are not nilpotent of a fixed order.** -/
theorem eq_zero_of_classPower_powerClass [IsProper X.hom]
    (i : letI := RK1.hasShift_hoSheaves (Prestack.point k);
      L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧) (n : ℕ)
    (h : ∀ (J : Type u) [Fintype J], classPower (colourClass hm (powerClass X c J)) n = 0) :
    c = 0 := by
  induction n with
  | zero =>
    have h₀ : 𝟙 (𝟙_ (ColoursQCoh hm (tuplesDeRham X PUnit.{u + 1}))) = 0 := h PUnit
    refine (colourClass_eq_zero_iff hm).1 ?_
    rw [← Category.id_comp (colourClass hm c), h₀, zero_comp]
  | succ n ih =>
    cases n with
    | zero =>
      have h₁ := h PUnit
      rw [classPower_one] at h₁
      have h₂ := (colourClass_eq_zero_iff hm).1 ((cancel_mono _).1 (h₁.trans zero_comp.symm))
      rwa [powerClass_punit] at h₂
    | succ n =>
      refine ih fun J _ => ?_
      have h' := h (J ⊕ J)
      rw [powerClass_sum, colourClass_add] at h'
      exact classPower_colourClass_eq_zero_of_add hm i
        (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
          isUniversallyLeftAdjointable_projectiveLine J) (isPullback_tuplesDiagonal X J J) (h J) h'

end SatakeTheory.Tori
