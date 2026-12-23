import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AlgebraicClosure
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WeightMaps

/-!
# Complexes without cohomology, with coefficients in a larger field

Let `K` be a field that is algebraic over the ring of coefficients of an abelian category. A direct
summand of a bounded complex, after the extension of scalars to `K`, is zero if its cohomology is.

## Main result

* `WebsterWilliamson.ScalarExtension.isZero_of_isZero_homology`
-/

open CategoryTheory Limits Idempotents DerivedCategory Pretriangulated Triangulated

noncomputable section

namespace WebsterWilliamson

section

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C]
  [Pretriangulated D] (E : C ⥤ D) [E.CommShift ℤ] [E.IsTriangulated] {T : Triangle C}
  (hT : T ∈ distTriang C) {M : D} (r : Retract M (E.obj T.obj₂))

include hT

/-- A direct summand of the second object of a triangle is one of the first object, if it has no map
to the third object. -/
theorem nonempty_retract_obj₁ (h : r.r ≫ r.i ≫ E.map T.mor₂ = 0) :
    Nonempty (Retract M (E.obj T.obj₁)) := by
  have h' : r.i ≫ E.map T.mor₂ = 0 := by rw [← cancel_epi r.r, h, comp_zero]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (E.map_distinguished _ hT) r.i h'
  exact ⟨g, E.map T.mor₁ ≫ r.r,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r.r) hg.symm).trans r.retract)⟩

/-- A direct summand of the second object of a triangle is one of the third object, if it has no map
from the first object. -/
theorem nonempty_retract_obj₃ (h : E.map T.mor₁ ≫ r.r ≫ r.i = 0) :
    Nonempty (Retract M (E.obj T.obj₃)) := by
  have h' : E.map T.mor₁ ≫ r.r = 0 := by rw [← cancel_mono r.i, Category.assoc, h, zero_comp]
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (E.map_distinguished _ hT) r.r h'
  exact ⟨r.i ≫ E.map T.mor₂, g,
    (Category.assoc _ _ _).trans ((congrArg (r.i ≫ ·) hg.symm).trans r.retract)⟩

end

namespace ScalarExtension

variable {R K A : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K] [Category* A]
  [Abelian A] [Linear R A] [HasDerivedCategory A]

/-- A map from a complex in degrees up to `d` to a complex in degrees from `d` on vanishes, if its
cohomology in degree `d` does. This stays true after a flat extension of scalars. -/
theorem eq_zero_of_map_homologyFunctor {X Y : Plus A} (d : ℤ) [X.IsLE d] [Y.IsGE d]
    {f : (of R K _ ⋙ toKaroubi _).obj X ⟶ (of R K _ ⋙ toKaroubi _).obj Y}
    (h : (mapKaroubi R K (Plus.homologyFunctor A d)).map f = 0) : f = 0 := by
  have := Module.Flat.of_faithfulSMul R K
  have h1 : Function.Injective ((Plus.homologyFunctor A d).mapLinearMap R (X := X) (Y := Y)) :=
    (injective_iff_map_eq_zero _).2 fun g hg ↦ Plus.ι.map_injective
      ((eq_zero_of_homology_map (X := Plus.ι.obj X) (Y := Plus.ι.obj Y) d hg).trans
        (Functor.map_zero _ _ _).symm)
  have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := K) _ h1
  exact Karoubi.hom_ext _ _ (h2 (congrArg Karoubi.Hom.f h |>.trans (map_zero _).symm))

variable [CharZero K] [Algebra.IsAlgebraic R K] {M : Karoubi (ScalarExtension R K (Plus A))}

/-- A direct summand of a complex in degrees from `d` on is a direct summand of the truncation in
degrees above `d`, if it has no cohomology in degree `d`. -/
theorem nonempty_retract_truncGT {L : Plus A} (d : ℤ) [L.IsGE d]
    (r : Retract M ((of R K _ ⋙ toKaroubi _).obj L))
    (h : IsZero ((mapKaroubi R K (Plus.homologyFunctor A d)).obj M)) :
    Nonempty (Retract M ((of R K _ ⋙ toKaroubi _).obj
      ((Plus.TStructure.t.truncGT d).obj L))) := by
  let t : TStructure (Plus A) := Plus.TStructure.t
  have : Plus.IsLE ((t.truncLE d).obj L) d := inferInstanceAs (t.IsLE _ _)
  have h₁ : (of R K _ ⋙ toKaroubi _).map ((t.truncLEι d).app L) ≫ r.r ≫ r.i = 0 := by
    refine eq_zero_of_map_homologyFunctor d ?_
    rw [Functor.map_comp, Functor.map_comp, h.eq_of_tgt ((mapKaroubi R K _).map r.r) 0,
      zero_comp, comp_zero]
  exact nonempty_retract_obj₃ _ (t.triangleLEGT_distinguished d L) r h₁

/-- A direct summand of a bounded complex, with coefficients in a larger field, is zero if its
cohomology is. -/
theorem isZero_of_isZero_homology {L : Plus A} {b : ℤ} (hL : L.IsLE b)
    (r : Retract M ((of R K _ ⋙ toKaroubi _).obj L))
    (h : ∀ j, IsZero ((mapKaroubi R K (Plus.homologyFunctor A j)).obj M)) : IsZero M := by
  let t : TStructure (Plus A) := Plus.TStructure.t
  obtain ⟨a, ha⟩ : ∃ a, L.IsGE a := by
    obtain ⟨a, ha⟩ := L.property
    exact ⟨a, (L.isGE_ι_obj_iff a).1 ha⟩
  have h1 (n : ℕ) : ∃ L' : Plus A, L'.IsLE b ∧ L'.IsGE (a + n) ∧
      Nonempty (Retract M ((of R K _ ⋙ toKaroubi _).obj L')) := by
    induction n with
    | zero => exact ⟨L, hL, by simpa using ha, ⟨r⟩⟩
    | succ n ih =>
      obtain ⟨L', h1, h2, ⟨r⟩⟩ := ih
      refine ⟨(t.truncGT (a + n)).obj L', inferInstanceAs (t.IsLE _ _), ?_,
        nonempty_retract_truncGT _ r (h _)⟩
      rw [Nat.cast_succ, ← add_assoc]
      exact inferInstanceAs (t.IsGE _ _)
  obtain ⟨L', h2, h3, ⟨r⟩⟩ := h1 (b + 1 - a).toNat
  exact .of_mono r.i ((of R K _ ⋙ toKaroubi _).map_isZero
    (t.isZero L' b (a + (b + 1 - a).toNat) (by lia)))

end WebsterWilliamson.ScalarExtension
