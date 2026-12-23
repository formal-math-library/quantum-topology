import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Degrees
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Pieces

/-!
# The D-module of the bundles of given degrees

An open and closed part of a prestack in groupoids has a D-module that is trivial on the part and
vanishes off it.  On a curve the bundles of given degrees along characters are such a part of the
stack of bundles.

## Main definitions

* `SatakeTheory.Tori.offPart P`: the points off a part.
* `SatakeTheory.Tori.IsLineOn`: D-modules that are invertible on some points and zero on others.

## Main results

* `SatakeTheory.Tori.exists_partSheaf`: the D-module of an open and closed part.
* `SatakeTheory.Tori.exists_degreeSheaf`: the D-module of the bundles of given degrees, which
  vanishes on those of other degrees by `SatakeTheory.Tori.HasDegrees.offPart`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack ClassicalLanglands AlgebraicGeometry
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo sheafClass pullbackClass)
open scoped ZeroObject

noncomputable section

namespace SatakeTheory.Tori

section Part

variable {k : Type u} [Field k]

/-- The points that lie in a part over no non-zero reduced algebra. -/
def offPart {Y : ClassicalPrestack k} (P : ObjectProperty Y.obj) : ObjectProperty Y.obj := fun a =>
  ∀ b, (a ⟶ b) → IsReduced (Y.p.obj b) → Nontrivial (Y.p.obj b) → ¬ P b

variable {Y : ClassicalPrestack k} {P : ObjectProperty Y.obj}

/-- The points off a part pass to targets. -/
theorem offPart_of_hom {a b : Y.obj} (φ : a ⟶ b) (h : offPart P a) : offPart P b := fun c ψ =>
  h c (φ ≫ ψ)

/-- A D-module is invertible on some points and zero on others. -/
def IsLineOn [CharZero k] (D E : ObjectProperty Y.obj)
    (M : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  (∀ {Z : ClassicalPrestack k} (G : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory), (∀ z, D (G.obj z)) →
    IsUnit (pullbackClass (deRhamMap G) (sheafClass M))) ∧
  ∀ {Z : ClassicalPrestack k} (G : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory), (∀ z, E (G.obj z)) →
    IsZero ((sheafPullback (deRhamMap G)).obj (hoObj M))

variable (P) (hP : ∀ {a b : Y.obj}, (a ⟶ b) → P a → P b)

/-- A part and what lies off it. -/
def partPiece (i : Bool) : ClassicalPrestack k :=
  match i with
  | true => restrictPoints Y P hP
  | false => restrictPoints Y (offPart P) offPart_of_hom

/-- The inclusions of a part and what lies off it. -/
def partPieceMap (i : Bool) : (partPiece P hP i).toBasedCategory ⥤ᵇ Y.toBasedCategory :=
  match i with
  | true => restrictPointsι Y P hP
  | false => restrictPointsι Y (offPart P) offPart_of_hom

variable [CharZero k] (hcov : ∀ a : Y.obj, IsReduced (Y.p.obj a) →
    ∃ (n : ℕ) (e : Fin n → Y.p.obj a), CompleteOrthogonalIdempotents e ∧
      ∀ (l : Fin n) (b : Y.obj) (φ : a ⟶ b), IsReduced (Y.p.obj b) →
        (Y.p.map φ).hom (e l) = 1 → P b ∨ offPart P b)

include hcov in
/-- **D-modules decompose** into those on an open and closed part and those off it. -/
theorem isEquivalence_pi'_partPieceMap :
    (Functor.pi' fun i => sheafPullback (deRhamMap (partPieceMap P hP i))).IsEquivalence := by
  refine isEquivalence_pi'_sheafPullback _ ?_ ?_ ?_
  · rintro (_ | _) z z' _ _
    · exact ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩
    · exact ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩
  · rintro (_ | _) (_ | _) z z' hr hn ⟨f⟩
    · rfl
    · exact (z.property z'.obj f hr hn z'.property).elim
    · exact (z'.property z'.obj (𝟙 _) hr hn (hP f z.property)).elim
    · rfl
  · intro a ha
    obtain ⟨n, e, he, h⟩ := hcov a ha
    refine ⟨n, e, he, fun l b φ hr hl => ?_⟩
    obtain hb | hb := h l b φ hr hl
    · exact ⟨true, ⟨b, hb⟩, ⟨𝟙 b⟩⟩
    · exact ⟨false, ⟨b, hb⟩, ⟨𝟙 b⟩⟩

/-- A sheaf that is zero pulls back to zero. -/
theorem isZero_obj_sheafPullback {S T : Prestack k} (f : S ⟶ T) {M : qcohHo.obj (op T)}
    (hM : IsZero M) : IsZero ((sheafPullback f).obj M) := by
  obtain ⟨_, _, _, _, _, _, -, hf, -⟩ := Prestack.exists_triangulated_qcohHo (k := k)
  have := hf f
  exact (qcohHo.map f.op).toFunctor.map_isZero hM

include hP hcov in
/-- **The D-module of an open and closed part** is trivial on the part and zero off it. -/
theorem exists_partSheaf :
    ∃ δ : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌, IsLineOn P (offPart P) δ := by
  have hE := isEquivalence_pi'_partPieceMap P hP hcov
  let E := Functor.pi' fun i => sheafPullback (deRhamMap (partPieceMap P hP i))
  have hz := Prestack.isStableCategory_qcoh (deRham (partPiece P hP false))
  have := hz.quasicategory
  have : HasZeroObject (qcohHo.obj (op (deRham (partPiece P hP false)))) :=
    hasZeroObject_hoFunctor hz.exists_zero
  obtain ⟨x, hx⟩ := Prestack.exists_sheafClass_eq
    (1 : Prestack.SheafClasses (deRham (partPiece P hP true)))
  let Q : ∀ i, qcohHo.obj (op (deRham (partPiece P hP i))) :=
    Bool.rec (0 : qcohHo.obj (op (deRham (partPiece P hP false)))) (hoObj x)
  have h₀ : IsZero (Q false) := isZero_zero _
  obtain ⟨δ, hδ⟩ := Truncated.HomotopyCategory.mk_surjective (E.objPreimage Q)
  have hQ (i : Bool) : Nonempty ((sheafPullback (deRhamMap (partPieceMap P hP i))).obj (hoObj δ) ≅
      Q i) := by
    rw [show hoObj δ = E.objPreimage Q from hδ]
    exact ⟨(Pi.eval _ i).mapIso (E.objObjPreimageIso Q)⟩
  refine ⟨δ, fun {Z} G hG => ?_, fun {Z} G hG => ?_⟩
  · have h : pullbackClass (deRhamMap (restrictPointsι Y P hP)) (sheafClass δ) = 1 :=
      (Prestack.pullbackClass_sheafClass _ _).trans
        ((Prestack.sheafClass_eq_iff.2 (hQ true)).trans hx)
    rw [show deRhamMap G = deRhamMap (restrictPointsLift G hG) ≫ deRhamMap (restrictPointsι Y P hP)
      from ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl),
      ← Prestack.pullbackClass_pullbackClass, h, map_one]
    exact isUnit_one
  · have h := isZero_obj_sheafPullback (deRhamMap (restrictPointsLift (hP := offPart_of_hom) G hG))
      (h₀.of_iso (hQ false).some)
    rw [show deRhamMap G = deRhamMap (restrictPointsLift (hP := offPart_of_hom) G hG) ≫
        deRhamMap (restrictPointsι Y (offPart P) offPart_of_hom) from
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl), sheafPullback_comp]
    exact h

end Part

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {r : ℕ} {χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H)}
  {d : Fin r → ℤ}

/-- Bundles of other degrees are off those of the given degrees. -/
theorem HasDegrees.offPart {d' : Fin r → ℤ} {P : BunPoint X (hopfGroup k H)}
    (h : HasDegrees χ d' P) (hd : d' ≠ d) :
    offPart (k := k) (Y := bunStack X (hopfGroup k H)) (HasDegrees χ d) P := fun _ m _ hn h' =>
  hd ((h.of_hom m).eq hn h')

variable (χ d) [CharZero k] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- **The D-module of the bundles of given degrees** is trivial on them and zero off them. -/
theorem exists_degreeSheaf :
    ∃ δ : (Prestack.QCoh (deRham (k := k) (bunStack X (hopfGroup k H))) : SSet.{u + 1}) _⦋0⦌,
      IsLineOn (k := k) (Y := bunStack X (hopfGroup k H)) (HasDegrees χ d)
        (offPart (HasDegrees χ d)) δ :=
  exists_partSheaf (k := k) (Y := bunStack X (hopfGroup k H)) (HasDegrees χ d)
    (fun m h => h.of_hom m) fun P _ => by
      obtain ⟨n, e, he, h⟩ := exists_degrees_cover χ P
      refine ⟨n, e, he, fun l Q m _ hl => ?_⟩
      obtain ⟨d', hd'⟩ := h l Q m hl
      obtain rfl | hd := eq_or_ne d' d
      · exact .inl hd'
      · exact .inr (hd'.offPart hd)

end SatakeTheory.Tori

end
