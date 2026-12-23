import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Basic
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DGPointRing
import Canon.Lemmas.DerivedGeometry.ToDeRham

/-!
# Functions at the initial dg point of a slice

The slice of a prestack under a point is the spectrum of the algebra of the point. It has an initial
dg point, and the ring of the point is `H₀` of the algebra of this dg point, naturally in the point.

## Main definitions and results

* `MainEquivalence.toDGRing`: from the ring of a point to `H₀` of the algebra of a dg point, with
  `MainEquivalence.bijective_toDGRing` and `MainEquivalence.zeroHomologyMap_toDGRing`.
* `MainEquivalence.exists_initialDGPoint`: initial dg points.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace MainEquivalence

section Ring

variable {k : Type u} [CommRing k] {B X Z : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (q : Z ⟶ B) {p : X ⟶ Z} {o a b c : X _⦋0⦌} {x y x' y' : Z _⦋0⦌}

/-- Squares of points under an initial one give commutative squares of rings. -/
theorem pointMap_square (ho : IsStronglyInitial o) {f : Edge o a} {g : Edge a c}
    {f' : Edge o b} {g' : Edge b c} {i : Edge x y} {j : Edge y y'}
    {i' : Edge x x'} {j' : Edge x' y'} (hi : i.edge = p.app _ f.edge) (hj : j.edge = p.app _ g.edge)
    (hi' : i'.edge = p.app _ f'.edge) (hj' : j'.edge = p.app _ g'.edge) :
    pointMap π q i ≫ pointMap π q j = pointMap π q i' ≫ pointMap π q j' := by
  obtain rfl : p.app _ o = x := (f.map p).src_eq.symm.trans ((congrArg _ hi.symm).trans i.src_eq)
  obtain rfl : p.app _ a = y := (f.map p).tgt_eq.symm.trans ((congrArg _ hi.symm).trans i.tgt_eq)
  obtain rfl : p.app _ b = x' :=
    (f'.map p).tgt_eq.symm.trans ((congrArg _ hi'.symm).trans i'.tgt_eq)
  obtain rfl : p.app _ c = y' := (g.map p).tgt_eq.symm.trans ((congrArg _ hj.symm).trans j.tgt_eq)
  obtain rfl : i = f.map p := Edge.ext hi
  obtain rfl : j = g.map p := Edge.ext hj
  obtain rfl : i' = f'.map p := Edge.ext hi'
  obtain rfl : j' = g'.map p := Edge.ext hj'
  obtain ⟨d⟩ := ho.nonempty_edge c
  exact (pointMap_comp_of_isStronglyInitial π (p ≫ q) ho f g d).trans
    (pointMap_comp_of_isStronglyInitial π (p ≫ q) ho f' g' d).symm

end Ring

section Homology

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {x y : Y.points _⦋0⦌}

/-- The ring of a point under a dg point goes to `H₀` of the algebra of the dg point. -/
def toDGRing (i : Edge x ((dgPoints.point Y).app _ v)) :
    pointRing (animatedAlgebras.piZero k) Y.proj x →ₐ[k]
      (algebraOf ((dgPoints.algebra Y).app _ v)).1.zeroHomology :=
  (dgPoints.pointRingEquiv v).symm.toAlgHom.comp (pointMap (animatedAlgebras.piZero k) Y.proj i).hom

/-- For a point equivalent to the dg point this is bijective. -/
theorem bijective_toDGRing {i : Edge x ((dgPoints.point Y).app _ v)} (hi : IsInvertibleEdge i) :
    Function.Bijective (toDGRing i) := by
  have key {A B : CommAlgCat.{u} k} {C : Type u} [CommRing C] [Algebra k C] (e : C ≃ₐ[k] B)
      (f : A ⟶ B) [IsIso f] : Function.Bijective (e.symm.toAlgHom.comp f.hom) :=
    e.symm.bijective.comp (ConcreteCategory.bijective_of_isIso f)
  have : IsIso (pointMap (animatedAlgebras.piZero k) Y.proj i) :=
    isIso_homEquiv_of_isInvertibleEdge (hi.map _)
  rw [toDGRing]
  exact key _ _

/-- Maps of dg points go with the maps of points. -/
theorem zeroHomologyMap_toDGRing {i : Edge x ((dgPoints.point Y).app _ v)}
    {j : Edge y ((dgPoints.point Y).app _ w)} {e : Edge x y}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v w)
    {φ : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (hφ : (dgPoints.algebra Y).app _ E.edge = (algebraEdge φ).edge)
    (h : pointMap (animatedAlgebras.piZero k) Y.proj i ≫
        pointMap (animatedAlgebras.piZero k) Y.proj (E.map (dgPoints.point Y)) =
      pointMap (animatedAlgebras.piZero k) Y.proj e ≫ pointMap (animatedAlgebras.piZero k) Y.proj j)
    (c : pointRing (animatedAlgebras.piZero k) Y.proj x) :
    CommDGAlgCat.zeroHomologyMap φ (toDGRing i c) =
      toDGRing j ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom c) := by
  have key {A B C D : CommAlgCat.{u} k} {P Q : Type u} [CommRing P] [Algebra k P] [CommRing Q]
      [Algebra k Q] (a : P ≃ₐ[k] B) (b : Q ≃ₐ[k] D) {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C}
      {g' : C ⟶ D} (w : f ≫ g = f' ≫ g') (ψ : P → Q) (hψ : ∀ x, g.hom (a x) = b (ψ x)) (c : A) :
      ψ (a.symm.toAlgHom.comp f.hom c) = b.symm.toAlgHom.comp g'.hom (f'.hom c) := by
    refine b.injective ((hψ _).symm.trans ?_)
    simpa using congrArg (fun t => t.hom c) w
  exact key (dgPoints.pointRingEquiv v) (dgPoints.pointRingEquiv w) h
    (CommDGAlgCat.zeroHomologyMap φ) (dgPoints.pointMap_pointRingEquiv E hφ) c

end Homology

section Initial

/-- The slice under a point has an initial dg point, equivalent to the identity. -/
theorem exists_initialDGPoint {k : Type u} [CommRing k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (Y : Prestack k) (z : Y.points _⦋0⦌) :
    ∃ (v : (dgPoints (pointSlice Y z) : SSet.{u + 1}) _⦋0⦌)
      (f : Edge (pointSlice.identityPoint Y z) ((dgPoints.point _).app _ v))
      (i : Edge z ((dgPoints.point Y).app _ ((dgPointsMap (pointSlice.toBase Y z)).app _ v))),
        IsStronglyInitial v ∧ IsInvertibleEdge i ∧
          i.edge = (Hom.points (pointSlice.toBase Y z)).app _ f.edge := by
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base (pointSlice Y z)
  have hz : IsStronglyInitial (pointSlice.identityPoint Y z) :=
    HomInitial.isStronglyInitial_identity z
  have hF := isEquivalence_dgPoints_fst hT (pointSlice Y z)
  obtain ⟨v, f, hf⟩ := hF.exists_edge_to_app (pointSlice.identityPoint Y z)
  let p := Hom.points (pointSlice.toBase Y z)
  exact ⟨v, f, (f.map p).ofEq (pointSlice.toBase_identityPoint Y z) rfl,
    hF.isStronglyInitial_of_app (hz.of_invStruct hf.nonempty_invStruct.some),
    isInvertibleEdge_of_edge_eq (f := f.map p) rfl (hf.map p), rfl⟩

variable {k : Type u} [CommRing k] {Y : Prestack k} {z z' : Y.points _⦋0⦌}

/-- The algebra of a dg point of a slice is that of its image. -/
theorem algebraVertex_slice (v : (dgPoints (pointSlice Y z) : SSet.{u + 1}) _⦋0⦌) :
    (dgPoints.algebra (pointSlice Y z)).app _ v = algebraVertex (algebraOf
      ((dgPoints.algebra Y).app _ ((dgPointsMap (pointSlice.toBase Y z)).app _ v))) := by
  rw [algebraVertex_algebraOf]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra _) (op ⦋0⦌)) v).symm

end Initial

end MainEquivalence
