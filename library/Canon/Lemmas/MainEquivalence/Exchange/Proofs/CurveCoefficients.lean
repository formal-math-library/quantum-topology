import Canon.Lemmas.MainEquivalence.Exchange.Proofs.LargerBundles
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.MovingPoints
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PieceCoefficients
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PointedCoefficients
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ProductCoefficients
import Canon.MainEquivalence.ChangedBundle

/-!
# Coefficients of integrals over a curve

Let the loops of a Whittaker orbit at a point `x` of a curve change a bundle.  Let a crystal on
bundles with a point of the curve have no coefficients at the changed bundles, neither with the
point `x` nor with points off `x`.  Then the integral over the curve of its product with a crystal
on the curve has no coefficient there.

## Main results

* `SatakeTheory.MainEquivalence.hasNoCoefficientAlong_movingPoints`: products at moving points.
* `SatakeTheory.MainEquivalence.RegluedRoot.isZero_coefficient_integral`: integrals over the curve.
-/

noncomputable section

universe u

open CategoryTheory Opposite SSet AlgebraicGeometry InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
  LanglandsSpectral HopfAlgebra SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
  SatakeTheory.CoarseFunctor.Frame
open ClassicalLanglands hiding productMap
open Algebra.TensorProduct (productMap)
open CategoryTheory.Limits (IsZero)
open DerivedGeometry.Prestack (SheafClasses isStableCategory_qcoh pullbackClass schemeDeRham
  sheafClass sheafPullback)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

section Algebras

variable {k : Type u} [Field k] {B R S : Type u} [CommRing B] [Algebra k B] [CommRing R]
  [Algebra k R] [CommRing S] [Algebra k S]

/-- The ground field adds nothing to a tensor product. -/
theorem bijective_productMap_ground (i : k →ₐ[k] S) {j : R →ₐ[k] S} (hj : Function.Bijective j) :
    Function.Bijective (productMap i j) := by
  have h : productMap i j = j.comp (Algebra.TensorProduct.lid k R).toAlgHom :=
    Algebra.TensorProduct.ext' fun c s => by
      have hc : i c = algebraMap k S c := i.commutes c
      simp [hc, Algebra.smul_def]
  exact h ▸ hj.comp (Algebra.TensorProduct.lid k R).bijective

/-- A tensor product of smooth algebras is smooth. -/
theorem smooth_of_bijective_productMap [Algebra.Smooth k B] [Algebra.Smooth k R] {i : B →ₐ[k] S}
    {j : R →ₐ[k] S} (h : Function.Bijective (productMap i j)) : Algebra.Smooth k S :=
  have : Algebra.Smooth k (TensorProduct k B R) := .comp k B _
  .of_equiv (AlgEquiv.ofBijective _ h)

attribute [local instance] sectionsAlgebra in
/-- Points of a smooth scheme other than a given closed one are in affine open parts without it. -/
theorem exists_smooth_affine_notMem {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {v z : X.left} (hz : IsClosed {z}) (h : v ≠ z) :
    ∃ (B : CommAlgCat.{u} k) (_ : Algebra.Smooth k B) (q : testScheme B ⟶ X),
      v ∈ Set.range q.left ∧ z ∉ Set.range q.left := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hv, hWz⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (show v ∈ ({z} : Set X.left)ᶜ from h) hz.isOpen_compl
  have h := hW.range_fromSpec
  exact ⟨.of k Γ(X.left, W), SmoothCrystals.smooth_functions hW, SmoothCrystalsLight.openPoint hW,
    h.ge hv, fun hz => hWz (h.le hz) rfl⟩

end Algebras

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Coefficients of a crystal at a point are those of its restriction to the affine scheme. -/
theorem coefficient_chartRestriction {W : ClassicalPrestack k} {w : W.obj}
    [hw : Algebra.Smooth k (W.p.obj w)] {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    (f : S ⟶ W.p.obj w) (ψ : W.p.obj w) (N : StableHomotopy (isStableCategory_qcoh W.deRham)) :
    haveI : Algebra.Smooth k ((ofFunctor ((Scheme.schemePoints (.of k)).obj
      (pointSpec w))).p.obj ⟨_, 𝟙 _⟩) := hw
    (coefficient (X := ofFunctor ((Scheme.schemePoints (.of k)).obj (pointSpec w)))
      ⟨W.p.obj w, 𝟙 _⟩ f.hom ψ).obj ((chartRestriction w).obj N) =
        (coefficient w f.hom ψ).obj N := by
  have h : chartRestriction (X := ofFunctor ((Scheme.schemePoints (.of k)).obj (pointSpec w)))
      (schemePoint (𝟙 (pointSpec w))) = 𝟭 _ :=
    (congrArg (StableHomotopy.map _ (isStableCategory_qcoh _))
      (pointRestriction_schemePoint (𝟙 (pointSpec w)))).trans ((congrArg sheafPullback
        ((schemeDeRham k).map_id (pointSpec w))).trans (Prestack.sheafPullback_id _))
  exact congrArg (fun t => (exponentialTwist ψ ⋙ directImage f.hom).obj
    ((moduleCrystal k (W.p.obj w)).inv.obj (t.obj ((chartRestriction w).obj N)))) h

section Moving

variable {X : Over (Spec (CommRingCat.of k))} (ι : Type u) [Unique ι] {B : ClassicalPrestack k}
  {E F : StableHomotopy (isStableCategory_qcoh (B.prod (pointsStack X ι)).deRham)}
  {c : SheafClasses (tuplesDeRham X ι)}

/-- **Crystals at moving points have no coefficient** along a map where the crystals of which they
are multiples have none. -/
theorem hasNoCoefficientAlong_movingPoints
    (hE : sheafClass E.as.as = pullbackClass (Tori.tuplePart B ι) c * sheafClass F.as.as)
    {w w' : B.obj} (n : w ⟶ w') [hw' : Algebra.Smooth k (B.p.obj w')] {ψ : B.p.obj w}
    {ψ' : B.p.obj w'} (hψ : (B.p.map n).hom ψ = ψ') {R S S' : CommAlgCat.{u} k}
    [Algebra.Smooth k S'] {f : S ⟶ B.p.obj w} {i : R ⟶ S'} {j : S ⟶ S'} {g : S' ⟶ B.p.obj w'}
    (hg : g.hom.toRingHom.Smooth) (b : testScheme R ⟶ X) (h : j ≫ g = f ≫ B.p.map n)
    (hS : Function.Bijective (productMap i.hom j.hom))
    (hA : Function.Bijective (productMap (i ≫ g).hom (B.p.map n).hom))
    (hF : haveI : Algebra.Smooth k ((B.prod (pointsStack X ι)).p.obj
        (pointWithTuple ι w' (testHom (i ≫ g) ≫ b))) := hw'
      IsZero ((coefficient (pointWithTuple ι w' (testHom (i ≫ g) ≫ b)) g.hom ψ').obj F)) :
    HasNoCoefficientAlong f ψ ((hoPull (deRhamMap (movingPoints X ι w))).obj E) b := by
  subst hψ
  have hc := sheafClass_movingPoints hE n (testHom_comp_comp i g b).symm
  obtain ⟨x, hx⟩ := Prestack.exists_sheafClass_eq (pullbackClass (pointTuple ι (testHom i ≫ b)) c)
  rw [← hx, Prestack.pullbackClass_sheafClass, ← Skeleton.toSkeleton_tensorObj] at hc
  obtain ⟨e⟩ := Prestack.toSkeleton_eq_toSkeleton_iff.1 hc
  refine ⟨S', B.p.obj w', i, j, g, B.p.map n, inferInstance, hw', h, hS, hA, ?_⟩
  have : Algebra.Smooth k ((B.prod (pointsStack X ι)).p.obj
    (pointWithTuple ι w' (testHom (i ≫ g) ≫ b))) := hw'
  exact isZero_coefficient_of_product (W := B.prod (pointsStack X ι))
    (w := pointWithTuple ι w' (testHom (i ≫ g) ≫ b)) g hg ((B.p.map n).hom ψ) _
      (N := (toSheafColours _).obj (hoObj x)) e hF

end Moving

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {y : testScheme (CommAlgCat.of k k) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage (ratPoint y))}
  {ht : IsUniformizerAt (ratPoint y) t} {ι : Type u} [Finite ι] {Λ Λ' : Type*} [AddCommGroup Λ]
  [AddCommGroup Λ'] {D : CellDatum k H ι Λ Λ'} {b : D.P.Base} {m : ι → ℤ}

/-- **Integrals over the curve have no coefficient at a changed bundle** if the crystal has none
there, with points of the curve. -/
theorem RegluedRoot.isZero_coefficient_integral {E F : StableHomotopy (isStableCategory_qcoh
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)}
    {d : SheafClasses (tuplesDeRham X (Labels.{u} 0))} (hE : sheafClass E.as.as =
      pullbackClass (Tori.tuplePart (squareRootGerbe L) _) d * sheafClass F.as.as)
    {N : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    {η : E ⟶ (sheafPullback (Tori.bundlePart X (squareRootGerbe L) _)).obj N}
    (hη : (sheafPullback (Tori.bundlePart X (squareRootGerbe L) _)).IsUniversalArrowTo η)
    {P : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k P.algebra]
    (c : RegluedRoot L P (toOrbit D b m 0 P.algebra)
      (loopSection k H _ (D.orbitLoop b m 0 P.algebra)))
    [hc : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)]
    (h₀ : ∀ i : CommAlgCat.of k k ⟶ (squareRootGerbe L).p.obj c.point,
      haveI : Algebra.Smooth k (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj
        (rootWithPoint c.point (testHom i ≫ y))) := hc
      IsZero ((Joint.coefficient (rootWithPoint c.point (testHom i ≫ y))
        (toOrbit D b m 0 P.algebra ≫ c.hom.map).hom
          (c.hom.map.hom (D.orbitCharacter b m 0 P.algebra))).obj F))
    (h₁ : ∀ (P : OffPoint (hopfGroup k H) (pointCover ht)) (_ : Algebra.Smooth k P.algebra)
      (z : testScheme P.algebra ⟶ X), ratPointImage (ratPoint y) ∉ Set.range z.left →
        HasNoCoefficientAt ht D b m F P z) :
    IsZero ((Joint.coefficient c.point (toOrbit D b m 0 P.algebra ≫ c.hom.map).hom
      (c.hom.map.hom (D.orbitCharacter b m 0 P.algebra))).obj N) := by
  let : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have := c.isIso
  let G := squareRootGerbe L
  let f : P.algebra ⟶ G.p.obj c.point := toOrbit D b m 0 P.algebra ≫ c.hom.map
  have hs {R A : CommAlgCat.{u} k} (e : CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m 0) R) ⟶ A)
      [IsIso e] : (toOrbit D b m 0 R ≫ e).hom.toRingHom.Smooth :=
    have h₀ : Algebra.Smooth R (MvPolynomial (D.OrbitIndex b m 0) R) :=
      { formallySmooth := inferInstance, finitePresentation := inferInstance }
    (RingHom.smooth_algebraMap.2 h₀).comp (.of_bijective (f := e.hom.toRingHom)
      (ConcreteCategory.bijective_of_isIso e))
  have hf : f.hom.toRingHom.Smooth := hs c.hom.map
  obtain ⟨ζ, hζ⟩ := exists_isUniversalArrowTo_movingPoints c.point hη
  refine (congrArg IsZero (coefficient_chartRestriction f _ N)).mp
    (isZero_coefficient_of_pieces f hf _ hζ fun v => ?_)
  by_cases hv : v = ratPointImage (ratPoint y)
  · refine ⟨CommAlgCat.of k k, inferInstance, y, ⟨IsLocalRing.closedPoint k, hv.symm⟩, ?_⟩
    let i : CommAlgCat.of k k ⟶ P.algebra := CommAlgCat.ofHom (Algebra.ofId k _)
    have e : G.p.map (𝟙 c.point) = 𝟙 _ := G.p.map_id _
    have e' (a) : (G.p.map (𝟙 c.point)).hom a = a :=
      DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom e) a
    refine hasNoCoefficientAlong_movingPoints (Labels.{u} 0) hE (𝟙 c.point) (e' _) (i := i)
      (j := 𝟙 _) (g := f) hf y ?_ (bijective_productMap_ground _ Function.bijective_id)
        (bijective_productMap_ground _ ?_) (h₀ (i ≫ f))
    · exact (Category.id_comp f).trans ((congrArg (f ≫ ·) e).trans (Category.comp_id f)).symm
    · exact (congrArg Function.Bijective (funext e')).mpr Function.bijective_id
  · obtain ⟨B, _, q, hvq, hyq⟩ := exists_smooth_affine_notMem
      (isClosed_singleton_ratPointImage (ratPoint y)) hv
    obtain ⟨S, i, j, w, n, Q, e, hS, he, h, hA, hψ⟩ := c.exists_tensor B
    have hS' : Algebra.Smooth k S := smooth_of_bijective_productMap hS
    have hw : Algebra.Smooth k (G.p.obj w) := smooth_of_bijective_productMap hA
    let z := pointWithTuple (Labels.{u} 0) w (testHom (i ≫ toOrbit D b m 0 S ≫ e.map) ≫ q)
    have hz : Algebra.Smooth k ((G.prod (pointsStack X (Labels.{u} 0))).p.obj z) := hw
    have h₂ : IsZero ((Joint.coefficient z (toOrbit D b m 0 S ≫ e.map).hom
        (e.map.hom (D.orbitCharacter b m 0 S))).obj F) := by
      refine @h₁ (P.push j) hS' (testHom i ≫ q) (fun ⟨a, ha⟩ => hyq ⟨_, ha⟩) z hz Q e he
        (funext fun _ => ?_)
      exact (testHom_comp_comp i _ q).trans (congrArg (fun g => testHom (toOrbit D b m 0 S ≫ g) ≫
        testHom i ≫ q) (Category.comp_id e.map).symm)
    exact ⟨B, inferInstance, q, hvq, hasNoCoefficientAlong_movingPoints (Labels.{u} 0) hE n hψ
      (hs e.map) q h hS hA h₂⟩

end SatakeTheory.MainEquivalence

end
