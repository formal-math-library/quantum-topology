import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Connective
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.PointRing
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.SpecPointComponents

/-!
# Maps of dg points under points of a scheme

Let `η` send the points of a scheme `X` to those of a prestack `Y` over animated algebras.  The
image of a point over an algebra `R` has `R` as the ring of its components, naturally in `R`.  So
the dg points under it have `R` as `H₀`, and a map of algebras `g : R ⟶ R'` joins them by maps of
dg algebras that are `g` on `H₀`.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, I.2.4.

## Main results

* `DerivedGeometry.Prestack.exists_pointRing_schemePointImage`: the rings of the images.
* `DerivedGeometry.Prestack.exists_edge_dgPoints_schemePoint`: the maps of dg points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

section

variable {k : Type u} [CommRing k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {Y : Prestack k} (η : (schemeOrdinaryPoints k).obj X ⟶ Y.obj)

/-- A map to the discrete algebras has the algebras as rings of components, naturally. -/
theorem exists_iso_of_comp_ofAlgebraFunctor {K : SSet.{u + 1}}
    {G : K ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
    {π : K ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
    (h : G = π ≫ animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k) :
    ∃ γ : ∀ x : K _⦋0⦌, nerveEquiv (G.app _ x) ≅ nerveEquiv (π.app _ x),
      ∀ {x y : K _⦋0⦌} (e : SSet.Edge x y),
        nerve.homEquiv (e.map G) ≫ (γ y).hom = (γ x).hom ≫ nerve.homEquiv (e.map π) := by
  subst h
  obtain ⟨ν, hν⟩ := Spec.exists_discretePiZero_iso k
  exact ⟨fun x => ν (π.app _ x), fun e => hν (e.map π)⟩

/-- The point of the scheme over `R` as a vertex of its points. -/
abbrev schemePointVertex (R : CommAlgCat.{u} k)
    (p : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X) :
    ((schemeOrdinaryPoints k).obj X).left _⦋0⦌ :=
  ComposableArrows.mk₀
    (Functor.elementsMk ((Scheme.schemePoints (CommRingCat.of k)).obj X) R p)

/-- The image of a point of `X` over `R`. -/
abbrev schemePointImage (R : CommAlgCat.{u} k)
    (p : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X) : Y.points _⦋0⦌ :=
  η.left.app (op ⦋0⦌) (schemePointVertex R p)

/-- **The rings of the images of points are their algebras**, naturally. -/
theorem exists_pointRing_schemePointImage :
    ∃ γ : ∀ R p, pointRing (animatedAlgebras.piZero k) Y.proj (schemePointImage η R p) ≅ R,
      ∀ {R R' : CommAlgCat.{u} k} (g : R ⟶ R')
        (p : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X),
        ∃ E : SSet.Edge (schemePointImage η R p)
            (schemePointImage η R' ((algSpec (CommRingCat.of k)).map g.op ≫ p)),
          pointMap (animatedAlgebras.piZero k) Y.proj E ≫ (γ R' _).hom = (γ R p).hom ≫ g := by
  obtain ⟨γ, hγ⟩ := exists_iso_of_comp_ofAlgebraFunctor
    (π := nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X)))
    (G := η.left ≫ Y.proj ≫ animatedAlgebras.piZero k)
    ((Over.w_assoc η _).trans (Category.assoc _ _ _))
  refine ⟨fun R p => γ (schemePointVertex R p), fun {R R'} g p => ?_⟩
  let E : SSet.Edge (X := nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)
      (schemePointVertex R p)
      (schemePointVertex R' ((algSpec (CommRingCat.of k)).map g.op ≫ p)) :=
    nerve.edgeMk (CategoryOfElements.homMk
      (Functor.elementsMk ((Scheme.schemePoints (CommRingCat.of k)).obj X) R p)
      (Functor.elementsMk ((Scheme.schemePoints (CommRingCat.of k)).obj X) R'
        ((algSpec (CommRingCat.of k)).map g.op ≫ p)) g rfl)
  have hg : nerve.homEquiv
      (E.map (nerveMap (CategoryOfElements.π
        ((Scheme.schemePoints (CommRingCat.of k)).obj X)))) = g :=
    (nerve.homEquiv_apply _).trans ((Category.id_comp _).trans (Category.comp_id _))
  refine ⟨E.map η.left, Eq.trans ?_ ((hγ E).trans (congrArg (_ ≫ ·) hg))⟩
  rfl

/-- Commuting classes of edges give commuting maps of the algebras under them. -/
theorem homEquiv_map_comm {K : SSet.{u + 1}} (G : K ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}))
    {x y z t : K _⦋0⦌} {e : SSet.Edge x y} {f : SSet.Edge y t} {e' : SSet.Edge x z}
    {f' : SSet.Edge z t}
    (h : SSet.Truncated.HomotopyCategory.homMk e.toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk f.toTruncated =
      SSet.Truncated.HomotopyCategory.homMk e'.toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk f'.toTruncated) :
    nerve.homEquiv (e.map G) ≫ nerve.homEquiv (f.map G) =
      nerve.homEquiv (e'.map G) ≫ nerve.homEquiv (f'.map G) := by
  have h₁ := congrArg (indexFunctor G).map h
  rw [Functor.map_comp, Functor.map_comp, indexFunctor_map, indexFunctor_map, indexFunctor_map,
    indexFunctor_map] at h₁
  exact h₁

/-- An edge with invertible class has an invertible map of the algebras under it. -/
theorem isIso_homEquiv_map {K : SSet.{u + 1}} (G : K ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}))
    {x y : K _⦋0⦌} (e : SSet.Edge x y)
    [IsIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated)] :
    IsIso (nerve.homEquiv (e.map G)) := by
  have h : IsIso ((indexFunctor G).map (SSet.Truncated.HomotopyCategory.homMk e.toTruncated)) :=
    inferInstance
  rwa [indexFunctor_map] at h

end

variable {k : Type u} [Field k] [CharZero k]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {Y : Prestack k}
  (η : (schemeOrdinaryPoints k).obj X ⟶ Y.obj)

/-- **Maps of algebras give maps of the dg points under points of a scheme.** -/
theorem exists_edge_dgPoints_schemePoint (hT : InfinityCat.IsEquivalence (toAnimated k))
    {R : CommAlgCat.{u} k} (p : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X)
    (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (a : SSet.hoObj w.1.1 ≅ SSet.hoObj (schemePointImage η R p)) :
    ∃ α : (algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology ≃ₐ[k] R,
      ∀ {R' : CommAlgCat.{u} k} (g : R ⟶ R') (w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌),
        (SSet.hoObj w'.1.1 ≅ SSet.hoObj
          (schemePointImage η R' ((algSpec (CommRingCat.of k)).map g.op ≫ p))) →
        ∃ (e : SSet.Edge w w') (φ : (algebraOf ((dgPoints.algebra Y).app _ w)).1 ⟶
            (algebraOf ((dgPoints.algebra Y).app _ w')).1),
          (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge ∧
            ∀ r, IsUnit (g.hom (α r)) → IsUnit (CommDGAlgCat.zeroHomologyMap φ r) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨γ, hγ⟩ := exists_pointRing_schemePointImage η
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq a.hom
  have : IsIso (SSet.Truncated.HomotopyCategory.homMk c.toTruncated) := hc ▸ a.isIso_hom
  have hci : IsIso (pointMap (animatedAlgebras.piZero k) Y.proj c) := isIso_homEquiv_map _ c
  let a₀ := asIso (pointMap (animatedAlgebras.piZero k) Y.proj c)
  let α₁ := CommAlgCat.algEquivOfIso (a₀ ≪≫ γ R p)
  refine ⟨(dgPoints.piZeroEquiv w).trans α₁, fun {R'} g w' a' => ?_⟩
  obtain ⟨E, hE⟩ := hγ g p
  obtain ⟨e, he⟩ := exists_dgPointsEdge_of_hom hT (w := w) (w' := w')
    (a.hom ≫ SSet.Truncated.HomotopyCategory.homMk E.toTruncated ≫ a'.inv)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq
    (R := algebraOf ((dgPoints.algebra Y).app _ w)) (S := algebraOf ((dgPoints.algebra Y).app _ w'))
    (SSet.Edge.mk (e.map (dgPoints.algebra Y)).edge
      ((e.map (dgPoints.algebra Y)).src_eq.trans (CoherentNerve.eq_vertexOf_obj _))
      ((e.map (dgPoints.algebra Y)).tgt_eq.trans (CoherentNerve.eq_vertexOf_obj _)))
  refine ⟨e, φ, hφ.symm, fun r hr => ?_⟩
  let ε : SSet.Edge w.1.1 w'.1.1 := e.map ((dgPoints Y).ι ≫ fst _ _)
  obtain ⟨c', hc'⟩ := TwoCells.exists_homMk_eq a'.hom
  have : IsIso (SSet.Truncated.HomotopyCategory.homMk c'.toTruncated) := hc' ▸ a'.isIso_hom
  have hci' : IsIso (pointMap (animatedAlgebras.piZero k) Y.proj c') := isIso_homEquiv_map _ c'
  let b := asIso (pointMap (animatedAlgebras.piZero k) Y.proj c')
  -- the map on rings is `g`
  have hmid : pointMap (animatedAlgebras.piZero k) Y.proj ε ≫ b.hom =
      a₀.hom ≫ pointMap (animatedAlgebras.piZero k) Y.proj E :=
    homEquiv_map_comm _ (e := ε) (f := c') (e' := c) (f' := E)
      (((congrArg₂ (· ≫ ·) he hc').trans ((Category.assoc _ _ _).trans
        (congrArg (a.hom ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) a'.inv_hom_id).trans (Category.comp_id _)))))).trans
        (congrArg (· ≫ _) hc.symm))
  have hsq : pointMap (animatedAlgebras.piZero k) Y.proj ε ≫ b.hom ≫ (γ R' _).hom =
      a₀.hom ≫ (γ R p).hom ≫ g := by
    rw [← Category.assoc, hmid, Category.assoc, hE]
  have h₃ := dgPoints.pointMap_piZeroEquiv e hφ.symm ε rfl r
  let β := CommAlgCat.algEquivOfIso (b ≪≫ γ R' _)
  have h₄ : β (dgPoints.piZeroEquiv w' (CommDGAlgCat.zeroHomologyMap φ r)) =
      g.hom (α₁ (dgPoints.piZeroEquiv w r)) := by
    rw [← h₃]
    exact ConcreteCategory.congr_hom hsq (dgPoints.piZeroEquiv w r)
  rw [AlgEquiv.trans_apply, ← h₄] at hr
  exact (isUnit_map_iff ((dgPoints.piZeroEquiv w').trans β) _).1 hr

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
