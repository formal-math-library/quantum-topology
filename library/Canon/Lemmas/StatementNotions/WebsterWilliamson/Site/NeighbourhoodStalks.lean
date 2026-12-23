import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.CartesianSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FrobeniusPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FrobeniusStalk

/-!
# The stalks on an étale neighbourhood

## Main results

* `WebsterWilliamson.QuotientStack.GeometricPoint.nonempty_toPoint_iso_of_hom`: an étale
  neighbourhood of a geometric point has the same stalks.
* `WebsterWilliamson.nonempty_frobeniusStalk_iso_of_hom`: the stalks of a Weil sheaf at two points
  with a unique map, with their Frobenius automorphisms.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

open QuotientStack GrothendieckTopology.Point

/-- The functor between the categories of neighbourhoods that a map `a` gives. -/
theorem initial_over_map {C : Type*} [Category* C] {P Q : C} [IsCofiltered (Over P)]
    [IsCofiltered (Over Q)] (a : Q ⟶ P) : (Over.map a).Initial := by
  refine Functor.initial_of_exists_of_isCofiltered _ (fun d ↦ ?_) fun {d c} s s' ↦ ?_
  · obtain ⟨W, u, v, -⟩ := IsCofilteredOrEmpty.cone_objs d (Over.mk a)
    exact ⟨Over.mk v.left, ⟨Over.homMk u.left ((Over.w u).trans (Over.w v).symm)⟩⟩
  · obtain ⟨W, u, hu⟩ := IsCofilteredOrEmpty.cone_maps s s'
    exact ⟨Over.mk (u.left ≫ c.hom), Over.homMk u.left, Over.OverMorphism.ext congr(($hu).left)⟩

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

/-- An étale neighbourhood of a geometric point has the same stalks. -/
theorem QuotientStack.GeometricPoint.nonempty_toPoint_iso_of_hom [Algebra.IsSeparable k F]
    [IsAlgClosure k F] {P Q : GeometricPoint S F} (a : Q ⟶ P) :
    Nonempty (Q.toPoint ≅ P.toPoint) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have := initial_over_map a
  obtain ⟨i⟩ := nonempty_fiber_iso (Over.map a) (p' := Over.forget P ⋙ GeometricPoint.forget)
    (p := Over.forget Q ⋙ GeometricPoint.forget)
    (Functor.isoWhiskerRight (Over.mapForget a) GeometricPoint.forget)
  exact nonempty_iso_of_fiber_iso i

variable [Fintype k] [IsAlgClosure k F] {P Q : GeometricPoint S F} {R : Type} [CommRing R]

/-- The stalks of a Weil sheaf at two points with a unique map, with the action of
`F_(q ^ n)^*`. -/
theorem nonempty_frobeniusStalk_iso_of_hom (π : P.toPoint ⟶ Q.toPoint)
    (hπ : ∀ π' : P.toPoint ⟶ Q.toPoint, π' = π) {V : WeilSystem S F R}
    (hV : ∀ (m : ℕᵒᵖ) {p q : LisseEtale S F} (f : p ⟶ q), Weil.IsInverseImage (V.obj.a.obj m) f)
    {n : ℕ} (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint)
    (f' : frobeniusPoint^[n] Q.toPoint ≅ Q.toPoint) :
    Nonempty ((frobeniusStalk f').obj V ≅ (frobeniusStalk f).obj V) := by
  obtain ⟨π', hπ'⟩ := exists_iterate_frobeniusPoint_hom R n π
  have h : π' ≫ f'.hom = f.hom ≫ π := by
    rw [← hπ (f.inv ≫ π' ≫ f'.hom), f.hom_inv_id_assoc]
  let φ := Functor.whiskerLeft V.obj.a (π.sheafFiber (A := ModuleCat.{0} R))
  have (m : ℕᵒᵖ) : IsIso (φ.app m) := IsCartesian.isIso π fun _ _ ↦ hV m
  have := NatIso.isIso_of_isIso_app φ
  let i := asIso φ
  refine ⟨(mapEndomorphism lim).mapIso (Endofunctor.Algebra.isoMk i ?_)⟩
  have h₁ : φ ≫ Functor.whiskerLeft V.obj.a f.hom.sheafFiber =
      Functor.whiskerLeft V.obj.a f'.hom.sheafFiber ≫
        Functor.whiskerLeft V.obj.a π'.sheafFiber := by
    rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, ← Hom.sheafFiber_comp,
      ← Hom.sheafFiber_comp, h]
  exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc ..).trans
    ((congrArg (_ ≫ ·) (hπ' V)).trans (Category.assoc ..).symm)))

end WebsterWilliamson
