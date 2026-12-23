import Canon.Lemmas.MainEquivalence.Kernels.LoopActions
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.StrictSquares

/-!
# Pairs of a loop and a point of the affine Grassmannian

A framed chain of two bundles is a pair of points of the affine Grassmannian over one algebra.  The
first point may be the class of a loop of a family over `Y`.  Then the pairs are the product of the
affine Grassmannian with `Y`, a fibre of the first projection.

## Main definitions and results

* `SatakeTheory.OneLabel.isPullback_pointPair`: pairs of points are a product.
* `SatakeTheory.OneLabel.LoopFamily.withPoint`: the pairs of a loop of a family and a point.
* `SatakeTheory.OneLabel.LoopFamily.isPullback_withPoint`: they are a fibre.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open DerivedGeometry hiding pointsMap

namespace SatakeTheory.OneLabel

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- **Pairs of points** of the affine Grassmannian are the product of two copies of it. -/
theorem isPullback_pointPair : IsPullback (pointsMap (framedRestrict k H ![(1 : Fin 2)]))
    (pointsMap (framedRestrict k H ![(0 : Fin 2)])) (framedChains k H 1).pointsProjection
      (framedChains k H 1).pointsProjection := by
  refine isPullback_nerveMap_of_existsUnique (P := (framedChains k H 1).p)
    (G := (framedChains k H 1).p) (L := (framedRestrict k H ![(1 : Fin 2)]).toFunctor)
    (M := (framedRestrict k H ![(0 : Fin 2)]).toFunctor) rfl
    (fun (e a : FramedChain k H 1) h => ?_) fun {x y : FramedChain k H 2}
      (f : FramedChain.Hom ⟨x.base, x.loop ∘ ![1]⟩ ⟨y.base, y.loop ∘ ![1]⟩)
      (g : FramedChain.Hom ⟨x.base, x.loop ∘ ![0]⟩ ⟨y.base, y.loop ∘ ![0]⟩) h => ?_
  · obtain ⟨R, l⟩ := e
    obtain ⟨R', l'⟩ := a
    obtain rfl : R = R' := h
    refine ⟨(⟨R, ![l' 0, l 0]⟩ : FramedChain k H 2), ⟨congrArg (FramedChain.mk R)
      (funext fun i => by fin_cases i; rfl), congrArg (FramedChain.mk R)
      (funext fun i => by fin_cases i; rfl)⟩, fun (d : FramedChain k H 2) hd => ?_⟩
    obtain ⟨R', l''⟩ := d
    obtain ⟨rfl, h'⟩ := FramedChain.mk.inj hd.1
    exact congrArg (FramedChain.mk R') (funext fun i => by
      fin_cases i <;> [exact congrFun (eq_of_heq (FramedChain.mk.inj hd.2).2) 0;
        exact congrFun (eq_of_heq h') 0])
  · replace h : f.base = g.base := h.trans ((Category.id_comp _).trans (Category.comp_id _))
    have hg := g.isArc 0
    rw [← h] at hg
    exact ⟨(⟨f.base, Fin.forall_fin_two.2 ⟨hg, f.isArc 0⟩⟩ : FramedChain.Hom x y),
      ⟨rfl, FramedChain.Hom.ext h⟩, fun t ht => FramedChain.Hom.ext (congrArg
        (FramedChain.Hom.base (P := ⟨x.base, x.loop ∘ ![1]⟩) (Q := ⟨y.base, y.loop ∘ ![1]⟩)) ht.1)⟩

namespace LoopFamily

variable {Y : ClassicalPrestack k} (u : LoopFamily H Y)

private theorem loops_transport {R S : CommAlgCat.{u} k} {y z : Y.obj} (e : Y.p.obj y = R)
    (e' : Y.p.obj z = S) (f : y ⟶ z) {φ : R ⟶ S} [hφ : Y.p.IsHomLift φ f] :
    (DiscChange.ofUnit φ 1).loops H ((DiscChange.ofUnit (eqToHom e) 1).loops H (u.loop y)) =
      (DiscChange.ofUnit (eqToHom e') 1).loops H (u.loop z) := by
  subst e e'
  obtain rfl : φ = Y.p.map f := by simpa using IsHomLift.fac Y.p φ f
  simp only [eqToHom_refl, DiscChange.ofUnit_id_one, DiscChange.loops_id, u.loops_loop]

/-- **The pairs of a loop** of a family and a point of the affine Grassmannian. -/
def withPoint : ((framedChains k H 1).prod Y).toBasedCategory ⥤ᵇ
    (framedChains k H 2).toBasedCategory where
  toFunctor :=
    { obj := fun P => (⟨P.fst.base, ![(DiscChange.ofUnit (eqToHom P.base_eq) 1).loops H
        (u.loop P.snd), P.fst.loop 0]⟩ : FramedChain k H 2)
      map := fun {P Q} f => (⟨f.fst.base, Fin.forall_fin_two.2 ⟨
        (inv_mul_eq_one.2 (u.loops_transport P.base_eq Q.base_eq f.snd
          (hφ := FiberProductPoint.isHomLift_snd f)).symm).symm ▸ one_mem _, f.fst.isArc 0⟩⟩ :
          FramedChain.Hom ⟨P.fst.base, ![_, P.fst.loop 0]⟩ ⟨Q.fst.base, ![_, Q.fst.loop 0]⟩)
      map_id := fun _ => FramedChain.Hom.ext rfl
      map_comp := fun _ _ => FramedChain.Hom.ext rfl }
  w := rfl

omit u in
private theorem mk_loops {R S : CommAlgCat.{u} k} (e : R = S) (g : LoopGroup k H R) :
    (⟨S, fun _ => (DiscChange.ofUnit (eqToHom e) 1).loops H g⟩ : FramedChain k H 1) =
      ⟨R, fun _ => g⟩ := by
  subst e
  rw [eqToHom_refl, DiscChange.ofUnit_id_one, DiscChange.loops_id]

/-- The first point of such a pair. -/
theorem withPoint_comp_fst :
    u.withPoint.comp (framedRestrict k H ![(0 : Fin 2)]) = (prodSnd _ Y).comp u.point :=
  framed_ext fun P => Eq.trans (congrArg (FramedChain.mk _)
    (funext fun i => by fin_cases i; rfl)) (mk_loops P.base_eq (u.loop P.snd))

/-- The second point of such a pair. -/
theorem withPoint_comp_snd :
    u.withPoint.comp (framedRestrict k H ![(1 : Fin 2)]) = prodFst _ Y :=
  framed_ext fun P => congrArg (FramedChain.mk _) (funext fun i => by fin_cases i; rfl)

/-- **The pairs of a loop and a point** are the fibre of the first projection. -/
theorem isPullback_withPoint : IsPullback (pointsMap u.withPoint) (pointsMap (prodSnd _ Y))
    (pointsMap (framedRestrict k H ![(0 : Fin 2)])) (pointsMap u.point) := by
  have s : IsPullback (pointsMap u.withPoint ≫ pointsMap (framedRestrict k H ![(1 : Fin 2)]))
      (pointsMap (prodSnd _ Y)) (framedChains k H 1).pointsProjection
      (pointsMap u.point ≫ (framedChains k H 1).pointsProjection) := by
    rw [pointsMap_pointsProjection]
    have e : pointsMap u.withPoint ≫ pointsMap (framedRestrict k H ![(1 : Fin 2)]) =
      pointsMap (prodFst _ Y) := congrArg pointsMap u.withPoint_comp_snd
    exact e ▸ LanglandsTheory.isPullback_pointsMap_prod (framedChains k H 1) Y
  exact s.of_right (congrArg pointsMap u.withPoint_comp_fst) isPullback_pointPair

end LoopFamily

end SatakeTheory.OneLabel

end
