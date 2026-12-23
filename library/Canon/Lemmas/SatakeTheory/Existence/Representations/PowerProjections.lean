import Canon.DerivedGeometry.ClassifyingMap
import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroups

/-!
# The projections of a power of an affine group

A homomorphism of affine groups, given on points naturally in the algebra, comes from a map of the
Hopf algebras of functions.  So a group with the points of the power `Gᵐ` has `m` projections to
`G`, and conversely homomorphisms to `G` that are bijective on points make a group a power.

## Main results

* `SatakeTheory.exists_pointsPrecomp_eq`
* `SatakeTheory.exists_powerProjections`
* `SatakeTheory.exists_powerIso`
-/

universe u

open CategoryTheory Opposite MonObj DerivedGeometry LanglandsStatement HopfAlgebra
  SatakeTheory.DerivedFoundations

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {H K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K] {m : ℕ}

/-- **A homomorphism of affine groups** that is given on points comes from a map of the Hopf
algebras of functions. -/
theorem exists_pointsPrecomp_eq (φ : affineGroupFunctor k K ⟶ affineGroupFunctor k H) :
    ∃ p : H →ₐc[k] K, ∀ (R : CommAlgCat.{u} k) (g : Points k K R),
      (φ.app R).hom g = pointsPrecomp p R g := by
  let ψ : yonedaGrp.obj (.mk (op (CommAlgCat.of k K))) ⟶
      yonedaGrp.obj (.mk (op (CommAlgCat.of k H))) :=
    Functor.whiskerLeft (unopUnop _) ((affineGroupFunctorIso k K).inv ≫ φ ≫
      (affineGroupFunctorIso k H).hom)
  obtain ⟨f, hf⟩ := yonedaGrp.map_surjective ψ
  refine ⟨((commHopfAlgCatEquivCogrpCommAlgCat k).inverse.map f.op).hom, fun R g =>
    (pointsMulEquiv k H R).injective ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op (op R))) (pointsMulEquiv k K R g)
  refine Eq.trans ?_ h.symm
  exact congrArg (fun x => pointsMulEquiv k H R ((φ.app R).hom x))
    ((pointsMulEquiv k K R).left_inv g).symm

/-- A map of Hopf algebras is determined by its map on points. -/
theorem bialgHom_ext_points {p p' : H →ₐc[k] K}
    (h : ∀ (R : CommAlgCat.{u} k) (g : Points k K R), pointsPrecomp p R g = pointsPrecomp p' R g) :
    p = p' :=
  DFunLike.ext _ _ fun a => congrArg (fun g : Points k H K => g.1.ofConv a)
    (h (CommAlgCat.of k K) (universalPoint k K))

/-- An isomorphism of affine groups comes from a bijective map of Hopf algebras. -/
theorem exists_bijective_pointsPrecomp_eq (φ : affineGroupFunctor k K ≅ affineGroupFunctor k H) :
    ∃ p : H →ₐc[k] K, Function.Bijective p ∧ ∀ (R : CommAlgCat.{u} k) (g : Points k K R),
      (φ.hom.app R).hom g = pointsPrecomp p R g := by
  obtain ⟨p, hp⟩ := exists_pointsPrecomp_eq φ.hom
  obtain ⟨q, hq⟩ := exists_pointsPrecomp_eq φ.inv
  have h1 : p.comp q = BialgHom.id k K := bialgHom_ext_points fun R g =>
    (congrArg (pointsPrecomp q R) (hp R g).symm).trans ((hq R _).symm.trans
      (ConcreteCategory.congr_hom (φ.hom_inv_id_app R) g))
  have h2 : q.comp p = BialgHom.id k H := bialgHom_ext_points fun R g =>
    (congrArg (pointsPrecomp p R) (hq R g).symm).trans ((hp R _).symm.trans
      (ConcreteCategory.congr_hom (φ.inv_hom_id_app R) g))
  exact ⟨p, Function.bijective_iff_has_inverse.2
    ⟨q, DFunLike.congr_fun h2, DFunLike.congr_fun h1⟩, hp⟩

/-- **The projections** of a group with the points of `Gᵐ`. -/
theorem exists_powerProjections (e : affineGroupFunctor k K ≅ powerGroup k H m) :
    ∃ p : Fin m → (H →ₐc[k] K), ∀ (R : CommAlgCat.{u} k) (g : Points k K R) (i : Fin m),
      (e.hom.app R).hom g i = pointsPrecomp (p i) R g := by
  let π : Fin m → (powerGroup k H m ⟶ affineGroupFunctor k H) := fun i =>
    { app := fun R => GrpCat.ofHom (Pi.evalMonoidHom (fun _ : Fin m => Points k H R) i)
      naturality := fun _ _ _ => rfl }
  choose p hp using fun i => exists_pointsPrecomp_eq (e.hom ≫ π i)
  exact ⟨p, fun R g i => hp i R g⟩

/-- Homomorphisms to `G` that are together bijective on points make a group a power of `G`. -/
theorem exists_powerIso {q : Fin m → (H →ₐc[k] K)} (hq : ∀ R : CommAlgCat.{u} k,
      Function.Bijective fun (g : Points k K R) i => pointsPrecomp (q i) R g) :
    ∃ e : affineGroupFunctor k K ≅ powerGroup k H m, ∀ (R : CommAlgCat.{u} k) (g : Points k K R)
      (i : Fin m), (e.hom.app R).hom g i = pointsPrecomp (q i) R g :=
  ⟨NatIso.ofComponents (fun R => (MulEquiv.ofBijective
    (MonoidHom.pi fun i => pointsPrecomp (q i) R) (hq R)).toGrpIso) fun _ => rfl, fun _ _ _ => rfl⟩

end SatakeTheory

end
