import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.LocalSystemPoints
import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.ValuePoints

/-!
# Local systems with a given value at a point

A local system on a curve, with values in a stack with affine paths, is closed among the local
systems with the same value at a point: the isomorphisms with it are closed in the isomorphisms of
the values.

## Main results

* `MainEquivalence.isAffineMorphismWith_surjective_toBase`: the theorem.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsTheory
open SatakeTheory SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Nonempty X.left] {Z E F : Prestack k}

/-- **Local systems with a given value at a point** are closed. -/
theorem isAffineMorphismWith_surjective_toBase (hZ : IsAffineMorphism (VerticalPath.ends Z.proj))
    (x : point k ⟶ schemeDeRham X) {e : E ⟶ Z} (he : leftFibrations (Hom.points e)) {a : F ⟶ E}
    {b : F ⟶ localSystems X Z} (sq : IsPullback (Hom.points a) (Hom.points b) (Hom.points e)
      (Hom.points (evaluationAt x Z))) {t : F.points _⦋0⦌}
    (ht : IsStronglyInitial ((Hom.points a).app _ t)) (hb : IsStronglyInitial (F.proj.app _ t)) :
    IsAffineMorphismWith F.proj {e | Function.Surjective (animatedAlgebras.piZeroMap e)}
      (Hom.points (pointSlice.toBase F t)) := by
  have hP := paths.isPathObject Z
  have hL := isPathObject_localSystems X Z
  let Y := localSystems X Z
  let v := paths.ends Z
  let L := localSystemsMap X v
  let ev := evaluationAt x Z
  let z := (Hom.points b).app _ t
  have key {V W : Prestack k} {f g : V ⟶ W} (h : f = g) (w : V.points _⦋0⦌) :
      (Hom.points f).app _ w = (Hom.points g).app _ w := h ▸ rfl
  have hz : IsStronglyInitial (Y.proj.app _ z) :=
    (congrArg (fun m => IsStronglyInitial (m.app _ t)) (Hom.points_proj b)).mpr hb
  obtain ⟨p, hp⟩ := exists_point_app_eq hz
  -- the local systems and values to which there are paths from the given ones
  obtain ⟨q, hq₁, hq₂⟩ := hL.exists_pair p
  let j : Z ⟶ Prestack.prod Z Z := Prestack.prod.lift (Prestack.toPoint Z ≫ p ≫ ev) (𝟙 Z)
  have hqj : q ≫ evaluationAt x (Prestack.prod Z Z) = ev ≫ j := by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, ← localSystemsMap_comp_evaluationAt, reassoc_of% hq₁,
        Prestack.prod.lift_fst, ← Category.assoc ev, comp_toPoint]
    · rw [Category.assoc, Category.assoc, ← localSystemsMap_comp_evaluationAt, reassoc_of% hq₂,
        Prestack.prod.lift_snd, Category.comp_id]
  have sqQ := (strictPullback.isPullback_points q L hL.leftFibrations).flip
  have sqE := (strictPullback.isPullback_points j v hP.leftFibrations).flip
  obtain ⟨c, hcr, hcs, hc⟩ := hL.exists_isStronglyInitial hq₁ hq₂ sqQ hz hp
  have hz' : Z.proj.app _ ((Hom.points ev).app _ z) = Y.proj.app _ z :=
    congrArg (fun m => m.app _ z) (Hom.points_proj ev)
  have hp' : (Hom.points (Prestack.toPoint Z ≫ p ≫ ev)).app _ ((Hom.points ev).app _ z) =
      (Hom.points ev).app _ z := by
    have e : ev ≫ Prestack.toPoint Z ≫ p ≫ ev = (Prestack.toPoint Y ≫ p) ≫ ev := by
      rw [← Category.assoc, comp_toPoint, Category.assoc]
    exact (key e z).trans (congrArg ((Hom.points ev).app _) hp)
  obtain ⟨ε, hεr, hεs, hε⟩ := hP.exists_isStronglyInitial (p := p ≫ ev)
    (Prestack.prod.lift_fst _ _) (Prestack.prod.lift_snd _ _) sqE (hz'.symm ▸ hz) hp'
  -- the values of paths
  obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_hom_of_isPullback sqE
    (strictPullback.snd q L hL.leftFibrations ≫ evaluationAt x (paths Z))
    (strictPullback.fst q L hL.leftFibrations ≫ ev) (by
      rw [Category.assoc, Category.assoc, ← localSystemsMap_comp_evaluationAt, ← hqj,
        ← Category.assoc, ← Category.assoc, strictPullback.condition])
  have hρ : (Hom.points ρ).app _ c = ε := by
    refine app_ext_of_isPullback sqE ((key hρ₁ c).trans ?_) ((key hρ₂ c).trans ?_)
    · exact (congrArg ((Hom.points (evaluationAt x (paths Z))).app _) hcr).trans
        ((key (localSystemsMap_comp_evaluationAt x (paths.refl Z)) z).trans hεr.symm)
    · exact (congrArg ((Hom.points ev).app _) hcs).trans hεs.symm
  exact isAffineMorphismWith_surjective_of_value x hP.leftFibrations hZ hqj sqQ sqE hρ₁ hρ₂ hc
    (hρ.symm ▸ hε) he sq ht hcs.symm

end MainEquivalence
