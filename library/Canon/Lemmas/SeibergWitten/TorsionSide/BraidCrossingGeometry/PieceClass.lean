/-
The class of a closed curve is that of its loop, carried to any base point.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkCurves
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Filling

/-!
# Classes of link pieces

The meridian and the parallel of a component are curves on the torus of its end.  For a link in
the 3-sphere a homomorphism out of the homology of the piece to a group without torsion is given
by its arbitrary values on the meridians, and its value on a parallel is read from the linking
matrix of the tube.

## Main results

* `SeibergWitten.TorsionSide.linkPiece_hom_ext`, `SeibergWitten.TorsionSide.exists_linkPiece_hom`
* `SeibergWitten.TorsionSide.isAdmissible_linkPiece`: non-zero classes which are non-zero on a
  meridian or a parallel of each component are admissible.
-/

open scoped Manifold ContDiff Topology
open Set Knot SingularHomology FundamentalGroup AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The class of a closed curve is that of its loop, carried to any base point. -/
theorem map_circleGenerator_eq_loopClass {X : Type} [TopologicalSpace X] {x y : X} (p : Path x x)
    (P : Path x y) (γ : C(Circle, X))
    (h : ∀ t : unitInterval, γ (Circle.exp (2 * Real.pi * t)) = p t) :
    integralH1.map γ integralH1.circleGenerator =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) y (Additive.ofMul (fundamentalGroupMulEquivOfPath P
        (fromPath (Path.Homotopic.Quotient.mk p)))) := by
  obtain ⟨q, hq⟩ : RepresentsLoop
      (fundamentalGroupMulEquivOfPath P (fromPath (Path.Homotopic.Quotient.mk p))) γ :=
    (representsLoop_mulEquivOfPath_iff P).2 (representsLoop_fromPath _ γ h)
  rw [integralH1.map_circleGenerator, ← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ q]
  exact congrArg _ (congrArg _ hq.symm)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Link (𝓡 3) M n}

variable (T : Tube L) {o : Manifold.Orientation (𝓡 3) M}

theorem linkMeridian_eq_loopClass {y₀ : L.complement} (i : Fin n)
    (P : Path (T.basePoint i) y₀) :
    linkMeridian T o i = (linkPiece T o).classMap (Hurewicz.loopClass (coeffEquiv.{0} ℤ) y₀
      (Additive.ofMul (fundamentalGroupMulEquivOfPath P
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0)))))) := by
  rw [linkMeridian, ← integralH1.map_comp_apply]
  refine congrArg _ (map_circleGenerator_eq_loopClass (T.torusLoop i 1 0) P _ fun t =>
    Subtype.ext ?_)
  rw [T.coe_torusLoop]
  show punctMap T i (((1 : Circle), Circle.exp (2 * Real.pi * t)), 0) = _
  rw [← Circle.exp_zero, punctMap_exp]
  push_cast
  ring_nf

theorem linkParallel_eq_loopClass {y₀ : L.complement} (i : Fin n)
    (P : Path (T.basePoint i) y₀) :
    linkParallel T o i = (linkPiece T o).classMap (Hurewicz.loopClass (coeffEquiv.{0} ℤ) y₀
      (Additive.ofMul (fundamentalGroupMulEquivOfPath P
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 0 1)))))) := by
  rw [linkParallel, ← integralH1.map_comp_apply]
  refine congrArg _ (map_circleGenerator_eq_loopClass (T.torusLoop i 0 1) P _ fun t =>
    Subtype.ext ?_)
  rw [T.coe_torusLoop]
  show punctMap T i ((Circle.exp (2 * Real.pi * t), (1 : Circle)), 0) = _
  rw [← Circle.exp_zero, punctMap_exp]
  push_cast
  ring_nf

/-- A non-zero class which is non-zero on the meridian or the parallel of each component is
admissible. -/
theorem isAdmissible_linkPiece {α : (linkPiece T o).H →+ ℤ} (hα : α ≠ 0)
    (h : ∀ i, α (linkMeridian T o i) ≠ 0 ∨ α (linkParallel T o i) ≠ 0) :
    (linkPiece T o).IsAdmissible α := by
  refine ⟨hα, fun i => ?_⟩
  rcases h i with hm | hp
  · exact ⟨integralH1.map meridianCurve integralH1.circleGenerator, hm⟩
  · exact ⟨integralH1.map parallelCurve integralH1.circleGenerator, hp⟩

private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {L : Link (𝓡 3) S3 n} (T : Tube L) {o : Manifold.Orientation (𝓡 3) S3}
  {G : Type} [AddCommGroup G]

/-- For a link in the 3-sphere a homomorphism out of the homology of the piece is determined by
its values on the meridians. -/
theorem linkPiece_hom_ext {c d : (linkPiece T o).H →+ G}
    (h : ∀ i, c (linkMeridian T o i) = d (linkMeridian T o i)) : c = d := by
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace L.complement := L.pathConnectedSpace_complement_sphere
  obtain ⟨y₀⟩ : Nonempty L.complement := inferInstance
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  let δ : FundamentalGroup L.complement y₀ →* Multiplicative G :=
    AddMonoidHom.toMultiplicativeRight (((c - d).comp (linkPiece T o).classMap).comp
      (Hurewicz.loopClass (coeffEquiv.{0} ℤ) y₀))
  have hδ := T.eq_one_of_forall_torusLoop δ P fun i => by
    refine (congrArg (fun v => Multiplicative.ofAdd ((c - d) v))
      (linkMeridian_eq_loopClass (o := o) T i (P i)).symm).trans ?_
    simp [h]
  refine sub_eq_zero.1 (AddMonoidHom.ext fun x => ?_)
  obtain ⟨y, rfl⟩ := (linkPiece T o).surjective_classMap x
  have hs := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) y₀
  obtain ⟨u, rfl⟩ := hs y
  exact congrArg Multiplicative.toAdd (hδ u.toMul)

/-- For a link in the 3-sphere the values of a homomorphism on the meridians are arbitrary, and
those on the parallels are given by the linking matrix. -/
theorem exists_linkPiece_hom (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    [IsAddTorsionFree G] (a : Fin n → G) :
    ∃ c : (linkPiece T o).H →+ G, (∀ i, c (linkMeridian T o i) = a i) ∧
      ∀ j, c (linkParallel T o j) = ∑ i, L.linkingMatrix
        (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i • a i := by
  have : PathConnectedSpace L.complement := L.pathConnectedSpace_complement_sphere
  obtain ⟨y₀⟩ : Nonempty L.complement := inferInstance
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨ξ, hξm, hξp⟩ := T.exists_monoidHom_linkingMatrix hT P a
  let e := Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) y₀
  let c₀ : integralH1 L.complement →+ G :=
    (MonoidHom.toAdditiveLeft (Abelianization.lift ξ)).comp e.symm.toAddMonoidHom
  have hc₀ : ∀ u, c₀ (Hurewicz.loopClass (coeffEquiv.{0} ℤ) y₀ (Additive.ofMul u)) =
      Multiplicative.toAdd (ξ u) := fun u => by
    show MonoidHom.toAdditiveLeft (Abelianization.lift ξ) (e.symm _) = _
    rw [← Hurewicz.hurewiczAddEquiv_apply, AddEquiv.symm_apply_apply]
    exact congrArg Multiplicative.toAdd (Abelianization.lift_apply_of ξ u)
  let c : (linkPiece T o).H →+ G := QuotientAddGroup.lift _ c₀ fun x hx =>
    (isOfFinAddOrder_iff_eq_zero _).1 (c₀.isOfFinAddOrder hx)
  refine ⟨c, fun i => ?_, fun j => ?_⟩
  · rw [linkMeridian_eq_loopClass T i (P i)]
    exact (hc₀ _).trans (congrArg Multiplicative.toAdd (hξm i))
  · rw [linkParallel_eq_loopClass T j (P j)]
    exact (hc₀ _).trans (congrArg Multiplicative.toAdd (hξp j))

end SeibergWitten.TorsionSide

end
