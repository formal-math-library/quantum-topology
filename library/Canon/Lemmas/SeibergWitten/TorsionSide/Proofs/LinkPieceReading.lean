/-
The first homology of a link piece, read for differences of structures.
-/
import Canon.Lemmas.Kirby.BraidExterior.ExteriorPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PieceClass

/-!
# The first homology of the link piece of a surgery

The first homology of the piece of a link in the 3-sphere is free on the meridians: a
homomorphism out of it, to any group, is given by its values on them.  So a map of the homology
of the result of a surgery which sends the meridians to `μ i` sends every class of the piece to
the combination of the `μ i` by its linking vector.

## Main results

* `SeibergWitten.TorsionSide.bijective_comp_classMap_linkPiece`: the classes are linking vectors.
* `SeibergWitten.TorsionSide.hom_comp_classMap_eq_linkPiece`: maps out of the link piece.
-/

open scoped Manifold
open Knot SingularHomology FundamentalGroup AlgebraicTopology
open Metric (sphere)

noncomputable section

namespace SeibergWitten.TorsionSide

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

variable {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L)

/-- The meridian in the homology of the piece. -/
def pieceMeridianH1 (i : Fin n) : integralH1 (linkPiece T o3).carrier :=
  integralH1.map ((linkPiece T o3).torus i)
    (integralH1.map meridianCurve integralH1.circleGenerator)

/-- Modulo torsion it is the meridian. -/
theorem classMap_pieceMeridianH1 (i : Fin n) :
    (linkPiece T o3).classMap (pieceMeridianH1 T i) = T.pieceMeridian i :=
  (T.pieceMeridian_eq i).symm

variable {T}

/-- **A homomorphism out of the homology of the piece is given on the meridians.** -/
theorem linkPiece_h1_hom_ext {G : Type*} [AddCommGroup G]
    {f g : integralH1 (linkPiece T o3).carrier →+ G}
    (h : ∀ i, f (pieceMeridianH1 T i) = g (pieceMeridianH1 T i)) : f = g := by
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace L.complement := L.pathConnectedSpace_complement_sphere
  obtain ⟨y₀⟩ : Nonempty L.complement := inferInstance
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  have hloop : ∀ i, pieceMeridianH1 T i = Hurewicz.loopClass (coeffEquiv.{0} ℤ) y₀
      (Additive.ofMul (fundamentalGroupMulEquivOfPath (P i)
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0))))) := fun i => by
    rw [pieceMeridianH1, ← integralH1.map_comp_apply]
    refine map_circleGenerator_eq_loopClass (T.torusLoop i 1 0) (P i) _ fun t => Subtype.ext ?_
    rw [T.coe_torusLoop]
    show punctMap T i (((1 : Circle), Circle.exp (2 * Real.pi * t)), 0) = _
    rw [← Circle.exp_zero, punctMap_exp]
    push_cast
    ring_nf
  let δ : FundamentalGroup L.complement y₀ →* Multiplicative G :=
    AddMonoidHom.toMultiplicativeRight ((f - g).comp (Hurewicz.loopClass (coeffEquiv.{0} ℤ) y₀))
  have hδ := T.eq_one_of_forall_torusLoop δ P fun i => by
    refine (congrArg (fun v => Multiplicative.ofAdd ((f - g) v)) (hloop i).symm).trans ?_
    simp [h]
  refine sub_eq_zero.1 (AddMonoidHom.ext fun x => ?_)
  have hs := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) y₀
  obtain ⟨u, rfl⟩ := hs x
  exact congrArg Multiplicative.toAdd (hδ u.toMul)

variable {π : (linkPiece T o3).H →+ Fin n → ℤ}

/-- **A map out of the piece is the combination of its values on the meridians** by the linking
vector. -/
theorem linkPiece_h1_apply_eq_sum (hπ : ∀ i, π (T.pieceMeridian i) = Pi.single i 1)
    {G : Type*} [AddCommGroup G] (F : integralH1 (linkPiece T o3).carrier →+ G)
    (x : integralH1 (linkPiece T o3).carrier) :
    F x = ∑ i, π ((linkPiece T o3).classMap x) i • F (pieceMeridianH1 T i) := by
  classical
  have h : F = ∑ i, ((zmultiplesHom G) (F (pieceMeridianH1 T i))).comp
      ((Pi.evalAddMonoidHom (fun _ => ℤ) i).comp (π.comp (linkPiece T o3).classMap)) :=
    linkPiece_h1_hom_ext fun j => by
      simp [AddMonoidHom.finsetSum_apply, classMap_pieceMeridianH1, hπ, Pi.single_apply,
        ite_smul]
  conv_lhs => rw [h]
  simp [AddMonoidHom.finsetSum_apply]

/-- **The classes of the piece are the linking vectors.** -/
theorem bijective_comp_classMap_linkPiece (hπ : ∀ i, π (T.pieceMeridian i) = Pi.single i 1) :
    Function.Bijective (π.comp (linkPiece T o3).classMap) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun m =>
    ⟨∑ i, m i • pieceMeridianH1 T i, ?_⟩⟩
  · have h := linkPiece_h1_apply_eq_sum hπ (AddMonoidHom.id _) x
    simpa [show π ((linkPiece T o3).classMap x) = 0 from hx] using h
  · funext j
    simp [classMap_pieceMeridianH1, hπ, Pi.single_apply]

/-- A homomorphism with the values of a map on the meridians is that map on all classes. -/
theorem hom_comp_classMap_eq_linkPiece {G : Type*} [AddCommGroup G]
    {F : integralH1 (linkPiece T o3).carrier →+ G} {f : (linkPiece T o3).H →+ G}
    (h : ∀ i, f (T.pieceMeridian i) = F (pieceMeridianH1 T i))
    (x : integralH1 (linkPiece T o3).carrier) : f ((linkPiece T o3).classMap x) = F x :=
  DFunLike.congr_fun (linkPiece_h1_hom_ext (f := f.comp (linkPiece T o3).classMap) (g := F)
    fun i => (congrArg f (classMap_pieceMeridianH1 T i)).trans (h i)) x

end SeibergWitten.TorsionSide

end
