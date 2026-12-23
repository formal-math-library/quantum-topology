/-
The classes of a link piece read by linking numbers.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Kirby.BraidExterior.ExteriorPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PieceClass
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.PieceMeridians
import Canon.Lemmas.SingularHomology.LoopChain
import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingCocycle

/-!
# The classes of a link piece are linking vectors

Let a tube of a link in the 3-sphere have positive meridians for the same link read in space with
period one.  Then a homomorphism `π` of the homology of the piece which is the `i`-th unit vector
on the meridian of the component `i` reads the class of every loop off the link by its linking
numbers with the components: both are homomorphisms of the group of the link, and they agree on
the meridians.

## Main results

* `SeibergWitten.TorsionSide.linkPiece_hom_loop_eq_linkingNumber`: the reading of the classes.
-/

open scoped Manifold ContDiff unitInterval
open Set Knot SingularHomology FundamentalGroup AlgebraicTopology
open Metric (sphere)

noncomputable section

namespace SeibergWitten.TorsionSide

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- **Linking numbers read the classes of the piece.**  The hypotheses on the link and on the
meridians hold for the tubes of a link of period one read in the 3-sphere and for their twists. -/
theorem linkPiece_hom_loop_eq_linkingNumber {M : Canon.Link}
    {L : Link (𝓡 3) S3 M.numComponents} (R : Tube L)
    (hL : ∀ i t, L i t = Canon.toSphereThree (M.curve i ((2 * Real.pi)⁻¹ * t)))
    (hmer : ∀ i, ∃ γ : C(Circle, ↥M.imageᶜ),
      Canon.IsMeridianLoop (Canon.standardOrientation 3) M.image (M.curve i) univ γ ∧
      ∀ z : Circle, Canon.toSphereThree (γ z) = R i (0, (z : ℂ)))
    (π : (linkPiece R o3).H →+ (Fin M.numComponents → ℤ))
    (hπ : ∀ i, π (R.pieceMeridian i) = Pi.single i 1)
    (δ : ℝ → EuclideanSpace ℝ (Fin 3)) (h : ∀ i, Canon.AreDisjointLoops δ (M.curve i))
    (γ : C(stdSimplex ℝ (Fin 2), (linkPiece R o3).carrier))
    (hγ : ∀ s, (γ s : L.complement).1 = Canon.toSphereThree (δ (s.1 1))) (i : Fin M.numComponents) :
    π ((linkPiece R o3).classMap (cycleClass ℤ
        (singularChainComplexB ℤ (linkPiece R o3).carrier) 1
        (singularChainComplexB.ofSimplex ℤ 1 γ))) i = Canon.linkingNumber (h i) := by
  classical
  have : PathConnectedSpace L.complement := L.pathConnectedSpace_complement_sphere
  have hoff : ∀ x : L.complement, (x : S3) ∉ M.sphereImage := by
    rintro x ⟨y, hy, hxy⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    refine (L.mem_complement x.1).1 x.2 j (2 * Real.pi * t) ?_
    rw [hL, inv_mul_cancel_left₀ (by positivity), hxy]
  let ι : C(L.complement, ↥(M.sphereImage)ᶜ) := ⟨fun x => ⟨x.1, hoff x⟩, by fun_prop⟩
  -- the angles as a class
  obtain ⟨y₀⟩ : Nonempty L.complement := inferInstance
  let ξ : FundamentalGroup L.complement y₀ →* Multiplicative (Fin M.numComponents → ℤ) :=
    (M.angleHom (ι y₀)).comp (FundamentalGroup.map ι y₀)
  have hξ : ∀ {x : L.complement} (P : Path x y₀) (p : Path x x)
      {ε : ℝ → EuclideanSpace ℝ (Fin 3)} (hε : ∀ j, Canon.AreDisjointLoops ε (M.curve j)),
      (∀ t : I, (p t : S3) = Canon.toSphereThree (ε t)) → ∀ j,
        (ξ (fundamentalGroupMulEquivOfPath P
          (fromPath (Path.Homotopic.Quotient.mk p)))).toAdd j = Canon.linkingNumber (hε j) := by
    intro x P p ε hε hp j
    rw [← M.linkingCocycle_pathSimplex_eq_linkingNumber j (p.map ι.continuous) (hε j) hp,
      M.linkingCocycle_loop]
    have hmap : FundamentalGroup.map ι y₀
        (fundamentalGroupMulEquivOfPath P (fromPath (Path.Homotopic.Quotient.mk p))) =
        fundamentalGroupMulEquivOfPath (P.map ι.continuous)
          (fromPath (Path.Homotopic.Quotient.mk (p.map ι.continuous))) := by
      show fromPath (Path.Homotopic.Quotient.mk ((P.symm.trans (p.trans P)).map ι.continuous)) = _
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
      rfl
    show (M.angleHom (ι y₀) (FundamentalGroup.map ι y₀ _)).toAdd j = _
    rw [hmap, M.angleHom_conj]
  let e := Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) y₀
  let c₀ : integralH1 L.complement →+ (Fin M.numComponents → ℤ) :=
    (MonoidHom.toAdditiveLeft (Abelianization.lift ξ)).comp e.symm.toAddMonoidHom
  have hc₀ : ∀ u, c₀ (Hurewicz.loopClass (coeffEquiv.{0} ℤ) y₀ (Additive.ofMul u)) =
      Multiplicative.toAdd (ξ u) := fun u => by
    show MonoidHom.toAdditiveLeft (Abelianization.lift ξ) (e.symm _) = _
    rw [← Hurewicz.hurewiczAddEquiv_apply, AddEquiv.symm_apply_apply]
    exact congrArg Multiplicative.toAdd (Abelianization.lift_apply_of ξ u)
  let c : (linkPiece R o3).H →+ (Fin M.numComponents → ℤ) :=
    QuotientAddGroup.lift _ c₀ fun x hx =>
      (isOfFinAddOrder_iff_eq_zero _).1 (c₀.isOfFinAddOrder hx)
  -- they agree on the meridians
  have hcπ : π = c := R.hom_ext_pieceMeridian fun k => by
    obtain ⟨μ, hμ, hμR⟩ := hmer k
    obtain ⟨P⟩ : Nonempty (Path (R.basePoint k) y₀) := ⟨PathConnectedSpace.somePath _ _⟩
    refine (hπ k).trans ?_
    rw [R.pieceMeridian_eq]
    refine Eq.trans ?_
      ((congrArg c (linkMeridian_eq_loopClass (o := o3) R k P)).trans (hc₀ _)).symm
    funext j
    have hd := M.areDisjointLoops_of_isMeridianLoop hμ
    rw [hξ P _ hd (fun t => ?_) j, Canon.Link.linkingNumber_isMeridianLoop hμ j (hd j),
      Pi.single_apply]
    refine (R.coe_torusLoop k 1 0 t).trans (Eq.trans ?_ (hμR _).symm)
    rw [Circle.coe_exp]
    simp
  -- the class of the loop
  have hclosed : γ (stdSimplex.vertex 1) = γ (stdSimplex.vertex 0) := by
    refine Subtype.ext ((hγ _).trans ((congrArg Canon.toSphereThree ?_).trans (hγ _).symm))
    simpa [stdSimplex.vertex] using (h i).periodic_left 0
  have : PathConnectedSpace (linkPiece R o3).carrier := ‹PathConnectedSpace L.complement›
  obtain ⟨P⟩ : Nonempty (Path (γ (stdSimplex.vertex 0) : L.complement) y₀) :=
    ⟨PathConnectedSpace.somePath _ _⟩
  rw [hcπ, cycleClass_ofSimplex_one ℤ γ hclosed,
    ← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (coeffEquiv.{0} ℤ) P]
  refine (congrFun (hc₀ _) i).trans (hξ P _ h (fun t => ?_) i)
  refine (hγ _).trans ?_
  congr 2

end SeibergWitten.TorsionSide

end
