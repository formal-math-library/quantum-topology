import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumExists
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.Satellite.DiscShrink
import Canon.Other.Proofs.Lemmas.Knot.GenusRank.Carrier
import Canon.Other.Proofs.Lemmas.Knot.GenusZero.Extension
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Disc
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Disc
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The knots of genus zero are the unknots

A Seifert surface of genus zero of a knot, extended beyond the knot, is a region of a surface on
which every map to the circle lifts, hence a smooth closed disc, and a knot that bounds a smooth
disc is an unknot. Conversely an unknot bounds a disc.

## Main results

* `Knot.hasSeifertGenus_zero_iff`: a knot has genus zero exactly when it is an unknot.
-/

noncomputable section

open scoped ContDiff Topology Real
open Set Filter Function Metric

namespace Canon

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The Euclidean plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The flat disc has genus zero. -/
lemma FlatDisc.hasGenus_zero : FlatDisc.unknotDisc.HasGenus 0 := fun x => by
  have : ContractibleSpace FlatDisc.unknotDisc.carrier :=
    (FlatDisc.convex_flatDisc 1).contractibleSpace ⟨0, by simp [FlatDisc.flatDisc]⟩
  have : SimplyConnectedSpace FlatDisc.unknotDisc.carrier := SimplyConnectedSpace.ofContractible _
  have : Subsingleton (AbelianizedFundamentalGroup FlatDisc.unknotDisc.carrier x) :=
    (QuotientGroup.mk_surjective.subsingleton :
      Subsingleton (Abelianization (FundamentalGroup FlatDisc.unknotDisc.carrier x)))
  have : IsEmpty (Fin (2 * 0 + ((Link.unlink 1).numComponents - 1))) :=
    inferInstanceAs (IsEmpty (Fin 0))
  exact ⟨AddEquiv.ofBijective (0 : AbelianizedFundamentalGroup FlatDisc.unknotDisc.carrier x →+
      (Fin (2 * 0 + ((Link.unlink 1).numComponents - 1)) → ℤ))
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

namespace Knot

/-- An unknot has genus zero. -/
theorem hasSeifertGenus_zero_of_isUnknot {K : Knot} (h : K.1.IsUnknot) :
    K.1.HasSeifertGenus 0 :=
  (isIsotopic_circle_of_isUnknot h).symm.hasSeifertGenus
    ⟨⟨FlatDisc.unknotDisc, FlatDisc.hasGenus_zero⟩, fun _ _ => Nat.zero_le _⟩

/-- A knot that is the edge of a smooth disc, as a set, is an unknot. -/
theorem isUnknot_of_range_eq {K : Knot} {φ : ℂ → E3} (hφ : ContDiff ℝ ∞ φ) (hinj : Injective φ)
    (himm : ∀ z, Injective (fderiv ℝ φ z)) (hK : range K.curve = φ '' sphere 0 1) :
    K.1.IsUnknot := by
  set e : E2 ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  set D : E2 → E3 := φ ∘ e
  have hD : ContDiff ℝ ∞ D := hφ.comp e.contDiff
  have hDd : ∀ z ∈ closedBall (0 : E2) 1,
      Injective (fderivWithin ℝ D (closedBall 0 1) z) := fun z hz => by
    rw [fderivWithin_eq_fderiv ((uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)) z hz)
      (hD.differentiable (by simp) z),
      ((hφ.differentiable (by simp) (e z)).hasFDerivAt.comp z e.hasFDerivAt).fderiv]
    exact (himm (e z)).comp e.injective
  obtain ⟨K₁, hK₁⟩ := exists_knot_concentric hD.contDiffOn (hinj.comp e.injective).injOn hDd
    one_pos le_rfl
  have hcurve : K₁.curve = fun t => φ (circleMap 0 1 (2 * π * t)) := by
    rw [hK₁]
    funext t
    show φ (e ((1 : ℝ) • discEdge t)) = _
    congr 1
    rw [one_smul]
    show Complex.orthonormalBasisOneI.repr.symm (discEdge t) = _
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext i
    fin_cases i <;> simp [discEdge, circleMap, Complex.exp_re, Complex.exp_im,
      Complex.orthonormalBasisOneI]
  have hrange : range K₁.curve = φ '' sphere 0 1 := by
    rw [hcurve, ← abs_one (α := ℝ), ← range_circleMap, abs_one, ← range_comp]
    exact Surjective.range_comp (f := fun t : ℝ => 2 * π * t)
      (fun θ => ⟨θ / (2 * π), by field_simp⟩) (φ ∘ circleMap 0 1)
  have h₁ : K₁.1.IsUnknot := isUnknot_of_disc hD.contDiffOn (hinj.comp e.injective).injOn hDd
    fun t => by simp [hK₁, D]
  obtain ⟨r, g, hg⟩ := exists_circleReparam K.contDiff_curve K₁.contDiff_curve K.periodic_curve
    K₁.periodic_curve K.deriv_curve_ne_zero K₁.deriv_curve_ne_zero
    (fun s t h => (K.1.eq_imp _ _ s t h).2) (fun s t h => (K₁.1.eq_imp _ _ s t h).2)
    (hK.trans hrange.symm).subset
  refine ⟨fun _ => r, Link.IsIsotopic.trans ?_ (isIsotopic_circle_of_isUnknot h₁)⟩
  refine ⟨finCongr ((K.2 : K.1.numComponents = 1).trans
    (K₁.2 : K₁.1.numComponents = 1).symm), .refl, fun _ => g, fun i t => ?_⟩
  show (if r then K.1.curve i (-t) else K.1.curve i t) = K₁.1.curve _ (g.toFun t)
  refine (congrFun (congrArg (fun c : ℝ → E3 => fun u => if r then c (-u) else c u)
    (curve_apply K i)) t).trans ?_
  refine Eq.trans ?_ (congrFun (curve_apply K₁ _) (g.toFun t)).symm
  rw [← hg t]
  cases r <;> rfl

/-- **A knot of genus zero is an unknot.** -/
theorem isUnknot_of_hasGenus_zero {K : Knot} (F : SeifertSurface K.1) (hF : F.HasGenus 0) :
    K.1.IsUnknot := by
  obtain ⟨S, hS, hFS, hopen, hnhds, hedge⟩ := F.exists_extension
  have hlift : ∀ f : C(F.carrier, Circle), ∃ g : C(F.carrier, ℝ), ∀ x, Circle.exp (g x) = f x :=
    fun f => by
      obtain ⟨x₀⟩ : Nonempty F.carrier := F.isConnected.nonempty.to_subtype
      obtain ⟨e⟩ := hF x₀
      have hK : K.1.numComponents = 1 := K.2
      have : IsEmpty (Fin (2 * 0 + (K.1.numComponents - 1))) := by
        rw [hK]; exact inferInstanceAs (IsEmpty (Fin 0))
      have : Subsingleton (AbelianizedFundamentalGroup F.carrier x₀) := e.toEquiv.subsingleton
      exact CircleMaps.exists_lift_of_circleTurns_eq_zero f x₀ _
        (Circle.exp_surjective (f x₀)).choose_spec
        (AddMonoidHom.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero])
  have hregion : IsRegion S F.carrier K.1.image :=
    { isCompact := F.isCompact
      subset := hFS
      isConnected := F.isConnected
      isConnected_boundary := image_eq_range K ▸ isConnected_range K.contDiff_curve.continuous
      boundary_subset := F.image_subset
      exists_lift := hlift
      mem_nhdsWithin := hnhds
      exists_patch := hedge }
  obtain ⟨φ, -, hφK⟩ := hregion.isClosedDisc hS hopen
  exact isUnknot_of_range_eq φ.contDiff φ.injective φ.injective_fderiv
    ((image_eq_range K).symm.trans hφK)

/-- **The knots of genus zero are the unknots.** -/
theorem hasSeifertGenus_zero_iff (K : Knot) : K.1.HasSeifertGenus 0 ↔ K.1.IsUnknot :=
  ⟨fun ⟨⟨F, hF⟩, _⟩ => isUnknot_of_hasGenus_zero F hF, hasSeifertGenus_zero_of_isUnknot⟩

end Knot

end Canon
