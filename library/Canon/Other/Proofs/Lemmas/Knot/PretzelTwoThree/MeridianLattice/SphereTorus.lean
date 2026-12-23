import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.Collar
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.ContractibleLoop
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.LevelCurves
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.KnotSphereValue
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.SpaceSpan

/-!
# The level without its sides in the three-sphere

Once the knot is forgotten the collar extends over the whole level torus. There the two sides are
filled: a loop of one cell bounds a disc, and all graphs over the angle along the inner circle are
isotopic to that circle.

## Main definitions

* `Canon.PretzelTwoThree.fillSides`: the skeins of the level in the whole torus.
* `Canon.PretzelTwoThree.torusCore`: the circle along the inner circle.
* `Canon.PretzelTwoThree.torusSphereValue`: the value in the three-sphere of a skein of the torus.

## Main results

* `Canon.PretzelTwoThree.sphereValue_collarClass`
* `Canon.PretzelTwoThree.fillSides_cellLoop`
* `Canon.PretzelTwoThree.fillSides_graph`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

open Skein.Torus (angleMap planeManifoldOrientation)

local instance finrankComplexFact : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skeins of the level in the torus with the sides filled in. -/
def fillSides : SkeinAlgebra levelOrientation R A →ₐ[R] SkeinAlgebra Skein.Torus.orientation R A :=
  SkeinAlgebra.inducedMap R A contMDiff_subtype_val Subtype.val_injective
    (show IsOrientationPreserving levelOrientation Skein.Torus.orientation Subtype.val from
      Skein.Torus.orientation.isOrientationPreserving_restrict levelTorus)

lemma contMDiff_torusSphere :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞
      (fun p : Torus × openUnitInterval => toSphereThree (collarPoint p)) :=
  contMDiff_toSphereThree.comp contMDiff_collarPoint

lemma injective_torusSphere :
    Injective fun p : Torus × openUnitInterval => toSphereThree (collarPoint p) := by
  rintro ⟨z, s⟩ ⟨z', s'⟩ h
  obtain ⟨x, rfl⟩ := exists_levelPoint z
  obtain ⟨y, rfl⟩ := exists_levelPoint z'
  have e := toSphereThree_injective h
  rw [collarPoint_levelPoint 0, collarPoint_levelPoint 0] at e
  obtain ⟨hθ, k, l, hk, hl⟩ := eq_of_straightPoint_eq (x := (x.1, x.2, collarTime s))
    (y := (y.1, y.2, collarTime s')) (collarTime_mem_Icc s.2) (collarTime_mem_Icc s'.2) e
  simp only [collarTime] at hθ
  exact Prod.ext (levelPoint_eq_iff.2 ⟨k, l, Prod.ext hk hl⟩) (Subtype.ext (by linarith))

lemma isOrientationPreserving_torusSphere :
    IsOrientationPreserving (Skein.thickeningOrientation Skein.Torus.orientation)
      (ManifoldOrientation.sphere 3)
      fun p : Torus × openUnitInterval => toSphereThree (collarPoint p) := fun p =>
  (preservesOrientationAt_toSphereThree _).comp (isOrientationPreserving_collarPoint p)
    (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    (contMDiff_collarPoint.mdifferentiableAt (by simp))

/-- The value in the three-sphere of a skein of the torus, placed at the level. -/
def torusSphereValue : SkeinAlgebra Skein.Torus.orientation R A →ₗ[R] R :=
  Skein.SpaceBracket.sphereBracket A ∘ₗ SkeinModule.map R A contMDiff_torusSphere
    injective_torusSphere isOrientationPreserving_torusSphere

variable {R A}

/-- In the three-sphere a skein in the collar only depends on its skein in the filled torus. -/
theorem sphereValue_collarClass (n : ℤ) (x : SkeinAlgebra levelOrientation R A) :
    (modelKnot n).sphereValue A (collarClass n R A x) =
      torusSphereValue R A (fillSides R A x) := by
  refine LinearMap.congr_fun (f := (modelKnot n).sphereValue A ∘ₗ collarClass n R A)
    (g := torusSphereValue R A ∘ₗ (fillSides R A).toLinearMap)
    (SkeinModule.hom_ext fun L => ?_) x
  show (modelKnot n).sphereValue A (collarClass n R A (SkeinAlgebra.mk _ R A L)) =
    torusSphereValue R A (fillSides R A (SkeinAlgebra.mk _ R A L))
  rw [collarClass_mk, Knot.sphereValue_mk, fillSides, SkeinAlgebra.inducedMap_mk]
  refine congrArg (Skein.SpaceBracket.sphereBracket A) (.trans ?_ (SkeinModule.map_mk
    contMDiff_torusSphere injective_torusSphere isOrientationPreserving_torusSphere _).symm)
  exact SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => by
      simp only [FramedLink.map]
      rw [← tangentMap_comp_at, ← tangentMap_comp_at]
      · rfl
      all_goals first
        | exact contMDiff_torusSphere.mdifferentiableAt (by simp)
        | exact (contMDiff_collarEmbedding n).mdifferentiableAt (by simp)
        | exact contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
        | exact (Skein.contMDiff_thicken contMDiff_subtype_val).mdifferentiableAt (by simp))

variable {b : ℝ → ℝ × ℝ}

/-- A lift with no condition at the sides gives a curve of the torus. -/
def liftCurve (hs : ContDiff ℝ ∞ b) (hp : ∀ t, levelPoint (b (t + 1)) = levelPoint (b t))
    (hi : ∀ s t, levelPoint (b s) = levelPoint (b t) → ∃ m : ℤ, t = s + m)
    (hd : ∀ t, deriv b t ≠ 0) : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus where
  toFun t := levelPoint (b t)
  contMDiff_toFun := contMDiff_levelPoint.comp hs.contMDiff
  periodic := hp
  injective_mod := hi
  immersion t h := by
    rw [show (fun t => levelPoint (b t)) = levelPoint ∘ b from rfl,
      mfderiv_comp t (contMDiff_levelPoint.mdifferentiableAt (by simp))
        (hs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h
    refine hd t ?_
    rw [← fderiv_apply_one_eq_deriv]
    exact injective_mfderiv_levelPoint (b t) (h.trans (map_zero _).symm)

lemma fillSides_skein (hb : IsLevelLoop b) (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus)
    (h : range γ = range fun t => levelPoint (b t)) :
    fillSides R A (hb.curve.skein levelOrientation R A) =
      γ.skein Skein.Torus.orientation R A :=
  SkeinAlgebra.map_mk_flatLift_of_range_eq _ _ _ _ _ _
    ((range_comp _ _).symm.trans h.symm)

/-! ### Loops of one cell -/

/-- The open cell as the whole plane. -/
def cellMap (p : ℝ × ℝ) : Torus := levelPoint (1 / 2 + arctan p.1 / π, 1 / 2 + arctan p.2 / π)

lemma contMDiff_cellMap : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ cellMap :=
  contMDiff_levelPoint.comp (ContDiff.contMDiff ((contDiff_const.add
    ((contDiff_arctan.comp contDiff_fst).div_const π)).prodMk (contDiff_const.add
      ((contDiff_arctan.comp contDiff_snd).div_const π))))

lemma arctan_div_pi_mem (x : ℝ) : 1 / 2 + arctan x / π ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨a, b⟩ := arctan_mem_Ioo x
  constructor <;> field_simp <;> linarith

lemma injective_cellMap : Injective cellMap := fun p q h => by
  obtain ⟨k, l, e⟩ := levelPoint_eq_iff.1 h
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at e
  have z : ∀ {x y : ℝ} {k : ℤ}, 1 / 2 + arctan x / π = 1 / 2 + arctan y / π + k → x = y :=
    fun {x y k} e => by
      have hx := arctan_div_pi_mem x
      have hy := arctan_div_pi_mem y
      have a₁ : (-1 : ℤ) < k := by
        exact_mod_cast (show (-1 : ℝ) < k by linarith [hx.1, hy.2])
      have a₂ : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hx.2, hy.1])
      obtain rfl : k = 0 := by omega
      refine arctan_injective ?_
      field_simp at e
      push_cast at e
      linarith
  exact Prod.ext (z e.1) (z e.2)

lemma isOrientationPreserving_cellMap :
    IsOrientationPreserving Skein.PlanarCircle.planeOrientation Skein.Torus.orientation
      cellMap := fun p => by
  rw [Skein.WritheForm.planeOrientation_eq]
  set f : ℝ × ℝ → ℝ × ℝ := fun q =>
    (2 * π * (1 / 2 + arctan q.1 / π), 2 * π * (1 / 2 + arctan q.2 / π)) with hf
  have e : cellMap = angleMap 1 ∘ f := funext fun q => by simp [cellMap, levelPoint, f]
  have h1 : ∀ x : ℝ, HasDerivAt (fun x => 2 * π * (1 / 2 + arctan x / π))
      (2 * π * (1 / (1 + x ^ 2) / π)) x := fun x =>
    (((hasDerivAt_arctan x).div_const π).const_add _).const_mul _
  have hd : HasFDerivAt f (((2 * π * (1 / (1 + p.1 ^ 2) / π)) • ContinuousLinearMap.id ℝ ℝ).prodMap
      ((2 * π * (1 / (1 + p.2 ^ 2) / π)) • ContinuousLinearMap.id ℝ ℝ)) p := by
    refine ((((h1 p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
      ((h1 p.2).hasFDerivAt.comp p hasFDerivAt_snd))).congr_fderiv ?_
    ext <;> simp
  have hfp : ContDiff ℝ ∞ f :=
    (contDiff_const.mul (contDiff_const.add
      ((contDiff_arctan.comp contDiff_fst).div_const π))).prodMk
      (contDiff_const.mul (contDiff_const.add ((contDiff_arctan.comp contDiff_snd).div_const π)))
  rw [e]
  refine PreservesOrientationAt.comp (Skein.Torus.isOrientationPreserving_angleMap (f p)) ?_
    ((Skein.Torus.contMDiff_angleMap 1).mdifferentiableAt (by simp))
    (hfp.contMDiff.mdifferentiableAt (by simp))
  have hp : 0 < 2 * π * (1 / (1 + p.1 ^ 2) / π) ∧ 0 < 2 * π * (1 / (1 + p.2 ^ 2) / π) :=
    ⟨by positivity, by positivity⟩
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p).toLinearMap
    Skein.Torus.planeOrientation Skein.Torus.planeOrientation
  rw [differential, mfderiv_eq_fderiv, hd.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
  simpa using mul_pos hp.1 hp.2

/-- A loop of one cell is trivial in the filled torus. -/
theorem fillSides_cellLoop (hb : IsCellLoop b) :
    fillSides R A (hb.isLevelLoop.curve.skein levelOrientation R A) =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • 1 := by
  set c : ℝ → ℝ := fun x => π * (x - 1 / 2)
  have hc : ∀ x ∈ Ioo (0 : ℝ) 1, c x ∈ Ioo (-(π / 2)) (π / 2) := fun x hx => by
    simp only [c]
    constructor <;> nlinarith [pi_pos, hx.1, hx.2]
  set f : ℝ → ℝ × ℝ := fun t => (tan (c (b t).1), tan (c (b t).2))
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun t =>
    (ContDiffAt.comp (g := tan) (f := fun t => c (b t).1) t
      (contDiffAt_tan.2 (cos_pos_of_mem_Ioo (hc _ (hb.turn_mem t))).ne')
      (contDiffAt_const.mul (hb.smooth.fst.contDiffAt.sub contDiffAt_const))).prodMk
    (ContDiffAt.comp (g := tan) (f := fun t => c (b t).2) t
      (contDiffAt_tan.2 (cos_pos_of_mem_Ioo (hc _ (hb.angle_mem t))).ne')
      (contDiffAt_const.mul (hb.smooth.snd.contDiffAt.sub contDiffAt_const)))
  have he : ∀ t, cellMap (f t) = levelPoint (b t) := fun t => by
    simp only [cellMap, f]
    rw [arctan_tan (hc _ (hb.turn_mem t)).1 (hc _ (hb.turn_mem t)).2,
      arctan_tan (hc _ (hb.angle_mem t)).1 (hc _ (hb.angle_mem t)).2]
    congr 1
    exact Prod.ext (by simp [c]) (by simp [c])
  let γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
    { toFun := f
      contMDiff_toFun := hf.contMDiff
      periodic := fun t => by simp only [f, hb.periodic t]
      injective_mod := fun s t e => hb.isLevelLoop.injective s t
        (levelPoint_eq_iff.1 ((he s).symm.trans ((congrArg cellMap e).trans (he t))))
      immersion := fun t h => by
        rw [mfderiv_eq_fderiv] at h
        refine hb.moving t ?_
        rw [← fderiv_apply_one_eq_deriv]
        have h1 := mfderiv_comp_apply (g := cellMap) (f := f) t
          (contMDiff_cellMap.mdifferentiableAt (by simp))
          (hf.contMDiff.mdifferentiableAt (by simp)) (1 : ℝ)
        have h2 := mfderiv_comp_apply (g := levelPoint) (f := b) t
          (contMDiff_levelPoint.mdifferentiableAt (by simp))
          (hb.smooth.contMDiff.mdifferentiableAt (by simp)) (1 : ℝ)
        rw [← (funext he : cellMap ∘ f = levelPoint ∘ b)] at h2
        rw [mfderiv_eq_fderiv] at h1 h2
        exact injective_mfderiv_levelPoint (b t)
          ((h2.symm.trans (h1.trans ((congrArg _ h).trans (map_zero _)))).trans (map_zero _).symm) }
  let δ := liftCurve hb.smooth (fun t => congrArg levelPoint (hb.periodic t))
    (fun s t e => hb.isLevelLoop.injective s t (levelPoint_eq_iff.1 e)) hb.moving
  rw [fillSides_skein hb.isLevelLoop δ rfl,
    show δ.skein Skein.Torus.orientation R A =
      SkeinAlgebra.inducedMap R A contMDiff_cellMap injective_cellMap
        isOrientationPreserving_cellMap (SkeinAlgebra.mk _ R A γ.flatLift) from
      (SkeinAlgebra.map_mk_flatLift_of_range_eq _ _ _ _ γ δ
        ((range_comp _ _).symm.trans (congrArg range
          (funext he : cellMap ∘ f = fun t => levelPoint (b t))))).symm,
    Skein.PlanarCircle.mk_flatLift_eq_algebraMap, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    neg_add, sub_eq_add_neg]

/-! ### Graphs over the angle along the inner circle -/

lemma deriv_graph_ne_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    deriv (fun t => (t, g t)) t ≠ 0 := fun h => by
  rw [((hasDerivAt_id' t).prodMk (hg.differentiable (by simp) t).hasDerivAt).deriv] at h
  simpa using congrArg Prod.fst h

/-- The graph of a periodic function on the filled torus. -/
def graphCurve {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hp : Periodic g 1) :
    SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus :=
  liftCurve (b := fun t => (t, g t)) (contDiff_id.prodMk hg)
    (fun t => levelPoint_eq_iff.2 ⟨1, 0, by simp [hp t]⟩)
    (fun s t e => by
      obtain ⟨k, l, e⟩ := levelPoint_eq_iff.1 e
      exact ⟨-k, by
        have := congrArg Prod.fst e
        simp at this
        push_cast
        linarith⟩)
    (deriv_graph_ne_zero hg)

variable (R A) in
/-- The circle along the inner circle on the filled torus. -/
def torusCore : SkeinAlgebra Skein.Torus.orientation R A :=
  (graphCurve (contDiff_const (c := (0 : ℝ))) fun _ => rfl).skein Skein.Torus.orientation R A

/-- A graph over the angle along the inner circle is the circle in the filled torus. -/
theorem fillSides_graph {g : ℝ → ℝ} (hp : Periodic g 1) (hb : IsLevelLoop fun t => (t, g t)) :
    fillSides R A (hb.curve.skein levelOrientation R A) = torusCore R A := by
  have hg : ContDiff ℝ ∞ g := hb.smooth.snd
  rw [fillSides_skein hb (graphCurve hg hp) rfl]
  refine (SkeinAlgebra.mk_eq_of_isIsotopic _ R A (SimpleClosedCurve.IsIsotopic.flatLift ⟨fun s =>
    graphCurve (g := fun t => (1 - s) * g t) (contDiff_const.mul hg)
      (fun t => by simp only [hp t]), ?_, ?_, ?_⟩))
  · exact (contMDiff_levelPoint.comp (contDiff_snd.prodMk ((contDiff_const.sub contDiff_fst).mul
      (hg.comp contDiff_snd))).contMDiff).comp (contMDiff_fst.prodMk_space contMDiff_snd)
  · simp [graphCurve, liftCurve]
  · simp [graphCurve, liftCurve, SimpleClosedCurve.range]

end Canon.PretzelTwoThree

end
