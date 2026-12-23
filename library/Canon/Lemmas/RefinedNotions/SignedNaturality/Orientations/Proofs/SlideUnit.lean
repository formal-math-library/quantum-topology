/-
The four polygons from the top generators of the nice model of a slide.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Finger.Proofs.FingerSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.DiscSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.Proofs.CapSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.Proofs.SlideRectangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.UpwardPairs

/-!
# The top cycle of a slide

In the nice model of a slide four polygons lead from the two top generators to the next two.  On a
flat frame their signs have the product one for every coordinate system of orientations, so that the
two top generators form a cycle.  Frames of the two tori that turn give the signs: at the beginning
of the turn the two caps look alike, at its end the two rectangles.

## Main results

* `RefinedNotions.polygonSign_mul_eq_one`: the product of the signs.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open HeegaardFloer.CurveFamily
open FloerAnalysis.Orientation FloerAnalysis.NiceModel FarFloer FarFloer.Based FarFloer.Signs
open FloerTheory.TwistedInfinity (TamedSystem)
open RefinedNotions.SignedNaturality
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K} {e δ : ℝ}
  {E : ℂ → ℂ} {χ : OpenPartialHomeomorph D.Surface ℂ}

/-- **The signs of the four polygons** from the top generators to the next two have the product one
on a flat frame, for coordinate systems of orientations. -/
theorem polygonSign_mul_eq_one (h : IsFlatFrame B e δ E χ) (hδ : 0 < δ)
    (he : B.shape.IsPictureSmall e (frameMargin B)) (heδ : e < B.δ)
    {R : NiceRealisation (toBasedDiagram D) {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid}}
    (hR : NiceRealisation.IsFramed (D := toBasedDiagram D) B e R) (A : FloerAnalysis.AnalyticData D)
    {o : TamedSystem D} (ho : IsCoordinateSystem o)
    (ht : {J | A.IsPath J} ⊆ {J | Orientation.IsTamedPath
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J})
    (r : {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) :
    let s := fun (x y : Gen) (c : Coeff) => Sutured.polygonSign (toBasedData A)
      (restrictPaths o ht) (R.generator (x, r)) (R.generator (y, r))
      (R.table.spread (ofCoeff (c, 0)))
    s (genPF true true) (genPF true false) ⟨0, 0, 1, 0, 0, 0, 0⟩ *
        s (genPF true true) (genQE true true) ⟨0, 0, 0, 0, 0, 1, 0⟩ *
      (s (genQE false true) (genPF true false) ⟨0, 0, 0, 1, 0, 0, 1⟩ *
        s (genQE false true) (genQE true true) ⟨0, 1, 0, 0, 0, 0, 0⟩) = 1 := by
  intro s
  wlog hδ2 : δ ≤ 2 generalizing δ
  · have hsub := flatWindow_mono (not_le.1 hδ2).le
    exact this ⟨h.isFlatRing.mono hsub, h.chart_mem, fun z hz => h.mem_source z (hsub hz),
      fun z hz => h.apply_eq z (hsub hz)⟩ two_pos le_rfl
  have hsys := isSignSystem_stripSigns D.d
  have hins := isNormalised_stripSigns D.d
  have hb : IsSmoothFamily D.upper := ⟨D.isCurveFamily_upper, D.contMDiff_upper⟩
  have hp₀ := h.isFlatPair hδ he heδ
  rw [← hR.lower_eq, ← hR.upper_eq] at hp₀
  obtain ⟨a, ha, hab, hal, hp, hupw⟩ :=
    hp₀.exists_upward ⟨D.isCurveFamily_lower, D.contMDiff_lower⟩ D.crosses
  obtain ⟨T, hT⟩ := hp.exists_slideTurns ha hb hab
  let o' (t : ℝ) : TamedSystem D := orientationOfSigns hsys hins
    (T.extendsLocally_tori ha hb hab hal t) fun _ h => h
  let s' (t : ℝ) (x y : Gen) (c : Coeff) : ℤ := Sutured.polygonSign (toBasedData A)
    (restrictPaths (o' t) ht) (R.generator (x, r)) (R.generator (y, r))
    (R.table.spread (ofCoeff (c, 0)))
  have hrest (x y : Gen) (c : Coeff) : s' 1 x y c = s' 0 x y c := by
    refine (ComparisonTheorems.HatHomology.polygonSign_eq_mul (o := restrictPaths (o' 0) ht) (ε := 1)
      fun φ _ J q hJ => ?_).trans (by rw [Units.val_one, one_mul])
    exact T.hasSignRatio_tori ha hb hab hal 0 (ht A.isPath_complexStructurePath) hsys hins
      (isSteady_stripSigns D.d) 1 φ J q (ht hJ)
  obtain ⟨μ, hμ⟩ := (isCoordinateSystem_orientationOfSigns hsys hins
    (T.extendsLocally_tori ha hb hab hal 1)
    (T.isCoordinateFrame_tori ha hb hab hal 1).1
    (T.isCoordinateFrame_tori ha hb hab hal 1).2).exists_hasSignRatio ho
  have hratio (x y : Gen) (c : Coeff) :
      s x y c = (μ (R.generator (x, r)) * μ (R.generator (y, r)) : ℤˣ) * s' 1 x y c :=
    ComparisonTheorems.HatHomology.polygonSign_eq_mul fun φ _ J q hJ => hμ _ _ φ J q (ht hJ)
  have hcaps : s' 0 (genPF true true) (genPF true false) ⟨0, 0, 1, 0, 0, 0, 0⟩ =
      s' 0 (genQE false true) (genQE true true) ⟨0, 1, 0, 0, 0, 0, 0⟩ :=
    polygonSign_cap_eq he hR h hδ (by linarith) (by linarith) ha hal hp hT
      (fun u hu => hupw u (image_mono (flatWindow_mono (by linarith)) hu))
      (fun σ v => by rw [(T.frame_tori ha hb hab hal 0 σ).1])
      (fun σ v => by rw [(T.frame_tori ha hb hab hal 0 σ).2])
      (T.extendsLocally_tori ha hb hab hal 0) (T.angle_tori ha hb hab hal 0) hsys hins A ht r
  have hrect : s' 1 (genQE false true) (genPF true false) ⟨0, 0, 0, 1, 0, 0, 1⟩ =
      s' 1 (genPF true true) (genQE true true) ⟨0, 0, 0, 0, 0, 1, 0⟩ :=
    polygonSign_rectangles h hδ he hR A ht ha hb hab hal hp (by linarith) (by linarith)
      (by linarith) hT hsys hins r
  have hunit {x y : Gen} {c : Coeff} (hc : c ∈ indexOne x y) : s' 1 x y c * s' 1 x y c = 1 := by
    obtain ⟨⟨φ, hφ⟩, hclass, hpoly⟩ := isPolygonDomain_spread R
      ((isIndexOne_iff (x, r) (y, r) (c, 0)).2 (.inl ⟨rfl, hc, rfl⟩))
    obtain ⟨ψ, u, hψ, hu, -⟩ := Sutured.exists_class_of_isPolygonDomain (toBasedData A) hpoly
    exact Int.isUnit_mul_self (Sutured.polygonSign_eq (toBasedData A) _ hφ
      (((hclass φ hφ).1 1).2 rfl) hpoly hψ hu).2
  have key {p q u v : ℤˣ} {α β : ℤ} (hα : α * α = 1) (hβ : β * β = 1) :
      (p * q : ℤˣ) * α * ((p * v : ℤˣ) * β) * ((u * q : ℤˣ) * β * ((u * v : ℤˣ) * α)) = 1 := by
    calc _ = (p * p : ℤ) * (q * q) * (u * u) * (v * v) * (α * α) * (β * β) := by push_cast; ring
      _ = 1 := by simp only [Int.units_coe_mul_self, hα, hβ, one_mul]
  rw [hratio, hratio, hratio, hratio, hrect, hrest, hcaps, ← hrest]
  exact key (hunit (capCoeff_mem false)) (hunit (rectCoeff_mem true))

end RefinedNotions
