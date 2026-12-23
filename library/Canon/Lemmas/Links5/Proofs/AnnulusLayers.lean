/-
Annuli around a marked disc as layers at the marked point.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LayerParameters
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitSplitIn
import Canon.Lemmas.Published5.AnnulusEmbeddings

/-!
# Annuli around a marked disc as layers

The reduction of factorization homology to marked discs describes an annulus around a marked disc as
a layer, by what its embedding does to the depth `-log ‖z‖`.  The embeddings in the action of annuli
on a marked disc are of this kind, and so is the isotopy of its associativity.

## Main definitions

* `Links5.AnnulusAction.depthMap hu`: what the radial map `u` of the plane does to the depth.
* `Links5.AnnulusAction.aroundLayers t`: the layers given by the isotopy at the time `t`.
* `Links5.AnnulusAction.ofQuad`, `Links5.AnnulusAction.toOne`: the marked disc with two annuli
  beside it and the marked disc alone, as members of the families of the reduction.

## Main results

* `Links5.AnnulusAction.ofQuad_comp`: the embedding at the time `t` of the isotopy is the one given
  by the layers.
-/

universe u w

open CategoryTheory InfinityCat.OperadicNerve
open FactorizationHomology FactorizationHomology.Bridge FactorizationHomology.MarkedPointSurface
open Published5
open scoped ContDiff

noncomputable section

namespace Links5.AnnulusAction

/-! ### Radial maps and depth -/

section Depth

variable {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- What a radial map of the plane does to the depth `-log ‖z‖`. -/
def depthMap (hu : IsRadial u) : IncreasingMap :=
  ⟨fun d => -Real.log ‖u (planeCoords (Real.exp (-d)))‖, by
    obtain ⟨g, hg, h⟩ := hu
    have hg (d : ℝ) := hg _ (pow_pos (Real.exp_pos (-d)) 2)
    have e : (fun d : ℝ => -Real.log ‖u (planeCoords (Real.exp (-d)))‖) =
        fun d => d - Real.log (g (Real.exp (-d) ^ 2)) := funext fun d => by
      rw [h, norm_smul, planeCoords.norm_map, Complex.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (hg d).2.1.le, Real.log_mul (hg d).2.1.ne' (Real.exp_ne_zero _),
        Real.log_exp]
      ring
    rw [e]
    refine ⟨contDiff_iff_contDiffAt.2 fun d => contDiffAt_id.sub (((hg d).1.comp d
      (contDiff_neg.exp.pow 2).contDiffAt).log (hg d).2.1.ne'), fun d => ?_⟩
    have hd : HasDerivAt (fun d => d - Real.log (g (Real.exp (-d) ^ 2))) _ d :=
      (hasDerivAt_id d).sub ((((hg d).1.differentiableAt (by simp)).hasDerivAt.comp d
        ((hasDerivAt_neg d).exp.fun_pow 2)).log (hg d).2.1.ne')
    rw [hd.deriv]
    refine (div_pos (hg d).2.2 (hg d).2.1).trans_eq ?_
    have := (hg d).2.1.ne'
    simp only [Function.comp_apply]
    field_simp
    ring⟩

theorem depthMap_neg_log (hu : IsRadial u) {z : ℂ} (hz : z ≠ 0) :
    depthMap hu (-Real.log ‖z‖) = -Real.log ‖u (planeCoords z)‖ := by
  obtain ⟨g, -, h⟩ := id hu
  change -Real.log ‖u (planeCoords (Real.exp (- -Real.log ‖z‖)))‖ = _
  rw [neg_neg, Real.exp_log (norm_pos_iff.2 hz), h, h, norm_smul, norm_smul, planeCoords.norm_map,
    planeCoords.norm_map, Complex.norm_real, norm_norm]

/-- A radial map is determined by what it does to the depth. -/
theorem planeCoords_radialScale (hu : IsRadial u) (z : ℂ) :
    planeCoords (radialScale (depthMap hu) z) = u (planeCoords z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [radialScale_zero, map_zero, hu.map_zero]
  · obtain ⟨c, hc, h⟩ := hu.exists_smul (planeCoords z)
    rw [radialScale, depthMap_neg_log hu hz, h, norm_smul, planeCoords.norm_map,
      Real.norm_of_nonneg hc.le, Real.log_mul hc.ne' (norm_ne_zero_iff.2 hz), map_smul, neg_add,
      neg_neg, add_neg_cancel_right, Real.exp_log hc]

theorem planeCoords_exp_ne_zero (d : ℝ) : planeCoords (Real.exp d) ≠ 0 :=
  planeCoords.map_eq_zero_iff.not.2 (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero d))

/-- Points further from the origin have smaller depth. -/
theorem depthMap_lt (hu : IsRadial u) (hv : IsRadial v) (h : ∀ p q, q ≠ 0 → ‖u p‖ < ‖v q‖)
    (x y : ℝ) : depthMap hv y < depthMap hu x :=
  neg_lt_neg (Real.log_lt_log (norm_pos_iff.2 (hu.ne_zero (planeCoords_exp_ne_zero _)))
    (h _ _ (planeCoords_exp_ne_zero _)))

theorem ringMap_eq (hu : IsRadial u) : ringMap.{w} hu = radialPunctured (depthMap hu) :=
  punctured_hom_ext fun x => planeCoords.injective ((planeCoords.apply_symm_apply _).trans
    (Eq.trans (congrArg u (planeCoords.apply_symm_apply _).symm)
      ((planeCoords_radialScale hu _).symm.trans
        (congrArg planeCoords (puncturedCoord_radialPunctured (depthMap hu) x).symm))))

theorem core_eq (hu : IsRadial u) (hu' : IsCentral u) (h : ExtendsToOrigin (depthMap hu)) :
    (core.{w} hu hu').1 = planeRadial (depthMap hu) h :=
  planeComplexMap_injective (funext fun z => by
    rw [planeComplexMap_planeRadial]
    exact planeCoords.symm_apply_eq.2 (planeCoords_radialScale hu z).symm)

end Depth

/-! ### The isotopy as layers -/

theorem shrink_eq (p : EuclideanSpace ℝ (Fin 2)) : shrink p = (√(1 + ‖p‖ ^ 2))⁻¹ • p :=
  rfl

theorem shrink_shrink (p : EuclideanSpace ℝ (Fin 2)) :
    shrink (shrink p) = (√(1 + 2 * ‖p‖ ^ 2))⁻¹ • p := by
  have h : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have h' : ‖shrink p‖ ^ 2 = ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2) := by
    rw [shrink_eq, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt h.le, inv_mul_eq_div]
  rw [shrink_eq (shrink p), h', shrink_eq, smul_smul, ← mul_inv, ← Real.sqrt_mul (by positivity)]
  congr 3
  field_simp
  ring

/-- The factor by which the isotopy scales the marked disc. -/
def discFactor (t : ℝ) (z : ℂ) : ℝ :=
  AffineMap.lineMap (√(1 + ‖z‖ ^ 2))⁻¹ (√(1 + 2 * ‖z‖ ^ 2))⁻¹ t

theorem discFactor_pos (t : unitInterval) (z : ℂ) : 0 < discFactor t z :=
  (convex_Ioi (0 : ℝ)).lineMap_mem (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
    (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) t.2

theorem aroundMaps_zero_planeCoords (t : unitInterval) (z : ℂ) :
    aroundMaps t 0 (planeCoords z) = discFactor t z • planeCoords z := by
  change AffineMap.lineMap (shrink _) (shrink (shrink _)) t.1 = _
  rw [shrink_shrink, shrink_eq, planeCoords.norm_map]
  exact ((LinearMap.toSpanSingleton ℝ _ (planeCoords z)).toAffineMap.apply_lineMap _ _ _).symm

theorem contDiff_discFactor : ContDiff ℝ ∞ fun q : ℝ × ℂ => discFactor q.1 q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => ‖q.2‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_snd
  have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℂ => (√(1 + ‖q.2‖ ^ 2))⁻¹ :=
    ((contDiff_const.add h).sqrt fun q => by positivity).inv fun q => by positivity
  have h₂ : ContDiff ℝ ∞ fun q : ℝ × ℂ => (√(1 + 2 * ‖q.2‖ ^ 2))⁻¹ :=
    ((contDiff_const.add (contDiff_const.mul h)).sqrt fun q => by positivity).inv
      fun q => by positivity
  exact (contDiff_fst.mul (h₂.sub h₁)).add h₁

/-- What the isotopy adds to the depth of the points of the marked disc, also at the origin. -/
def discExtension (t : unitInterval) : C(ℂ, ℝ) :=
  ⟨fun z => -Real.log (discFactor t z), ((contDiff_discFactor.continuous.comp
    (continuous_const.prodMk continuous_id)).log fun z => (discFactor_pos t z).ne').neg⟩

theorem isExtension_discExtension {t : unitInterval} (h : IsRadial (aroundMaps t 0)) :
    IsExtension ⟨depthMap h, (depthMap h).differentiable.continuous⟩ (discExtension t) := by
  refine ⟨((contDiff_discFactor.comp (contDiff_const.prodMk contDiff_id)).log
    fun z => (discFactor_pos t z).ne').neg, fun z hz => ?_⟩
  refine Eq.trans ?_ (congrArg (· + Real.log ‖z‖) (depthMap_neg_log h hz).symm)
  rw [aroundMaps_zero_planeCoords, norm_smul, planeCoords.norm_map,
    Real.norm_of_nonneg (discFactor_pos t z).le, Real.log_mul (discFactor_pos t z).ne'
      (norm_ne_zero_iff.2 hz), neg_add, neg_add_cancel_right]
  rfl

/-- The marked disc and the two annuli around it at the time `t` of the isotopy, as layers. -/
def aroundLayers (t : unitInterval) : leftTriples :=
  have h := isNesting_aroundMaps t
  ⟨((⟨depthMap (h.1 0), (depthMap _).differentiable.continuous⟩, discExtension t),
      (⟨depthMap (h.1 2), (depthMap _).differentiable.continuous⟩,
        ⟨depthMap (h.1 1), (depthMap _).differentiable.continuous⟩)),
    ⟨isIncreasing_continuousMap _, isExtension_discExtension (h.1 0)⟩,
    ⟨isIncreasing_continuousMap _, isIncreasing_continuousMap _,
      depthMap_lt (h.1 1) (h.1 2) (h.2.2 1 2 (by decide) rfl)⟩,
    depthMap_lt (h.1 0) (h.1 1) (h.2.2 0 1 (by decide) rfl)⟩

theorem continuous_depthMap (i : Fin 3) :
    Continuous fun q : unitInterval × ℝ => depthMap ((isNesting_aroundMaps q.1).1 i) q.2 := by
  have h : Continuous fun q : unitInterval × ℝ => (q.1, planeCoords (Real.exp (-q.2))) := by
    fun_prop
  have h' : Continuous fun q : unitInterval × ℝ =>
      aroundMaps q.1 i (planeCoords (Real.exp (-q.2))) :=
    continuous_iff_continuousAt.2 fun q => ContinuousAt.comp
      (f := fun q : unitInterval × ℝ => (q.1, planeCoords (Real.exp (-q.2))))
      (continuousAt_aroundMaps i (planeCoords_exp_ne_zero _)) h.continuousAt
  exact (h'.norm.log fun q => norm_ne_zero_iff.2 (((isNesting_aroundMaps q.1).1 i).ne_zero
    (planeCoords_exp_ne_zero _))).neg

theorem continuous_aroundLayers : Continuous aroundLayers :=
  (((ContinuousMap.continuous_of_continuous_uncurry _ (continuous_depthMap 0)).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _
      ((contDiff_discFactor.continuous.comp (continuous_subtype_val.prodMap continuous_id)).log
        fun q => (discFactor_pos q.1 q.2).ne').neg)).prodMk
    ((ContinuousMap.continuous_of_continuous_uncurry _ (continuous_depthMap 2)).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_depthMap 1)))).subtype_mk _

/-! ### The embeddings -/

/-- The marked disc with `n` annuli beside it, among the families of marked surfaces of the
reduction. -/
abbrev discBeside (n : ℕ) : {_X : coveringClass.{w + 1}.Wide // True} :=
  ⟨⟨discRings n⟩, trivial⟩

/-- The members of the two descriptions of the marked disc with two annuli beside it are equal. -/
def ofTripleComponent : ∀ i : Fin 3, (markedTriple markedPlane.{w + 1} (unmarked puncturedPlane)
    (unmarked puncturedPlane)).fam.2 i ⟶ piece i
  | 0 => 𝟙 markedPlane
  | 1 => 𝟙 (unmarked puncturedPlane)
  | 2 => 𝟙 (unmarked puncturedPlane)

/-- The two descriptions of the marked disc with two annuli beside it agree. -/
def ofTriple :
    markedTriple markedPlane.{w + 1} (unmarked puncturedPlane) (unmarked puncturedPlane) ⟶
      (discBeside.{w} 2).1 :=
  ⟨Fam.Hom.ofIndexed (X := (markedTriple markedPlane (unmarked puncturedPlane)
        (unmarked puncturedPlane)).fam) (Y := discRings 2) id ofTripleComponent
      (fun _ => injective_markedForget_map _) fun _ _ h _ _ e => h.ne (congrArg Sigma.fst e),
    fun j q hq => ⟨j, ofTripleComponent j, rfl, by
      fin_cases j
      exacts [hits_id _ q hq, hits_id _ q hq, hits_id _ q hq]⟩⟩

/-- The marked disc without annuli is the marked disc. -/
def toOne : (discBeside.{w} 0).1 ⟶ markedOne markedPlane :=
  ⟨Fam.Hom.ofIndexed (X := discRings 0) (Y := (markedOne markedPlane.{w + 1}).fam) id
      (Fin.cons (𝟙 markedPlane) finZeroElim)
      (fun _ => injective_markedForget_map _) fun _ _ h _ _ e => h.ne (congrArg Sigma.fst e),
    fun j q hq => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨(0 : Fin 1), 𝟙 markedPlane, rfl, hits_id _ q hq⟩⟩

theorem ofTriple_nestedHom {v : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : IsNesting fun i => ((0 : Fin 1), v i)) (hc : CoversMarks (nestedHom h)) (hb h₁ h₂) :
    ofTriple.{w} ≫ (⟨nestedHom h, hc⟩ : (discBeside.{w} 2).1 ⟶ (discBeside 0).1) ≫ toOne =
      layersIn (depthMap (h.1 0)) (depthMap (h.1 1)) (depthMap (h.1 2)) hb h₁ h₂ := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact tripleInr_congr ((Category.id_comp _).trans ((Category.comp_id _).trans
      (core_eq (h.1 0) h.2.1.2 hb)))
  · exact tripleInr_congr ((Category.id_comp _).trans ((Category.comp_id _).trans
      (congrArg (· ≫ puncturedIncl) (ringMap_eq (h.1 1)))))
  · exact tripleInr_congr ((Category.id_comp _).trans ((Category.comp_id _).trans
      (congrArg (· ≫ puncturedIncl) (ringMap_eq (h.1 2)))))

/-- The marked disc and the two annuli among the four members of the reduction. -/
def ofQuad (S' : Surface.{w + 1} false) : standardQuad S' ⟶ (discBeside.{w} 2).1 :=
  keepReversedThree (unmarked S') (unmarked puncturedPlane) (unmarked puncturedPlane)
    markedPlane ≫ ofTriple

/-- The embedding at the time `t` of the isotopy is the one given by the layers. -/
theorem ofQuad_comp {S' : Surface.{w + 1} false} {f : (discBeside.{w} 2).1 ⟶ (discBeside 0).1}
    {t : unitInterval} (hf : IsGivenBy f.1 fun i => (0, aroundMaps t i)) :
    ofQuad S' ≫ f ≫ toOne = leftTripleHom S' (aroundLayers t) ≫
      inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) := by
  have h := isGivenBy_nestedHom.{w + 1} (isNesting_aroundMaps t)
  obtain rfl : f = ⟨nestedHom (isNesting_aroundMaps t), h.coversMarks⟩ := Subtype.ext (hf.unique h)
  let p := aroundLayers t
  refine Eq.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)) (quadLeft_snd S' p.2.1.1.map
    p.2.2.1.1.map p.2.2.1.2.1.map (p.2.1.2.extendsToOrigin p.2.1.1) p.2.2.2 p.2.2.1.2.2).symm
  exact ofTriple_nestedHom (isNesting_aroundMaps t) _ _ _ _

end Links5.AnnulusAction
