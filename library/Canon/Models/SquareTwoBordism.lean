import Canon.Lemmas.Bordism.UnitSquare
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Self-maps of the unit square acting on each coordinate separately

Two self-maps of the unit interval, one per coordinate, together define a self-map of the unit
square `Sq`. The square differs from the product of two intervals only by the linear change of
coordinates `pairCLE`, so smoothness and immersivity of the two factors pass to the map of the
square.

The maps of this kind used as examples for open-closed bordisms are:

* `lowerHalf` and `upperHalf`, which compress the square onto the parts `t ≤ 1/2` and `1/2 ≤ t`;
  these parts share the horizontal segment at middle height;
* `slideSq`, which moves points vertically according to `t ↦ t / (2 - t)` and leaves every point
  of the two horizontal edges in place.
-/

open Set Topology Manifold
open scoped ContDiff

noncomputable section

namespace SquareTwoBordism

/-- The quadrant of the plane, on which the square is modelled. -/
abbrev unitSqModel :=
  modelWithCornersEuclideanQuadrant 2

/-- The model with corners for the product of two intervals. -/
abbrev unitSqProdModel :=
  (𝓡∂ 1).prod (𝓡∂ 1)

/-- Sends a point of the square to its pair of coordinates. -/
def toProd (q : Sq) : unitInterval × unitInterval :=
  ⟨sc q, tc q⟩

/-- Sends a pair of coordinates to the corresponding point of the square. -/
def ofProd (w : unitInterval × unitInterval) : Sq :=
  pt w.fst w.snd

/-- The passage from the square to the product of intervals is smooth. -/
theorem contMDiff_toProd : ContMDiff unitSqModel unitSqProdModel ∞ toProd := by
  intro q
  have near := extChartAt_target_mem_nhdsWithin (I := unitSqModel) q
  refine contMDiffAt_iff.mpr (And.intro ?_ ?_)
  · exact continuous_id.continuousAt
  · refine pairCLE.symm.contDiff.contDiffWithinAt
      |>.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
    filter_upwards [near] with v hv
    have chart : extChartAt unitSqModel q ((extChartAt unitSqModel q).symm v)
        = pairCLE (extChartAt unitSqProdModel (toProd q) (toProd
            ((extChartAt unitSqModel q).symm v))) :=
      quad_comp _
    have back := ((extChartAt unitSqModel q).right_inv hv).symm.trans chart
    exact (pairCLE.symm_apply_eq.mpr back).symm

/-- The passage from the product of intervals to the square is smooth. -/
theorem contMDiff_ofProd : ContMDiff unitSqProdModel unitSqModel ∞ ofProd := by
  intro w
  have near := extChartAt_target_mem_nhdsWithin (I := unitSqProdModel) w
  refine contMDiffAt_iff.mpr (And.intro ?_ ?_)
  · exact continuous_id.continuousAt
  · refine pairCLE.contDiff.contDiffWithinAt
      |>.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
    filter_upwards [near] with v hv
    have back := (extChartAt unitSqProdModel w).right_inv hv
    have chart : extChartAt unitSqModel (ofProd w)
          (ofProd ((extChartAt unitSqProdModel w).symm v))
        = pairCLE (extChartAt unitSqProdModel w
            ((extChartAt unitSqProdModel w).symm v)) :=
      quad_comp _
    have total := chart.trans (congrArg pairCLE back)
    exact total

/-- The self-map of the square acting by `φ` on the first coordinate and by `ψ` on the second. -/
def sqMap (φ ψ : unitInterval → unitInterval) (q : Sq) : Sq :=
  pt (φ (sc q)) (ψ (tc q))

/-- If both factors are smooth, so is the map of the square they define. -/
theorem contMDiff_sqMap {φ ψ : unitInterval → unitInterval}
    (hφ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ φ) (hψ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ ψ) :
    ContMDiff unitSqModel unitSqModel ∞ (sqMap φ ψ) := by
  have inner := (hφ.prodMap hψ).comp contMDiff_toProd
  have whole := contMDiff_ofProd.comp inner
  exact whole

/-- If both factors are smooth and injective, the map of the square is a closed embedding. -/
theorem isClosedEmbedding_sqMap {φ ψ : unitInterval → unitInterval}
    (hφ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ φ) (hψ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ ψ)
    (iφ : Function.Injective φ) (iψ : Function.Injective ψ) :
    IsClosedEmbedding (sqMap φ ψ) := by
  refine (contMDiff_sqMap hφ hψ).continuous.isClosedEmbedding ?_
  intro q r same
  have same₁ := congrArg sc same
  have same₂ := congrArg tc same
  have first : sc q = sc r := iφ same₁
  have second : tc q = tc r := iψ same₂
  exact ext_coord (congrArg Subtype.val first) (congrArg Subtype.val second)

/-- The derivative of the inclusion of the interval into the real line is injective. -/
theorem injective_mfderiv_val (x : unitInterval) :
    Function.Injective
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) x) := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
      (Subtype.val : unitInterval → ℝ) x
  let u : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) x)
  have hu : L u = 1 := mfderiv_subtypeVal_Icc_one x
  have onto : Function.Surjective L.toLinearMap := by
    intro r
    refine ⟨r • u, ?_⟩
    simp [hu]
  have inj : Function.Injective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by simp)).mpr onto
  exact inj

/-- If a smooth self-map of the interval is undone by a smooth function on the line, then its
derivative is injective. -/
theorem injective_mfderiv_of_leftInverse {ψ : unitInterval → unitInterval}
    (hψ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ ψ) {g : ℝ → ℝ} (gsmooth : ContDiff ℝ ∞ g)
    (undo : ∀ s, g (ψ s) = s) (x : unitInterval) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) ψ x) := by
  have incl : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : unitInterval → ℝ) :=
    contMDiff_subtypeVal_Icc
  have outer : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun s : unitInterval => g s :=
    gsmooth.contMDiff.comp incl
  have factor : ((fun s : unitInterval => g s) ∘ ψ) = Subtype.val := funext undo
  have key := injective_mfderiv_val x
  rw [← factor] at key
  rw [mfderiv_comp x (outer.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp)),
    ContinuousLinearMap.coe_comp] at key
  exact Function.Injective.of_comp key

/-- If both factors are immersive, so is the map of the square they define. -/
theorem injective_mfderiv_sqMap {φ ψ : unitInterval → unitInterval}
    (hφ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ φ) (hψ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ ψ)
    (iφ : ∀ s, Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) φ s))
    (iψ : ∀ s, Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) ψ s)) (q : Sq) :
    Function.Injective (mfderiv unitSqModel unitSqModel (sqMap φ ψ) q) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have dTo := contMDiff_toProd.mdifferentiable hn
  have dMid := (hφ.prodMap hψ).mdifferentiable hn
  have dOf := contMDiff_ofProd.mdifferentiable hn
  -- Each change of coordinates is immersive, since the other one undoes it.
  have iTo : Function.Injective (mfderiv unitSqModel unitSqProdModel toProd q) := by
    have trip : Function.Injective (mfderiv unitSqModel unitSqModel (ofProd ∘ toProd) q) := by
      have cancel : ofProd ∘ toProd = id := rfl
      rw [cancel, mfderiv_id]
      exact Function.injective_id
    rw [mfderiv_comp q (dOf _) (dTo q), ContinuousLinearMap.coe_comp] at trip
    exact trip.of_comp
  have iOf : Function.Injective (mfderiv unitSqProdModel unitSqModel ofProd
      (Prod.map φ ψ (toProd q))) := by
    have trip : Function.Injective (mfderiv unitSqProdModel unitSqProdModel (toProd ∘ ofProd)
        (Prod.map φ ψ (toProd q))) := by
      have cancel : toProd ∘ ofProd = id := rfl
      rw [cancel, mfderiv_id]
      exact Function.injective_id
    rw [mfderiv_comp _ (dTo _) (dOf _), ContinuousLinearMap.coe_comp] at trip
    exact trip.of_comp
  -- The chain rule now splits the derivative into three injective maps.
  change Function.Injective
    (mfderiv unitSqModel unitSqModel (ofProd ∘ Prod.map φ ψ ∘ toProd) q)
  rw [mfderiv_comp q (dOf _) ((dMid _).comp q (dTo q)), mfderiv_comp q (dMid _) (dTo q),
    mfderiv_prodMap (hφ.mdifferentiableAt hn) (hψ.mdifferentiableAt hn)]
  intro v w same
  exact iTo (((iφ _).prodMap (iψ _)) (iOf same))

/-- A self-map of the interval is smooth as soon as it is given by a real function that is smooth
at every point of the interval. -/
theorem contMDiff_of_eq_coe {ψ : unitInterval → unitInterval} {F : ℝ → ℝ}
    (smooth : ∀ x : unitInterval, ContDiffAt ℝ ∞ F (x : ℝ))
    (agree : ∀ x, (ψ x : ℝ) = F x) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ ψ := by
  have viaF : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (F ∘ (Subtype.val : unitInterval → ℝ)) := by
    intro x
    exact (smooth x).contMDiffAt.comp x (contMDiff_subtypeVal_Icc (x := 0) (y := 1) x)
  have lift : Subtype.val ∘ ψ = F ∘ Subtype.val := funext agree
  rw [← lift] at viaF
  refine contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨?_, viaF⟩
  exact continuous_induced_rng.mpr viaF.continuous

/-! ### Compressing the square onto its halves -/

/-- Halving, as a map from the interval onto `[0, 1/2]`. -/
def σLow (x : unitInterval) : unitInterval :=
  ⟨x / 2,
    div_nonneg x.2.1 two_pos.le,
    by linarith [x.2.2]⟩

/-- The affine map `t ↦ (1 + t) / 2` from the interval onto `[1/2, 1]`. -/
def σUp (x : unitInterval) : unitInterval :=
  ⟨(1 + x) / 2,
    by linarith [x.2.1],
    by linarith [x.2.2]⟩

/-- `σLow` leaves `0` in place. -/
theorem σLow_zero : σLow 0 = 0 := by
  apply Subtype.ext
  exact zero_div 2

/-- `σUp` leaves `1` in place. -/
theorem σUp_one : σUp 1 = 1 := by
  apply Subtype.ext
  simp [σUp, one_add_one_eq_two]

/-- `σLow` is smooth. -/
theorem contMDiff_σLow : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ σLow :=
  contMDiff_of_eq_coe (F := fun r => r / 2) (fun _ => by fun_prop) (fun _ => rfl)

/-- `σUp` is smooth. -/
theorem contMDiff_σUp : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ σUp :=
  contMDiff_of_eq_coe (F := fun r => (1 + r) / 2) (fun _ => by fun_prop) (fun _ => rfl)

/-- `σLow` takes distinct points to distinct points. -/
theorem injective_σLow : Function.Injective σLow := by
  intro x y same
  have halves : (x : ℝ) / 2 = (y : ℝ) / 2 := congrArg Subtype.val same
  exact Subtype.ext (by linarith)

/-- `σUp` takes distinct points to distinct points. -/
theorem injective_σUp : Function.Injective σUp := by
  intro x y same
  have halves : (1 + (x : ℝ)) / 2 = (1 + (y : ℝ)) / 2 := congrArg Subtype.val same
  exact Subtype.ext (by linarith)

/-- Compresses the square vertically onto the part `t ≤ 1/2`. -/
def lowerHalf (q : Sq) : Sq :=
  pt (sc q) (σLow (tc q))

/-- Compresses the square vertically onto the part `1/2 ≤ t`. -/
def upperHalf (q : Sq) : Sq :=
  pt (sc q) (σUp (tc q))

/-- `lowerHalf` is smooth. -/
theorem contMDiff_lowerHalf : ContMDiff unitSqModel unitSqModel ∞ lowerHalf := by
  have whole := contMDiff_sqMap contMDiff_id contMDiff_σLow
  exact whole

/-- `upperHalf` is smooth. -/
theorem contMDiff_upperHalf : ContMDiff unitSqModel unitSqModel ∞ upperHalf := by
  have whole := contMDiff_sqMap contMDiff_id contMDiff_σUp
  exact whole

/-- `lowerHalf` embeds the square as a closed subset of itself. -/
theorem isClosedEmbedding_lowerHalf : IsClosedEmbedding lowerHalf := by
  have whole := isClosedEmbedding_sqMap contMDiff_id contMDiff_σLow Function.injective_id
    injective_σLow
  exact whole

/-- `upperHalf` embeds the square as a closed subset of itself. -/
theorem isClosedEmbedding_upperHalf : IsClosedEmbedding upperHalf := by
  have whole := isClosedEmbedding_sqMap contMDiff_id contMDiff_σUp Function.injective_id
    injective_σUp
  exact whole

/-- The derivative of `lowerHalf` is injective at every point. -/
theorem injective_mfderiv_lowerHalf (q : Sq) :
    Function.Injective (mfderiv unitSqModel unitSqModel lowerHalf q) := by
  have horiz : ∀ s, Function.Injective
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : unitInterval → unitInterval) s) :=
    injective_mfderiv_of_leftInverse contMDiff_id contDiff_id (fun _ => rfl)
  have undo (s : unitInterval) : 2 * (σLow s : ℝ) = s := by
    change 2 * ((s : ℝ) / 2) = (s : ℝ)
    ring
  have vert := injective_mfderiv_of_leftInverse contMDiff_σLow
    (g := fun r => 2 * r) (by fun_prop) undo
  have whole := injective_mfderiv_sqMap contMDiff_id contMDiff_σLow horiz vert q
  exact whole

/-- The derivative of `upperHalf` is injective at every point. -/
theorem injective_mfderiv_upperHalf (q : Sq) :
    Function.Injective (mfderiv unitSqModel unitSqModel upperHalf q) := by
  have horiz : ∀ s, Function.Injective
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : unitInterval → unitInterval) s) :=
    injective_mfderiv_of_leftInverse contMDiff_id contDiff_id (fun _ => rfl)
  have undo (s : unitInterval) : 2 * (σUp s : ℝ) - 1 = s := by
    change 2 * ((1 + (s : ℝ)) / 2) - 1 = (s : ℝ)
    ring
  have vert := injective_mfderiv_of_leftInverse contMDiff_σUp
    (g := fun r => 2 * r - 1) (by fun_prop) undo
  have whole := injective_mfderiv_sqMap contMDiff_id contMDiff_σUp horiz vert q
  exact whole

/-- Every point of the square lies in one of the two halves. -/
theorem range_lowerHalf_union_range_upperHalf :
    range lowerHalf ∪ range upperHalf = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨low, high⟩ := (tc q).2
  rcases le_total (tc q : ℝ) (1 / 2) with below | above
  · refine Or.inl ⟨pt (sc q) ⟨2 * tc q, by linarith, by linarith⟩, ext_coord rfl ?_⟩
    change 2 * (tc q : ℝ) / 2 = (tc q : ℝ)
    ring
  · refine Or.inr ⟨pt (sc q) ⟨2 * tc q - 1, by linarith, by linarith⟩, ext_coord rfl ?_⟩
    change (1 + (2 * (tc q : ℝ) - 1)) / 2 = (tc q : ℝ)
    ring

/-- The common part of the two halves is the top edge, carried along by `lowerHalf`. -/
theorem range_lowerHalf_inter_range_upperHalf : range lowerHalf ∩ range upperHalf =
    lowerHalf '' tEdge 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨a, rfl⟩, b, hb⟩
    have meet : (1 + (tc b : ℝ)) / 2 = (tc a : ℝ) / 2 := congrArg (fun x => (tc x : ℝ)) hb
    have low := (tc b).2.1
    have top : (tc a : ℝ) = 1 := le_antisymm (tc a).2.2 (by linarith)
    exact ⟨a, Subtype.ext top, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    have top : tc a = 1 := ha
    have middle : (1 + (0 : ℝ)) / 2 = (tc a : ℝ) / 2 := by
      rw [top]
      norm_num
    exact ⟨mem_range_self a, pt (sc a) 0, ext_coord rfl middle⟩

/-! ### Sliding the square vertically -/

/-- The self-map `t ↦ t / (2 - t)` of the interval, an increasing bijection. -/
def slide (x : unitInterval) : unitInterval :=
  ⟨x / (2 - x),
    div_nonneg x.2.1 (by linarith [x.2.2]),
    (div_le_one (by linarith [x.2.2])).mpr
      (by linarith [x.2.2])⟩

/-- The self-map `t ↦ 2 t / (1 + t)` of the interval, inverse to `slide`. -/
def slideInv (x : unitInterval) : unitInterval :=
  ⟨2 * x / (1 + x),
    div_nonneg (by linarith [x.2.1]) (by linarith [x.2.1]),
    (div_le_one (by linarith [x.2.1])).mpr
      (by linarith [x.2.2])⟩

/-- Applying `slide` and then `slideInv` changes nothing. -/
theorem slideInv_slide (x : unitInterval) :
    slideInv (slide x) = x := by
  have hne : (2 : ℝ) - x ≠ 0 := (sub_pos.2 (x.2.2.trans_lt one_lt_two)).ne'
  apply Subtype.ext
  simp only [slide, slideInv]
  field_simp
  ring

/-- Applying `slideInv` and then `slide` changes nothing. -/
theorem slide_slideInv (x : unitInterval) :
    slide (slideInv x) = x := by
  have hne : (1 : ℝ) + x ≠ 0 := (add_pos_of_pos_of_nonneg one_pos x.2.1).ne'
  apply Subtype.ext
  simp only [slide, slideInv]
  field_simp
  ring

/-- `slide` leaves `0` in place. -/
theorem slide_zero : slide 0 = 0 := by
  apply Subtype.ext
  exact zero_div _

/-- `slide` leaves `1` in place. -/
theorem slide_one : slide 1 = 1 := by
  apply Subtype.ext
  norm_num [slide]

/-- `slide` is smooth, as its denominator does not vanish on the interval. -/
theorem contMDiff_slide : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ slide :=
  have den (s : unitInterval) : (2 : ℝ) - s ≠ 0 :=
    (sub_pos.2 (s.2.2.trans_lt one_lt_two)).ne'
  contMDiff_of_eq_coe (F := fun r => r / (2 - r))
    (fun s => contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (den s))
    (fun _ => rfl)

/-- `slideInv` is smooth, for the same reason. -/
theorem contMDiff_slideInv : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ slideInv :=
  have den (s : unitInterval) : (1 : ℝ) + s ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos s.2.1).ne'
  contMDiff_of_eq_coe (F := fun r => 2 * r / (1 + r))
    (fun s => (contDiffAt_const.mul contDiffAt_id).div
      (contDiffAt_const.add contDiffAt_id) (den s))
    (fun _ => rfl)

/-- The diffeomorphism of the square that applies `slide` to the vertical coordinate. -/
def slideSq :
    Sq ≃ₘ⟮unitSqModel, unitSqModel⟯ Sq where
  toFun := sqMap id slide
  invFun := sqMap id slideInv
  left_inv r := ext_coord rfl (congrArg Subtype.val (slideInv_slide (tc r)))
  right_inv r := ext_coord rfl (congrArg Subtype.val (slide_slideInv (tc r)))
  contMDiff_toFun :=
    contMDiff_sqMap contMDiff_id contMDiff_slide
  contMDiff_invFun :=
    contMDiff_sqMap contMDiff_id contMDiff_slideInv

end SquareTwoBordism
