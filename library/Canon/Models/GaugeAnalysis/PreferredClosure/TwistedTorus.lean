/-
The three-torus reglued along a torus by a double Dehn twist.
-/
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Sutured.Models.EuclideanTorusClosure

/-!
# The twisted three-torus

The three-torus of the great circle, cut along the torus of height `±1` and reglued by the double
Dehn twist along the direction of the width that the longitude counts, is a closed oriented
manifold.  It is made of two open parts of the three-torus, away from height `±1` and away from
height `0`, which are glued by the identity where the height is positive and by the twist where it
is negative.

## Main definitions and results

* `GaugeAnalysis.PreferredClosure.twist`: the twist of the three-torus, preserving orientation.
* `GaugeAnalysis.PreferredClosure.Twisted`: the reglued manifold, with its orientation.
* `GaugeAnalysis.PreferredClosure.glueFun`: functions on it from functions that the twist keeps.
* `GaugeAnalysis.PreferredClosure.lift`: a point of the three-torus with a choice of height, in it.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

noncomputable section

namespace GaugeAnalysis.PreferredClosure

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- The three-torus. -/
abbrev Torus : Type := EuclideanTorus.Torus

/-- The orientation of the three-torus as a closure. -/
abbrev torusOrientation : Manifold.Orientation (𝓡 3) Torus :=
  Manifold.OverEuclidean.orientation 3 SolidTorus.torusOrientation

/-- The three angles of a point: height, width and longitude. -/
def co (x : Torus) : Circle × Circle × Circle := SolidTorus.coord3 (EuclideanTorus.toTorus.symm x)

/-- The point with three given angles. -/
def pt (q : Circle × Circle × Circle) : Torus := EuclideanTorus.toTorus (SolidTorus.mk3 q)

/-- The angles of the point with given angles. -/
@[simp] theorem co_pt (q : Circle × Circle × Circle) : co (pt q) = q := by simp [co, pt]

/-- A point is the point with its angles. -/
@[simp] theorem pt_co (x : Torus) : pt (co x) = x := by simp [co, pt]

/-- The angles are smooth. -/
theorem contMDiff_co : ContMDiff (𝓡 3) ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) ∞ co :=
  SolidTorus.contMDiff_coord3.comp EuclideanTorus.toTorus.symm.contMDiff

/-- The point with given angles is smooth in them. -/
theorem contMDiff_pt : ContMDiff ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) (𝓡 3) ∞ pt :=
  EuclideanTorus.toTorus.contMDiff.comp SolidTorus.contMDiff_mk3

/-- The height angle, as a complex number. -/
def heightAngle (x : Torus) : ℂ := ((co x).1 : ℂ)

/-- The height angle is continuous. -/
theorem continuous_heightAngle : Continuous heightAngle :=
  continuous_subtype_val.comp (continuous_fst.comp contMDiff_co.continuous)

/-- The Dehn twist along one circle. -/
def halfTwist : Torus ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Torus where
  toFun x := pt ((co x).1, (co x).2.1 * (co x).2.2, (co x).2.2)
  invFun x := pt ((co x).1, (co x).2.1 * (co x).2.2⁻¹, (co x).2.2)
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun := by
    have h := contMDiff_co
    exact contMDiff_pt.comp (h.fst.prodMk ((h.snd.fst.mul h.snd.snd).prodMk h.snd.snd))
  contMDiff_invFun := by
    have h := contMDiff_co
    exact contMDiff_pt.comp (h.fst.prodMk ((h.snd.fst.mul h.snd.snd.inv).prodMk h.snd.snd))

/-- The angles after the Dehn twist. -/
@[simp] theorem co_halfTwist (x : Torus) :
    co (halfTwist x) = ((co x).1, (co x).2.1 * (co x).2.2, (co x).2.2) :=
  co_pt _

/-- The angles after the inverse Dehn twist. -/
@[simp] theorem co_halfTwist_symm (x : Torus) :
    co (halfTwist.symm x) = ((co x).1, (co x).2.1 * (co x).2.2⁻¹, (co x).2.2) :=
  co_pt _

/-- The double Dehn twist. -/
def twist : Torus ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Torus := halfTwist.trans halfTwist

/-- The angles after the double twist. -/
@[simp] theorem co_twist (x : Torus) :
    co (twist x) = ((co x).1, (co x).2.1 * (co x).2.2 * (co x).2.2, (co x).2.2) := by
  show co (halfTwist (halfTwist x)) = _
  simp

/-- The angles after the inverse double twist. -/
@[simp] theorem co_twist_symm (x : Torus) :
    co (twist.symm x) = ((co x).1, (co x).2.1 * (co x).2.2⁻¹ * (co x).2.2⁻¹, (co x).2.2) := by
  show co (halfTwist.symm (halfTwist.symm x)) = _
  simp

/-- The twist keeps the height. -/
@[simp] theorem heightAngle_twist (x : Torus) : heightAngle (twist x) = heightAngle x := by
  simp [heightAngle]

/-- The inverse twist keeps the height. -/
@[simp] theorem heightAngle_twist_symm (x : Torus) :
    heightAngle (twist.symm x) = heightAngle x := by
  simp [heightAngle]

/-- The twist fixes the points of longitude one. -/
theorem twist_eq_self {x : Torus} (h : (co x).2.2 = 1) : twist x = x := by
  rw [← pt_co (twist x), co_twist, h, mul_one, mul_one, ← h, pt_co]

/-- The three-torus is connected. -/
theorem isPreconnected_univ_torus : IsPreconnected (univ : Set Torus) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  rw [← Surjective.range_eq (f := pt) fun x => ⟨co x, pt_co x⟩]
  exact isPreconnected_range contMDiff_pt.continuous

/-- The double twist preserves orientation, the twist preserving it everywhere or nowhere. -/
theorem preserves_twist : torusOrientation.Preserves torusOrientation twist := by
  have hb : ∀ x ∈ (univ : Set Torus),
      Bijective (mfderiv (𝓡 3) (𝓡 3) halfTwist x) := fun x _ =>
    (halfTwist.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have hc : ∀ x ∈ (univ : Set Torus), ContMDiffAt (𝓡 3) (𝓡 3) 1 halfTwist x := fun x _ =>
    (halfTwist.contMDiff x).of_le (by simp)
  set x₀ : Torus := pt (1, 1, 1)
  rcases Manifold.Orientation.preservesAt_or_neg torusOrientation torusOrientation
    (hb x₀ trivial) with h | h
  · have hp : torusOrientation.Preserves torusOrientation halfTwist := fun x =>
      h.of_isPreconnected isPreconnected_univ_torus hc hb (mem_univ _) (mem_univ x)
    exact hp.diffeomorph_trans hp
  · have hp : torusOrientation.Preserves (-torusOrientation) halfTwist := fun x =>
      h.of_isPreconnected isPreconnected_univ_torus hc hb (mem_univ _) (mem_univ x)
    have hn : (-torusOrientation).Preserves (-(-torusOrientation)) halfTwist :=
      Manifold.Orientation.preserves_neg_neg_iff.2 hp
    have e : -(-torusOrientation) = torusOrientation := by
      rcases torusOrientation with ⟨f, hf⟩
      exact Manifold.Orientation.ext fun x => _root_.neg_neg (f x)
    rw [e] at hn
    exact hp.diffeomorph_trans hn

/-- The part away from height `±1`. -/
def awayTop : TopologicalSpace.Opens Torus :=
  ⟨{x | heightAngle x ≠ -1}, isOpen_ne_fun continuous_heightAngle continuous_const⟩

/-- The part away from height `0`. -/
def awayZero : TopologicalSpace.Opens Torus :=
  ⟨{x | heightAngle x ≠ 1}, isOpen_ne_fun continuous_heightAngle continuous_const⟩

/-- The identity on positive heights and the twist on negative ones. -/
def seamMap (x : Torus) : Torus := if 0 < (heightAngle x).im then x else twist x

/-- The inverse of the seam map. -/
def seamInv (x : Torus) : Torus := if 0 < (heightAngle x).im then x else twist.symm x

/-- The seam map keeps the height. -/
theorem heightAngle_seamMap (x : Torus) : heightAngle (seamMap x) = heightAngle x := by
  unfold seamMap; split_ifs <;> simp

/-- The inverse seam map keeps the height. -/
theorem heightAngle_seamInv (x : Torus) : heightAngle (seamInv x) = heightAngle x := by
  unfold seamInv; split_ifs <;> simp

/-- The inverse seam map undoes the seam map. -/
theorem seamInv_seamMap (x : Torus) : seamInv (seamMap x) = x := by
  rw [seamInv, heightAngle_seamMap]
  unfold seamMap
  split_ifs <;> simp

/-- The seam map undoes its inverse. -/
theorem seamMap_seamInv (x : Torus) : seamMap (seamInv x) = x := by
  rw [seamMap, heightAngle_seamInv]
  unfold seamInv
  split_ifs <;> simp

/-- Off the heights `0` and `±1` the seam map is locally a diffeomorphism preserving orientation. -/
theorem seamMap_eventuallyEq {x : Torus} (h : (heightAngle x).im ≠ 0) :
    ∃ φ : Torus ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Torus, torusOrientation.Preserves torusOrientation φ ∧
      seamMap =ᶠ[𝓝 x] φ ∧ seamInv =ᶠ[𝓝 x] φ.symm := by
  rcases h.lt_or_gt with h | h
  · have hO : ∀ᶠ y in 𝓝 x, (heightAngle y).im < 0 :=
      (Complex.continuous_im.comp continuous_heightAngle).continuousAt.eventually
        (gt_mem_nhds h)
    exact ⟨twist, preserves_twist, hO.mono fun y hy => if_neg hy.le.not_gt,
      hO.mono fun y hy => if_neg hy.le.not_gt⟩
  · have hO : ∀ᶠ y in 𝓝 x, 0 < (heightAngle y).im :=
      (Complex.continuous_im.comp continuous_heightAngle).continuousAt.eventually
        (lt_mem_nhds h)
    exact ⟨Diffeomorph.refl (𝓡 3) Torus ∞, Manifold.Orientation.preserves_diffeomorph_refl _,
      hO.mono fun y hy => if_pos hy, hO.mono fun y hy => if_pos hy⟩

/-- The height angle is real only at the heights `0` and `±1`. -/
theorem im_eq_zero_iff (x : Torus) :
    (heightAngle x).im = 0 ↔ heightAngle x = 1 ∨ heightAngle x = -1 := by
  refine ⟨fun h => ?_, by rintro (h | h) <;> simp [h]⟩
  have hn : (heightAngle x).re * (heightAngle x).re +
      (heightAngle x).im * (heightAngle x).im = 1 := by
    rw [← Complex.normSq_apply]
    exact Circle.normSq_coe (co x).1
  rw [h, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.1 hn with e | e
  · exact Or.inl (Complex.ext (by simp [e]) (by simp [h]))
  · exact Or.inr (Complex.ext (by simp [e]) (by simp [h]))

/-- Where the height angle is not real the point is away from height `±1`. -/
theorem mem_awayTop_of_im {x : Torus} (h : (heightAngle x).im ≠ 0) : x ∈ awayTop :=
  fun e => h ((im_eq_zero_iff x).2 (Or.inr e))

/-- Where the height angle is not real the point is away from height `0`. -/
theorem mem_awayZero_of_im {x : Torus} (h : (heightAngle x).im ≠ 0) : x ∈ awayZero :=
  fun e => h ((im_eq_zero_iff x).2 (Or.inl e))

open Classical in
/-- A point as a point of the part away from height `±1`. -/
def toTop (x : Torus) : awayTop :=
  if h : x ∈ awayTop then ⟨x, h⟩
  else ⟨pt (1, 1, 1), by show heightAngle _ ≠ -1; norm_num [heightAngle]⟩

open Classical in
/-- A point as a point of the part away from height `0`. -/
def toZero (x : Torus) : awayZero :=
  if h : x ∈ awayZero then ⟨x, h⟩
  else ⟨pt (Circle.exp Real.pi, 1, 1), by
    show heightAngle _ ≠ 1
    norm_num [heightAngle, Circle.coe_exp]⟩

/-- A point away from height `±1` is unchanged as a point of that part. -/
theorem coe_toTop {x : Torus} (h : x ∈ awayTop) : (toTop x : Torus) = x := by rw [toTop, dif_pos h]

/-- A point away from height `0` is unchanged as a point of that part. -/
theorem coe_toZero {x : Torus} (h : x ∈ awayZero) : (toZero x : Torus) = x := by
  rw [toZero, dif_pos h]

/-- The gluing of the two parts. -/
def gluing : Manifold.OpenGluing awayTop awayZero where
  U := ⟨{x | (heightAngle x.1).im ≠ 0}, isOpen_ne_fun
    (Complex.continuous_im.comp (continuous_heightAngle.comp continuous_subtype_val))
    continuous_const⟩
  V := ⟨{x | (heightAngle x.1).im ≠ 0}, isOpen_ne_fun
    (Complex.continuous_im.comp (continuous_heightAngle.comp continuous_subtype_val))
    continuous_const⟩
  σ x := toZero (seamMap x)
  τ y := toTop (seamInv y)
  σ_mem x hx := by
    have h : (heightAngle (seamMap x.1)).im ≠ 0 := by rw [heightAngle_seamMap]; exact hx
    show (heightAngle (toZero (seamMap x.1) : Torus)).im ≠ 0
    rwa [coe_toZero (mem_awayZero_of_im h)]
  τ_mem y hy := by
    have h : (heightAngle (seamInv y.1)).im ≠ 0 := by rw [heightAngle_seamInv]; exact hy
    show (heightAngle (toTop (seamInv y.1) : Torus)).im ≠ 0
    rwa [coe_toTop (mem_awayTop_of_im h)]
  τ_σ x hx := Subtype.ext <| by
    have h : (heightAngle (seamMap x.1)).im ≠ 0 := by rw [heightAngle_seamMap]; exact hx
    rw [coe_toZero (mem_awayZero_of_im h), seamInv_seamMap, coe_toTop (mem_awayTop_of_im hx)]
  σ_τ y hy := Subtype.ext <| by
    have h : (heightAngle (seamInv y.1)).im ≠ 0 := by rw [heightAngle_seamInv]; exact hy
    rw [coe_toTop (mem_awayTop_of_im h), seamMap_seamInv, coe_toZero (mem_awayZero_of_im hy)]
  continuousOn_σ x hx := by
    obtain ⟨φ, -, h, -⟩ := seamMap_eventuallyEq hx
    refine ContinuousAt.continuousWithinAt (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
    refine (φ.continuous.comp continuous_subtype_val).continuousAt.congr ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually h,
      continuous_subtype_val.continuousAt.eventually
        ((isOpen_ne_fun (Complex.continuous_im.comp continuous_heightAngle)
          continuous_const).mem_nhds hx)] with z hz hz'
    show φ z.1 = (toZero (seamMap z.1) : Torus)
    rw [coe_toZero (mem_awayZero_of_im (by rw [heightAngle_seamMap]; exact hz')), hz]
  continuousOn_τ y hy := by
    obtain ⟨φ, -, -, h⟩ := seamMap_eventuallyEq hy
    refine ContinuousAt.continuousWithinAt (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
    refine (φ.symm.continuous.comp continuous_subtype_val).continuousAt.congr ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually h,
      continuous_subtype_val.continuousAt.eventually
        ((isOpen_ne_fun (Complex.continuous_im.comp continuous_heightAngle)
          continuous_const).mem_nhds hy)] with z hz hz'
    show φ.symm z.1 = (toTop (seamInv z.1) : Torus)
    rw [coe_toTop (mem_awayTop_of_im (by rw [heightAngle_seamInv]; exact hz')), hz]

/-- The change of part is the seam map. -/
theorem coe_σ {x : awayTop} (h : x ∈ gluing.U) : (gluing.σ x : Torus) = seamMap x :=
  coe_toZero (mem_awayZero_of_im (by rw [heightAngle_seamMap]; exact h))

/-- The inverse change of part is the inverse seam map. -/
theorem coe_τ {y : awayZero} (h : y ∈ gluing.V) : (gluing.τ y : Torus) = seamInv y :=
  coe_toTop (mem_awayTop_of_im (by rw [heightAngle_seamInv]; exact h))

/-- The gluing is smooth. -/
theorem isSmooth_gluing : gluing.IsSmooth (𝓡 3) (∞ : WithTop ℕ∞) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨φ, -, h, -⟩ := seamMap_eventuallyEq hx
    refine Manifold.contMDiffWithinAt_opens_iff.2 ?_
    refine ContMDiffAt.congr_of_eventuallyEq (φ.contMDiff.comp contMDiff_subtype_val x) ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually h,
      gluing.U.isOpen.mem_nhds hx] with z hz hzU
    show (gluing.σ z : Torus) = φ z.1
    rw [coe_σ hzU, hz]
  · obtain ⟨φ, -, -, h⟩ := seamMap_eventuallyEq hy
    refine Manifold.contMDiffWithinAt_opens_iff.2 ?_
    refine ContMDiffAt.congr_of_eventuallyEq (φ.symm.contMDiff.comp contMDiff_subtype_val y) ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually h,
      gluing.V.isOpen.mem_nhds hy] with z hz hzV
    show (gluing.τ z : Torus) = φ.symm z.1
    rw [coe_τ hzV, hz]

/-- The reglued three-torus. -/
abbrev Twisted : Type := gluing.Space

instance : IsManifold (𝓡 3) ∞ Twisted := gluing.isManifold isSmooth_gluing

instance : T2Space Twisted := by
  refine gluing.t2Space fun x y hx hy => ?_
  have hx1 : heightAngle x.1 = 1 := ((im_eq_zero_iff x.1).1 (not_not.1 hx)).resolve_right x.2
  have hy1 : heightAngle y.1 = -1 := ((im_eq_zero_iff y.1).1 (not_not.1 hy)).resolve_left y.2
  refine ⟨{z : awayTop | 0 < (heightAngle z.1).re}, {z : awayZero | (heightAngle z.1).re < 0},
    isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_heightAngle.comp continuous_subtype_val)),
    isOpen_lt (Complex.continuous_re.comp (continuous_heightAngle.comp continuous_subtype_val))
      continuous_const, by simp [hx1], by simp [hy1], fun z hz hzU hz' => ?_⟩
  simp only [mem_ofPred_eq, coe_σ hzU, heightAngle_seamMap] at hz'
  exact lt_asymm (show 0 < (heightAngle z.1).re from hz) hz'

instance : CompactSpace Twisted := by
  have hc := Complex.continuous_re.comp continuous_heightAngle
  refine gluing.compactSpace (K₁ := {x : awayTop | 0 ≤ (heightAngle x.1).re})
    (K₂ := {y : awayZero | (heightAngle y.1).re ≤ 0}) ?_ ?_ (fun x => ?_) (fun y => ?_)
  · rw [Subtype.isCompact_iff, show Subtype.val '' {x : awayTop | 0 ≤ (heightAngle x.1).re} =
      {x : Torus | 0 ≤ (heightAngle x).re} from ?_]
    · exact (isClosed_le continuous_const hc).isCompact
    · refine Subset.antisymm (image_subset_iff.2 fun x hx => hx) fun x hx => ⟨⟨x, ?_⟩, hx, rfl⟩
      intro e
      norm_num [show heightAngle x = -1 from e] at hx
  · rw [Subtype.isCompact_iff, show Subtype.val '' {y : awayZero | (heightAngle y.1).re ≤ 0} =
      {x : Torus | (heightAngle x).re ≤ 0} from ?_]
    · exact (isClosed_le hc continuous_const).isCompact
    · refine Subset.antisymm (image_subset_iff.2 fun x hx => hx) fun x hx => ⟨⟨x, ?_⟩, hx, rfl⟩
      intro e
      norm_num [show heightAngle x = 1 from e] at hx
  · rcases le_or_gt 0 (heightAngle x.1).re with h | h
    · exact Or.inl h
    · have hU : x ∈ gluing.U := fun e => by
        rcases (im_eq_zero_iff x.1).1 e with e | e
        · norm_num [e] at h
        · exact x.2 e
      refine Or.inr ⟨hU, ?_⟩
      show (heightAngle (gluing.σ x).1).re ≤ 0
      rw [coe_σ hU, heightAngle_seamMap]
      exact h.le
  · rcases le_or_gt (heightAngle y.1).re 0 with h | h
    · exact Or.inl h
    · have hV : y ∈ gluing.V := fun e => by
        rcases (im_eq_zero_iff y.1).1 e with e | e
        · exact y.2 e
        · norm_num [e] at h
      refine Or.inr ⟨hV, ?_⟩
      show 0 ≤ (heightAngle (gluing.τ y).1).re
      rw [coe_τ hV, heightAngle_seamInv]
      exact h.le

/-- The reglued torus has an orientation extending those of the two parts. -/
theorem exists_twistedOrientation :
    ∃ o : Manifold.Orientation (𝓡 3) Twisted,
      (torusOrientation.restrictOpens awayTop).Preserves o gluing.inl ∧
        (torusOrientation.restrictOpens awayZero).Preserves o gluing.inr := by
  have hs : gluing.IsSmooth (𝓡 3) 1 :=
    ⟨fun x hx => (isSmooth_gluing.1 x hx).of_le (by simp),
      fun y hy => (isSmooth_gluing.2 y hy).of_le (by simp)⟩
  refine gluing.exists_orientation hs _ _ fun x hx => ?_
  obtain ⟨φ, hφ, h, -⟩ := seamMap_eventuallyEq hx
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : awayTop → Torus) x :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : awayZero → Torus))
    (torusOrientation.restrictOpens_preserves awayZero _) ?_
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((hs.1 x hx).mdifferentiableAt one_ne_zero)
  refine (Manifold.Orientation.PreservesAt.comp (hφ x.1)
    (torusOrientation.restrictOpens_preserves awayTop x)
    (φ.mdifferentiable (by simp) _) hval).congr_of_eventuallyEq ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually h, gluing.U.isOpen.mem_nhds hx]
    with z hz hzU
  show φ z.1 = (gluing.σ z).1
  rw [coe_σ hzU, hz]

/-- The orientation of the reglued torus. -/
def orientation : Manifold.Orientation (𝓡 3) Twisted := exists_twistedOrientation.choose

/-- The point of the reglued torus over `x` at the height `h`. -/
def lift (h : ℝ) (x : Torus) : Twisted :=
  if |h| < 1 then gluing.inl (toTop x)
  else gluing.inr (toZero (if 0 < h then x else twist x))

/-- The function on the reglued torus of a function that the twist keeps. -/
def glueFun {β : Type*} (g : Torus → β) : Twisted → β := fun p =>
  Sum.elim (fun x => g x.1) (fun y => g y.1.1) p.val

/-- A glued function on the part away from height `±1`. -/
@[simp] theorem glueFun_inl {β : Type*} (g : Torus → β) (x : awayTop) :
    glueFun g (gluing.inl x) = g x := rfl

/-- A glued function on the part away from height `0`. -/
theorem glueFun_inr {β : Type*} {g : Torus → β} (hg : ∀ x, g (twist x) = g x) (y : awayZero) :
    glueFun g (gluing.inr y) = g y := by
  by_cases hy : y ∈ gluing.V
  · rw [gluing.inr_of_mem hy, glueFun_inl, coe_τ hy, seamInv]
    split_ifs
    · rfl
    · conv_rhs => rw [← twist.apply_symm_apply y.1, hg]
  · rw [gluing.inr_of_notMem hy]
    rfl

/-- A glued function of a smooth function is smooth. -/
theorem contMDiff_glueFun {g : Torus → ℂ} (hg : ∀ x, g (twist x) = g x)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (glueFun g) := by
  intro p
  obtain ⟨x | y, rfl⟩ := gluing.surjective_proj p
  · have hl := gluing.isLocalDiffeomorphAt_inl isSmooth_gluing x
    show ContMDiffAt _ _ _ _ (gluing.inl x)
    refine (((hs.comp contMDiff_subtype_val) _).comp _
      hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_eventuallyEq_right] with z hz
    conv_lhs => rw [← show gluing.inl (hl.localInverse z) = z from hz]
    rfl
  · have hl := gluing.isLocalDiffeomorphAt_inr isSmooth_gluing y
    show ContMDiffAt _ _ _ _ (gluing.inr y)
    refine (((hs.comp contMDiff_subtype_val) _).comp _
      hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_eventuallyEq_right] with z hz
    conv_lhs => rw [← show gluing.inr (hl.localInverse z) = z from hz]
    exact glueFun_inr hg _

end GaugeAnalysis.PreferredClosure

end
