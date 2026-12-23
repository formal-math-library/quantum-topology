import Canon.Other.Proofs.FactorizationHomology.GluingPatternOrientation
import Canon.Other.Proofs.FactorizationHomology.GluingPatternSurface
import Canon.Other.Proofs.FactorizationHomology.MarkedInterval
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternCharts
import Canon.Other.Proofs.Lemmas.Manifold.FanMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
# The surface of a gluing pattern is an oriented surface with a marked disc

The surface of a gluing pattern is a connected Hausdorff surface without boundary, its marked disc
is positively embedded, and pushing it off the marking is a positive open embedding which misses the
marked disc and is isotopic to the identity.
-/

open Set Topology Filter Complex

noncomputable section

namespace Canon

theorem planeChart_target {S : Type*} [TopologicalSpace S] {U : Set ℂ} [Nonempty U]
    (hU : IsOpen U) {f : U → S} (hf : IsOpenEmbedding f) : (planeChart hU hf).target = U := by
  simp [planeChart]

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n)

/-- Every point of the surface is interior. -/
theorem mem_manifoldInterior (x : P.Surface) : x ∈ manifoldInterior 2 P.Surface := by
  obtain ⟨e, -, he⟩ : ∃ e ∈ P.orientation.charts, x ∈ e.source := by
    rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
    · exact ⟨P.discChart, mem_insert _ _, by
        simp [discChart, planeChart_source]⟩
    · exact ⟨P.bandChart i, mem_insert_of_mem _ (mem_range_self i),
        (planeChart_source isOpen_handleBand (P.isOpenEmbedding_band i)).symm ▸ mem_range_self w⟩
  exact ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
    he, mem_univ _⟩

theorem discChart_symm_apply (z : gluingDisc n) : P.discChart.symm z = P.discMap z :=
  planeChart_symm_apply _ _ z

theorem bandChart_symm_apply (i : Fin n) (w : handleBand) :
    (P.bandChart i).symm w = P.bandMap (i, w) :=
  planeChart_symm_apply _ (P.isOpenEmbedding_band i) w

/-- The disc is positively placed in the surface. -/
theorem isPositiveAt_discChart_symm {z : ℂ} (hz : z ∈ gluingDisc n) :
    P.orientation.IsPositiveAt P.discChart.symm z :=
  SurfaceOrientation.isPositiveAt_symm (mem_insert _ _)
    (by rwa [discChart, planeChart_target]) (P.mem_manifoldInterior _)

/-- Each band is positively placed in the surface. -/
theorem isPositiveAt_bandChart_symm (i : Fin n) {w : ℂ} (hw : w ∈ handleBand) :
    P.orientation.IsPositiveAt (P.bandChart i).symm w :=
  SurfaceOrientation.isPositiveAt_symm (mem_insert_of_mem _ (mem_range_self i))
    (by rwa [bandChart, planeChart_target]) (P.mem_manifoldInterior _)

/-- A map of an open part of the disc, composed into the surface, is positive where it preserves
the orientation of the plane. -/
theorem isPositiveAt_discChart_symm_comp {f : ℂ → ℂ} {p : ℂ}
    (hf : IsPlaneOrientationPreservingAt f p) (hc : ContinuousAt f p) (hp : f p ∈ gluingDisc n) :
    P.orientation.IsPositiveAt (P.discChart.symm ∘ f) p := by
  have ht : P.discChart.target = gluingDisc n := planeChart_target _ _
  exact (P.isPositiveAt_discChart_symm hp).comp hf hc ((isOpen_gluingDisc n).mem_nhds hp)
    (P.discChart.continuousOn_symm.mono ht.ge) (P.discChart.symm.injOn.mono ht.ge)

theorem halfPlanePoint_mem {c a : ℂ} (ha : a ≠ 0) (hc : ‖a‖ ≤ c.im) (z : PlaneDisc) :
    c + a * z ∈ gluingDisc n := by
  refine Or.inl ?_
  have h := (abs_le.1 (Complex.abs_im_le_norm (a * (z : ℂ)))).1
  have hz : ‖a * (z : ℂ)‖ < ‖a‖ := by
    rw [norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 ha) (mem_ball_zero_iff.1 z.2)
  simp only [mem_ofPred_eq, add_im]
  linarith

/-- A round disc in the half plane of the pattern, read by an affine parameter. -/
def halfPlaneDiscMap {c a : ℂ} (ha : a ≠ 0) (hc : ‖a‖ ≤ c.im) : C(PlaneDisc, P.Surface) :=
  P.discMap.comp ⟨fun z => ⟨c + a * z, halfPlanePoint_mem ha hc z⟩, by fun_prop⟩

/-- A round disc in the half plane is positive. -/
theorem isPositiveAt_halfPlaneDiscMap {c a : ℂ} (ha : a ≠ 0) (hc : ‖a‖ ≤ c.im) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    P.orientation.IsPositiveAt (discToPlane (P.halfPlaneDiscMap ha hc)) z := by
  refine (P.isPositiveAt_discChart_symm_comp
    ((isPlaneOrientationPreservingAt_affine ha c z).congr
      (g := fun u => c + a * u) (Eventually.of_forall fun u => add_comm _ _))
    (by fun_prop) (halfPlanePoint_mem ha hc ⟨z, hz⟩)).congr ?_
  refine (Metric.isOpen_ball.eventually_mem hz).mono fun u hu => ?_
  rw [Function.comp_apply, discToPlane, dif_pos hu]
  exact P.discChart_symm_apply ⟨_, halfPlanePoint_mem ha hc ⟨u, hu⟩⟩

theorem isOpenEmbedding_halfPlaneDiscMap {c a : ℂ} (ha : a ≠ 0) (hc : ‖a‖ ≤ c.im) :
    IsOpenEmbedding (P.halfPlaneDiscMap ha hc) := by
  refine P.isOpenEmbedding_discMap.comp (IsOpenEmbedding.of_comp _
    (isOpen_gluingDisc n).isOpenEmbedding_subtypeVal ?_)
  exact ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addLeft c)).isOpenEmbedding.comp
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal

/-- A round disc in the half plane as an embedding of one disc. -/
def halfPlaneDisc {c a : ℂ} (ha : a ≠ 0) (hc : ‖a‖ ≤ c.im) : DiscEmbeddings P.orientation 1 :=
  ⟨(P.halfPlaneDiscMap ha hc).comp ⟨Prod.snd, continuous_snd⟩,
    (P.isOpenEmbedding_halfPlaneDiscMap ha hc).comp
      (Homeomorph.uniqueProd (Fin 1) PlaneDisc).isOpenEmbedding,
    fun _ _ hz => P.isPositiveAt_halfPlaneDiscMap ha hc hz⟩

theorem markedRadius_le : ‖(1 / 2 : ℂ)‖ ≤ (4 * n + 3 + I : ℂ).im := by
  norm_num

/-- The marked disc is positive. -/
theorem isPositiveAt_markedDisc {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    P.orientation.IsPositiveAt (discToPlane P.markedDisc) z :=
  P.isPositiveAt_halfPlaneDiscMap (one_div_ne_zero two_ne_zero) markedRadius_le hz

theorem isOpenEmbedding_markedDisc : IsOpenEmbedding P.markedDisc :=
  P.isOpenEmbedding_halfPlaneDiscMap (one_div_ne_zero two_ne_zero) markedRadius_le

/-- The marked disc as an embedding of one disc. -/
def markedEmbedding : DiscEmbeddings P.orientation 1 :=
  ⟨P.markedDisc.comp ⟨Prod.snd, continuous_snd⟩,
    (P.halfPlaneDisc (one_div_ne_zero two_ne_zero) markedRadius_le).2⟩

/-- No band meets the marked disc. -/
theorem bandMap_ne_markedDisc (p : Fin n × handleBand) (u : PlaneDisc) :
    P.bandMap p ≠ P.markedDisc u := fun h => by
  have := P.re_le_of_bandMap_eq_discMap (z := ⟨_, markedPoint_mem u⟩) h
  have := (abs_le.1 (Complex.abs_re_le_norm (u : ℂ))).1
  have := mem_ball_zero_iff.1 u.2
  simp at *
  linarith

/-- A point of the disc which lies in a band is over the segment of a leg. -/
theorem exists_re_mem_of_bandMap_eq_discMap {i : Fin n} {w : handleBand} {z : gluingDisc n}
    (h : P.bandMap (i, w) = P.discMap z) :
    ∃ k : Fin (2 * n), (z : ℂ).re ∈ Ioo (2 * (k : ℝ)) (2 * k + 1) := by
  rcases P.bandMap_eq_discMap_iff.1 h with ⟨-, e⟩ | ⟨-, e⟩
  · exact ⟨P.fst i, by simp [e, lowerEnd]; constructor <;> linarith [w.2.1.1, w.2.1.2]⟩
  · exact ⟨P.snd i, by simp [e, upperEnd]; constructor <;> linarith [w.2.1.1, w.2.1.2]⟩

@[simp]
theorem pushOffMarking_discMap (z : gluingDisc n) :
    P.pushOffMarking (P.discMap z) = P.discMap (pushUp z) :=
  rfl

@[simp]
theorem pushOffMarking_bandMap (p : Fin n × handleBand) :
    P.pushOffMarking (P.bandMap p) = P.bandMap p :=
  rfl

/-- Heights by which the plane may be sheared up: continuous, nowhere negative and zero over the
legs. -/
def ShearHeight (n : ℕ) : Type :=
  {h : C(ℝ, ℝ) // (∀ x, 0 ≤ h x) ∧
    ∀ k : Fin (2 * n), ∀ x ∈ Ioo (2 * (k : ℝ)) (2 * k + 1), h x = 0}

/-- The shear of the plane upwards by a multiple `s` of a height depending on the real part. -/
def shearPlane (h : C(ℝ, ℝ)) (s : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := z + (s * h z.re : ℝ) * I
  invFun z := z - (s * h z.re : ℝ) * I
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem shearPlane_apply (h : C(ℝ, ℝ)) (s : ℝ) (z : ℂ) :
    shearPlane h s z = z + (s * h z.re : ℝ) * I :=
  rfl

theorem shearPlane_mem (h : ShearHeight n) {s : ℝ} (hs : 0 ≤ s) (z : gluingDisc n) :
    shearPlane h.1 s z ∈ gluingDisc n := by
  have h0 : 0 ≤ s * h.1 (z : ℂ).re := mul_nonneg hs (h.2.1 _)
  rcases z.2 with hz | hz
  · refine Or.inl ?_
    simp only [mem_ofPred_eq] at hz ⊢
    simp [shearPlane_apply]
    linarith
  · obtain ⟨k, hk, h₃, h₄⟩ := mem_iUnion.1 hz
    rw [shearPlane_apply, h.2.2 k _ hk]
    exact Or.inr (mem_iUnion.2 ⟨k, by simpa [mem_reProdIm] using ⟨hk, h₃, h₄⟩⟩)

/-- A point of the disc sheared to a stage. -/
def shearDisc (h : ShearHeight n) (t : unitInterval) (z : gluingDisc n) : gluingDisc n :=
  ⟨shearPlane h.1 t z, shearPlane_mem h t.2.1 z⟩

theorem shearPlane_of_bandMap_eq_discMap (h : ShearHeight n) (s : ℝ) {i : Fin n} {w : handleBand}
    {z : gluingDisc n} (e : P.bandMap (i, w) = P.discMap z) : shearPlane h.1 s z = z := by
  obtain ⟨k, hk⟩ := P.exists_re_mem_of_bandMap_eq_discMap e
  simp [shearPlane_apply, h.2.2 k _ hk]

/-- The shear of the surface by a part `t` of a height, leaving the bands fixed. -/
def shearBy (h : ShearHeight n) : C(unitInterval × P.Surface, P.Surface) where
  toFun q := Quot.liftOn q.2
    (Sum.elim (fun z => P.discMap (shearDisc h q.1 z)) fun p => P.bandMap p)
    (by
      rintro _ _ ⟨i, w, z, rfl, rfl, e⟩
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact (P.bandMap_eq_discMap_iff.2 e).trans (congrArg P.discMap (Subtype.ext
        (P.shearPlane_of_bandMap_eq_discMap h q.1 (P.bandMap_eq_discMap_iff.2 e)).symm)))
  continuous_toFun := continuous_iff_continuousAt.2 fun ⟨t, x⟩ => by
    rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
    · refine (IsOpenEmbedding.id.prodMap P.isOpenEmbedding_discMap).continuousAt_iff.1
        (Continuous.continuousAt (x := (t, z)) ?_)
      exact P.discMap.continuous.comp
        (Continuous.subtype_mk (by simp only [shearPlane_apply]; fun_prop) _)
    · refine (IsOpenEmbedding.id.prodMap P.isOpenEmbedding_bandMap).continuousAt_iff.1
        (Continuous.continuousAt (x := (t, (i, w))) ?_)
      exact P.bandMap.continuous.comp continuous_snd

theorem shearBy_zero (h : ShearHeight n) (x : P.Surface) : P.shearBy h (0, x) = x := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · exact congrArg P.discMap (Subtype.ext (by simp [shearDisc, shearPlane_apply]))
  · rfl

theorem shearBy_injective (h : ShearHeight n) (t : unitInterval) :
    Function.Injective fun x => P.shearBy h (t, x) := by
  have key : ∀ z p, P.discMap (shearDisc h t z) = P.bandMap p → P.discMap z = P.bandMap p :=
    fun z p e => by
      rwa [show shearDisc h t z = z from Subtype.ext ((shearPlane h.1 t).injective
        (P.shearPlane_of_bandMap_eq_discMap h t e.symm))] at e
  intro x y e
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩ <;>
    rcases P.exists_discMap_or_bandMap y with ⟨z', rfl⟩ | ⟨j, v, rfl⟩
  · exact congrArg P.discMap (Subtype.ext ((shearPlane h.1 t).injective
      (congrArg Subtype.val (P.discMap_injective e))))
  · exact key z _ e
  · exact (key z' _ e.symm).symm
  · exact e

theorem isOpenEmbedding_shearBy (h : ShearHeight n) (t : unitInterval) :
    IsOpenEmbedding fun x => P.shearBy h (t, x) := by
  refine .of_continuous_injective_isOpenMap
    ((P.shearBy h).continuous.comp (Continuous.prodMk_right t)) (P.shearBy_injective h t)
    fun U hU => ?_
  have e : (fun x => P.shearBy h (t, x)) '' U =
      P.discMap '' (shearDisc h t '' (P.discMap ⁻¹' U)) ∪ P.bandMap '' (P.bandMap ⁻¹' U) := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
      · exact .inl ⟨_, ⟨z, hx, rfl⟩, rfl⟩
      · exact .inr ⟨_, hx, rfl⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, hz, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hp, rfl⟩
  rw [e]
  have hD : IsOpenEmbedding (shearDisc h t) :=
    IsOpenEmbedding.of_comp _ (isOpen_gluingDisc n).isOpenEmbedding_subtypeVal
      ((shearPlane h.1 t).isOpenEmbedding.comp (isOpen_gluingDisc n).isOpenEmbedding_subtypeVal)
  exact (P.isOpenEmbedding_discMap.isOpenMap _ (hD.isOpenMap _
    (hU.preimage P.discMap.continuous))).union
      (P.isOpenEmbedding_bandMap.isOpenMap _ (hU.preimage P.bandMap.continuous))

theorem isPlaneOrientationPreservingAt_shearPlane (h : C(ℝ, ℝ)) (s : ℝ) (p : ℂ) :
    IsPlaneOrientationPreservingAt (shearPlane h s) p :=
  isPlaneOrientationPreservingAt_of_isotopy (fun t z => shearPlane h (t * s) z)
    (by simp only [shearPlane_apply]; fun_prop) (fun t _ => (shearPlane h (t * s)).injective)
    (funext fun z => by simp [shearPlane_apply]) (funext fun z => by simp) p

/-- A stage of a shear keeps continuous positive maps positive. -/
theorem isPositiveAt_shearBy_comp (h : ShearHeight n) (t : unitInterval) {f : ℂ → P.Surface}
    {p : ℂ} (hh : P.orientation.IsPositiveAt f p) :
    P.orientation.IsPositiveAt (fun u => P.shearBy h (t, f u)) p := by
  have hc := hh.2.1
  rcases P.exists_discMap_or_bandMap (f p) with ⟨z, hz⟩ | ⟨i, w, hw⟩
  · have hps : f p ∈ P.discChart.source := by
      rw [discChart, planeChart_source]
      exact ⟨z, hz⟩
    have hf : IsPlaneOrientationPreservingAt (P.discChart ∘ f) p :=
      hh.2.2 _ (mem_insert _ _) hps
    have hfc : ContinuousAt (P.discChart ∘ f) p := (P.discChart.continuousAt hps).comp hc
    have hg : IsPlaneOrientationPreservingAt (shearPlane h.1 t ∘ (P.discChart ∘ f)) p :=
      SurfaceOrientation.IsPositiveAt.preserves
        ((SurfaceOrientation.isPositiveAt_plane (by fun_prop)
          (isPlaneOrientationPreservingAt_shearPlane h.1 t _)).comp hf hfc univ_mem
            (shearPlane h.1 t).continuous.continuousOn (shearPlane h.1 t).injective.injOn)
    have hp' : (shearPlane h.1 t ∘ (P.discChart ∘ f)) p ∈ gluingDisc n := by
      rw [Function.comp_apply, Function.comp_apply, ← hz, discChart, planeChart_apply]
      exact (shearDisc h t z).2
    refine (P.isPositiveAt_discChart_symm_comp hg
      ((shearPlane h.1 t).continuous.continuousAt.comp hfc) hp').congr ?_
    filter_upwards [hc.eventually (P.discChart.open_source.eventually_mem hps)] with u hu
    obtain ⟨z', hz'⟩ : f u ∈ range P.discMap := by
      rwa [discChart, planeChart_source] at hu
    simp only [Function.comp_apply, ← hz']
    rw [show P.discChart (P.discMap z') = (z' : ℂ) from planeChart_apply _ _ z']
    exact P.discChart_symm_apply (shearDisc h t z')
  · refine hh.congr ?_
    filter_upwards [hc.eventually ((P.isOpenEmbedding_bandMap.isOpen_range).eventually_mem
      ⟨_, hw⟩)] with u hu
    obtain ⟨q, hq⟩ := hu
    rw [← hq]
    rfl

/-- Where the height of a shear is at least the height of a point above the axis, the shear takes
no point there, at its end or afterwards. -/
theorem shearBy_one_ne (h : ShearHeight n) {u : gluingDisc n} (hu : 0 < (u : ℂ).im)
    (hle : (u : ℂ).im ≤ h.1 (u : ℂ).re) (t : unitInterval) (x : P.Surface) :
    P.shearBy h (1, x) ≠ P.discMap u ∧
      P.shearBy h (t, P.shearBy h (1, x)) ≠ P.discMap u := by
  suffices H : ∀ s : unitInterval, P.shearBy h (s, P.shearBy h (1, x)) ≠ P.discMap u from
    ⟨fun e => H 0 ((P.shearBy_zero h _).trans e), H t⟩
  intro s e
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · have e' := congrArg Subtype.val (P.discMap_injective e)
    have hr : (z : ℂ).re = (u : ℂ).re := by
      simpa [shearDisc, shearPlane_apply] using congrArg Complex.re e'
    have hi := congrArg Complex.im e'
    simp [shearDisc, shearPlane_apply, hr] at hi
    rcases z.2 with hz | hz
    · simp only [mem_ofPred_eq] at hz
      nlinarith [mul_nonneg s.2.1 (h.2.1 (u : ℂ).re)]
    · obtain ⟨k, hk, -⟩ := mem_iUnion.1 hz
      rw [mem_preimage, hr] at hk
      linarith [h.2.2 k _ hk]
  · obtain ⟨k, hk⟩ := P.exists_re_mem_of_bandMap_eq_discMap e
    linarith [h.2.2 k _ hk]

/-- The height of the push: it grows to the right of the legs. -/
def rampHeight (n : ℕ) : ShearHeight n :=
  ⟨⟨fun x => max 0 (x - 4 * n), by fun_prop⟩, fun _ => le_max_left _ _, fun k x hx => by
    have hk : ((k : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast k.2
    exact max_eq_left (by linarith [hx.2])⟩

/-- The push of the plane behind `pushUp`, as a homeomorphism. -/
def pushPlane (n : ℕ) (s : ℝ) : ℂ ≃ₜ ℂ :=
  shearPlane (rampHeight n).1 s

theorem pushPlane_apply (s : ℝ) (z : ℂ) :
    pushPlane n s z = z + (s * max 0 (z.re - 4 * n) : ℝ) * I :=
  rfl

theorem pushPlane_mem {s : ℝ} (hs : 0 ≤ s) (z : gluingDisc n) :
    pushPlane n s z ∈ gluingDisc n :=
  shearPlane_mem (rampHeight n) hs z

@[simp]
theorem coe_shearDisc_rampHeight (t : unitInterval) (z : gluingDisc n) :
    (shearDisc (rampHeight n) t z : ℂ) = pushPlane n t z :=
  rfl

/-- The push by a part `t` of its height. -/
def pushBy : C(unitInterval × P.Surface, P.Surface) :=
  P.shearBy (rampHeight n)

theorem pushBy_zero (x : P.Surface) : P.pushBy (0, x) = x :=
  P.shearBy_zero _ x

theorem pushBy_one (x : P.Surface) : P.pushBy (1, x) = P.pushOffMarking x := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · exact congrArg P.discMap (Subtype.ext
      (by simp [shearDisc, shearPlane_apply, rampHeight, pushUp]))
  · rfl

/-- The push at a stage. -/
def pushStage (t : unitInterval) : C(P.Surface, P.Surface) :=
  P.pushBy.curry t

theorem pushStage_zero : P.pushStage 0 = ContinuousMap.id _ :=
  ContinuousMap.ext P.pushBy_zero

theorem isOpenEmbedding_pushOffMarking : IsOpenEmbedding P.pushOffMarking := by
  rw [← funext P.pushBy_one]
  exact P.isOpenEmbedding_shearBy _ 1

/-- The height of the push over the marked disc is at least the height of its points. -/
theorem im_le_rampHeight (u : PlaneDisc) :
    0 < ((4 * n + 3 + I : ℂ) + 1 / 2 * u).im ∧
      ((4 * n + 3 + I : ℂ) + 1 / 2 * u).im ≤
        (rampHeight n).1 ((4 * n + 3 + I : ℂ) + 1 / 2 * u).re := by
  have := abs_le.1 (Complex.abs_re_le_norm (u : ℂ))
  have := abs_le.1 (Complex.abs_im_le_norm (u : ℂ))
  have := mem_ball_zero_iff.1 u.2
  simp [rampHeight]
  constructor
  · linarith
  · right
    linarith

/-- The push misses the marked disc. -/
theorem pushOffMarking_ne_markedDisc (x : P.Surface) (u : PlaneDisc) :
    P.pushOffMarking x ≠ P.markedDisc u :=
  P.pushBy_one x ▸ (P.shearBy_one_ne (rampHeight n) (u := ⟨_, markedPoint_mem u⟩)
    (im_le_rampHeight u).1 (im_le_rampHeight u).2 0 x).1

theorem disjoint_range_pushOffMarking_markedDisc :
    Disjoint (range P.pushOffMarking) (range P.markedDisc) :=
  disjoint_range_iff.2 P.pushOffMarking_ne_markedDisc

/-- The marked disc with the push of the surface off it. -/
def markedPush : PushOffDisc P.orientation :=
  .of (disc := P.markedEmbedding) (pushBy := P.pushBy) (pushBy_zero := P.pushBy_zero)
    (isOpenEmbedding_pushBy := P.isOpenEmbedding_shearBy _)
    (isPositiveAt_pushBy_comp := fun t _ _ hh => P.isPositiveAt_shearBy_comp _ t hh)
    (pushBy_one_ne := fun x z => by
      rw [pushBy_one]
      exact P.pushOffMarking_ne_markedDisc x z)

/-- The push moves the left half of the marked disc straight up, off the right half at all
times. -/
theorem markedPush_halves_ne (t : unitInterval) (z w : PlaneDisc) :
    P.markedPush.pushBy (t, ((DiscConfiguration.pair 0).precomp P.markedPush.disc).1 (0, z)) ≠
      ((DiscConfiguration.pair 0).precomp P.markedPush.disc).1 (1, w) := fun h => by
  have h' := congrArg Complex.re (congrArg Subtype.val (P.isOpenEmbedding_discMap.injective h))
  simp [shearDisc, shearPlane_apply, DiscConfiguration.toFun, DiscConfiguration.pair] at h'
  have h1 := abs_le.1 (Complex.abs_re_le_norm (z : ℂ))
  have h2 := abs_le.1 (Complex.abs_re_le_norm (w : ℂ))
  linarith [mem_ball_zero_iff.1 z.2, mem_ball_zero_iff.1 w.2]

/-- What has been pushed off the marked disc is pushed further up, so stays off it. -/
theorem markedPush_push_ne (t : unitInterval) (x : P.Surface) (u : PlaneDisc) :
    P.markedPush.pushBy (t, P.markedPush.pushBy (1, x)) ≠ P.markedPush.disc.1 (0, u) :=
  (P.shearBy_one_ne (rampHeight n) (u := ⟨_, markedPoint_mem u⟩)
    (im_le_rampHeight u).1 (im_le_rampHeight u).2 t x).2

/-- A point of the disc below the real axis lies in a band. -/
theorem discMap_mem_range_bandMap {z : gluingDisc n} (hz : (z : ℂ).im < 0) :
    P.discMap z ∈ range P.bandMap := by
  rcases z.2 with h | h
  · exact absurd h (not_lt.2 hz.le)
  obtain ⟨k, ⟨h₁, h₂⟩, h₃, -⟩ := mem_iUnion.1 h
  obtain ⟨⟨i, _ | _⟩, rfl⟩ := P.place.surjective k
  · refine ⟨(i, ⟨-1 * (z : ℂ) + ((2 * (P.fst i : ℕ) + 1 : ℝ) - 2 * I), ⟨?_, ?_⟩, ?_, ?_⟩),
      P.bandMap_eq_discMap_iff.2 (.inl ⟨?_, by simp [lowerEnd]; ring⟩)⟩ <;> simp [fst] <;>
      linarith
  · refine ⟨(i, ⟨(z : ℂ) - ((2 * (P.snd i : ℕ) : ℝ) - 2 * I), ⟨?_, ?_⟩, ?_, ?_⟩),
      P.bandMap_eq_discMap_iff.2 (.inr ⟨?_, by simp [upperEnd]⟩)⟩ <;> simp [snd] <;>
      linarith

/-- A point of a band at height beyond `1` or `-1` lies in the disc. -/
theorem bandMap_mem_range_discMap {i : Fin n} {w : handleBand}
    (hw : (w : ℂ).im < -1 ∨ 1 < (w : ℂ).im) : P.bandMap (i, w) ∈ range P.discMap := by
  rcases hw with h | h
  · exact ⟨⟨_, P.lowerEnd_mem i w.2 h⟩, (P.bandMap_eq_discMap_iff.2 (.inl ⟨h, rfl⟩)).symm⟩
  · exact ⟨⟨_, P.upperEnd_mem i w.2 h⟩, (P.bandMap_eq_discMap_iff.2 (.inr ⟨h, rfl⟩)).symm⟩

theorem separated_disc_band {z : gluingDisc n} {i : Fin n} {w : handleBand}
    (hz : P.discMap z ∉ range P.bandMap) (hw : P.bandMap (i, w) ∉ range P.discMap) :
    ∃ U V : Set P.Surface, IsOpen U ∧ IsOpen V ∧ P.discMap z ∈ U ∧ P.bandMap (i, w) ∈ V ∧
      Disjoint U V := by
  have hzim : 0 ≤ (z : ℂ).im := not_lt.1 fun h => hz (P.discMap_mem_range_bandMap h)
  have hwim : -1 ≤ (w : ℂ).im ∧ (w : ℂ).im ≤ 1 :=
    ⟨not_lt.1 fun h => hw (P.bandMap_mem_range_discMap (.inl h)),
      not_lt.1 fun h => hw (P.bandMap_mem_range_discMap (.inr h))⟩
  refine ⟨P.discMap '' {a | -1 / 2 < (a : ℂ).im},
    P.bandMap '' {p | -5 / 4 < (p.2 : ℂ).im ∧ (p.2 : ℂ).im < 5 / 4},
    P.isOpenEmbedding_discMap.isOpenMap _ (isOpen_lt continuous_const (by fun_prop)),
    P.isOpenEmbedding_bandMap.isOpenMap _ (isOpen_Ioo.preimage
      (show Continuous fun p : Fin n × handleBand => (p.2 : ℂ).im by fun_prop)),
    ⟨z, by simp only [mem_ofPred_eq]; linarith, rfl⟩,
    ⟨(i, w), by simp only [mem_ofPred_eq]; constructor <;> linarith [hwim.1, hwim.2], rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨⟨j, v⟩, ⟨hv₁, hv₂⟩, e⟩
  simp only [mem_ofPred_eq] at ha hv₁ hv₂
  rcases P.bandMap_eq_discMap_iff.1 e with ⟨h, e'⟩ | ⟨h, e'⟩ <;>
    simp [e', lowerEnd, upperEnd] at ha <;> linarith

instance : T2Space P.Surface := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hd : x ∈ range P.discMap ∧ y ∈ range P.discMap
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hd
    exact separated_by_isOpenEmbedding P.isOpenEmbedding_discMap fun h => hxy (congrArg _ h)
  by_cases hb : x ∈ range P.bandMap ∧ y ∈ range P.bandMap
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hb
    exact separated_by_isOpenEmbedding P.isOpenEmbedding_bandMap fun h => hxy (congrArg _ h)
  rcases P.exists_discMap_or_bandMap x with ⟨a, rfl⟩ | ⟨i, v, rfl⟩ <;>
    rcases P.exists_discMap_or_bandMap y with ⟨b, rfl⟩ | ⟨j, w, rfl⟩
  · exact absurd ⟨mem_range_self _, mem_range_self _⟩ hd
  · exact P.separated_disc_band (fun h => hb ⟨h, mem_range_self _⟩)
      fun h => hd ⟨mem_range_self _, h⟩
  · obtain ⟨U, V, hU, hV, h1, h2, hUV⟩ := P.separated_disc_band
      (fun h => hb ⟨mem_range_self _, h⟩) fun h => hd ⟨h, mem_range_self _⟩
    exact ⟨V, U, hV, hU, h2, h1, hUV.symm⟩
  · exact absurd ⟨mem_range_self _, mem_range_self _⟩ hb

theorem isPreconnected_reProdIm_Ioo (a b c d : ℝ) : IsPreconnected (Ioo a b ×ℂ Ioo c d) :=
  (((convex_Ioo a b).linear_preimage Complex.reLm).inter
    ((convex_Ioo c d).linear_preimage Complex.imLm)).isPreconnected

theorem isPreconnected_gluingDisc (n : ℕ) : IsPreconnected (gluingDisc n) := by
  have hH : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  let D : Option (Fin (2 * n)) → Set ℂ := fun o => {z : ℂ | 0 < z.im} ∪
    o.elim ∅ fun k => Ioo (2 * (k : ℝ)) (2 * k + 1) ×ℂ Ioo (-1) 1
  have hD : ∀ o, IsPreconnected (D o) := by
    rintro (_ | k)
    · simpa [D] using hH
    · refine hH.union' ?_ (isPreconnected_reProdIm_Ioo _ _ _ _)
      exact ⟨(2 * (k : ℝ) + 1 / 2 : ℝ) + (1 / 2 : ℝ) * I, by simp, by
        simp [mem_reProdIm]; norm_num⟩
  have : gluingDisc n = ⋃ o, D o := by
    ext z
    simp only [gluingDisc, D, mem_union, mem_iUnion, Option.exists, Option.elim,
        mem_empty_iff_false,
      or_false]
    exact ⟨fun h => h.elim .inl fun ⟨k, hk⟩ => .inr ⟨k, .inr hk⟩,
      fun h => h.elim .inl fun ⟨k, hk⟩ => hk.elim .inl fun hk => .inr ⟨k, hk⟩⟩
  rw [this]
  exact isPreconnected_iUnion ⟨I, mem_iInter.2 fun o => Or.inl (by simp)⟩ hD

/-- The surface is connected. -/
instance : ConnectedSpace P.Surface where
  toPreconnectedSpace := by
    refine ⟨?_⟩
    have hd : IsPreconnected (range P.discMap) := by
      have := Subtype.preconnectedSpace (isPreconnected_gluingDisc n)
      exact isPreconnected_range P.discMap.continuous
    have hband : ∀ i, IsPreconnected (range fun w : handleBand => P.bandMap (i, w)) := fun i => by
      have := Subtype.preconnectedSpace
        (show IsPreconnected handleBand from isPreconnected_reProdIm_Ioo _ _ _ _)
      exact isPreconnected_range (P.bandMap.continuous.comp (Continuous.prodMk_right i))
    let D : Option (Fin n) → Set P.Surface := fun o => range P.discMap ∪
      o.elim ∅ fun i => range fun w : handleBand => P.bandMap (i, w)
    have hD : ∀ o, IsPreconnected (D o) := by
      rintro (_ | i)
      · simpa [D] using hd
      · refine hd.union' ?_ (hband i)
        have hw : (1 / 2 + 3 / 2 * I : ℂ) ∈ handleBand := by
          simp [handleBand, mem_reProdIm]; norm_num
        exact ⟨_, P.bandMap_mem_range_discMap (i := i) (w := ⟨_, hw⟩) (.inr (by simp; norm_num)),
          mem_range_self _⟩
    have : (univ : Set P.Surface) = ⋃ o, D o := by
      refine (eq_univ_of_forall fun x => mem_iUnion.2 ?_).symm
      rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
      · exact ⟨none, Or.inl (mem_range_self z)⟩
      · exact ⟨some i, Or.inr (mem_range_self w)⟩
    rw [this]
    exact isPreconnected_iUnion
      ⟨P.discMap (Classical.arbitrary _), mem_iInter.2 fun o => Or.inl (mem_range_self _)⟩ hD
  toNonempty := ⟨P.discMap (Classical.arbitrary _)⟩

end GluingPattern

end Canon

end
