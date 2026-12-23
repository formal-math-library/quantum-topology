/-
Surfaces with parametrised boundary circles closed by discs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Circles

/-!
# Surfaces with boundary circles closed by discs

A point is added at the lower end of every collar of a surface with parametrised boundary circles.
The collar and the point are a disc, so that the surface is what is left when discs are removed.

## Main definitions

* `Links5.StringNet.Capped`: the surface with the added points.
* `Links5.StringNet.Capped.discFamily`: the discs.

## Main results

* `Links5.StringNet.Capped.isHoled`: the surface is what is left.
-/

open Set Filter Topology
open BordismPresentation.StringNet (SurfaceOrientation)
open FurtherTheorems.AnnularNets hiding orientation
open Published5.StringNet
open scoped Manifold

noncomputable section

namespace Links5.StringNet

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {σ : SurfaceOrientation S} {A : Type}

/-- The surface with a point added at the lower end of every collar. -/
inductive Capped (c : Collars σ A) : Type s
  /-- The points of the surface. -/
  | incl (x : S)
  /-- The added points. -/
  | cap (a : A)

namespace Capped

variable (c : Collars σ A)

/-- The open sets are those of the surface, where a set with an added point contains the collar
below some height. -/
instance : TopologicalSpace (Capped c) where
  IsOpen U := IsOpen (incl (c := c) ⁻¹' U) ∧
    ∀ a, cap a ∈ U → ∃ r : ℝ, ∀ x : Cylinder, x.2 < r → incl (c.map a x) ∈ U
  isOpen_univ := ⟨isOpen_univ, fun _ _ => ⟨0, fun _ _ => trivial⟩⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun a ha =>
    let ⟨r, hr⟩ := hU.2 a ha.1
    let ⟨r', hr'⟩ := hV.2 a ha.2
    ⟨min r r', fun x hx => ⟨hr x (hx.trans_le (min_le_left _ _)),
      hr' x (hx.trans_le (min_le_right _ _))⟩⟩⟩
  isOpen_sUnion u hu := ⟨by
    rw [preimage_sUnion]
    exact isOpen_biUnion fun U hU => (hu U hU).1, fun a ⟨U, hU, ha⟩ =>
      let ⟨r, hr⟩ := (hu U hU).2 a ha
      ⟨r, fun x hx => ⟨U, hU, hr x hx⟩⟩⟩

theorem incl_injective : Function.Injective (incl (c := c)) := fun _ _ h => Capped.incl.inj h

/-- The surface is an open part of the surface with the added points. -/
theorem isOpenEmbedding_incl : IsOpenEmbedding (incl (c := c)) :=
  .of_continuous_injective_isOpenMap (continuous_def.2 fun _ hU => hU.1) (incl_injective c)
    fun V hV => ⟨by rwa [preimage_image_eq _ (incl_injective c)], nofun⟩

open Classical in
/-- The disc around an added point. -/
def disc (a : A) (w : ℂ) : Capped c :=
  if w = 0 then cap a else incl (c.map a (polarPoint w))

theorem disc_zero (a : A) : disc c a 0 = cap a :=
  if_pos rfl

theorem disc_of_ne {w : ℂ} (hw : w ≠ 0) (a : A) : disc c a w = incl (c.map a (polarPoint w)) :=
  if_neg hw

/-- The collars in the discs. -/
theorem disc_planeMap (a : A) {x : Cylinder} (hx : x.2 < 5) :
    disc c a (2 / planeMap x) = incl (c.map a x) := by
  rw [disc_of_ne c (div_ne_zero two_ne_zero (planeMap_ne_zero hx)), polarPoint_planeMap hx]

/-- A point is in one place of one disc. -/
theorem eq_of_disc_eq {a b : A} {w z : ℂ} (h : disc c a w = disc c b z) : a = b ∧ w = z := by
  rcases eq_or_ne w 0 with rfl | hw <;> rcases eq_or_ne z 0 with rfl | hz
  · rw [disc_zero, disc_zero] at h
    exact ⟨Capped.cap.inj h, rfl⟩
  · rw [disc_zero, disc_of_ne c hz] at h
    cases h
  · rw [disc_zero, disc_of_ne c hw] at h
    cases h
  · rw [disc_of_ne c hw, disc_of_ne c hz] at h
    obtain ⟨rfl, e⟩ := c.eq_of_map_eq (Capped.incl.inj h)
    refine ⟨rfl, ?_⟩
    have := congrArg planeMap e
    rw [planeMap_polarPoint hw, planeMap_polarPoint hz, div_eq_mul_inv, div_eq_mul_inv] at this
    exact inv_injective (mul_left_cancel₀ two_ne_zero this)

theorem continuous_disc (a : A) : Continuous (disc c a) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · intro U hU
    obtain ⟨V, hVU, hV, h0⟩ := mem_nhds_iff.1 hU
    rw [disc_zero] at h0
    obtain ⟨r, hr⟩ := hV.2 a h0
    have hr0 : 0 < |r| + 6 := by positivity
    refine mem_map.2 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (div_pos (by norm_num : (0 : ℝ) < 6) hr0)]
      with w hw
    refine hVU ?_
    rcases eq_or_ne w 0 with rfl | hw0
    · rwa [disc_zero]
    · rw [disc_of_ne c hw0]
      refine hr _ ?_
      have h := (lt_div_comm₀ (norm_pos_iff.2 hw0) hr0).1 (mem_ball_zero_iff.1 hw)
      change 5 - 6 / ‖w‖ < r
      linarith [neg_abs_le r]
  · refine ((isOpenEmbedding_incl c).continuous.continuousAt.comp
      ((c.isSurfaceEmbedding a).continuous.continuousAt.comp (continuousAt_polarPoint hw))).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    exact (disc_of_ne c hz a).symm

/-- An embedding of surfaces keeps positive maps positive. -/
theorem isPositiveAt_comp {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T]
    {τ : SurfaceOrientation T} {φ : T → S} (hφ : IsSurfaceEmbedding τ σ φ) {h : ℂ → T} {z : ℂ}
    (hc : ContinuousAt h z) (hh : τ.IsPositiveAt h z) : σ.IsPositiveAt (φ ∘ h) z := by
  classical
  intro e he hze
  obtain ⟨e₁, he₁, h₁⟩ := τ.exists_chart (h z)
  obtain ⟨u₁, hu₁, A₁, hdet₁, hA₁⟩ := hh e₁ he₁ h₁
  obtain ⟨u₂, hu₂, A₂, hdet₂, hA₂⟩ := hφ.positive e₁ he₁ e he (h z) h₁ hze
  refine ⟨u₁ ∩ h ⁻¹' u₂, inter_mem hu₁ (hc.preimage_mem_nhds hu₂),
    Finset.image₂ (fun b a => b.comp a) A₂ A₁, ?_, ?_⟩
  · intro c hc'
    obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_image₂.1 hc'
    simpa [LinearMap.det_comp] using mul_pos (by simpa using hdet₂ b hb)
      (by simpa using hdet₁ a ha)
  · rintro y ⟨hy, hy'⟩
    obtain ⟨a, ha, ea⟩ := hA₁ y hy
    obtain ⟨b, hb, eb⟩ := hA₂ _ hy'
    exact ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, eb.trans (congrArg b ea)⟩

/-- The discs without their centres preserve the orientation of the surface. -/
theorem isPositiveAt_polarPoint (a : A) {w : ℂ} (hw : w ≠ 0) :
    (topOrientation σ).IsPositiveAt (c.map a ∘ polarPoint) w := by
  obtain ⟨z, hz⟩ := surjective_proj (polarPoint w)
  have hz5 : z.im < 5 := (congrArg Prod.snd hz).trans_lt (height_polarPoint hw)
  obtain ⟨e, he, h⟩ := isLocalHomeomorph_proj z
  set g := e.trans polarChart
  have hg : ∀ y, g y = 2 / planeMap (proj y) := fun y => by rw [h]; rfl
  have hzg : z ∈ g.source := ⟨he, (congrArg (fun f => (f z).2) h.symm).trans_lt hz5⟩
  have hgz : g z = w := by rw [hg, hz, planeMap_polarPoint hw, div_div_cancel₀ two_ne_zero]
  have hz' : g.symm w = z := by rw [← hgz, g.left_inv hzg]
  have h₁ : (topOrientation σ).IsPositiveAt (c.map a ∘ proj) z :=
    isPositiveAt_topOrientation e.open_source
      ((c.isSurfaceEmbedding a).continuous.comp continuous_proj).continuousOn
        ((c.isSurfaceEmbedding a).injective.comp_injOn (h ▸ e.injOn)) he
          (isPositiveAt_comp (c.isSurfaceEmbedding a) continuous_proj.continuousAt
            (isPositiveAt_proj (a := AffineMap.id ℝ ℂ) (by simp) z))
  have hP : planeMap (proj z) ≠ 0 := planeMap_ne_zero hz5
  have h₂ : Canon.IsPlaneOrientationPreservingAt g z := by
    have hd : Canon.IsPlaneOrientationPreservingAt (fun y : ℂ => 2 / y) (planeMap (proj z)) :=
      Canon.isPlaneOrientationPreservingAt_of_hasDerivAt ((hasDerivAt_inv hP).const_mul 2)
        (by simp [hP]) ((isOpen_ne.eventually_mem hP).mono fun y hy =>
          continuousAt_const.div continuousAt_id hy)
    refine ((Canon.SurfaceOrientation.isPositiveAt_plane (continuousAt_const.div continuousAt_id hP)
      hd).comp (f := planeMap ∘ proj) (isPlaneOrientationPreservingAt_planeMap hz5)
        (continuous_planeMap.comp continuous_proj).continuousAt (isOpen_ne.mem_nhds hP)
          (continuousOn_const.div continuousOn_id fun _ hy => hy) ?_).preserves.congr
            (Eventually.of_forall fun y => (hg y).symm)
    exact fun x _ y _ h => inv_injective (mul_left_cancel₀ two_ne_zero h)
  have h₃ := Canon.isPlaneOrientationPreservingAt_symm g hzg h₂
  rw [hgz] at h₃
  have hwg : w ∈ g.target := hgz ▸ g.map_source hzg
  refine (Canon.SurfaceOrientation.IsPositiveAt.comp (f := g.symm) (p := w) (by rwa [hz']) h₃
    (g.continuousAt_symm hwg) (U := e.source) (by rw [hz']; exact e.open_source.mem_nhds he)
      ((c.isSurfaceEmbedding a).continuous.comp continuous_proj).continuousOn
        ((c.isSurfaceEmbedding a).injective.comp_injOn (h ▸ e.injOn))).congr ?_
  filter_upwards [g.open_target.mem_nhds hwg] with v hv
  exact congrArg (c.map a) ((congrFun h _).trans (e.right_inv hv.2))

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

theorem isOpenMap_disc (a : A) : IsOpenMap (disc c a) := by
  refine fun V hV => ⟨?_, fun b hb => ?_⟩
  · have : incl (c := c) ⁻¹' (disc c a '' V) =
        c.map a '' ({x | x.2 < 5} ∩ (fun x => 2 / planeMap x) ⁻¹' V) := by
      ext s
      refine ⟨fun ⟨w, hw, e⟩ => ?_, fun ⟨x, ⟨hx, hV⟩, e⟩ => ⟨_, hV, e ▸ disc_planeMap c a hx⟩⟩
      rcases eq_or_ne w 0 with rfl | hw0
      · exact nomatch (disc_zero c a).symm.trans e
      · rw [disc_of_ne c hw0] at e
        refine ⟨polarPoint w, ⟨height_polarPoint hw0, ?_⟩, Capped.incl.inj e⟩
        rwa [mem_preimage, planeMap_polarPoint hw0, div_div_cancel₀ two_ne_zero]
    rw [this]
    exact (c.isSurfaceEmbedding a).isOpenMap _ (ContinuousOn.isOpen_inter_preimage
      (continuousOn_const.div continuous_planeMap.continuousOn fun x hx => planeMap_ne_zero hx)
        (isOpen_lt continuous_snd continuous_const) hV)
  · obtain ⟨w, hw, e⟩ := hb
    obtain ⟨rfl, rfl⟩ := eq_of_disc_eq c (e.trans (disc_zero c b).symm)
    obtain ⟨ε, hε, hV⟩ := Metric.isOpen_iff.1 hV 0 hw
    refine ⟨5 - 6 / ε, fun x hx => ?_⟩
    have hx5 : x.2 < 5 := hx.trans (sub_lt_self _ (by positivity))
    refine ⟨2 / planeMap x, hV (mem_ball_zero_iff.2 ?_), disc_planeMap c a hx5⟩
    rw [norm_div, norm_planeMap hx5, Complex.norm_ofNat, div_div_eq_mul_div,
      div_lt_comm₀ (by linarith) hε]
    linarith

/-- The discs are open parts of the surface. -/
theorem isOpenEmbedding_disc (a : A) : IsOpenEmbedding (disc c a) :=
  .of_continuous_injective_isOpenMap (continuous_disc c a) (fun _ _ h => (eq_of_disc_eq c h).2)
    (isOpenMap_disc c a)

/-- The surface with the added points is a Hausdorff space. -/
instance : T2Space (Capped c) := by
  have := σ.t2Space
  -- points of discs
  have h₁ : ∀ a b w z, disc c a w ≠ disc c b z → ∃ u v, IsOpen u ∧ IsOpen v ∧ disc c a w ∈ u ∧
      disc c b z ∈ v ∧ Disjoint u v := fun a b w z h => by
    by_cases hab : a = b
    · subst hab
      obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := t2_separation fun e => h (congrArg (disc c a) e)
      exact ⟨_, _, isOpenMap_disc c a u hu, isOpenMap_disc c a v hv, mem_image_of_mem _ h1,
        mem_image_of_mem _ h2, (disjoint_image_iff (isOpenEmbedding_disc c a).injective).2 h3⟩
    · exact ⟨_, _, (isOpenMap_disc c a).isOpen_range, (isOpenMap_disc c b).isOpen_range, ⟨w, rfl⟩,
        ⟨z, rfl⟩, disjoint_left.2 fun _ ⟨w, h⟩ ⟨z, h'⟩ => hab (eq_of_disc_eq c (h.trans h'.symm)).1⟩
  -- an added point and a point of the surface
  have h₂ : ∀ a s, ∃ u v, IsOpen u ∧ IsOpen v ∧ (cap a : Capped c) ∈ u ∧ incl s ∈ v ∧
      Disjoint u v := fun a s => by
    by_cases hs : s ∈ ⋃ b, c.map b '' {x | x.2 ≤ 0}
    · obtain ⟨b, x, hx, rfl⟩ := mem_iUnion.1 hs
      have hx : x.2 < 5 := lt_of_le_of_lt hx (by norm_num)
      have := h₁ a b 0 (2 / planeMap x) (by rw [disc_zero, disc_planeMap c b hx]; nofun)
      rwa [disc_zero, disc_planeMap c b hx] at this
    · refine ⟨_, _, isOpenMap_disc c a _ (Metric.isOpen_ball (x := 0) (ε := 1)),
        (isOpenEmbedding_incl c).isOpenMap _ c.isClosed.isOpen_compl, ⟨0, by simp, disc_zero c a⟩,
          mem_image_of_mem _ hs, disjoint_left.2 ?_⟩
      rintro _ ⟨w, hw, h⟩ ⟨s, hs, rfl⟩
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact nomatch (disc_zero c a).symm.trans h
      refine hs (mem_iUnion.2 ⟨a, polarPoint w, ?_,
        Capped.incl.inj ((disc_of_ne c hw0 a).symm.trans h)⟩)
      have := (le_div_iff₀ (norm_pos_iff.2 hw0)).2
        (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hw).le (by norm_num : (0 : ℝ) ≤ 6))
      change 5 - 6 / ‖w‖ ≤ 0
      linarith
  refine ⟨fun x y h => ?_⟩
  cases x with
  | incl s =>
    cases y with
    | incl s' =>
      obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := t2_separation fun e => h (congrArg incl e)
      exact ⟨_, _, (isOpenEmbedding_incl c).isOpenMap u hu, (isOpenEmbedding_incl c).isOpenMap v hv,
        mem_image_of_mem _ h1, mem_image_of_mem _ h2, (disjoint_image_iff (incl_injective c)).2 h3⟩
    | cap a =>
      obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := h₂ a s
      exact ⟨v, u, hv, hu, h2, h1, h3.symm⟩
  | cap a =>
    cases y with
    | incl s => exact h₂ a s
    | cap b => simpa only [disc_zero] using h₁ a b 0 0 (by simpa only [disc_zero])

/-- Compatibility of charts is symmetric. -/
theorem isPlaneOrientationPreservingAt_swap {T : Type*} [TopologicalSpace T]
    {e e' : OpenPartialHomeomorph T ℂ} {x : T} (hx : x ∈ e.source ∩ e'.source)
    (h : Canon.IsPlaneOrientationPreservingAt (e' ∘ e.symm) (e x)) :
    Canon.IsPlaneOrientationPreservingAt (e ∘ e'.symm) (e' x) := by
  have := Canon.isPlaneOrientationPreservingAt_symm (e.symm.trans e')
    (p := e x) ⟨e.map_source hx.1, by simpa [e.left_inv hx.1] using hx.2⟩ h
  simpa [e.left_inv hx.1] using this

/-- The charts of the surface and the discs are an orientation. -/
def orientation : Canon.SurfaceOrientation (Capped c) where
  charts := (fun e => e.lift_openEmbedding (isOpenEmbedding_incl c)) '' σ.charts ∪
    range fun a => ((isOpenEmbedding_disc c a).toOpenPartialHomeomorph (disc c a)).symm
  exists_chart x _ := match x with
    | incl x => let ⟨e, he, hx⟩ := σ.exists_chart x; ⟨_, .inl ⟨e, he, rfl⟩, mem_image_of_mem _ hx⟩
    | cap a => ⟨_, .inr ⟨a, rfl⟩, 0, trivial, disc_zero c a⟩
  compatible := by
    have key : ∀ e ∈ σ.charts, ∀ a, ∀ x ∈ (e.lift_openEmbedding (isOpenEmbedding_incl c)).source ∩
        ((isOpenEmbedding_disc c a).toOpenPartialHomeomorph (disc c a)).symm.source,
        Canon.IsPlaneOrientationPreservingAt ((e.lift_openEmbedding (isOpenEmbedding_incl c)) ∘
          ((isOpenEmbedding_disc c a).toOpenPartialHomeomorph (disc c a)).symm.symm)
          (((isOpenEmbedding_disc c a).toOpenPartialHomeomorph (disc c a)).symm x) := by
      rintro e he a _ ⟨⟨s, hs, rfl⟩, w, -, hw⟩
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact nomatch (disc_zero c a).symm.trans hw
      have hs' : c.map a (polarPoint w) = s :=
        Capped.incl.inj ((disc_of_ne c hw0 a).symm.trans hw)
      rw [← hw, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      refine ((isPositiveAt_polarPoint c a hw0).2.2 e he (hs' ▸ hs :)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
      refine (OpenPartialHomeomorph.lift_openEmbedding_apply e (isOpenEmbedding_incl c)).symm.trans
        (congrArg _ (disc_of_ne c hz a).symm)
    rintro _ (⟨e, he, rfl⟩ | ⟨a, rfl⟩) _ (⟨e', he', rfl⟩ | ⟨b, rfl⟩) x hx
    · obtain ⟨⟨s, hs, rfl⟩, s', hs', h⟩ := hx
      obtain rfl := incl_injective c h
      rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
      refine ((topOrientation σ).compatible e he e' he' s' ⟨hs, hs'⟩).congr
        (Eventually.of_forall fun z => ?_)
      exact (OpenPartialHomeomorph.lift_openEmbedding_apply e' (isOpenEmbedding_incl c)).symm
    · exact isPlaneOrientationPreservingAt_swap hx.symm (key e he b x hx)
    · exact key e' he' a x hx.symm
    · obtain ⟨⟨w, -, rfl⟩, w', -, h⟩ := hx
      obtain ⟨rfl, rfl⟩ := eq_of_disc_eq c h
      refine (Canon.isPlaneOrientationPreservingAt_id _).congr (Eventually.of_forall fun z => ?_)
      exact (IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _).symm

/-- The charts around the added points. -/
theorem mem_charts (a : A) : ((isOpenEmbedding_disc c a).toOpenPartialHomeomorph (disc c a)).symm ∈
    (orientation c).charts :=
  .inr ⟨a, rfl⟩

/-- Every point is an interior point. -/
theorem mem_manifoldInterior (x : Capped c) : x ∈ Canon.manifoldInterior 2 (Capped c) := by
  have key : ∀ e : OpenPartialHomeomorph (Capped c) ℂ, x ∈ e.source →
      x ∈ Canon.manifoldInterior 2 (Capped c) := fun e he =>
    ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simpa⟩
  cases x with
  | incl x =>
    obtain ⟨e, -, hx⟩ := σ.exists_chart x
    exact key (e.lift_openEmbedding (isOpenEmbedding_incl c)) (mem_image_of_mem _ hx)
  | cap a =>
    exact key ((isOpenEmbedding_disc c a).toOpenPartialHomeomorph (disc c a)).symm
      ⟨0, trivial, disc_zero c a⟩

/-- The discs around the added points as a family. -/
def discFamily : Canon.StringNet.DiscFamily (orientation c) A where
  disc := disc c
  continuousOn a := (continuous_disc c a).continuousOn
  injOn := fun _ _ _ _ h => Prod.ext (eq_of_disc_eq c h).1 (eq_of_disc_eq c h).2
  positive a z _ := Canon.SurfaceOrientation.isPositiveAt_symm (mem_charts c a) (mem_univ z)
    (mem_manifoldInterior c _)

/-- The surface with its collars is what is left when the discs are removed. -/
theorem image_withCollars : incl (c := c) '' withCollars c = (discFamily c).holed := by
  ext x
  cases x with
  | incl s =>
    rw [(incl_injective c).mem_set_image]
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨a, x, hx, rfl⟩ := mem_iUnion.1 h
      have hx : x.2 ≤ -1 := hx
      have hx5 : x.2 < 5 := by linarith
      refine mem_iUnion.2 ⟨a, 2 / planeMap x, mem_closedBall_zero_iff.2 ?_, disc_planeMap c a hx5⟩
      rw [norm_div, norm_planeMap hx5, Complex.norm_ofNat, div_div_eq_mul_div,
        div_le_one (by linarith)]
      linarith
    · obtain ⟨a, w, hw, e⟩ := mem_iUnion.1 h
      rcases eq_or_ne w 0 with rfl | hw0
      · exact nomatch (disc_zero c a).symm.trans e
      · refine mem_iUnion.2 ⟨a, polarPoint w, ?_,
          Capped.incl.inj ((disc_of_ne c hw0 a).symm.trans e)⟩
        have := (le_div_iff₀ (norm_pos_iff.2 hw0)).2
          ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) (by norm_num : (0 : ℝ) ≤ 6)))
        change 5 - 6 / ‖w‖ ≤ -1
        linarith
  | cap a =>
    refine iff_of_false (fun ⟨_, _, h⟩ => nomatch h) fun h => h (mem_iUnion.2 ⟨a, 0, ?_, ?_⟩)
    · simp
    · exact disc_zero c a

/-- **Every surface with parametrised boundary circles is one that is left when discs are
removed.** -/
theorem isHoled : IsHoled c (discFamily c) (incl (c := c)) where
  isEmbedding := (isOpenEmbedding_incl c).isEmbedding.comp .subtypeVal
  image := image_withCollars c
  positive g z hz h := by
    refine ⟨mem_manifoldInterior c _, (isOpenEmbedding_incl c).continuous.continuousAt.comp h.2.1,
      ?_⟩
    rintro _ (⟨e, he, rfl⟩ | ⟨a, rfl⟩) hg
    · obtain ⟨s, hs, e'⟩ := hg
      obtain rfl := Capped.incl.inj e'
      refine (h.2.2 e he hs).congr (Eventually.of_forall fun z => ?_)
      exact (OpenPartialHomeomorph.lift_openEmbedding_apply e (isOpenEmbedding_incl c)).symm
    · obtain ⟨w, -, hw⟩ := hg
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact nomatch (disc_zero c a).symm.trans hw
      have : Nonempty S := ⟨g z⟩
      let e₀ := ((isOpenEmbedding_incl c).toOpenPartialHomeomorph incl).trans
        ((isOpenEmbedding_disc c a).toOpenPartialHomeomorph (disc c a)).symm
      have h₁ : e₀ (g z) = w := (congrArg _ hw.symm).trans
        (IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ (isOpenEmbedding_disc c a))
      refine Canon.SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp (e := e₀) ?_ h
        ⟨mem_univ _, w, mem_univ _, hw⟩
      rw [h₁]
      refine (isPositiveAt_polarPoint c a hw0).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hw0] with v hv
      exact ((congrArg _ (disc_of_ne c hv a)).trans
        (IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ (isOpenEmbedding_incl c))).symm
  collar a x hx := (disc_planeMap c a (hx.2.trans_lt (by norm_num))).symm

end Capped

end Links5.StringNet
