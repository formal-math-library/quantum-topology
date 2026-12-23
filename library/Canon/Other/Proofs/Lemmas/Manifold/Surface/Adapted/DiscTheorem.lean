import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Adapted.PlaneDiscTheorem
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Position.Moves
import Canon.Other.Proofs.QuantumInvariant.StringNet.BoundarySpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Separation.Hausdorff

/-!
# The disc theorem for families of discs in an oriented surface

On a closed oriented topological surface two finite families of disjoint parametrised discs, with
centres in the same components, correspond on the discs of radius one by a homeomorphism that keeps
positive maps positive. Motions of the plane carried into the surface by positive charts squeeze
the discs, carry the centres to each other and then correct the small discs at each centre.

## Main definitions

* `Canon.StringNet.IsPush`: a homeomorphism that keeps positive maps positive and the components.

## Main results

* `Canon.StringNet.DiscFamily.exists_isPush_eqOn`: the disc theorem.
* `Canon.StringNet.DiscFamily.exists_homeomorph_discs`: the images of the discs and marked points.
-/

open Set Metric Function Filter Topology
open scoped unitInterval

noncomputable section

namespace Canon.StringNet

universe s t

variable {S : Type s} [TopologicalSpace S] {o : SurfaceOrientation S}

/-- A homeomorphism of a surface that keeps positive maps positive and each component. -/
structure IsPush (o : SurfaceOrientation S) (h : S ≃ₜ S) : Prop where
  /-- It keeps positive maps positive. -/
  positive : ∀ (f : ℂ → S) p, o.IsPositiveAt f p → o.IsPositiveAt (h ∘ f) p
  /-- It keeps each component. -/
  mem_component : ∀ x, h x ∈ connectedComponent x

/-- The identity is a push. -/
theorem isPush_refl : IsPush o (Homeomorph.refl S) :=
  ⟨fun _ _ h => h, fun _ => mem_connectedComponent⟩

/-- The composite of two pushes is a push. -/
theorem IsPush.trans {h k : S ≃ₜ S} (hh : IsPush o h) (hk : IsPush o k) :
    IsPush o (h.trans k) :=
  ⟨fun f p hf => hk.positive _ p (hh.positive f p hf), fun x => by
    rw [connectedComponent_eq (hh.mem_component x)]
    exact hk.mem_component (h x)⟩

variable [T2Space S] [CompactSpace S]

/-- A compactly supported motion of the plane, carried into the surface by a positive chart
defined on the whole plane, ends in a push fixed off the chart. -/
theorem exists_isPush_chart (P : OpenPartialHomeomorph ℂ S) (hsrc : P.source = univ)
    (hP : ∀ z, o.IsPositiveAt P z) {τ : I → ℂ → ℂ} (hτ : IsPlaneMotion univ τ) :
    ∃ h : S ≃ₜ S, IsPush o h ∧ (∀ z, h (P z) = P (τ 1 z)) ∧ ∀ x ∉ P.target, h x = x := by
  obtain ⟨K, hK, -, hKf⟩ := hτ.exists_support
  set Hc : ℝ → ℂ → ℂ := fun t => τ (projIcc 0 1 zero_le_one t) with hHc
  have hc : Continuous (uncurry Hc) := hτ.continuous.comp
    (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp continuous_fst).prodMk continuous_snd)
  have hsub : K ⊆ P.source := hsrc ▸ subset_univ K
  have hfam := exists_isMoveFamily_chartTransfer (o := o) (U := univ) (Q := ∅) P
    (fun z _ => hP z) hsub hK (by simp) hc (fun t => (hτ.bijective _).1)
    (fun z => by simpa [Hc] using hτ.zero z) (fun t z hz => hKf _ z hz)
  have h1 : Hc 1 = τ 1 := by
    simp only [Hc, projIcc_right]
    rfl
  set Φ := chartTransfer P (Hc 1) with hΦ
  have hval : ∀ z, Φ (P z) = P (τ 1 z) := fun z => by
    rw [hΦ, chartTransfer_apply P (hsrc ▸ mem_univ z), h1]
  have hoff : ∀ x ∉ P.target, Φ x = x := fun x hx => if_neg hx
  have hbij : Bijective Φ := ⟨(hfam.isMove 1).injective, fun x => by
    by_cases hx : x ∈ P.target
    · obtain ⟨z, hz⟩ := (hτ.bijective 1).2 (P.symm x)
      exact ⟨P z, by rw [hval, hz, P.right_inv hx]⟩
    · exact ⟨x, hoff x hx⟩⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hbij)
    (hfam.isMove 1).continuous, ⟨(hfam.isMove 1).positive, fun x => ?_⟩, hval, hoff⟩
  show Φ x ∈ connectedComponent x
  by_cases hx : x ∈ P.target
  · have hconn : IsPreconnected (P '' univ) :=
      isPreconnected_univ.image _ (hsrc ▸ P.continuousOn)
    rw [← P.right_inv hx, hval]
    exact hconn.subset_connectedComponent (mem_image_of_mem P (mem_univ _))
      (mem_image_of_mem P (mem_univ _))
  · rw [hoff x hx]
    exact mem_connectedComponent

/-- Discs in disjoint charts are carried to each other by one push. -/
theorem exists_isPush_discs {δ : Type t} [Finite δ] (P : δ → OpenPartialHomeomorph ℂ S)
    (hsrc : ∀ a, (P a).source = univ) (hP : ∀ a z, o.IsPositiveAt (P a) z)
    (hd : Pairwise fun a b => Disjoint (P a).target (P b).target) {d d' : δ → ℂ → S}
    (hc : ∀ a, ContinuousOn (d a) (closedBall 0 2)) (hi : ∀ a, InjOn (d a) (closedBall 0 2))
    (hm : ∀ a, MapsTo (d a) (closedBall 0 2) (P a).target)
    (hp : ∀ a, ∀ w ∈ ball (0 : ℂ) 2, o.IsPositiveAt (d a) w)
    (hc' : ∀ a, ContinuousOn (d' a) (closedBall 0 2)) (hi' : ∀ a, InjOn (d' a) (closedBall 0 2))
    (hm' : ∀ a, MapsTo (d' a) (closedBall 0 2) (P a).target)
    (hp' : ∀ a, ∀ w ∈ ball (0 : ℂ) 2, o.IsPositiveAt (d' a) w) :
    ∃ h : S ≃ₜ S, IsPush o h ∧ (∀ a, ∀ w ∈ closedBall (0 : ℂ) (3 / 2), h (d a w) = d' a w) ∧
      ∀ x, (∀ a, x ∉ (P a).target) → h x = x := by
  classical
  have := Fintype.ofFinite δ
  have key : ∀ a (g : ℂ → S), MapsTo g (closedBall 0 2) (P a).target →
      (∀ w ∈ ball (0 : ℂ) 2, o.IsPositiveAt g w) →
      ∀ w ∈ ball (0 : ℂ) 2, IsPlaneOrientationPreservingAt ((P a).symm ∘ g) w :=
    fun a g hg hgp w hw => SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp
      (e := (P a).symm) (by simpa using hP a _) (hgp w hw)
      (by simpa using hg (ball_subset_closedBall hw))
  choose τ hτ hτv using fun a => exists_planeMotion_discs
    ((P a).continuousOn_symm.comp (hc a) (hm a)) ((P a).symm.injOn.comp (hi a) (hm a))
    (key a _ (hm a) (hp a))
    ((P a).continuousOn_symm.comp (hc' a) (hm' a)) ((P a).symm.injOn.comp (hi' a) (hm' a))
    (key a _ (hm' a) (hp' a))
  choose f hf hfv hfo using fun a => exists_isPush_chart (P a) (hsrc a) (hP a) (hτ a)
  have hfd : ∀ a, ∀ w ∈ closedBall (0 : ℂ) (3 / 2), f a (d a w) = d' a w := fun a w hw => by
    have hw2 : w ∈ closedBall (0 : ℂ) 2 := closedBall_subset_closedBall (by norm_num) hw
    have e := congrArg (P a) (hτv a w hw)
    simp only [comp_apply] at e
    rw [(P a).right_inv (hm' a hw2)] at e
    rw [← e, ← hfv, (P a).right_inv (hm a hw2)]
  suffices h : ∀ F : Finset δ, ∃ h : S ≃ₜ S, IsPush o h ∧
      (∀ a ∈ F, ∀ w ∈ closedBall (0 : ℂ) (3 / 2), h (d a w) = d' a w) ∧
      ∀ x, (∀ a ∈ F, x ∉ (P a).target) → h x = x by
    obtain ⟨h, hh, hv, ho⟩ := h Finset.univ
    exact ⟨h, hh, fun a => hv a (Finset.mem_univ a), fun x hx => ho x fun a _ => hx a⟩
  intro F
  induction F using Finset.induction with
  | empty => exact ⟨Homeomorph.refl S, isPush_refl, by simp, fun _ _ => rfl⟩
  | insert a F ha ih =>
    obtain ⟨h, hh, hv, ho⟩ := ih
    refine ⟨(f a).trans h, (hf a).trans hh, fun b hb w hw => ?_, fun x hx => ?_⟩
    · have hw2 : w ∈ closedBall (0 : ℂ) 2 := closedBall_subset_closedBall (by norm_num) hw
      rw [Homeomorph.trans_apply]
      rcases Finset.mem_insert.1 hb with rfl | hbF
      · rw [hfd b w hw]
        exact ho _ fun c hc hmem => disjoint_left.1
          (hd (show b ≠ c from fun e => ha (by rw [e]; exact hc))) (hm' b hw2) hmem
      · rw [hfo a _ fun hmem => disjoint_left.1
          (hd (show a ≠ b from fun e => ha (by rw [e]; exact hbF))) hmem (hm b hw2)]
        exact hv b hbF w hw
    · rw [Homeomorph.trans_apply, hfo a x (hx a (Finset.mem_insert_self a F))]
      exact ho x fun c hc => hx c (Finset.mem_insert_of_mem hc)

omit [T2Space S] [CompactSpace S] in
/-- The radial map `z ↦ c + r • z / (1 + ‖z‖)` of the plane into a disc is injective and preserves
the orientation. -/
theorem injective_preserving_squeeze (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Injective (fun z : ℂ => c + (r / (1 + ‖z‖)) • z) ∧
      ∀ p, IsPlaneOrientationPreservingAt (fun z : ℂ => c + (r / (1 + ‖z‖)) • z) p := by
  set H : ℝ → ℂ → ℂ := fun t z => t • c + ((1 - t) + t * (r / (1 + ‖z‖))) • z with hH
  have hden : ∀ z : ℂ, (0 : ℝ) < 1 + ‖z‖ := fun z => by positivity
  have hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective (H t) := by
    intro t ht z w e
    set g : ℝ → ℝ := fun x => (1 - t) + t * (r / (1 + x)) with hg
    have hpos : ∀ x, 0 ≤ x → 0 < g x := fun x hx => by
      rcases ht.1.eq_or_lt with rfl | h0
      · simp [g]
      · have : 0 < t * (r / (1 + x)) := by positivity
        linarith [ht.2]
    have hmono : ∀ x y : ℝ, 0 ≤ x → x < y → g x * x < g y * y := fun x y hx hxy => by
      have hy : 0 ≤ y := hx.trans hxy.le
      rcases ht.1.eq_or_lt with rfl | h0
      · simpa [g] using hxy
      · have h1 : r / (1 + x) * x < r / (1 + y) * y := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        simp only [g]
        nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left hxy.le
          (sub_nonneg.2 ht.2)]
    have e' : g ‖z‖ • z = g ‖w‖ • w := add_left_cancel e
    have hn : g ‖z‖ * ‖z‖ = g ‖w‖ * ‖w‖ := by
      have := congrArg (fun u : ℂ => ‖u‖) e'
      simpa [norm_smul, abs_of_pos (hpos _ (norm_nonneg z)),
        abs_of_pos (hpos _ (norm_nonneg w))] using this
    have hzw : ‖z‖ = ‖w‖ := by
      rcases lt_trichotomy ‖z‖ ‖w‖ with h | h | h
      · exact absurd hn (hmono _ _ (norm_nonneg z) h).ne
      · exact h
      · exact absurd hn.symm (hmono _ _ (norm_nonneg w) h).ne
    rw [hzw] at e'
    exact smul_right_injective ℂ (hpos _ (norm_nonneg w)).ne' e'
  have h1 : H 1 = fun z : ℂ => c + (r / (1 + ‖z‖)) • z := funext fun z => by simp [H]
  refine ⟨h1 ▸ hinj 1 ⟨zero_le_one, le_rfl⟩, fun p =>
    isPlaneOrientationPreservingAt_of_isotopy H ?_ hinj (funext fun z => by simp [H]) h1 p⟩
  exact (continuous_fst.smul continuous_const).add (((continuous_const.sub continuous_fst).add
    (continuous_fst.mul (continuous_const.div (continuous_const.add continuous_snd.norm)
      fun x => (hden x.2).ne'))).smul continuous_snd)

omit [T2Space S] [CompactSpace S] in
/-- A map of a round disc that is continuous, injective and positive there gives, after the radial
map onto the disc, a positive chart defined on the whole plane. -/
theorem exists_chart_of_disc (hS : manifoldInterior 2 S = univ) {f : ℂ → S} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : ContinuousOn f (ball c r)) (hi : InjOn f (ball c r))
    (hp : ∀ z ∈ ball c r, o.IsPositiveAt f z) :
    ∃ P : OpenPartialHomeomorph ℂ S, P.source = univ ∧ (∀ z, o.IsPositiveAt P z) ∧
      P 0 = f c ∧ P.target = f '' ball c r := by
  obtain ⟨hinj, hpres⟩ := injective_preserving_squeeze c hr
  set sq : ℂ → ℂ := fun z => c + (r / (1 + ‖z‖)) • z with hsq
  have hsqc : Continuous sq := continuous_const.add
    ((continuous_const.div (continuous_const.add continuous_norm)
      fun z => (by positivity : (0 : ℝ) < 1 + ‖z‖).ne').smul continuous_id)
  have hsqm : ∀ z, sq z ∈ ball c r := fun z => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg z]
  have hrange : range sq = ball c r := by
    refine subset_antisymm (range_subset_iff.2 hsqm) fun u hu => ?_
    have hu' := mem_ball_iff_norm.1 hu
    refine ⟨(1 / (r - ‖u - c‖)) • (u - c), ?_⟩
    have h0 : 0 < r - ‖u - c‖ := sub_pos.2 hu'
    simp only [sq]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_smul,
      show r / (1 + 1 / (r - ‖u - c‖) * ‖u - c‖) * (1 / (r - ‖u - c‖)) = 1 by field_simp; ring,
      one_smul, add_sub_cancel]
  have hFc : Continuous (f ∘ sq) := hf.comp_continuous hsqc hsqm
  have hFi : Injective (f ∘ sq) := fun a b e => hinj (hi (hsqm a) (hsqm b) e)
  have hFo : IsOpenMap (f ∘ sq) := fun V hV => isOpen_image_of_planeCharts hasPlaneCharts_plane
    (hasPlaneCharts_of_manifoldInterior_eq_univ hS) hV hFc.continuousOn hFi.injOn
  refine ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap hFc hFi
    hFo).toOpenPartialHomeomorph _, rfl, fun z => ?_, by simp [sq], ?_⟩
  · exact (hp _ (hsqm z)).comp (hpres z) hsqc.continuousAt (isOpen_ball.mem_nhds (hsqm z)) hf hi
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_target, range_comp, hrange]

omit [T2Space S] [CompactSpace S] in
/-- Each neighbourhood of a point contains a positive chart defined on the whole plane and
centred at the point. -/
theorem exists_chart_at (hS : manifoldInterior 2 S = univ) {p : S} {W : Set S} (hW : W ∈ 𝓝 p) :
    ∃ P : OpenPartialHomeomorph ℂ S, P.source = univ ∧ (∀ z, o.IsPositiveAt P z) ∧ P 0 = p ∧
      P.target ⊆ W := by
  obtain ⟨e, he, hpe⟩ := o.exists_chart p (hS ▸ mem_univ p)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (e.open_target.mem_nhds (e.map_source hpe))
    ((e.continuousAt_symm (e.map_source hpe)).preimage_mem_nhds
      (by rwa [e.left_inv hpe] : W ∈ 𝓝 (e.symm (e p)))))
  obtain ⟨P, hs, hP, h0, ht⟩ := exists_chart_of_disc (o := o) hS hr
    (e.continuousOn_symm.mono fun z hz => (hball hz).1)
    (e.symm.injOn.mono fun z hz => (hball hz).1) fun z hz => by
      refine ⟨hS ▸ mem_univ _, e.continuousAt_symm (hball hz).1, fun d hd hzd => ?_⟩
      have := o.compatible e he d hd (e.symm z) ⟨e.map_target (hball hz).1, hzd⟩
      rwa [e.right_inv (hball hz).1] at this
  exact ⟨P, hs, hP, by rw [h0, e.left_inv hpe], ht.subset.trans
    (image_subset_iff.2 fun z hz => (hball hz).2)⟩

/-- In a component any point avoiding a finite set is pushed to any other by a push that fixes the
set. -/
theorem exists_isPush_point (o : SurfaceOrientation S) (hS : manifoldInterior 2 S = univ)
    {F : Set S} (hF : F.Finite)
    {x y : S} (hx : x ∉ F) (hy : y ∉ F) (hxy : y ∈ connectedComponent x) :
    ∃ h : S ≃ₜ S, IsPush o h ∧ h x = y ∧ ∀ q ∈ F, h q = q := by
  have hch : ∀ x, ∃ e ∈ o.charts, x ∈ e.source := fun x => o.exists_chart x (hS ▸ mem_univ x)
  choose c _ hcs using hch
  let _ : ChartedSpace ℂ S :=
    { atlas := range c, chartAt := c, mem_chart_source := hcs,
      chart_mem_atlas := fun x => mem_range_self x }
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hU : IsPreconnected (connectedComponent x \ F) :=
    isPreconnected_diff_finite hrank isOpen_connectedComponent isPreconnected_connectedComponent
      hF
  set R := {z | ∃ h : S ≃ₜ S, IsPush o h ∧ h x = z ∧ ∀ q ∈ F, h q = q} with hR
  have hmove : ∀ z ∉ F, ∀ᶠ z' in 𝓝 z, z ∈ R ↔ z' ∈ R := fun z hz => by
    obtain ⟨P, hs, hP, h0, ht⟩ := exists_chart_at (o := o) hS (hF.isClosed.isOpen_compl.mem_nhds hz)
    have hto : ∀ a b, P a ∈ R → P b ∈ R := fun a b ⟨h, hh, hxa, hfix⟩ => by
      obtain ⟨T, ⟨s, hs'⟩, hT⟩ := exists_homeomorph_translate (b - a) ‖a‖
      obtain ⟨τ, hτ, hτ1⟩ := exists_motion_of_bijective T.continuous T.bijective (a := 0)
        (fun w hw => hs' w (by simpa using hw)) (subset_univ (closedBall (0 : ℂ) s))
      obtain ⟨g, hg, hgv, hgo⟩ := exists_isPush_chart P hs hP hτ
      refine ⟨h.trans g, hh.trans hg, ?_, fun q hq => ?_⟩
      · rw [Homeomorph.trans_apply, hxa, hgv, hτ1, hT a (by simp)]
        simp
      · rw [Homeomorph.trans_apply, hfix q hq]
        exact hgo q fun hm => ht hm hq
    filter_upwards [P.open_target.mem_nhds (h0 ▸ P.map_source (hs ▸ mem_univ 0))] with z' hz'
    rw [← h0, ← P.right_inv hz']
    exact ⟨hto _ _, hto _ _⟩
  have hRo : IsOpen (R \ F) := isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [hmove z hz.2, hF.isClosed.isOpen_compl.mem_nhds hz.2] with z' h1 h2
    exact ⟨h1.1 hz.1, h2⟩
  have hRco : IsOpen (Rᶜ \ F) := isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [hmove z hz.2, hF.isClosed.isOpen_compl.mem_nhds hz.2] with z' h1 h2
    exact ⟨fun h => hz.1 (h1.2 h), h2⟩
  by_contra hne
  obtain ⟨z, -, h1, h2⟩ := hU _ _ hRo hRco
    (fun z hz => by by_cases h : z ∈ R; exacts [.inl ⟨h, hz.2⟩, .inr ⟨h, hz.2⟩])
    ⟨x, ⟨mem_connectedComponent, hx⟩, ⟨Homeomorph.refl S, isPush_refl, rfl, fun _ _ => rfl⟩, hx⟩
    ⟨y, ⟨hxy, hy⟩, hne, hy⟩
  exact h2.1 h1.1

namespace DiscFamily

variable {δ : Type t} [Finite δ]

omit [T2Space S] [CompactSpace S] [Finite δ] in
/-- The scaled discs of a family. -/
theorem scaled_spec (d : DiscFamily o δ) (a : δ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ContinuousOn (fun w : ℂ => d.disc a (s * w)) (closedBall 0 2) ∧
      InjOn (fun w : ℂ => d.disc a (s * w)) (closedBall 0 2) ∧
      ∀ w ∈ ball (0 : ℂ) 2, o.IsPositiveAt (fun w : ℂ => d.disc a (s * w)) w := by
  have hm : MapsTo (fun w : ℂ => (s : ℂ) * w) (closedBall 0 2) (closedBall 0 2) := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    nlinarith [norm_nonneg w]
  have hinj : InjOn (d.disc a) (closedBall 0 2) := fun u hu v hv e =>
    congrArg Prod.snd (d.injOn (mk_mem_prod (mem_univ a) hu) (mk_mem_prod (mem_univ a) hv) e)
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨(d.continuousOn a).comp (by fun_prop) hm,
    hinj.comp (mul_right_injective₀ hs').injOn hm, fun w hw => ?_⟩
  have hb : (s : ℂ) * w ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    nlinarith [norm_nonneg w]
  exact (d.positive a _ hb).comp (f := fun w : ℂ => (s : ℂ) * w)
    ((isPlaneOrientationPreservingAt_affine hs' 0 w).congr
      (Eventually.of_forall fun u => by simp)) (by fun_prop) (closedBall_mem_nhds_of_mem hb)
    (d.continuousOn a) hinj

/-- A push squeezes or expands all the discs of a family about their centres. -/
theorem exists_isPush_rescale (d : DiscFamily o δ) (hS : manifoldInterior 2 S = univ)
    {s s' : δ → ℝ} (hs : ∀ a, 0 < s a ∧ s a ≤ 2 / 3) (hs' : ∀ a, 0 < s' a ∧ s' a ≤ 2 / 3) :
    ∃ h : S ≃ₜ S, IsPush o h ∧
      ∀ a, ∀ w ∈ closedBall (0 : ℂ) (3 / 2), h (d.disc a (s a * w)) = d.disc a (s' a * w) := by
  choose P hsrc hP _ ht using fun a => exists_chart_of_disc (o := o) hS (c := 0) two_pos
    ((d.continuousOn a).mono ball_subset_closedBall)
    (fun u hu v hv e => congrArg Prod.snd (d.injOn
      (mk_mem_prod (mem_univ a) (ball_subset_closedBall hu))
      (mk_mem_prod (mem_univ a) (ball_subset_closedBall hv)) e)) (d.positive a)
  have hd : Pairwise fun a b => Disjoint (P a).target (P b).target := fun a b hab => by
    show Disjoint (P a).target (P b).target
    rw [ht a, ht b, disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    exact hab (congrArg Prod.fst (d.injOn (mk_mem_prod (mem_univ b) (ball_subset_closedBall hv))
      (mk_mem_prod (mem_univ a) (ball_subset_closedBall hu)) e)).symm
  have hm : ∀ a (r : ℝ), 0 < r → r ≤ 2 / 3 →
      MapsTo (fun w : ℂ => d.disc a (r * w)) (closedBall 0 2) (P a).target :=
        fun a r hr hr' w hw => by
    rw [ht]
    refine mem_image_of_mem _ ?_
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    nlinarith [norm_nonneg w]
  have h1 := fun a => d.scaled_spec a (hs a).1 ((hs a).2.trans (by norm_num))
  have h2 := fun a => d.scaled_spec a (hs' a).1 ((hs' a).2.trans (by norm_num))
  obtain ⟨h, hh, hv, -⟩ := exists_isPush_discs P hsrc hP hd
    (fun a => (h1 a).1) (fun a => (h1 a).2.1) (fun a => hm a _ (hs a).1 (hs a).2)
    (fun a => (h1 a).2.2)
    (fun a => (h2 a).1) (fun a => (h2 a).2.1) (fun a => hm a _ (hs' a).1 (hs' a).2)
    (fun a => (h2 a).2.2)
  exact ⟨h, hh, hv⟩

omit [CompactSpace S] [T2Space S] [Finite δ] in
/-- The centres of the discs are different. -/
theorem injective_centre (d : DiscFamily o δ) : Injective fun a => d.disc a 0 := fun a b e =>
  congrArg Prod.fst (d.injOn (mk_mem_prod (mem_univ a) (mem_closedBall_self zero_le_two))
    (mk_mem_prod (mem_univ b) (mem_closedBall_self zero_le_two)) e)

/-- A push carries the centres of one family to those of the other. -/
theorem exists_isPush_centres (hS : manifoldInterior 2 S = univ) (i j : DiscFamily o δ)
    (hc : ∀ a, j.disc a 0 ∈ connectedComponent (i.disc a 0)) :
    ∃ h : S ≃ₜ S, IsPush o h ∧ ∀ a, h (i.disc a 0) = j.disc a 0 := by
  classical
  have := Fintype.ofFinite δ
  suffices h : ∀ F : Finset δ, ∃ h : S ≃ₜ S, IsPush o h ∧
      ∀ a ∈ F, h (i.disc a 0) = j.disc a 0 by
    obtain ⟨h, hh, hv⟩ := h Finset.univ
    exact ⟨h, hh, fun a => hv a (Finset.mem_univ a)⟩
  intro F
  induction F using Finset.induction with
  | empty => exact ⟨Homeomorph.refl S, isPush_refl, by simp⟩
  | insert a F ha ih =>
    obtain ⟨h, hh, hv⟩ := ih
    obtain ⟨g, hg, hga, hgF⟩ := exists_isPush_point o hS
      (F := (fun b => j.disc b 0) '' (F : Set δ)) (F.finite_toSet.image _)
      (x := h (i.disc a 0)) (y := j.disc a 0)
      (by
        rintro ⟨b, hb, e⟩
        exact ha (i.injective_centre (h.injective (((hv b hb).trans e).symm)) ▸ hb))
      (by
        rintro ⟨b, hb, e⟩
        exact ha (j.injective_centre e ▸ hb))
      (by rw [← connectedComponent_eq (hh.mem_component _)]; exact hc a)
    refine ⟨h.trans g, hh.trans hg, fun b hb => ?_⟩
    rw [Homeomorph.trans_apply]
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hga
    · rw [hv b hb]
      exact hgF _ (mem_image_of_mem (fun b => j.disc b 0) hb)

omit [CompactSpace S] [T2Space S] in
/-- **The disc theorem.** Two finite families of disjoint discs in a closed oriented surface, with
centres in the same components, correspond on the discs of radius one by a push. -/
theorem exists_isPush_eqOn (hS : IsClosedTopologicalManifold 2 S) (i j : DiscFamily o δ)
    (hc : ∀ a, j.disc a 0 ∈ connectedComponent (i.disc a 0)) :
    ∃ h : S ≃ₜ S, IsPush o h ∧ ∀ a, EqOn (h ∘ i.disc a) (j.disc a) (closedBall 0 1) := by
  have := hS.compactSpace
  have := hS.t2Space
  have hI := hS.interior_eq_univ
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_isPush_centres hI i j hc
  obtain ⟨W, hW, hWd⟩ := (finite_range fun a => j.disc a 0).t2_separation
  choose P hsrc hP h0 ht using fun a => exists_chart_at (o := o) hI
    ((hW (j.disc a 0)).2.mem_nhds (hW (j.disc a 0)).1)
  have hd : Pairwise fun a b => Disjoint (P a).target (P b).target := fun a b hab =>
    (hWd (mem_range_self a) (mem_range_self b) (j.injective_centre.ne hab)).mono (ht a) (ht b)
  have hsmall : ∀ a, ∃ s : ℝ, (0 < s ∧ s ≤ 2 / 3) ∧ ∀ w ∈ closedBall (0 : ℂ) 2,
      Φ (i.disc a (s * w)) ∈ (P a).target ∧ j.disc a (s * w) ∈ (P a).target := fun a => by
    have hn : (P a).target ∈ 𝓝 (j.disc a 0) :=
      (P a).open_target.mem_nhds (h0 a ▸ (P a).map_source (hsrc a ▸ mem_univ 0))
    have hi0 : ContinuousAt (i.disc a) 0 :=
      (i.continuousOn a).continuousAt (closedBall_mem_nhds 0 two_pos)
    have hj0 : ContinuousAt (j.disc a) 0 :=
      (j.continuousOn a).continuousAt (closedBall_mem_nhds 0 two_pos)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem
      ((Φ.continuous.continuousAt.comp hi0).preimage_mem_nhds
        (show (P a).target ∈ 𝓝 ((Φ ∘ i.disc a) 0) by rwa [comp_apply, hΦc a]))
      (hj0.preimage_mem_nhds hn))
    refine ⟨min (2 / 3) (ε / 3), ⟨lt_min (by norm_num) (by linarith), min_le_left _ _⟩,
      fun w hw => hsub ?_⟩
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_min (by norm_num) (by linarith))]
    nlinarith [norm_nonneg w, min_le_right (2 / 3) (ε / 3), hε]
  choose s hs hsm using hsmall
  have hi1 := fun a => i.scaled_spec a (hs a).1 ((hs a).2.trans (by norm_num))
  have hj1 := fun a => j.scaled_spec a (hs a).1 ((hs a).2.trans (by norm_num))
  obtain ⟨g, hg, hgv, -⟩ := exists_isPush_discs P hsrc hP hd
    (d := fun a w => Φ (i.disc a (s a * w))) (d' := fun a w => j.disc a (s a * w))
    (fun a => Φ.continuous.comp_continuousOn (hi1 a).1)
    (fun a => Φ.injective.comp_injOn (hi1 a).2.1) (fun a w hw => (hsm a w hw).1)
    (fun a w hw => hΦ.positive _ w ((hi1 a).2.2 w hw))
    (fun a => (hj1 a).1) (fun a => (hj1 a).2.1) (fun a w hw => (hsm a w hw).2)
    (fun a => (hj1 a).2.2)
  have h23 : ∀ _ : δ, (0 : ℝ) < 2 / 3 ∧ (2 / 3 : ℝ) ≤ 2 / 3 := fun _ => ⟨by norm_num, le_rfl⟩
  obtain ⟨q, hq, hqv⟩ := i.exists_isPush_rescale hI h23 hs
  obtain ⟨q', hq', hqv'⟩ := j.exists_isPush_rescale hI hs h23
  refine ⟨q.trans (Φ.trans (g.trans q')), hq.trans (hΦ.trans (hg.trans hq')), fun a z hz => ?_⟩
  have hw : (3 / 2 : ℂ) * z ∈ closedBall (0 : ℂ) (3 / 2) := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
    linarith
  have e : ((2 / 3 : ℝ) : ℂ) * ((3 / 2 : ℂ) * z) = z := by push_cast; ring
  have h1 := hqv a _ hw
  have h2 := hqv' a _ hw
  rw [e] at h1 h2
  show q' (g (Φ (q (i.disc a z)))) = j.disc a z
  rw [h1, hgv a _ hw, h2]

omit [CompactSpace S] [T2Space S] in
/-- Two finite families of discs with centres in the same components are carried to each other by
a homeomorphism that keeps positive maps positive, with the marked points of the circles. -/
theorem exists_homeomorph_discs (hS : IsClosedTopologicalManifold 2 S) (i j : DiscFamily o δ)
    (hc : ∀ a, j.disc a 0 ∈ connectedComponent (i.disc a 0)) :
    ∃ h : S ≃ₜ S, (∀ f p, o.IsPositiveAt f p → o.IsPositiveAt (h ∘ f) p) ∧
      ∀ a, h '' (i.disc a '' closedBall 0 1) = j.disc a '' closedBall 0 1 ∧
        h (i.disc a 1) = j.disc a 1 := by
  obtain ⟨h, hh, he⟩ := exists_isPush_eqOn hS i j hc
  exact ⟨h, hh.positive, fun a => ⟨by rw [← image_comp]; exact (he a).image_eq,
    he a (by simp)⟩⟩

end DiscFamily

end Canon.StringNet
