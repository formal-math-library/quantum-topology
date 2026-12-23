/-
The open handle of a trace extended across the seam into the ball.
-/
import Canon.Lemmas.Kirby.ZeroTrace.Seam
import Canon.Lemmas.Kirby.ZeroTrace.HandleGerm
import Canon.Lemmas.Kirby.ZeroTrace.HandleMap
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# The handle extended into the ball

For a trace glued from the ball and a handle along a tube, the handle `D × B(r)`, `r < 1`, extends
to an embedding of `B(1 + η) × B(r)` into the interior of the trace which lands in the open ball
over `1 < ‖a‖`.  Together with it comes a smooth partial inverse of the map of the ball defined
near the image of the open ball and of these seams.

## Main results

* `TopologicalFour.TraceSphere.ExtendedHandle`: the data.
* `TopologicalFour.TraceSphere.exists_extendedHandle`: their existence.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace TopologicalFour.TraceSphere

open Kirby

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- An open extension of the handle across the seam, with an inverse of the map of the ball. -/
structure ExtendedHandle (G : TraceGluing T W) (r : ℝ) where
  /-- The width of the extension. -/
  width : ℝ
  /-- The extension is proper. -/
  width_pos : 0 < width
  /-- The extended handle. -/
  toFun : ℂ × ℂ → W
  /-- It is injective. -/
  injOn : InjOn toFun (ball 0 (1 + width) ×ˢ ball 0 r)
  /-- It is a local diffeomorphism. -/
  localDiffeo : ∀ q ∈ ball (0 : ℂ) (1 + width) ×ˢ ball (0 : ℂ) r,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ toFun q
  /-- It takes interior values. -/
  isInteriorPoint : ∀ q ∈ ball (0 : ℂ) (1 + width) ×ˢ ball (0 : ℂ) r,
    (𝓡∂ 4).IsInteriorPoint (toFun q)
  /-- It extends the handle. -/
  eq_handle : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 1 → toFun q = G.handle q
  /-- Outside the handle it lands in the open ball. -/
  exists_ball : ∀ q : ℂ × ℂ, 1 < ‖q.1‖ → q ∈ ball 0 (1 + width) ×ˢ ball 0 r →
    ∃ p, ‖p‖ < 1 ∧ toFun q = G.ball p
  /-- The inverse of the map of the ball. -/
  inv : W → EuclideanSpace ℝ (Fin 4)
  /-- The set on which the inverse is a local diffeomorphism. -/
  dom : Set W
  /-- This set is open. -/
  isOpen_dom : IsOpen dom
  /-- The inverse is a local diffeomorphism there. -/
  localDiffeo_inv : ∀ x ∈ dom, IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ inv x
  /-- The open ball lies over this set. -/
  ball_mem_dom : ∀ p : EuclideanSpace ℝ (Fin 4), ‖p‖ < 1 → G.ball p ∈ dom
  /-- The seam lies over this set. -/
  seam_mem_dom : ∀ (a : Circle) (b : ℂ), ‖b‖ < r → toFun ((a : ℂ), b) ∈ dom
  /-- It inverts the map of the ball. -/
  inv_ball : ∀ p : EuclideanSpace ℝ (Fin 4), ‖p‖ ≤ 1 → G.ball p ∈ dom → inv (G.ball p) = p
  /-- Along the seam the outward radius of the handle points into the ball. -/
  inward : ∀ (a : Circle) (b : ℂ), ‖b‖ < r →
    ⟪inv (toFun ((a : ℂ), b)), fderiv ℝ (inv ∘ toFun) ((a : ℂ), b) ((a : ℂ), 0)⟫_ℝ < 0

variable [IsManifold (𝓡∂ 4) ∞ W] (G : TraceGluing T W)

include G

/-- The map of the ball is a local diffeomorphism at the interior points of the ball. -/
theorem isLocalDiffeomorphAt_ball {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ G.ball p := by
  have hev : ∀ y : EuclideanSpace ℝ (Fin 4), ‖y‖ < 1 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ G.ball y ∧
        Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) G.ball y) := fun y hy => by
    have hyc : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := mem_closedBall_zero_iff.2 hy.le
    have hn : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 y :=
      mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)) ball_subset_closedBall
    have hnt : y ∉ Subtype.val '' T.boundaryTorus 0 := by
      rintro ⟨v, -, rfl⟩
      rw [mem_sphere_zero_iff_norm.1 v.2] at hy
      exact lt_irrefl _ hy
    obtain ⟨hs, A, hA, hAb⟩ := G.ball_diffeo y ⟨hyc, hnt⟩
    exact ⟨hs.contMDiffAt hn, by rw [(hA.hasMFDerivAt hn).mfderiv]; exact hAb⟩
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ (hev p hp).2
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)] with y hy
  exact (hev y (mem_ball_zero_iff.1 hy)).1

/-- The map of the handle is a local diffeomorphism at the interior points of the handle. -/
theorem isLocalDiffeomorphAt_handle {q : ℂ × ℂ} (h1 : ‖q.1‖ < 1) (h2 : ‖q.2‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ G.handle q := by
  have hev : ∀ y ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
      ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ G.handle y ∧
        Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) G.handle y) := fun y hy => by
    have hyD : y ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
      prod_mono ball_subset_closedBall ball_subset_closedBall hy
    have hn : closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 ∈ 𝓝 y :=
      mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds hy)
        (prod_mono ball_subset_closedBall ball_subset_closedBall)
    have hnt : y ∉ sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 := fun h =>
      (mem_ball_zero_iff.1 hy.1).ne (mem_sphere_zero_iff_norm.1 h.1)
    obtain ⟨hs, A, hA, hAb⟩ := G.handle_diffeo y ⟨hyD, hnt⟩
    exact ⟨hs.contMDiffAt hn, by rw [(hA.hasMFDerivAt hn).mfderiv]; exact hAb⟩
  have hq : q ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 :=
    ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ (hev q hq).2
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hq] with y hy using (hev y hy).1

/-- **The extended handle exists.** -/
theorem exists_extendedHandle {r : ℝ} (hr : r < 1) : Nonempty (ExtendedHandle G r) := by
  classical
  have := G.t2Space
  have : Nonempty W := ⟨G.ball 0⟩
  obtain ⟨L, O, hL, hO, -, hLi, hLd, hseam, hLg, hout⟩ := G.exists_seamInverse hr
  obtain ⟨Λ, U, hU, hΛ, hUseam, hΛeq, hΛtube, hΛd⟩ :=
    G.exists_handleGerm hr hL hO hLd hseam hLg hout
  set C₀ : Set (ℂ × ℂ) := (fun p : Circle × ℂ => ((p.1 : ℂ), p.2)) '' (univ ×ˢ closedBall 0 r)
  have hC₀ : IsCompact C₀ := (isCompact_univ.prod (isCompact_closedBall 0 r)).image (by fun_prop)
  have hn : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → ‖Λ ((a : ℂ), b)‖ = 1 := fun a b hb => by
    rw [hΛtube a b (hUseam a b hb) (hb.trans hr.le)]
    exact norm_tubePoint T _
  -- the germ is injective near the seam
  have hΛinj : InjOn Λ C₀ := by
    rintro _ ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩ _ ⟨⟨a', b'⟩, ⟨-, hb'⟩, rfl⟩ e
    have h1 := mem_closedBall_zero_iff.1 hb
    have h2 := mem_closedBall_zero_iff.1 hb'
    rw [hΛtube a b (hUseam a b h1) (h1.trans hr.le),
      hΛtube a' b' (hUseam a' b' h2) (h2.trans hr.le)] at e
    rw [injective_tubePoint T e]
  have hloc : ∀ {q : ℂ × ℂ}, Bijective (fderiv ℝ Λ q) →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ Λ q := fun {q} h =>
    Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun _ => hΛ.contDiffAt) ((hΛ.differentiable (by simp) q).hasFDerivAt) h
  have hbij : ∀ q ∈ C₀, Bijective (fderiv ℝ Λ q) := by
    rintro _ ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩
    exact (hΛd a b (mem_closedBall_zero_iff.1 hb)).1
  obtain ⟨V₀, hV₀, hC₀V₀, hV₀i⟩ := hΛinj.exists_isOpen_superset hC₀
    (fun q _ => hΛ.continuous.continuousAt) fun q hq => by
      obtain ⟨Φ, hqΦ, hΦ⟩ := hloc (hbij q hq)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hqΦ, fun x hx y hy e =>
        Φ.toPartialEquiv.injOn hx hy ((hΦ hx).symm.trans (e.trans (hΦ hy)))⟩
  -- the good set around the seam
  have hLO : IsOpen (L '' O) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨Φ, hyΦ, hΦ⟩ := hLd y hy
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter hO) inter_subset_left).mem_nhds ⟨y, ⟨hyΦ, hy⟩, (hΦ hyΦ).symm⟩) ?_
    rintro _ ⟨z, ⟨hzΦ, hzO⟩, rfl⟩
    exact ⟨z, hzO, hΦ hzΦ⟩
  set N : Set (ℂ × ℂ) := U ∩ V₀ ∩ Λ ⁻¹' (L '' O) ∩ interior {q | Bijective (fderiv ℝ Λ q)}
  have hNo : IsOpen N :=
    ((hU.inter hV₀).inter (hLO.preimage hΛ.continuous)).inter isOpen_interior
  have hC₀N : C₀ ⊆ N := fun q hq => by
    refine ⟨⟨⟨?_, hC₀V₀ hq⟩, ?_⟩,
      mem_interior_iff_mem_nhds.2 (Kirby.HandleMap.eventually_bijective_fderiv hΛ (hbij q hq))⟩
    all_goals obtain ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩ := hq
    all_goals rw [mem_closedBall_zero_iff] at hb
    · exact hUseam a b hb
    · obtain ⟨h1, h2⟩ := hΛeq _ (hUseam a b hb) a.norm_coe.le (hb.trans hr.le)
      exact ⟨_, h1, h2.symm⟩
  -- a uniform width
  obtain ⟨d, hd, hd1, hrad⟩ :=
    Kirby.HandleMap.exists_radial hΛ r hn fun a b hb => (hΛd a b hb).2
  obtain ⟨η, hη, hηd, hηN⟩ : ∃ η > 0, η ≤ d ∧
      ∀ q : ℂ × ℂ, 1 - η < ‖q.1‖ → ‖q.1‖ < 1 + η → ‖q.2‖ ≤ r → q ∈ N := by
    obtain ⟨η, hη, hsub⟩ := hC₀.exists_thickening_subset_open hNo hC₀N
    refine ⟨min η d, lt_min hη hd, min_le_right _ _, fun q h1 h2 h3 => hsub ?_⟩
    have hne : q.1 ≠ 0 := fun h => by
      rw [h, norm_zero] at h1
      linarith [min_le_right η d]
    obtain ⟨a, -, ha⟩ := Kirby.HandleMap.exists_circle_eq_smul hne
    refine mem_thickening_iff.2
      ⟨((a : ℂ), q.2), ⟨(a, q.2), ⟨mem_univ _, mem_closedBall_zero_iff.2 h3⟩, rfl⟩, ?_⟩
    rw [dist_prod_same_right, dist_eq_norm, ha, abs_lt]
    constructor <;> linarith [min_le_left η d]
  have hout' : ∀ q : ℂ × ℂ, 1 < ‖q.1‖ → ‖q.1‖ < 1 + η → ‖q.2‖ ≤ r → ‖Λ q‖ < 1 :=
    fun q h1 h2 h3 => (hrad q h3 (by linarith) (by linarith)).2 h1
  set κ : ℂ × ℂ → W := fun q => if ‖q.1‖ ≤ 1 then G.handle q else G.ball (Λ q)
  set S : Set (ℂ × ℂ) := {q | 1 - η < ‖q.1‖ ∧ ‖q.1‖ < 1 + η ∧ ‖q.2‖ < r}
  have hSo : IsOpen S := (isOpen_lt continuous_const continuous_fst.norm).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))
  have hkey : ∀ q ∈ S, κ q ∈ O ∧ L (κ q) = Λ q ∧ κ q = invFunOn L O (Λ q) := by
    rintro q ⟨h1, h2, h3⟩
    obtain ⟨⟨⟨hqU, -⟩, y, hy, hyq⟩, -⟩ := hηN q h1 h2 h3.le
    by_cases hq : ‖q.1‖ ≤ 1
    · obtain ⟨e1, e2⟩ := hΛeq q hqU hq (h3.le.trans hr.le)
      rw [show κ q = G.handle q from if_pos hq]
      exact ⟨e1, e2.symm, by rw [e2, hLi.leftInvOn_invFunOn e1]⟩
    · have e : κ q = y := by
        rw [show κ q = G.ball (Λ q) from if_neg hq, ← hyq]
        exact hout y hy (hyq.symm ▸ (hout' q (not_le.1 hq) h2 h3.le).le)
      rw [e]
      exact ⟨hy, hyq, by rw [← hyq, hLi.leftInvOn_invFunOn hy]⟩
  have hκloc : ∀ q ∈ ball (0 : ℂ) (1 + η) ×ˢ ball (0 : ℂ) r,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ κ q := by
    rintro q ⟨h1, h2⟩
    rw [mem_ball_zero_iff] at h1 h2
    rcases lt_or_ge ‖q.1‖ 1 with h | h
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (isLocalDiffeomorphAt_handle G h (h2.trans hr)) ?_
      filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds h] with y hy
      exact (if_pos (le_of_lt hy)).symm
    · have hqS : q ∈ S := ⟨by linarith, h1, h2⟩
      obtain ⟨-, hb⟩ := hηN q (by linarith) h1 h2.le
      obtain ⟨hκO, hLκ, -⟩ := hkey q hqS
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡∂ 4) W (hloc (interior_subset hb :))
          (g := invFunOn L O) (hLκ ▸ Manifold.isLocalDiffeomorphAt_invFunOn hO hLi hκO
            (hLd _ hκO))) ?_
      filter_upwards [hSo.mem_nhds hqS] with y hy using (hkey y hy).2.2.symm
  have hball := fun (p : EuclideanSpace ℝ (Fin 4)) (hp : p ∈ ball 0 1) =>
    isLocalDiffeomorphAt_ball G (mem_ball_zero_iff.1 hp)
  have hseamS : ∀ (a : Circle) (b : ℂ), ‖b‖ < r → ((a : ℂ), b) ∈ S := fun a b hb =>
    ⟨by linarith [a.norm_coe], by linarith [a.norm_coe], hb⟩
  refine ⟨{
    width := η
    width_pos := hη
    toFun := κ
    injOn := ?_
    localDiffeo := hκloc
    isInteriorPoint := fun q hq =>
      ((hκloc q hq).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
    eq_handle := fun q hq => if_pos hq
    exists_ball := fun q hq h => ⟨Λ q, hout' q hq (mem_ball_zero_iff.1 h.1)
      (mem_ball_zero_iff.1 h.2).le, if_neg (not_le.2 hq)⟩
    inv := fun y => if y ∈ O then L y else invFunOn G.ball (closedBall 0 1) y
    dom := G.ball '' ball 0 1 ∪ O
    isOpen_dom := (Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball hball).union hO
    localDiffeo_inv := ?_
    ball_mem_dom := fun p hp => Or.inl ⟨p, mem_ball_zero_iff.2 hp, rfl⟩
    seam_mem_dom := fun a b hb => Or.inr (hkey _ (hseamS a b hb)).1
    inv_ball := ?_
    inward := ?_ }⟩
  · rintro q ⟨h1, h2⟩ q' ⟨h1', h2'⟩ e
    rw [mem_ball_zero_iff] at h1 h2 h1' h2'
    have mixed : ∀ {x x' : ℂ × ℂ}, ‖x.1‖ ≤ 1 → ‖x.2‖ < r → 1 < ‖x'.1‖ → ‖x'.1‖ < 1 + η →
        ‖x'.2‖ < r → G.handle x ≠ G.ball (Λ x') := fun {x x'} a b c d' f e => by
      have hlt := hout' x' c d' f.le
      obtain ⟨t, -, ht⟩ :=
        (G.ball_eq_handle_iff hlt.le a (b.le.trans hr.le)).1 e.symm
      rw [ht, norm_tubePoint] at hlt
      exact lt_irrefl _ hlt
    simp only [κ] at e
    split_ifs at e with hq hq' hq'
    · exact G.injOn_handle ⟨mem_closedBall_zero_iff.2 hq,
        mem_closedBall_zero_iff.2 (h2.trans hr).le⟩ ⟨mem_closedBall_zero_iff.2 hq',
          mem_closedBall_zero_iff.2 (h2'.trans hr).le⟩ e
    · exact absurd e (mixed hq h2 (not_le.1 hq') h1' h2')
    · exact absurd e.symm (mixed hq' h2' (not_le.1 hq) h1 h2)
    · refine hV₀i (hηN q (by linarith) h1 h2.le).1.1.2 (hηN q' (by linarith) h1' h2'.le).1.1.2
        (G.injOn_ball ?_ ?_ e)
      · exact mem_closedBall_zero_iff.2 (hout' q (not_le.1 hq) h1 h2.le).le
      · exact mem_closedBall_zero_iff.2 (hout' q' (not_le.1 hq') h1' h2'.le).le
  · intro y hy
    by_cases hyO : y ∈ O
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hLd y hyO)
        (eventually_of_mem (hO.mem_nhds hyO) fun x hx => (if_pos hx).symm)
    · obtain ⟨p, hp, rfl⟩ := hy.resolve_right hyO
      have hinj : InjOn G.ball (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        G.injOn_ball.mono ball_subset_closedBall
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_ball hinj hp (hball p hp)) ?_
      filter_upwards [(Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball hball).mem_nhds
        ⟨p, hp, rfl⟩]
      rintro _ ⟨x, hx, rfl⟩
      rw [hinj.leftInvOn_invFunOn hx]
      split_ifs with h
      · exact (hLg x (ball_subset_closedBall hx) h).symm
      · exact (G.injOn_ball.leftInvOn_invFunOn (ball_subset_closedBall hx)).symm
  · intro p hp _
    split_ifs with h
    · exact hLg p (mem_closedBall_zero_iff.2 hp) h
    · exact G.injOn_ball.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hp)
  · intro a b hb
    obtain ⟨h1, h2, -⟩ := hkey _ (hseamS a b hb)
    have hev : ((fun y => if y ∈ O then L y else invFunOn G.ball (closedBall 0 1) y) ∘ κ) =ᶠ[
        𝓝 ((a : ℂ), b)] Λ := by
      filter_upwards [hSo.mem_nhds (hseamS a b hb)] with y hy
      rw [comp_apply, if_pos (hkey y hy).1, (hkey y hy).2.1]
    rw [hev.fderiv_eq, if_pos h1, h2]
    exact (hΛd a b hb.le).2

end TopologicalFour.TraceSphere
