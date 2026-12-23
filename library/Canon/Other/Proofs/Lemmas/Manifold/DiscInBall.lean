import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall.Inversion
import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall.SphereBand
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine

/-!
# Two-sided discs in the three-ball

A two-sided closed disc in the closed 3-ball is boundary parallel. After straightening its collar
on the sphere and in a shell below it, one of its sides is a ball by Brown's theorem, and a
homeomorphism of the disc times an interval onto that side is obtained by extending one of the
boundary along rays.
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon

open DiscInBall

namespace DiscInBall

/-- A map of the closed ball onto itself that fixes the sphere and moves the centre to a given
inner point. -/
def moveCentre (q v : Space) : Space := v + max 0 (1 - ‖v‖) • q

/-- The map moving the centre is continuous. -/
theorem continuous_moveCentre (q : Space) : Continuous (moveCentre q) :=
  continuous_id.add ((continuous_const.max (continuous_const.sub continuous_norm)).smul
    continuous_const)

/-- The map moving the centre to an inner point is a bijection of the ball that keeps the
sphere. -/
theorem bijOn_moveCentre {q : Space} (hq : ‖q‖ < 1) :
    BijOn (moveCentre q) (closedBall 0 1) (closedBall 0 1) ∧
      (∀ v ∈ closedBall (0 : Space) 1, ‖moveCentre q v‖ = 1 ↔ ‖v‖ = 1) := by
  have hmax : ∀ {v : Space}, ‖v‖ ≤ 1 → max 0 (1 - ‖v‖) = 1 - ‖v‖ := fun h =>
    max_eq_right (by linarith)
  have hle : ∀ {v : Space}, ‖v‖ ≤ 1 → ‖moveCentre q v‖ ≤ ‖v‖ + (1 - ‖v‖) * ‖q‖ := fun {v} h => by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [hmax h, norm_smul, Real.norm_of_nonneg (by linarith)]
  refine ⟨⟨fun v hv => ?_, fun v hv w hw h => ?_, fun y hy => ?_⟩, fun v hv => ?_⟩
  · rw [mem_closedBall_zero_iff] at hv ⊢
    nlinarith [hle hv]
  · rw [mem_closedBall_zero_iff] at hv hw
    have heq : v - w = (‖v‖ - ‖w‖) • q := by
      simp only [moveCentre, hmax hv, hmax hw] at h
      rw [sub_smul, sub_eq_iff_eq_add]
      linear_combination (norm := module) h
    have hn := congrArg norm heq
    rw [norm_smul, Real.norm_eq_abs] at hn
    have h0 : ‖v - w‖ = 0 := by
      nlinarith [abs_norm_sub_norm_le v w, norm_nonneg (v - w), norm_nonneg q,
        abs_nonneg (‖v‖ - ‖w‖)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  · rw [mem_closedBall_zero_iff] at hy
    let g : ℝ → ℝ := fun t => t - ‖y - (1 - t) • q‖
    obtain ⟨t, ht, hgt⟩ : (0 : ℝ) ∈ g '' Icc 0 1 := by
      refine intermediate_value_Icc zero_le_one (Continuous.continuousOn (by fun_prop)) ⟨?_, ?_⟩
      · simp [g]
      · simp [g, hy]
    have hv : ‖y - (1 - t) • q‖ = t := (sub_eq_zero.1 hgt).symm
    refine ⟨y - (1 - t) • q, mem_closedBall_zero_iff.2 (hv.trans_le ht.2), ?_⟩
    rw [moveCentre, hmax (hv.trans_le ht.2), hv, sub_add_cancel]
  · rw [mem_closedBall_zero_iff] at hv
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hne
      nlinarith [hle hv, lt_of_le_of_ne hv hne]
    · simp [moveCentre, h]

/-- The frontier of the cylinder over the unit disc consists of its two ends and its side. -/
theorem frontier_cylinder :
    frontier (planeProdLine '' (closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) 1)) =
      {y | ‖flat y‖ ≤ 1 ∧ (height y = 0 ∨ height y = 1) ∨
        ‖flat y‖ = 1 ∧ height y ∈ Icc (0 : ℝ) 1} := by
  rw [← planeProdLine.image_frontier, frontier_prod_eq, closure_Icc, frontier_Icc zero_le_one,
    closure_closedBall, frontier_closedBall _ one_ne_zero]
  ext y
  rw [planeProdLine.image_eq_preimage_symm]
  simp [flat, height]

/-- The collar of a two-sided disc in the ball, in coordinates on the disc and the interval. -/
theorem exists_collar {S : Set (closedBall (0 : Space) 1)}
    (e : S ≃ₜ closedBall (0 : Plane) 1) (hside : IsTwoSided S) :
    ∃ c₀ : Plane × ℝ → Space,
      ContinuousOn c₀ (closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      InjOn c₀ (closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1,
        ‖c₀ q‖ ≤ 1 ∧ (‖c₀ q‖ = 1 ↔ ‖q.1‖ = 1)) ∧
      (∀ x : S, c₀ ((e x : Plane), 0) = (x : closedBall (0 : Space) 1)) ∧
      ∃ O : Set Space, IsOpen O ∧
        c₀ '' (closedBall (0 : Plane) 1 ×ˢ Ioo (-1 : ℝ) 1) = O ∩ closedBall 0 1 := by
  classical
  obtain ⟨c, hc, hc0⟩ := hside
  have hD := isTopologicalManifoldWithBoundary_closedBall (n := 2)
  let K : Set (Plane × ℝ) := closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1
  have hK0 : ∀ p ∈ closedBall (0 : Plane) 1, (p, (0 : ℝ)) ∈ K :=
    fun p hp => ⟨hp, by norm_num, by norm_num⟩
  have hhalf : ∀ q ∈ K, q.2 / 2 ∈ Ioo (-1 : ℝ) 1 := fun q hq =>
    ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  let c₀ : Plane × ℝ → Space := fun q =>
    if h : q ∈ K then (c (e.symm ⟨q.1, h.1⟩, ⟨q.2 / 2, hhalf q h⟩) : Space) else 0
  have hc₀ : ∀ (q : Plane × ℝ) (h : q ∈ K),
      c₀ q = (c (e.symm ⟨q.1, h.1⟩, ⟨q.2 / 2, hhalf q h⟩) : Space) := fun q h => dif_pos h
  have hc₀c : ContinuousOn c₀ K := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (hc.continuous.comp ((e.symm.continuous.comp
      (Continuous.subtype_mk ?_ fun q : K => q.2.1)).prodMk
        (Continuous.subtype_mk ?_ fun q : K => hhalf q.1 q.2)))).congr fun q => (hc₀ q q.2).symm
    · fun_prop
    · fun_prop
  have hc₀i : InjOn c₀ K := fun q hq q' hq' h => by
    rw [hc₀ q hq, hc₀ q' hq'] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective (Subtype.ext h))
    have h2' := congrArg Subtype.val h2
    simp only at h2'
    exact Prod.ext (congrArg Subtype.val (e.symm.injective h1)) (by linarith)
  have hc₀n : ∀ q ∈ K, ‖c₀ q‖ ≤ 1 ∧ (‖c₀ q‖ = 1 ↔ ‖q.1‖ = 1) := fun q hq => by
    rw [hc₀ q hq]
    refine ⟨mem_closedBall_zero_iff.1 (c _).2, ?_⟩
    have : Nonempty (S × Ioo (-1 : ℝ) 1) :=
      ⟨(e.symm ⟨q.1, hq.1⟩, ⟨q.2 / 2, hhalf q hq⟩)⟩
    let g : Ioo (-1 : ℝ) 1 ≃ₜ ℝ := (orderIsoIooNegOneOne ℝ).toHomeomorph.symm
    rw [← mem_manifoldBoundary_closedBall_iff, ← IsOpenEmbedding.toOpenPartialHomeomorph_apply c hc,
      ← OpenPartialHomeomorph.mem_manifoldBoundary_iff _ (by simp),
      OpenPartialHomeomorph.mem_manifoldBoundary_iff (e.prodCongr g).toOpenPartialHomeomorph
        (mem_univ _),
      hD.mem_manifoldBoundary_prod_real_iff, mem_manifoldBoundary_closedBall_iff]
    simp
  have hc₀0 : ∀ x : S, c₀ ((e x : Plane), 0) = (x : closedBall (0 : Space) 1) := fun x => by
    rw [hc₀ _ (hK0 _ (e x).2)]
    simp only [Subtype.coe_eta, e.symm_apply_apply, zero_div]
    exact congrArg Subtype.val (hc0 x)
  refine ⟨c₀, hc₀c, hc₀i, hc₀n, hc₀0, ?_⟩
  show ∃ O : Set Space, IsOpen O ∧
      c₀ '' (closedBall (0 : Plane) 1 ×ˢ Ioo (-1 : ℝ) 1) = O ∩ closedBall 0 1
  let V : Set (S × Ioo (-1 : ℝ) 1) := {p | |(p.2 : ℝ)| < 1 / 2}
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (hc.isOpenMap V hV)
  refine ⟨O, hO, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hqK : q ∈ K := ⟨hq.1, Ioo_subset_Icc_self hq.2⟩
    rw [hc₀ q hqK]
    refine ⟨hOV.symm.subset (mem_image_of_mem c ?_), (c _).2⟩
    show |q.2 / 2| < 1 / 2
    rw [abs_lt]
    constructor <;> linarith [hq.2.1, hq.2.2]
  · rintro y ⟨hyO, hy⟩
    obtain ⟨⟨x, s⟩, hs, hxy⟩ := hOV.subset (show (⟨y, hy⟩ : closedBall (0 : Space) 1) ∈ _ from hyO)
    have hs' : |(s : ℝ)| < 1 / 2 := hs
    rw [abs_lt] at hs'
    have hmem : ((e x : Plane), 2 * (s : ℝ)) ∈ closedBall (0 : Plane) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
      ⟨(e x).2, by constructor <;> linarith⟩
    refine ⟨_, hmem, ?_⟩
    rw [hc₀ _ ⟨hmem.1, Ioo_subset_Icc_self hmem.2⟩]
    simp only [Subtype.coe_eta, e.symm_apply_apply, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    exact congrArg Subtype.val hxy

/-- A collared disc in the ball is carried, by a homeomorphism onto the ball of radius two, to
one that is standard in an outer shell and has a collar missing the centre. -/
theorem exists_straightening {c₀ : Plane × ℝ → Space}
    (hc : ContinuousOn c₀ (closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hci : InjOn c₀ (closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hcn : ∀ q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1,
      ‖c₀ q‖ ≤ 1 ∧ (‖c₀ q‖ = 1 ↔ ‖q.1‖ = 1))
    (hco : ∃ O : Set Space, IsOpen O ∧
      c₀ '' (closedBall (0 : Plane) 1 ×ˢ Ioo (-1 : ℝ) 1) = O ∩ closedBall 0 1) :
    ∃ T : Space → Space, ContinuousOn T (closedBall 0 1) ∧ InjOn T (closedBall 0 1) ∧
      SurjOn T (closedBall 0 1) (closedBall 0 2) ∧
      (∀ x ∈ closedBall (0 : Space) 1, ‖T x‖ = 2 → ‖x‖ = 1) ∧
      ∃ δ R : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ 1 ≤ R ∧ R < 2 ∧ ∃ C : Plane × ℝ → Space,
        ContinuousOn C (closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
        InjOn C (closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
        (∀ q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1,
          C q ≠ 0 ∧ ‖C q‖ ≤ 2 ∧ (‖C q‖ = 2 → ‖q.1‖ = 1)) ∧
        (∀ u : Plane, ‖u‖ = 1 → ∀ s : ℝ, |s| ≤ 1 → C (u, s) = (2 : ℝ) • band u (δ * s)) ∧
        (∀ p ∈ closedBall (0 : Plane) 1, C (p, 0) = T (c₀ (p, 0))) ∧
        (∀ p ∈ closedBall (0 : Plane) 1, R ≤ ‖C (p, 0)‖ → height (C (p, 0)) = 0) ∧
        ∀ v : Plane, R ≤ ‖v‖ → ‖v‖ ≤ 2 →
          ∃ p ∈ closedBall (0 : Plane) 1, C (p, 0) = pt v 0 := by
  classical
  set K := closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1 with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hK0 : ∀ p ∈ closedBall (0 : Plane) 1, (p, (0 : ℝ)) ∈ K :=
    fun p hp => ⟨hp, by norm_num, by norm_num⟩
  have hsub : sphere (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ K :=
    fun q hq => ⟨sphere_subset_closedBall hq.1, hq.2⟩
  obtain ⟨E, hE, hEb⟩ := exists_band_straightening (hc.mono hsub) (hci.mono hsub)
    fun q hq => (hcn q (hsub hq)).2.2 (mem_sphere_zero_iff_norm.1 hq.1)
  have hEs : ∀ x, ‖E.symm x‖ = ‖x‖ := fun x => by rw [← hE (E.symm x), E.apply_symm_apply]
  let c₂ : Plane × ℝ → Space := fun q => E.symm (c₀ q)
  have hc₂n : ∀ q ∈ K, ‖c₂ q‖ ≤ 1 ∧ (‖c₂ q‖ = 1 ↔ ‖q.1‖ = 1) := fun q hq => by
    simp only [c₂, hEs]
    exact hcn q hq
  have hc₂o : ∃ O' : Set Space, IsOpen O' ∧
      c₂ '' (closedBall (0 : Plane) 1 ×ˢ Ioo (-1 : ℝ) 1) = O' ∩ closedBall 0 1 := by
    obtain ⟨O, hO, hcO⟩ := hco
    refine ⟨E.symm '' O, E.symm.isOpenMap _ hO, ?_⟩
    rw [show c₂ = E.symm ∘ c₀ from rfl, image_comp, hcO, image_inter E.symm.injective]
    congr 1
    ext x
    rw [E.symm.image_eq_preimage_symm, mem_preimage, mem_closedBall_zero_iff,
      mem_closedBall_zero_iff, Homeomorph.symm_symm, hE]
  have hc₂c : ContinuousOn c₂ K := E.symm.continuous.comp_continuousOn hc
  have hc₂i : InjOn c₂ K := E.symm.injective.comp_injOn hci
  obtain ⟨G, hG, hGbij, hGn, hGb, R, hR, hR2, hshell, hplane⟩ :=
    exists_shell hc₂c hc₂i hc₂n (fun u hu s hs => by
      simp only [c₂]
      rw [← hEb u hu s hs, E.symm_apply_apply]) hc₂o
  have hball : ∀ q ∈ K, c₂ q ∈ closedBall (0 : Space) 1 := fun q hq =>
    mem_closedBall_zero_iff.2 (hc₂n q hq).1
  let c₃ : Plane × ℝ → Space := fun q => G (c₂ q)
  have hc₃ : ContinuousOn c₃ K := hG.comp hc₂c hball
  have hc₃i : InjOn c₃ K := fun q hq q' hq' h =>
    hc₂i hq hq' (hGbij.injOn (hball q hq) (hball q' hq') h)
  -- a point of the inner ball beside the disc
  obtain ⟨w, hw, hwS⟩ : ∃ w : Space, ‖w‖ < 1 ∧
      ∀ p ∈ closedBall (0 : Plane) 1, c₃ (p, 0) ≠ w := by
    by_cases h : ∀ p ∈ closedBall (0 : Plane) 1, c₃ (p, 0) ≠ 0
    · exact ⟨0, by simp, h⟩
    push Not at h
    obtain ⟨p, hp, hp0⟩ := h
    have hcont : ContinuousOn (fun s : ℝ => c₃ (p, s)) (Icc (-1) 1) :=
      hc₃.comp (by fun_prop) fun s hs => ⟨hp, hs⟩
    have hnhds : ∀ᶠ s in 𝓝[Icc (-1 : ℝ) 1] 0, ‖c₃ (p, s)‖ < 1 :=
      (hcont.norm 0 (by norm_num)).eventually (gt_mem_nhds (by simp [hp0]))
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
    set s := min (r / 2) 1 with hs
    have hs0 : 0 < s := lt_min (half_pos hr) one_pos
    have hsI : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, min_le_right _ _⟩
    have hps : (p, s) ∈ K := ⟨hp, hsI⟩
    refine ⟨c₃ (p, s), hrs ⟨?_, hsI⟩, fun p' hp' he => ?_⟩
    · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hs0]
      linarith [min_le_left (r / 2) 1]
    · exact hs0.ne (congrArg Prod.snd (hc₃i (hK0 p' hp') hps he))
  obtain ⟨⟨hmmaps, hminj, hmsurj⟩, hmn⟩ := bijOn_moveCentre hw
  have hfix : ∀ x : Space, 1 ≤ ‖x‖ → moveCentre w x = x := fun x hx => by
    simp [moveCentre, max_eq_left (sub_nonpos.2 hx)]
  have hm2inj : InjOn (moveCentre w) (closedBall 0 2) := fun x _ y _ h => by
    have key : ∀ z : Space, ‖z‖ < 1 → ‖moveCentre w z‖ < 1 := fun z hz =>
      (mem_closedBall_zero_iff.1 (hmmaps (mem_closedBall_zero_iff.2 hz.le))).lt_of_ne fun h' =>
        hz.ne ((hmn z (mem_closedBall_zero_iff.2 hz.le)).1 h')
    rcases lt_or_ge ‖x‖ 1 with hx | hx <;> rcases lt_or_ge ‖y‖ 1 with hy | hy
    · exact hminj (mem_closedBall_zero_iff.2 hx.le) (mem_closedBall_zero_iff.2 hy.le) h
    · have := key x hx
      rw [h, hfix y hy] at this
      linarith
    · have := key y hy
      rw [← h, hfix x hx] at this
      linarith
    · rwa [hfix x hx, hfix y hy] at h
  obtain ⟨mi, hmic, hmil⟩ := exists_continuousOn_leftInvOn (isCompact_closedBall (0 : Space) 2)
    (continuous_moveCentre w).continuousOn hm2inj
  have hmi : ∀ y ∈ closedBall (0 : Space) 2, mi y ∈ closedBall (0 : Space) 2 ∧
      moveCentre w (mi y) = y ∧ y ∈ moveCentre w '' closedBall 0 2 := fun y hy => by
    by_cases h : ‖y‖ ≤ 1
    · obtain ⟨x, hx, rfl⟩ := hmsurj (mem_closedBall_zero_iff.2 h)
      have hx2 : x ∈ closedBall (0 : Space) 2 := closedBall_subset_closedBall one_le_two hx
      rw [hmil hx2]
      exact ⟨hx2, rfl, x, hx2, rfl⟩
    · have he := hfix y (le_of_not_ge h)
      have hmy : mi y = y := by conv_lhs => rw [← he]; exact hmil hy
      rw [hmy]
      exact ⟨hy, he, y, hy, he⟩
  have hmifix : ∀ y ∈ closedBall (0 : Space) 2, 1 ≤ ‖y‖ → mi y = y := fun y hy h => by
    conv_lhs => rw [← hfix y h]
    exact hmil hy
  have hmibig : ∀ y ∈ closedBall (0 : Space) 2, 1 ≤ ‖mi y‖ → mi y = y := fun y hy h => by
    conv_rhs => rw [← (hmi y hy).2.1, hfix _ h]
  let T : Space → Space := fun x => mi (G (E.symm x))
  have hTball : ∀ x ∈ closedBall (0 : Space) 1, E.symm x ∈ closedBall (0 : Space) 1 :=
    fun x hx => by rwa [mem_closedBall_zero_iff, hEs, ← mem_closedBall_zero_iff]
  have hTG : ∀ x ∈ closedBall (0 : Space) 1, G (E.symm x) ∈ closedBall (0 : Space) 2 :=
    fun x hx => hGbij.mapsTo (hTball x hx)
  have h3ball : ∀ q ∈ K, c₃ q ∈ closedBall (0 : Space) 2 := fun q hq => hGbij.mapsTo (hball q hq)
  -- a thin collar missing the centre
  obtain ⟨δ, hδ, hδ', hδ0⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ q ∈ K, |q.2| ≤ δ → c₃ q ≠ w := by
    have hZc : IsCompact (Prod.snd '' (K ∩ c₃ ⁻¹' {w})) :=
      (hKc.of_isClosed_subset (hc₃.preimage_isClosed_of_isClosed hKc.isClosed isClosed_singleton)
        inter_subset_left).image continuous_snd
    have h0 : (0 : ℝ) ∉ Prod.snd '' (K ∩ c₃ ⁻¹' {w}) := by
      rintro ⟨⟨p, s⟩, ⟨hq, hq0⟩, rfl⟩
      exact hwS p hq.1 hq0
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hZc.isClosed.isOpen_compl 0 h0
    refine ⟨min (r / 2) (1 / 4), lt_min (half_pos hr) (by norm_num), min_le_right _ _,
      fun q hq hs h => hrs ?_ ⟨q, ⟨hq, h⟩, rfl⟩⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith [min_le_left (r / 2) (1 / 4 : ℝ)]
  let C : Plane × ℝ → Space := fun q => mi (c₃ (q.1, δ * q.2))
  have hscale : ∀ q ∈ K, (q.1, δ * q.2) ∈ K ∧ |δ * q.2| ≤ δ := fun q hq => by
    have h : |δ * q.2| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (abs_le.2 ⟨hq.2.1, hq.2.2⟩)
    exact ⟨⟨hq.1, by constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]⟩, h⟩
  have hmicl : ContinuousOn mi (closedBall 0 2) := hmic.mono fun y hy => (hmi y hy).2.2
  refine ⟨T, hmicl.comp (hG.comp E.symm.continuous.continuousOn hTball) hTG,
    fun x hx y hy h => E.symm.injective (hGbij.injOn (hTball x hx) (hTball y hy) ?_),
    fun y hy => ?_, fun x hx h => ?_, δ, R, hδ, hδ', hR, hR2, C,
    hmicl.comp (hc₃.comp (by fun_prop) fun q hq => (hscale q hq).1)
      fun q hq => h3ball _ (hscale q hq).1,
    fun q hq q' hq' h => ?_, fun q hq => ?_, fun u hu s hs => ?_, fun p hp => ?_,
    fun p hp hRp => ?_, fun v h1 h2 => ?_⟩
  · rw [← (hmi _ (hTG x hx)).2.1, ← (hmi _ (hTG y hy)).2.1]
    exact congrArg (moveCentre w) h
  · have hy' : moveCentre w y ∈ closedBall (0 : Space) 2 := by
      by_cases h : ‖y‖ ≤ 1
      · exact closedBall_subset_closedBall one_le_two (hmmaps (mem_closedBall_zero_iff.2 h))
      · rwa [hfix y (le_of_not_ge h)]
    obtain ⟨z, hz, hzy⟩ := hGbij.surjOn hy'
    refine ⟨E z, by rwa [mem_closedBall_zero_iff, hE, ← mem_closedBall_zero_iff], ?_⟩
    simp only [T, E.symm_apply_apply, hzy]
    exact hmil hy
  · rw [← hEs, ← hGn _ (hTball x hx)]
    simp only [T] at h
    rwa [hmibig _ (hTG x hx) (by rw [h]; norm_num)] at h
  · have hk := hc₃i (hscale q hq).1 (hscale q' hq').1 (by
      rw [← (hmi _ (h3ball _ (hscale q hq).1)).2.1, ← (hmi _ (h3ball _ (hscale q' hq').1)).2.1]
      exact congrArg (moveCentre w) h)
    exact Prod.ext (Prod.mk.inj hk).1 (mul_left_cancel₀ hδ.ne' (Prod.mk.inj hk).2)
  · obtain ⟨h1, h2, -⟩ := hmi _ (h3ball _ (hscale q hq).1)
    refine ⟨fun h => hδ0 _ (hscale q hq).1 (hscale q hq).2 ?_, mem_closedBall_zero_iff.1 h1,
      fun h => ?_⟩
    · rw [← h2, show mi (c₃ (q.1, δ * q.2)) = 0 from h]
      simp [moveCentre]
    · simp only [C] at h
      rw [hmibig _ (h3ball _ (hscale q hq).1) (by rw [h]; norm_num)] at h
      exact (hc₂n _ (hscale q hq).1).2.1 ((hGn _ (hball _ (hscale q hq).1)).1 h)
  · have hδs : |δ * s| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hδ]
      exact (mul_le_of_le_one_right hδ.le hs).trans hδ'
    have h2 : ‖(2 : ℝ) • band u (δ * s)‖ = 2 := by
      rw [norm_smul, norm_band (by linarith), hu, Real.norm_two, mul_one]
    have he : c₃ (u, δ * s) = (2 : ℝ) • band u (δ * s) := by
      rw [two_smul ℝ]
      exact (hGb u hu _ hδs).trans (two_nsmul _)
    simp only [C, he]
    exact hmifix _ (mem_closedBall_zero_iff.2 h2.le) (h2.symm ▸ one_le_two)
  · simp only [C, T, c₃, c₂, mul_zero]
  · have hb := h3ball _ (hK0 p hp)
    simp only [C, mul_zero] at hRp ⊢
    have hmieq := hmibig _ hb (hR.trans hRp)
    rw [hmieq] at hRp ⊢
    exact hshell p hp hRp
  · obtain ⟨p, hp, hpv⟩ := hplane v h1 h2
    have hn : ‖pt v 0‖ = ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_pt_sq]
      ring
    refine ⟨p, hp, ?_⟩
    simp only [C, mul_zero]
    rw [show c₃ (p, 0) = pt v 0 from hpv]
    exact hmifix _ (mem_closedBall_zero_iff.2 (hn.trans_le h2)) (hn.symm ▸ hR.trans h1)

/-- A map of the cylinder onto one side of the disc that is the inverted disc on the bottom and
goes to the cap on the top and on the side. -/
theorem exists_cylinder_map {C : Plane × ℝ → Space} {δ ε : ℝ} {κ : Space → Space}
    (hC : ContinuousOn C (closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hCi : InjOn C (closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hC0 : ∀ q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1,
      C q ≠ 0 ∧ ‖C q‖ ≤ 2 ∧ (‖C q‖ = 2 → ‖q.1‖ = 1))
    (hCb : ∀ u : Plane, ‖u‖ = 1 → ∀ s : ℝ, |s| ≤ 1 → C (u, s) = (2 : ℝ) • band u (δ * s))
    (hε : ε = 1 ∨ ε = -1) (hκ : ContinuousOn κ (closedBall 0 1))
    (hκi : InjOn κ (closedBall 0 1)) (hκn : ∀ x ∈ closedBall (0 : Space) 1, 1 / 2 ≤ ‖κ x‖)
    (hκs : κ '' sphere 0 1 = (fun p => invert (C (p, 0))) '' closedBall (0 : Plane) 1 ∪ cap ε) :
    ∃ P : Plane × ℝ → Space, ContinuousOn P (closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn P (closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖P q‖) ∧
      (∀ p ∈ closedBall (0 : Plane) 1, P (p, 0) = invert (C (p, 0))) ∧
      ∀ q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) 1, q.2 = 1 ∨ ‖q.1‖ = 1 →
        ‖P q‖ = 1 / 2 := by
  classical
  have hK0 : ∀ p ∈ closedBall (0 : Plane) 1,
      (p, (0 : ℝ)) ∈ closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun p hp => ⟨hp, by norm_num, by norm_num⟩
  obtain ⟨κi, hκic, hκil⟩ :=
    exists_continuousOn_leftInvOn (isCompact_closedBall (0 : Space) 1) hκ hκi
  let Z := planeProdLine '' (closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) 1)
  have hZc : IsCompact Z := ((isCompact_closedBall _ _).prod isCompact_Icc).image
    planeProdLine.continuous
  have hZv : Convex ℝ Z := by
    rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩ _ ⟨⟨v', t'⟩, ⟨hv', ht'⟩, rfl⟩ a a' ha ha' haa
    refine ⟨(a • v + a' • v', a * t + a' * t'),
      ⟨convex_closedBall _ _ hv hv' ha ha' haa, convex_Icc _ _ ht ht' ha ha' haa⟩, ?_⟩
    ext i
    fin_cases i <;> simp [planeProdLine]
  have hZint : (interior Z).Nonempty := by
    rw [← planeProdLine.image_interior, interior_prod_eq, interior_Icc, interior_closedBall _
      one_ne_zero]
    exact ⟨_, mem_image_of_mem _ (show ((0 : Plane), (1 / 2 : ℝ)) ∈ _ from
      ⟨mem_ball_self one_pos, by norm_num, by norm_num⟩)⟩
  obtain ⟨χ, hχ⟩ := exists_homeomorph_closedBall_of_convex hZv hZc.isClosed hZint hZc.isBounded
  let side : Space → Space := fun y =>
    pt ((1 / 2 * (1 - height y / 2)) • flat y)
      (ε / 2 * √(1 - ‖(1 - height y / 2) • flat y‖ ^ 2))
  let f : Space → Space := fun y =>
    if height y = 0 then invert (C (flat y, 0)) else side y
  have hedge : ∀ y : Space, ‖flat y‖ = 1 → height y = 0 → invert (C (flat y, 0)) = side y := by
    intro y h1 h0
    rw [hCb _ h1 0 (by norm_num), mul_zero, invert_smul_band h1 (by norm_num), band_zero_right,
      smul_pt]
    simp [side, h0, h1]
  have hsideNorm : ∀ y : Space, ‖flat y‖ ≤ 1 → height y ∈ Icc (0 : ℝ) 1 →
      ‖(1 - height y / 2) • flat y‖ ≤ 1 ∧ ‖side y‖ = 1 / 2 ∧ side y ∈ cap ε := fun y hy ht => by
    have hm : ‖(1 - height y / 2) • flat y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
      nlinarith [norm_nonneg (flat y), ht.1]
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hn : ‖side y‖ = 1 / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
      simp only [side]
      rw [norm_pt_sq, mul_smul, norm_smul, mul_pow, mul_pow, div_pow, hε2,
        Real.sq_sqrt (by nlinarith [norm_nonneg ((1 - height y / 2) • flat y)])]
      norm_num
      ring
    refine ⟨hm, hn, hn, ?_⟩
    simp only [side, height_pt]
    rw [← mul_assoc, ← mul_div_assoc, ← sq, hε2]
    positivity
  have hfr : ∀ z : closedBall (0 : Space) 1, ‖(z : Space)‖ = 1 →
      (‖flat (χ.symm z : Space)‖ ≤ 1 ∧ height (χ.symm z : Space) = 0 ∨
        ‖flat (χ.symm z : Space)‖ ≤ 1 ∧ height (χ.symm z : Space) ∈ Icc (0 : ℝ) 1 ∧
          (height (χ.symm z : Space) = 1 ∨ ‖flat (χ.symm z : Space)‖ = 1)) := fun z hz => by
    have := (hχ (χ.symm z)).1 (by rw [χ.apply_symm_apply]; exact hz)
    rw [frontier_cylinder] at this
    rcases this with ⟨h1, h0 | h0⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h0⟩
    · exact Or.inr ⟨h1, by simp [h0], Or.inl h0⟩
    · exact Or.inr ⟨h1.le, h2, Or.inr h1⟩
  let ρ₀ : Space → Space := fun z =>
    if h : z ∈ closedBall (0 : Space) 1 then f (χ.symm ⟨z, h⟩ : Space) else 0
  have hρ₀ : ∀ z (h : z ∈ closedBall (0 : Space) 1), ρ₀ z = f (χ.symm ⟨z, h⟩ : Space) :=
    fun z h => dif_pos h
  have hfimg : ∀ z ∈ sphere (0 : Space) 1, ρ₀ z ∈ κ '' sphere 0 1 := fun z hz => by
    rw [hρ₀ z (sphere_subset_closedBall hz), hκs]
    rcases hfr ⟨z, sphere_subset_closedBall hz⟩ (mem_sphere_zero_iff_norm.1 hz) with
      ⟨h1, h0⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨_, mem_closedBall_zero_iff.2 h1, (if_pos h0).symm⟩
    · simp only [f]
      split_ifs with h0
      · exact Or.inl ⟨_, mem_closedBall_zero_iff.2 h1, rfl⟩
      · exact Or.inr (hsideNorm _ h1 h2).2.2
  have hρc : ContinuousOn ρ₀ (sphere 0 1) := by
    let P₀ : Set Space := {y | ‖flat y‖ ≤ 1 ∧ height y = 0}
    let P₁ : Set Space := {y | ‖flat y‖ ≤ 1 ∧ height y ∈ Icc (0 : ℝ) 1 ∧
      (height y = 1 ∨ ‖flat y‖ = 1)}
    have hfc : ContinuousOn f (P₀ ∪ P₁) := by
      refine ContinuousOn.union_of_isClosed ?_ ?_
        ((isClosed_le continuous_flat.norm continuous_const).inter
          (isClosed_eq continuous_height continuous_const))
        ((isClosed_le continuous_flat.norm continuous_const).inter
          ((isClosed_Icc.preimage continuous_height).inter
            ((isClosed_eq continuous_height continuous_const).union
              (isClosed_eq continuous_flat.norm continuous_const))))
      · refine ContinuousOn.congr ?_ fun y hy => if_pos hy.2
        exact continuousOn_invert.comp (hC.comp (by fun_prop) fun y hy =>
          hK0 _ (mem_closedBall_zero_iff.2 hy.1)) fun y hy =>
            (hC0 _ (hK0 _ (mem_closedBall_zero_iff.2 hy.1))).1
      · refine ContinuousOn.congr (f := side) (Continuous.continuousOn (by fun_prop)) fun y hy => ?_
        simp only [f]
        split_ifs with h0
        · exact hedge y (hy.2.2.resolve_left (by rw [h0]; exact zero_ne_one)) h0
        · rfl
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hfc.comp_continuous (continuous_subtype_val.comp (χ.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val fun z : sphere (0 : Space) 1 =>
        sphere_subset_closedBall z.2))) fun z => hfr _ (mem_sphere_zero_iff_norm.1 z.2)).congr
      fun z => (hρ₀ z _).symm
  have hρi : InjOn ρ₀ (sphere 0 1) := by
    intro z hz z' hz' h
    rw [hρ₀ z (sphere_subset_closedBall hz), hρ₀ z' (sphere_subset_closedBall hz')] at h
    set y := (χ.symm ⟨z, sphere_subset_closedBall hz⟩ : Space) with hy
    set y' := (χ.symm ⟨z', sphere_subset_closedBall hz'⟩ : Space) with hy'
    suffices y = y' by
      exact congrArg Subtype.val (χ.symm.injective (Subtype.ext this))
    have hd := hfr ⟨z, sphere_subset_closedBall hz⟩ (mem_sphere_zero_iff_norm.1 hz)
    have hd' := hfr ⟨z', sphere_subset_closedBall hz'⟩ (mem_sphere_zero_iff_norm.1 hz')
    rw [← hy] at hd
    rw [← hy'] at hd'
    -- on the side and the top the two coordinates are recovered from the flat part
    have hrec : ∀ u u' : Space,
        (‖flat u‖ ≤ 1 ∧ height u ∈ Icc (0 : ℝ) 1 ∧ (height u = 1 ∨ ‖flat u‖ = 1)) →
        (‖flat u'‖ ≤ 1 ∧ height u' ∈ Icc (0 : ℝ) 1 ∧ (height u' = 1 ∨ ‖flat u'‖ = 1)) →
        side u = side u' → u = u' := by
      rintro u u' ⟨hu, hut, hu1⟩ ⟨hu', hut', hu1'⟩ he
      have e1 := (pt_inj.1 he).1
      rw [mul_smul, mul_smul] at e1
      replace e1 := smul_right_injective Plane (by norm_num : (1 / 2 : ℝ) ≠ 0) e1
      have hn := congrArg norm e1
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hut.2]),
        Real.norm_of_nonneg (by linarith [hut'.2])] at hn
      have ht : height u = height u' := by
        rcases hu1 with h1 | h1 <;> rcases hu1' with h2 | h2
        · rw [h1, h2]
        · rw [h1, h2, mul_one] at hn
          linarith [hu, hut'.2]
        · rw [h1, h2, mul_one] at hn
          linarith [hu', hut.2]
        · rw [h1, h2, mul_one, mul_one] at hn
          linarith
      rw [ht] at e1
      rw [← pt_flat_height u, smul_right_injective Plane
        (by linarith [hut'.2] : (1 - height u' / 2) ≠ 0) e1, ht, pt_flat_height]
    have hbottom : ∀ u u' : Space, ‖flat u‖ ≤ 1 → height u = 0 →
        ‖flat u'‖ ≤ 1 → height u' ≠ 0 →
        (‖flat u'‖ ≤ 1 ∧ height u' ∈ Icc (0 : ℝ) 1 ∧ (height u' = 1 ∨ ‖flat u'‖ = 1)) →
        invert (C (flat u, 0)) ≠ side u' := fun u u' hu h0 hu' h0' hd' he => by
      have hn := congrArg norm he
      rw [norm_invert, (hsideNorm u' hu' hd'.2.1).2.1, one_div, inv_inj] at hn
      have h1 : ‖flat u‖ = 1 := (hC0 _ (hK0 _ (mem_closedBall_zero_iff.2 hu))).2.2 hn
      rw [hedge u h1 h0] at he
      refine h0' ?_
      rw [← hrec u u' ⟨hu, by simp [h0], Or.inr h1⟩ hd' he, h0]
    simp only [f] at h
    have hside' : ∀ {u : Space}, (‖flat u‖ ≤ 1 ∧ height u = 0 ∨ ‖flat u‖ ≤ 1 ∧
        height u ∈ Icc (0 : ℝ) 1 ∧ (height u = 1 ∨ ‖flat u‖ = 1)) → height u ≠ 0 →
        ‖flat u‖ ≤ 1 ∧ height u ∈ Icc (0 : ℝ) 1 ∧ (height u = 1 ∨ ‖flat u‖ = 1) :=
      fun hd h0 => hd.resolve_left fun h' => h0 h'.2
    by_cases h0 : height y = 0 <;> by_cases h0' : height y' = 0
    · rw [if_pos h0, if_pos h0'] at h
      have hle : ‖flat y‖ ≤ 1 := hd.elim And.left And.left
      have hle' : ‖flat y'‖ ≤ 1 := hd'.elim And.left And.left
      have hC' := congrArg invert h
      rw [invert_invert, invert_invert] at hC'
      have := hCi (hK0 _ (mem_closedBall_zero_iff.2 hle))
        (hK0 _ (mem_closedBall_zero_iff.2 hle')) hC'
      rw [← pt_flat_height y, (Prod.mk.inj this).1, h0, ← h0', pt_flat_height]
    · rw [if_pos h0, if_neg h0'] at h
      exact absurd h (hbottom y y' (hd.elim And.left And.left) h0
        (hd'.elim And.left And.left) h0' (hside' hd' h0'))
    · rw [if_neg h0, if_pos h0'] at h
      exact absurd h.symm (hbottom y' y (hd'.elim And.left And.left) h0'
        (hd.elim And.left And.left) h0 (hside' hd h0))
    · rw [if_neg h0, if_neg h0'] at h
      exact hrec y y' (hside' hd h0) (hside' hd' h0') h
  obtain ⟨Φ, hΦn, hΦ⟩ := exists_homeomorph_of_injOn_sphere (f := κi ∘ ρ₀)
    (hκic.comp hρc fun z hz => image_mono sphere_subset_closedBall (hfimg z hz))
    (fun z hz z' hz' h => hρi hz hz' (by
      obtain ⟨a, ha, hae⟩ := hfimg z hz
      obtain ⟨a', ha', hae'⟩ := hfimg z' hz'
      rw [comp_apply, comp_apply, ← hae, ← hae', hκil (sphere_subset_closedBall ha),
        hκil (sphere_subset_closedBall ha')] at h
      rw [← hae, ← hae', h]))
    (fun z hz => by
      obtain ⟨a, ha, hae⟩ := hfimg z (mem_sphere_zero_iff_norm.2 hz)
      rw [comp_apply, ← hae, hκil (sphere_subset_closedBall ha)]
      exact mem_sphere_zero_iff_norm.1 ha)
  have hΦκ : ∀ z ∈ sphere (0 : Space) 1, κ (Φ z) = ρ₀ z := fun z hz => by
    obtain ⟨a, ha, hae⟩ := hfimg z hz
    rw [hΦ z (mem_sphere_zero_iff_norm.1 hz), comp_apply, ← hae,
      hκil (sphere_subset_closedBall ha)]
  have hcyl : ∀ q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) 1, pt q.1 q.2 ∈ Z := fun q hq =>
    ⟨q, hq, rfl⟩
  let P : Plane × ℝ → Space := fun q =>
    if h : q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) 1 then κ (Φ (χ ⟨_, hcyl q h⟩ : Space))
    else 0
  have hP : ∀ q (h : q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) 1),
      P q = κ (Φ (χ ⟨_, hcyl q h⟩ : Space)) := fun q h => dif_pos h
  have hball : ∀ w : closedBall (0 : Space) 1, Φ (w : Space) ∈ closedBall (0 : Space) 1 :=
    fun w => by
      rw [mem_closedBall_zero_iff, hΦn]
      exact mem_closedBall_zero_iff.1 w.2
  have hends : ∀ q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) 1,
      q.2 = 0 ∨ q.2 = 1 ∨ ‖q.1‖ = 1 → P q = f (pt q.1 q.2) := fun q hq ht => by
    have hsph : ‖(χ ⟨_, hcyl q hq⟩ : Space)‖ = 1 := by
      rw [hχ, frontier_cylinder]
      simp only [mem_ofPred_eq, flat_pt, height_pt]
      rcases ht with ht | ht | ht
      · exact Or.inl ⟨mem_closedBall_zero_iff.1 hq.1, Or.inl ht⟩
      · exact Or.inl ⟨mem_closedBall_zero_iff.1 hq.1, Or.inr ht⟩
      · exact Or.inr ⟨ht, hq.2⟩
    rw [hP q hq, hΦκ _ (mem_sphere_zero_iff_norm.2 hsph), hρ₀ _ (χ _).2]
    simp
  refine ⟨P, ?_, fun q hq q' hq' h => ?_, fun q hq => ?_, fun p hp => ?_, fun q hq ht => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hκ.comp_continuous (Φ.continuous.comp (continuous_subtype_val.comp
      (χ.continuous.comp (Continuous.subtype_mk
        (f := fun q : (closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) 1 : Set _) => pt q.1.1 q.1.2) ?_
        fun q => hcyl q.1 q.2)))) fun q => hball _).congr fun q => (hP q q.2).symm
    fun_prop
  · rw [hP q hq, hP q' hq'] at h
    have := congrArg Subtype.val
      (χ.injective (Subtype.ext (Φ.injective (hκi (hball _) (hball _) h))))
    obtain ⟨e1, e2⟩ := pt_inj.1 this
    exact Prod.ext e1 e2
  · rw [hP q hq]
    exact hκn _ (hball _)
  · rw [hends (p, 0) ⟨hp, by norm_num⟩ (Or.inl rfl)]
    simp [f]
  · have hle := mem_closedBall_zero_iff.1 hq.1
    have hs := (hsideNorm (pt q.1 q.2) (by simpa using hle) (by simpa using hq.2)).2.1
    rw [hends q hq (Or.inr ht)]
    simp only [f]
    split_ifs with h0
    · rw [height_pt] at h0
      have ht1 : ‖q.1‖ = 1 := ht.resolve_left (by rw [h0]; exact zero_ne_one)
      rw [hedge _ (by simpa using ht1) (by simpa using h0)]
      exact hs
    · exact hs

end DiscInBall

/-- A two-sided closed disc in the closed 3-ball is boundary parallel. -/
theorem isBoundaryParallel_of_disc {S : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (e : S ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (hside : IsTwoSided S) :
    IsBoundaryParallel S := by
  obtain ⟨C₀, hC₀, hC₀i, hC₀n, hC₀e, hC₀O⟩ := exists_collar e hside
  obtain ⟨T, hT, hTi, hTs, hTn, δ, R, hδ, hδ', hR, hR', C, hC, hCi, hC0, hCb, hCT, hshell,
    hplane⟩ := exists_straightening hC₀ hC₀i hC₀n hC₀O
  obtain ⟨ε, hε, κ, hκ, hκi, hκn, hκs⟩ :=
    exists_side_ball hδ hδ' hR hR' hC hCi hC0 hCb hshell hplane
  obtain ⟨P, hP, hPi, hPn, hP0, hPb⟩ := exists_cylinder_map hC hCi hC0 hCb hε hκ hκi hκn hκs
  obtain ⟨Ti, hTic, hTil⟩ := exists_continuousOn_leftInvOn (isCompact_closedBall (0 : Space) 1)
    hT hTi
  let coord : S × I → Plane × ℝ := fun q => ((e q.1 : Plane), (q.2 : ℝ))
  have hcoord : ∀ q, coord q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun q => ⟨(e q.1).2, q.2.2⟩
  have hQ : ∀ q, invert (P (coord q)) ∈ T '' closedBall 0 1 := fun q => hTs (by
    rw [mem_closedBall_zero_iff, norm_invert]
    have := hPn _ (hcoord q)
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith)
  have hTi' : ∀ y ∈ T '' closedBall (0 : Space) 1,
      Ti y ∈ closedBall (0 : Space) 1 ∧ T (Ti y) = y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hTil hx]
    exact ⟨hx, rfl⟩
  let h : S × I → closedBall (0 : Space) 1 := fun q =>
    ⟨Ti (invert (P (coord q))), (hTi' _ (hQ q)).1⟩
  have hh : Continuous h := by
    refine Continuous.subtype_mk (hTic.comp_continuous (continuousOn_invert.comp_continuous
      (hP.comp_continuous (by fun_prop) hcoord) fun q h0 => ?_) hQ) _
    have := hPn _ (hcoord q)
    rw [show P (coord q) = 0 from h0, norm_zero] at this
    norm_num at this
  have hhi : Injective h := fun q q' hqq => by
    have h1 := congrArg T (congrArg Subtype.val hqq)
    simp only [h, (hTi' _ (hQ q)).2, (hTi' _ (hQ q')).2] at h1
    have h2 := congrArg invert h1
    rw [invert_invert, invert_invert] at h2
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hPi (hcoord q) (hcoord q') h2)
    exact Prod.ext (e.injective (Subtype.ext e1)) (Subtype.ext e2)
  have hzero : ∀ x : S, h (x, 0) = (x : closedBall (0 : Space) 1) := fun x => by
    refine Subtype.ext (hTi (h (x, 0)).2 x.1.2 ?_)
    simp only [h, coord, Icc.coe_zero]
    rw [hP0 _ (e x).2, invert_invert, hCT _ (e x).2, hC₀e x, hTil x.1.2]
  have hbdy : ∀ (x : S) (t : I), ((t : ℝ) = 1 ∨ ‖(e x : Plane)‖ = 1) →
      h (x, t) ∈ manifoldBoundary 3 (closedBall (0 : Space) 1) := fun x t ht => by
    rw [mem_manifoldBoundary_closedBall_iff]
    refine hTn _ (h (x, t)).2 ?_
    simp only [h, (hTi' _ (hQ (x, t))).2]
    rw [norm_invert, hPb _ (hcoord (x, t)) ht]
    norm_num
  have : CompactSpace S := e.symm.compactSpace
  refine ⟨h, (hh.isClosedEmbedding hhi), hzero, fun x => hbdy x 1 (Or.inl Icc.coe_one),
    fun x hx t => hbdy x t (Or.inr ?_)⟩
  rw [← mem_manifoldBoundary_closedBall_iff]
  exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff e.toOpenPartialHomeomorph (mem_univ x)).1 hx

end Canon
