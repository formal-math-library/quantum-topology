/-
The half-twist number of bands which turn about fixed cores.
-/
import Canon.Lemmas.Analysis.AxisIndex
import Canon.Lemmas.Skein.Fibred.TwistInvariance

/-!
# Bands turning about fixed cores

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface, and let a family of
annuli and Möbius bands turn about fixed cores with immersed shadows.  Their vertical points move,
are born and die, but the signed number of them does not change.

Near a parameter `s` of a core the twist function and the vertical component of the bands form a
family of paths in the punctured plane, and the vertical points are their crossings of an axis.  So
the number of vertical points between two parameters changes by the difference of the numbers of
times the band passes the vertical direction at these parameters (`IsTurning.finsum_sub_eq`).  The
latter do not depend on the fibre chart, since the cores stand still, and for annuli and Möbius
bands they agree at parameters which differ by a period.

## Main definitions

* `Skein.Fibred.IsImmersedBands`, `Skein.Fibred.IsClosedBand`: bands immersed along their cores;
  annuli and Möbius bands.
* `Skein.Fibred.IsTurning`, `Skein.Fibred.IsTimeIndex`: families of bands turning about fixed cores,
  and how often they pass the vertical direction.
* `Skein.Fibred.HasHalfTwists`: the number of half twists of annuli and Möbius bands.

## Main results

* `Skein.Fibred.IsTurning.finsum_sub_eq`: the change of the number of vertical points between two
  parameters.
* `Skein.Fibred.HasHalfTwists.eq_add`: the change of the number of half twists.
* `Skein.Fibred.HasHalfTwists.unique`: **the number of half twists is well defined**.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}

/-- An additive function of the intervals with ends in a dense set vanishes if it vanishes on small
intervals. -/
theorem eq_zero_of_additive_of_dense {Δ : ℝ → ℝ → ℤ} {A : Set ℝ} (hA : Dense A)
    (hadd : ∀ x y z, x ≤ y → y ≤ z → Δ x z = Δ x y + Δ y z)
    (hloc : ∀ s, ∃ ε > 0, ∀ x ∈ A, ∀ y ∈ A, s - ε < x → x ≤ y → y < s + ε → Δ x y = 0)
    {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≤ y) : Δ x y = 0 := by
  set f : ℝ → ℤ := fun z => if 0 ≤ z then Δ 0 z else -Δ z 0 with hf
  have hsub : ∀ x y, x ≤ y → Δ x y = f y - f x := fun x y hxy => by
    simp only [hf]
    split_ifs with h1 h2 h2
    · rw [hadd 0 x y h2 hxy]; ring
    · rw [hadd x 0 y (not_le.1 h2).le h1]; ring
    · exact absurd (h2.trans hxy) h1
    · rw [hadd x y 0 hxy (not_le.1 h1).le]; ring
  have hne : ∀ z, (𝓝[A] z).NeBot := fun z => mem_closure_iff_nhdsWithin_neBot.1 (hA z)
  have key := PreconnectedSpace.induction₂'
    (fun z w => ∃ c, (∀ᶠ z' in 𝓝[A] z, f z' = c) ∧ ∀ᶠ w' in 𝓝[A] w, f w' = c) (fun z => by
      obtain ⟨ε, hε, h⟩ := hloc z
      have hb : Metric.ball z ε ∈ 𝓝 z := Metric.ball_mem_nhds z hε
      obtain ⟨a, haA, ha⟩ : ∃ a ∈ A, a ∈ Metric.ball z ε := by
        obtain ⟨a, ha, haA⟩ := hA.inter_open_nonempty _ Metric.isOpen_ball ⟨z, mem_of_mem_nhds hb⟩
        exact ⟨a, haA, ha⟩
      have hc : ∀ b ∈ Metric.ball z ε, b ∈ A → f b = f a := fun b hb hbA => by
        rw [Real.ball_eq_Ioo] at ha hb
        rcases le_total a b with hab | hab
        · have := h a haA b hbA ha.1 hab hb.2
          rw [hsub a b hab] at this
          omega
        · have := h b hbA a haA hb.1 hab ha.2
          rw [hsub b a hab] at this
          omega
      have hev : ∀ w ∈ Metric.ball z ε, ∀ᶠ w' in 𝓝[A] w, f w' = f a := fun w hw => by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hw),
          self_mem_nhdsWithin] with b hb hbA using hc b hb hbA
      filter_upwards [hb] with w hw
      have hz := hev z (mem_of_mem_nhds hb)
      exact ⟨⟨f a, hz, hev w hw⟩, f a, hev w hw, hz⟩)
    ⟨fun z w v ⟨c, h1, h2⟩ ⟨c', h3, h4⟩ => by
      obtain ⟨w', h5, h6⟩ := (h2.and h3).exists
      exact ⟨c, h1, h5 ▸ h6 ▸ h4⟩⟩ x y
  obtain ⟨c, h1, h2⟩ := key
  rw [hsub x y hxy, h1.self_of_nhdsWithin hx, h2.self_of_nhdsWithin hy, sub_self]

/-- **The twist data of all bands through a point in two fibre charts.** -/
theorem IsFibreChart.exists_twist_transition_point (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {x : M} (hx : x ∈ range ψ) (hx' : x ∈ range ψ') :
    ∃ a l : ℝ, 0 < a * l ∧ ∀ (g : Fin n → ℝ × ℝ → M) (i : Fin n) (s : ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) → g i (s, 0) = x →
      twistDet p e' g i s = a * twistDet p e g i s ∧
        (twistDet p e g i s = 0 → deriv (fun s => e (p (g i (s, 0)))) s ≠ 0 →
          twistLift p e' ψ' g i s = l * twistLift p e ψ g i s) := by
  have hq : ψ (fibreInv ψ x) ∈ range ψ' := by rwa [h.apply_fibreInv hx]
  have hpos := h.planeDet_mul_fderiv_transition_pos h' hq
  refine ⟨_, _, hpos, fun g i s hg hgx => ?_⟩
  subst hgx
  rw [h'.twistDet_eq hg i hx', h.twistDet_eq hg i hx, h'.twistLift_eq hg i hx',
    h.twistLift_eq hg i hx, h.fderiv_fibreInv_comp_eq h' (hg i) hx hx']
  refine ⟨planeDet_shadowL_apply_of_shadowL_vertical_eq_zero
    (h.shadowL_fderiv_transition_vertical h' hq) _ _, fun h0 hne => ?_⟩
  have h1 : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  rw [(h.deriv_comp_curve (hg i) h1 hx).1] at hne
  exact lift_apply_of_shadowL_vertical_eq_zero (h.shadowL_fderiv_transition_vertical h' hq)
    (left_ne_zero_of_mul hpos.ne') h0 hne

/-! ### Immersed bands -/

/-- The maps `g i` are bands immersed along their cores, which lie in the interior and have immersed
shadows. -/
structure IsImmersedBands (o : Manifold.Orientation I M) (p : M → F) (g : Fin n → ℝ × ℝ → M) :
    Prop where
  contMDiff (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)
  injective (i : Fin n) (s : ℝ) : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0))
  isInteriorPoint (i : Fin n) (s : ℝ) : I.IsInteriorPoint (g i (s, 0))
  shadow (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (h : IsFibreChart o p e ψ) (i : Fin n) (s : ℝ)
    (hs : p (g i (s, 0)) ∈ e.source) : deriv (fun s => e (p (g i (s, 0)))) s ≠ 0

/-- The vertical points of the bands `g i` are simple. -/
def HasSimpleVertical (o : Manifold.Orientation I M) (p : M → F) (g : Fin n → ℝ × ℝ → M) : Prop :=
  ∀ e ψ, IsFibreChart o p e ψ → ∀ i s, p (g i (s, 0)) ∈ e.source → twistDet p e g i s = 0 →
    deriv (twistDet p e g i) s ≠ 0

/-- The function `τ` gives the signs of the vertical points of the bands `g i`. -/
def IsVerticalSign (o : Manifold.Orientation I M) (p : M → F) (g : Fin n → ℝ × ℝ → M)
    (τ : Fin n → ℝ → ℤ) : Prop :=
  ∀ i s, IsVerticalAt o p g i s → ∀ e ψ, IsFibreChart o p e ψ → p (g i (s, 0)) ∈ e.source →
    τ i s = twistSign p e ψ g i s

/-- The `i`-th band is an annulus or a Möbius band. -/
def IsClosedBand (g : Fin n → ℝ × ℝ → M) (i : Fin n) : Prop :=
  (∀ s t, g i (s + 1, t) = g i (s, t)) ∨ ∀ s t, g i (s + 1, t) = g i (s, -t)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- If the parameter of a band is shifted by `1`, the twist function and the vertical component are
shifted; if also the transverse parameter is reversed, they change sign. -/
theorem exists_twist_add_one {g g' : Fin n → ℝ × ℝ → M} {i : Fin n}
    (hg : (∀ s t, g i (s + 1, t) = g' i (s, t)) ∨ ∀ s t, g i (s + 1, t) = g' i (s, -t))
    (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s,
      twistDet p e g i (s + 1) = ε * twistDet p e g' i s ∧
        twistLift p e ψ g i (s + 1) = ε * twistLift p e ψ g' i s := by
  have h0 : ∀ s, g i (s + 1, 0) = g' i (s, 0) := fun s =>
    hg.elim (fun h => h s 0) fun h => by simpa using h s 0
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : M → V) (s : ℝ),
      deriv (fun s => f (g i (s, 0))) (s + 1) = deriv (fun s => f (g' i (s, 0))) s := fun f s => by
    rw [← deriv_comp_add_const]
    simp only [h0]
  rcases hg with h | h
  · refine ⟨1, Or.inl rfl, fun s => ?_⟩
    simp only [twistDet, twistLift, h, one_mul, hd (fun x => e (p x)),
      hd (fun x => chartHeight ψ x), and_self]
  · refine ⟨-1, Or.inr rfl, fun s => ?_⟩
    have h1 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : M → V),
        deriv (fun t => f (g i (s + 1, t))) 0 = -deriv (fun t => f (g' i (s, t))) 0 := fun f => by
      simp only [h]
      rw [deriv_comp_neg (fun t => f (g' i (s, t))), neg_zero]
    simp only [twistDet, twistLift, h1 (fun x => e (p x)), h1 (fun x => chartHeight ψ x),
      hd (fun x => e (p x)), hd (fun x => chartHeight ψ x)]
    constructor
    · simp [planeDet]
      ring
    · rw [inner_neg_left]
      ring

/-- Being vertical has period `1` along the core. -/
theorem IsClosedBand.isVerticalAt_add_one {g : Fin n → ℝ × ℝ → M} {i : Fin n}
    (hc : IsClosedBand g i) (s : ℝ) : IsVerticalAt o p g i (s + 1) ↔ IsVerticalAt o p g i s := by
  refine exists₂_congr fun e ψ => ?_
  obtain ⟨ε, hε, h⟩ := exists_twist_add_one hc p e ψ
  have h0 : g i (s + 1, 0) = g i (s, 0) :=
    hc.elim (fun h => h s 0) fun h => by simpa using h s 0
  rw [h0, (h s).1, mul_eq_zero, or_iff_right (by rcases hε with rfl | rfl <;> norm_num)]

namespace IsImmersedBands

variable {g : Fin n → ℝ × ℝ → M}

/-- Near every parameter of a core there is at most one simple vertical point. -/
theorem exists_mem_nhds_forall_isVerticalAt_eq (hp : IsFibred o p) (hg : IsImmersedBands o p g)
    (hs : HasSimpleVertical o p g) (i : Fin n) (s₀ : ℝ) :
    ∃ N ∈ 𝓝 s₀, ∀ s ∈ N, IsVerticalAt o p g i s → s = s₀ := by
  obtain ⟨e, ψ, h, hsrc⟩ := hp (g i (s₀, 0)) (hg.isInteriorPoint i s₀)
  have hr : g i (s₀, 0) ∈ range ψ := h.mem_range _ (hg.isInteriorPoint i s₀) hsrc
  have hcont : ContinuousAt (fun s : ℝ => g i (s, 0)) s₀ :=
    (hg.contMDiff i).continuous.continuousAt.comp (by fun_prop)
  have hS : ∀ᶠ s in 𝓝 s₀, g i (s, 0) ∈ range ψ :=
    hcont.preimage_mem_nhds (h.isOpen_range.mem_nhds hr)
  have hvert : ∀ s, g i (s, 0) ∈ range ψ → IsVerticalAt o p g i s → twistDet p e g i s = 0 := by
    rintro s hsψ ⟨e', ψ', h', hsrc', h0⟩
    exact h'.twistDet_eq_zero_of_twistDet_eq_zero h hg.contMDiff i
      (h'.mem_range _ (hg.isInteriorPoint i s) hsrc') hsψ h0
  have hT := h.differentiableAt_twistDet hg.contMDiff i hr
  by_cases h0 : twistDet p e g i s₀ = 0
  · have hne := hT.hasDerivAt.eventually_ne (c := 0) (hs e ψ h i s₀ hsrc h0)
    rw [eventually_nhdsWithin_iff] at hne
    refine ⟨_, hS.and hne, fun s hsN hv => ?_⟩
    by_contra hcon
    exact hsN.2 hcon (hvert s hsN.1 hv)
  · have hne : ∀ᶠ s in 𝓝 s₀, twistDet p e g i s ≠ 0 := hT.continuousAt.eventually_ne h0
    exact ⟨_, hS.and hne, fun s hsN hv => absurd (hvert s hsN.1 hv) hsN.2⟩

/-- There are finitely many simple vertical points with parameter in a bounded interval. -/
theorem finite_isVerticalAt_inter_Icc (hp : IsFibred o p) (hg : IsImmersedBands o p g)
    (hs : HasSimpleVertical o p g) (i : Fin n) (x y : ℝ) :
    ({s | IsVerticalAt o p g i s} ∩ Icc x y).Finite := by
  choose N hN hNeq using fun s₀ : ℝ => hg.exists_mem_nhds_forall_isVerticalAt_eq hp hs i s₀
  obtain ⟨t, -, ht⟩ := (isCompact_Icc : IsCompact (Icc x y)).elim_nhds_subcover N
    fun s _ => hN s
  refine t.finite_toSet.subset fun s hs => ?_
  obtain ⟨z, hz, hsz⟩ := Set.mem_iUnion₂.1 (ht hs.2)
  rw [hNeq z s hsz hs.1]
  exact hz

/-- The signs of the vertical points do not depend on the fibre chart. -/
theorem exists_isVerticalSign (hp : IsFibred o p) (hg : IsImmersedBands o p g) :
    ∃ τ, IsVerticalSign o p g τ := by
  choose eC ψC hC hsrcC using fun x : Fin n × ℝ => hp (g x.1 (x.2, 0)) (hg.isInteriorPoint x.1 x.2)
  refine ⟨fun i s => twistSign p (eC (i, s)) (ψC (i, s)) g i s, fun i s hv e' ψ' h' hsrc' => ?_⟩
  obtain ⟨e₁, ψ₁, h₁, hsrc₁, h0₁⟩ := hv
  have hint := hg.isInteriorPoint i s
  have hr := (hC (i, s)).mem_range _ hint (hsrcC (i, s))
  exact ((hC (i, s)).twistSign_eq h' hg.contMDiff i hr (h'.mem_range _ hint hsrc')
    (h₁.twistDet_eq_zero_of_twistDet_eq_zero (hC (i, s)) hg.contMDiff i (h₁.mem_range _ hint hsrc₁)
      hr h0₁) (hg.shadow _ _ (hC (i, s)) i s (hsrcC (i, s)))).symm

/-- The twist function and the vertical component do not vanish together. -/
theorem twistLift_ne_zero (hg : IsImmersedBands o p g) (h : IsFibreChart o p e ψ) (i : Fin n)
    {s : ℝ} (hs : p (g i (s, 0)) ∈ e.source) (h0 : twistDet p e g i s = 0) :
    twistLift p e ψ g i s ≠ 0 :=
  h.twistLift_ne_zero hg.contMDiff i (h.mem_range _ (hg.isInteriorPoint i s) hs) (hg.injective i s)
    (hg.shadow e ψ h i s hs) h0

/-- The twist function is continuous over a fibre chart. -/
theorem continuousOn_twistDet (hg : IsImmersedBands o p g) (h : IsFibreChart o p e ψ) (i : Fin n)
    {S : Set ℝ} (hS : ∀ s ∈ S, p (g i (s, 0)) ∈ e.source) : ContinuousOn (twistDet p e g i) S :=
  fun s hs => (h.differentiableAt_twistDet hg.contMDiff i (h.mem_range _ (hg.isInteriorPoint i s)
    (hS s hs))).continuousAt.continuousWithinAt

/-- The vertical component is continuous over a fibre chart. -/
theorem continuousOn_twistLift (hg : IsImmersedBands o p g) (h : IsFibreChart o p e ψ) (i : Fin n)
    {S : Set ℝ} (hS : ∀ s ∈ S, p (g i (s, 0)) ∈ e.source) :
    ContinuousOn (twistLift p e ψ g i) S := by
  intro s hs
  have h1 := h.continuousAt_twistLift_family (G := fun _ => g) (u := 0)
    (fun i => (hg.contMDiff i).comp (contMDiff_iff_contDiff.2 contDiff_snd)) i
    (h.mem_range _ (hg.isInteriorPoint i s) (hS s hs)) (hg.shadow e ψ h i s (hS s hs))
  exact (h1.comp (f := fun s : ℝ => ((0 : ℝ), s)) (by fun_prop)).continuousWithinAt

/-- Over a fibre chart, the sum of the signs of simple vertical points is the number of crossings
of the axis by the twist function and the vertical component. -/
theorem finsum_eq_neg_index (hp : IsFibred o p) (hg : IsImmersedBands o p g)
    (hs : HasSimpleVertical o p g) {τ : Fin n → ℝ → ℤ} (hτ : IsVerticalSign o p g τ)
    (h : IsFibreChart o p e ψ) (i : Fin n) {x y : ℝ} (hxy : x ≤ y)
    (hsrc : ∀ s ∈ Icc x y, p (g i (s, 0)) ∈ e.source) (hx : ¬ IsVerticalAt o p g i x)
    (hy : ¬ IsVerticalAt o p g i y) :
    ∑ᶠ s ∈ {s | IsVerticalAt o p g i s} ∩ Ico x y, τ i s =
      -AxisCrossings.index (twistDet p e g i) (twistLift p e ψ g i) x y := by
  have hv : ∀ s ∈ Icc x y, (IsVerticalAt o p g i s ↔ twistDet p e g i s = 0) := fun s hs =>
    h.isVerticalAt_iff hg.contMDiff i (hg.isInteriorPoint i s) (hsrc s hs)
  have hfin := hg.finite_isVerticalAt_inter_Icc hp hs i x y
  have hZ : ∀ s, s ∈ hfin.toFinset ↔ s ∈ Icc x y ∧ twistDet p e g i s = 0 := fun s => by
    rw [hfin.mem_toFinset]
    exact ⟨fun h => ⟨h.2, (hv s h.2).1 h.1⟩, fun h => ⟨(hv s h.1).2 h.2, h.1⟩⟩
  rw [← AxisCrossings.sum_sign_eq_index hxy (hg.continuousOn_twistDet h i hsrc)
    (hg.continuousOn_twistLift h i hsrc) (fun s hs h0 => hg.twistLift_ne_zero h i (hsrc s hs) h0)
    (fun s hs' h0 => hs e ψ h i s (hsrc s hs') h0)
    (fun h0 => hx ((hv x (left_mem_Icc.2 hxy)).2 h0))
    (fun h0 => hy ((hv y (right_mem_Icc.2 hxy)).2 h0)) hZ, ← Finset.sum_neg_distrib,
    ← finsum_mem_coe_finset, hfin.coe_toFinset]
  have hset : {s | IsVerticalAt o p g i s} ∩ Ico x y = {s | IsVerticalAt o p g i s} ∩ Icc x y := by
    ext s
    refine and_congr_right fun hsv => ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, h.2.lt_of_ne ?_⟩⟩
    rintro rfl
    exact hy hsv
  rw [hset]
  refine finsum_mem_congr rfl fun s hs' => ?_
  rw [hτ i s hs'.1 e ψ h (hsrc s hs'.2), twistSign, neg_mul]

/-- The signed number of vertical points on a period does not depend on the period. -/
theorem finsum_period (hp : IsFibred o p) (hg : IsImmersedBands o p g)
    (hs : HasSimpleVertical o p g) {τ : Fin n → ℝ → ℤ} (hτ : IsVerticalSign o p g τ) {i : Fin n}
    (hc : IsClosedBand g i) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∑ᶠ s ∈ {s | IsVerticalAt o p g i s} ∩ Ico x (x + 1), τ i s =
      ∑ᶠ s ∈ {s | IsVerticalAt o p g i s} ∩ Ico 0 1, τ i s := by
  have h0 : ∀ s, g i (s + 1, 0) = g i (s, 0) := fun s =>
    hc.elim (fun h => h s 0) fun h => by simpa using h s 0
  have hv := hc.isVerticalAt_add_one (o := o) (p := p)
  have hshift : ∑ᶠ s ∈ {s | IsVerticalAt o p g i s} ∩ Ico (0 + 1) (x + 1), τ i s =
      ∑ᶠ s ∈ {s | IsVerticalAt o p g i s} ∩ Ico 0 x, τ i s := by
    refine (finsum_mem_eq_of_bijOn (fun s : ℝ => s + 1) ⟨fun s hs => ?_, fun s _ s' _ h =>
      add_right_cancel h, fun z hz => ?_⟩ fun s hs => ?_).symm
    · exact ⟨(hv s).2 hs.1, by linarith [hs.2.1], by linarith [hs.2.2]⟩
    · exact ⟨z - 1, ⟨(hv (z - 1)).1 (by rw [sub_add_cancel]; exact hz.1),
        by linarith [hz.2.1], by linarith [hz.2.2]⟩, sub_add_cancel z 1⟩
    · obtain ⟨e, ψ, h, hsrc⟩ := hp (g i (s, 0)) (hg.isInteriorPoint i s)
      obtain ⟨ε, hε, hsgn⟩ := exists_twist_add_one hc p e ψ
      have hd : deriv (twistDet p e g i) (s + 1) = ε * deriv (twistDet p e g i) s := by
        rw [← deriv_comp_add_const, ← deriv_const_mul_field]
        exact congrArg (deriv · s) (funext fun s => (hsgn s).1)
      rw [hτ i s hs.1 e ψ h hsrc, hτ i (s + 1) ((hv s).2 hs.1) e ψ h (by rwa [h0]), twistSign,
        twistSign, hd, (hsgn s).2]
      rcases hε with rfl | rfl
      · simp
      · simp [Left.sign_neg]
  have hfin := hg.finite_isVerticalAt_inter_Icc hp hs i
  rw [finsum_mem_inter_Ico_add hfin _ hx.1 hx.2,
    finsum_mem_inter_Ico_add hfin _ hx.2 (by linarith [hx.1] : (1 : ℝ) ≤ x + 1), ← hshift, zero_add,
    add_comm]

/-- Bands with simple vertical points have a half-twist number. -/
theorem exists_isHalfTwistNumber (hp : IsFibred o p) (hg : IsImmersedBands o p g)
    (hs : HasSimpleVertical o p g) : ∃ h, IsHalfTwistNumber o p g h := by
  obtain ⟨τ, hτ⟩ := hg.exists_isVerticalSign hp
  have hfin : {x : Fin n × ℝ | x.2 ∈ Ico (0 : ℝ) 1 ∧ IsVerticalAt o p g x.1 x.2}.Finite := by
    refine (Set.finite_iUnion fun i =>
      ((hg.finite_isVerticalAt_inter_Icc hp hs i 0 1).image (Prod.mk i))).subset fun x hx => ?_
    exact mem_iUnion.2 ⟨x.1, x.2, ⟨hx.2, Ico_subset_Icc_self hx.1⟩, rfl⟩
  exact ⟨_, hfin.toFinset, fun x => τ x.1 x.2, fun x => hfin.mem_toFinset,
    fun x hx e ψ h hsrc => hτ _ _ (hfin.mem_toFinset.1 hx).2 e ψ h hsrc, rfl⟩

end IsImmersedBands

/-! ### Turning bands -/

/-- The bands `K u`, `a ≤ u ≤ b`, turn about fixed cores. -/
structure IsTurning (o : Manifold.Orientation I M) (p : M → F) (K : ℝ → Fin n → ℝ × ℝ → M)
    (a b : ℝ) : Prop where
  bands (u : ℝ) (hu : u ∈ Icc a b) : IsImmersedBands o p (K u)
  core (u : ℝ) (hu : u ∈ Icc a b) (i : Fin n) (s : ℝ) : K u i (s, 0) = K a i (s, 0)
  continuousOn (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (h : IsFibreChart o p e ψ) (i : Fin n) :
    ContinuousOn (fun q : ℝ × ℝ => (twistDet p e (K q.1) i q.2, twistLift p e ψ (K q.1) i q.2))
      (Icc a b ×ˢ {s | p (K a i (s, 0)) ∈ e.source})

/-- The function `T` counts how often the bands `K u`, `a ≤ u ≤ b`, pass the vertical direction at
the parameters of their cores.  The bands are to turn about fixed cores (`Skein.Fibred.IsTurning`),
so that a fibre chart at a point of the core of `K a` serves all of them. -/
def IsTimeIndex (o : Manifold.Orientation I M) (p : M → F) (K : ℝ → Fin n → ℝ × ℝ → M) (a b : ℝ)
    (T : Fin n → ℝ → ℤ) : Prop :=
  ∀ i s e ψ, IsFibreChart o p e ψ → p (K a i (s, 0)) ∈ e.source →
    T i s = AxisCrossings.index (fun u => twistDet p e (K u) i s)
      (fun u => twistLift p e ψ (K u) i s) a b

namespace IsTurning

variable {K : ℝ → Fin n → ℝ × ℝ → M} {a b : ℝ} {T : Fin n → ℝ → ℤ}

/-- A smooth family of immersed bands with fixed cores. -/
theorem of_contMDiff {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2)
    (hb : ∀ u ∈ Icc a b, IsImmersedBands o p (G u))
    (hcore : ∀ u ∈ Icc a b, ∀ i s, G u i (s, 0) = G a i (s, 0)) : IsTurning o p G a b where
  bands := hb
  core := hcore
  continuousOn e ψ h i := by
    rintro ⟨u, s⟩ ⟨hu, hs⟩
    have hs' : p (G u i (s, 0)) ∈ e.source := by rwa [hcore u hu]
    have hr := h.mem_range _ ((hb u hu).isInteriorPoint i s) hs'
    exact ((h.continuousAt_twistDet_family hG i hr).prodMk (h.continuousAt_twistLift_family hG i hr
      ((hb u hu).shadow e ψ h i s hs'))).continuousWithinAt

/-- A family of turning bands with the time changed. -/
theorem comp (hK : IsTurning o p K a b) {a' b' : ℝ} (hab' : a' ≤ b') {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc a' b')) (hm : MapsTo r (Icc a' b') (Icc a b)) :
    IsTurning o p (fun u => K (r u)) a' b' := by
  have h0 := hK.core _ (hm (left_mem_Icc.2 hab'))
  refine ⟨fun u hu => hK.bands _ (hm hu), fun u hu i s => by rw [hK.core _ (hm hu), h0],
    fun e ψ h i => ?_⟩
  simp only [h0]
  exact (hK.continuousOn e ψ h i).comp (f := fun q : ℝ × ℝ => (r q.1, q.2))
    ((hr.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd)
    fun q hq => ⟨hm hq.1, hq.2⟩

/-- Two families of turning bands, run through one after the other. -/
theorem trans {K' : ℝ → Fin n → ℝ × ℝ → M} {c : ℝ} (hK : IsTurning o p K a b)
    (hK' : IsTurning o p K' b c) (hab : a ≤ b) (h0 : K b = K' b) :
    IsTurning o p (fun u => if u ≤ b then K u else K' u) a c := by
  have hneg : ∀ u ∈ Icc a c, u ≤ b → u ∈ Icc a b := fun u hu h => ⟨hu.1, h⟩
  have hpos : ∀ u ∈ Icc a c, ¬ u ≤ b → u ∈ Icc b c := fun u hu h => ⟨(not_le.1 h).le, hu.2⟩
  have hb := hK.core b (right_mem_Icc.2 hab)
  rw [h0] at hb
  refine ⟨fun u hu => ?_, fun u hu i s => ?_, fun e ψ h i => ?_⟩
  · split_ifs with h
    exacts [hK.bands _ (hneg u hu h), hK'.bands _ (hpos u hu h)]
  · rw [if_pos hab]
    split_ifs with h
    exacts [hK.core _ (hneg u hu h) i s, by rw [hK'.core _ (hpos u hu h), hb]]
  · simp only [if_pos hab]
    have h1 : ContinuousOn (fun q : ℝ × ℝ => (twistDet p e (K q.1) i q.2,
        twistLift p e ψ (K q.1) i q.2))
        ((Icc a c ×ˢ {s | p (K a i (s, 0)) ∈ e.source}) ∩ closure {q | q.1 ≤ b}) := by
      refine (hK.continuousOn e ψ h i).mono ?_
      rintro q ⟨⟨hq, hs⟩, hc⟩
      rw [(isClosed_le continuous_fst continuous_const).closure_eq] at hc
      exact ⟨hneg _ hq hc, hs⟩
    have h2 : ContinuousOn (fun q : ℝ × ℝ => (twistDet p e (K' q.1) i q.2,
        twistLift p e ψ (K' q.1) i q.2))
        ((Icc a c ×ˢ {s | p (K a i (s, 0)) ∈ e.source}) ∩ closure {q | ¬ q.1 ≤ b}) := by
      refine (hK'.continuousOn e ψ h i).mono ?_
      rintro q ⟨⟨hq, hs⟩, hc⟩
      have hc' : b ≤ q.1 := closure_minimal (fun q hq => (not_le.1 hq).le)
        (isClosed_le continuous_const continuous_fst) hc
      exact ⟨⟨hc', hq.2⟩, by simpa only [hb] using hs⟩
    refine (ContinuousOn.if (fun q hq => ?_) h1 h2).congr fun q _ => ?_
    · have hq0 : q.1 = b := frontier_le_subset_eq continuous_fst continuous_const hq.2
      simp only [hq0, h0]
    · by_cases hq0 : q.1 ≤ b
      · simp only [if_pos hq0]
      · simp only [if_neg hq0]

/-- The number of times a band of the family passes the vertical direction at a parameter of its
core does not depend on the fibre chart. -/
theorem exists_timeIndex (hp : IsFibred o p) (hab : a ≤ b) (hK : IsTurning o p K a b) :
    ∃ T : Fin n → ℝ → ℤ, IsTimeIndex o p K a b T := by
  have ha := hK.bands a (left_mem_Icc.2 hab)
  choose eC ψC hC hsrcC using fun x : Fin n × ℝ => hp (K a x.1 (x.2, 0))
    (ha.isInteriorPoint x.1 x.2)
  refine ⟨fun i s => AxisCrossings.index (fun u => twistDet p (eC (i, s)) (K u) i s)
    (fun u => twistLift p (eC (i, s)) (ψC (i, s)) (K u) i s) a b, fun i s e ψ h hsrc => ?_⟩
  have hcont : ∀ e ψ, IsFibreChart o p e ψ → p (K a i (s, 0)) ∈ e.source →
      ContinuousOn (fun u => (twistDet p e (K u) i s, twistLift p e ψ (K u) i s)) (Icc a b) :=
    fun e ψ h hsrc => (hK.continuousOn e ψ h i).comp (f := fun u : ℝ => (u, s)) (by fun_prop)
      fun u hu => ⟨hu, hsrc⟩
  have h1 := hcont e ψ h hsrc
  have h2 := hcont _ _ (hC (i, s)) (hsrcC (i, s))
  obtain ⟨c, l, hcl, hg⟩ := h.exists_twist_transition_point (n := n) (hC (i, s))
    (h.mem_range _ (ha.isInteriorPoint i s) hsrc)
    ((hC (i, s)).mem_range _ (ha.isInteriorPoint i s) (hsrcC (i, s)))
  have hcore : ∀ u ∈ Icc a b, p (K u i (s, 0)) ∈ e.source := fun u hu => by
    rwa [hK.core u hu]
  exact AxisCrossings.index_eq_of_linear hab h1.fst h1.snd
    (fun u hu h0 => (hK.bands u hu).twistLift_ne_zero h i (hcore u hu) h0) h2.snd hcl
    (fun u hu => (hg (K u) i s (hK.bands u hu).contMDiff (hK.core u hu i s)).1)
    fun u hu h0 => (hg (K u) i s (hK.bands u hu).contMDiff (hK.core u hu i s)).2 h0
      ((hK.bands u hu).shadow e ψ h i s (hcore u hu))

/-- For two families run through one after the other, the numbers of passes add up. -/
theorem isTimeIndex_trans {K' : ℝ → Fin n → ℝ × ℝ → M} {c : ℝ} {T' : Fin n → ℝ → ℤ}
    (hK : IsTurning o p K a b) (hK' : IsTurning o p K' b c) (hab : a ≤ b) (hbc : b ≤ c)
    (h0 : K b = K' b) (hT : IsTimeIndex o p K a b T) (hT' : IsTimeIndex o p K' b c T') :
    IsTimeIndex o p (fun u => if u ≤ b then K u else K' u) a c (T + T') := by
  intro i s e ψ h hsrc
  have hJ := hK.trans hK' hab h0
  have hc := (hJ.continuousOn e ψ h i).comp (f := fun u : ℝ => (u, s)) (by fun_prop)
    fun u hu => ⟨hu, hsrc⟩
  simp only [if_pos hab] at hsrc
  refine Eq.trans (congrArg₂ (· + ·)
    ((hT i s e ψ h hsrc).trans (AxisCrossings.index_congr fun u hu => ?_))
    ((hT' i s e ψ h ?_).trans (AxisCrossings.index_congr fun u hu => ?_)))
    (AxisCrossings.index_add hab hbc hc.fst hc.snd fun u hu h1 =>
      (hJ.bands u hu).twistLift_ne_zero h i (by rw [hJ.core u hu]; simpa only [if_pos hab]) h1)
  · simp only [if_pos hu.2, and_self]
  · rwa [← h0, hK.core b (right_mem_Icc.2 hab)]
  · rcases hu.1.eq_or_lt with rfl | hu1
    · simp only [le_refl, if_true, h0, and_self]
    · simp only [if_neg hu1.not_ge, and_self]

/-- **The change of the number of vertical points.**  While bands turn about fixed cores, the signed
number of vertical points between two parameters of a core changes by the difference of the numbers
of times the band passes the vertical direction at the two parameters. -/
theorem finsum_sub_eq (hp : IsFibred o p) (hab : a ≤ b) (hK : IsTurning o p K a b)
    (hsa : HasSimpleVertical o p (K a)) (hsb : HasSimpleVertical o p (K b)) {τa τb : Fin n → ℝ → ℤ}
    (hτa : IsVerticalSign o p (K a) τa) (hτb : IsVerticalSign o p (K b) τb)
    (hT : IsTimeIndex o p K a b T) (i : Fin n) {x y : ℝ} (hxy : x ≤ y)
    (hx : ¬ IsVerticalAt o p (K a) i x ∧ ¬ IsVerticalAt o p (K b) i x)
    (hy : ¬ IsVerticalAt o p (K a) i y ∧ ¬ IsVerticalAt o p (K b) i y) :
    ∑ᶠ s ∈ {s | IsVerticalAt o p (K b) i s} ∩ Ico x y, τb i s -
      ∑ᶠ s ∈ {s | IsVerticalAt o p (K a) i s} ∩ Ico x y, τa i s = T i x - T i y := by
  have ha := hK.bands a (left_mem_Icc.2 hab)
  have hb := hK.bands b (right_mem_Icc.2 hab)
  have hfa := ha.finite_isVerticalAt_inter_Icc hp hsa i
  have hfb := hb.finite_isVerticalAt_inter_Icc hp hsb i
  have hA : Dense {s | ¬ IsVerticalAt o p (K a) i s ∧ ¬ IsVerticalAt o p (K b) i s} := by
    have hc : ∀ S : Set ℝ, (∀ x y, (S ∩ Icc x y).Finite) → S.Countable := fun S hS => by
      refine (countable_iUnion fun m : ℕ => (hS (-m) m).countable).mono fun s hs => ?_
      obtain ⟨m, hm⟩ := exists_nat_ge |s|
      exact mem_iUnion.2 ⟨m, hs, abs_le.1 hm⟩
    convert ((hc _ hfa).union (hc _ hfb)).dense_compl ℝ using 1
    ext s
    simp
  refine sub_eq_zero.1 (eq_zero_of_additive_of_dense (Δ := fun x y =>
    ∑ᶠ s ∈ {s | IsVerticalAt o p (K b) i s} ∩ Ico x y, τb i s -
      ∑ᶠ s ∈ {s | IsVerticalAt o p (K a) i s} ∩ Ico x y, τa i s - (T i x - T i y)) hA
    (fun x y z hxy hyz => ?_) (fun s => ?_) hx hy hxy)
  · rw [finsum_mem_inter_Ico_add hfa _ hxy hyz, finsum_mem_inter_Ico_add hfb _ hxy hyz]
    ring
  obtain ⟨e, ψ, h, hsrc⟩ := hp (K a i (s, 0)) (ha.isInteriorPoint i s)
  have hr := h.mem_range _ (ha.isInteriorPoint i s) hsrc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (((ha.contMDiff i).continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
      |>.preimage_mem_nhds (h.isOpen_range.mem_nhds hr))
  refine ⟨ε, hε, fun x hx y hy hsx hxy hys => ?_⟩
  have hsrc : ∀ s ∈ Icc x y, p (K a i (s, 0)) ∈ e.source := fun z hz =>
    (h.mem_range_iff (ha.isInteriorPoint i z)).1 (hball (by
      rw [Real.ball_eq_Ioo]
      exact ⟨hsx.trans_le hz.1, hz.2.trans_lt hys⟩))
  have hsrc' : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, p (K u i (s, 0)) ∈ e.source := fun u hu s hs => by
    rw [hK.core u hu]
    exact hsrc s hs
  have hc := (hK.continuousOn e ψ h i).mono (prod_mono subset_rfl hsrc)
  have key := AxisCrossings.index_rectangle hab hxy hc.fst hc.snd fun u hu s hs h0 =>
    (hK.bands u hu).twistLift_ne_zero h i (hsrc' u hu s hs) h0
  rw [ha.finsum_eq_neg_index hp hsa hτa h i hxy hsrc hx.1 hy.1,
    hb.finsum_eq_neg_index hp hsb hτb h i hxy (hsrc' b (right_mem_Icc.2 hab)) hx.2 hy.2,
    hT i x e ψ h (hsrc x (left_mem_Icc.2 hxy)), hT i y e ψ h (hsrc y (right_mem_Icc.2 hxy))]
  linarith

/-- At parameters which differ by a period, closed bands pass the vertical direction equally
often. -/
theorem timeIndex_add_one (hp : IsFibred o p) (hab : a ≤ b) (hK : IsTurning o p K a b)
    (hT : IsTimeIndex o p K a b T) {i : Fin n} (hc : ∀ u ∈ Icc a b, IsClosedBand (K u) i) (x : ℝ) :
    T i (x + 1) = T i x := by
  have ha := hK.bands a (left_mem_Icc.2 hab)
  have h0 : K a i (x + 1, 0) = K a i (x, 0) :=
    (hc a (left_mem_Icc.2 hab)).elim (fun h => h x 0) fun h => by simpa using h x 0
  obtain ⟨e, ψ, h, hsrc⟩ := hp (K a i (x, 0)) (ha.isInteriorPoint i x)
  have hsrc' : p (K a i (x + 1, 0)) ∈ e.source := by rwa [h0]
  have hcont : ∀ s, p (K a i (s, 0)) ∈ e.source →
      ContinuousOn (fun u => (twistDet p e (K u) i s, twistLift p e ψ (K u) i s)) (Icc a b) :=
    fun s hs => (hK.continuousOn e ψ h i).comp (f := fun u : ℝ => (u, s)) (by fun_prop)
      fun u hu => ⟨hu, hs⟩
  have hne : ∀ s, p (K a i (s, 0)) ∈ e.source → ∀ u ∈ Icc a b, twistDet p e (K u) i s = 0 →
      twistLift p e ψ (K u) i s ≠ 0 := fun s hs u hu h1 =>
    (hK.bands u hu).twistLift_ne_zero h i (by rwa [hK.core u hu]) h1
  rw [hT i x e ψ h hsrc, hT i (x + 1) e ψ h hsrc']
  refine AxisCrossings.index_eq_of_mul_eq hab (hcont x hsrc).fst (hcont x hsrc).snd (hne x hsrc)
    (hcont _ hsrc').fst (hcont _ hsrc').snd (hne _ hsrc') fun u hu => ?_
  obtain ⟨ε, -, hε⟩ := exists_twist_add_one (hc u hu) p e ψ
  rw [(hε x).1, (hε x).2]
  ring

/-- **The change of the half-twist number.**  Let bands turn about fixed cores and be closed at the
ends.  If the number of times the `i`-th band passes the vertical direction grows by `c i` once
round the core, then the half-twist number falls by the sum of the `c i`. -/
theorem halfTwistNumber_eq_add (hp : IsFibred o p) (hab : a ≤ b) (hK : IsTurning o p K a b)
    (hT : IsTimeIndex o p K a b T) {c : Fin n → ℤ} (hc : ∀ i s, T i (s + 1) = T i s + c i)
    (hca : ∀ i, IsClosedBand (K a) i) (hcb : ∀ i, IsClosedBand (K b) i)
    (hsa : HasSimpleVertical o p (K a)) (hsb : HasSimpleVertical o p (K b)) {k k' : ℤ}
    (hk : IsHalfTwistNumber o p (K a) k) (hk' : IsHalfTwistNumber o p (K b) k') :
    k = k' + ∑ i, c i := by
  have ha := hK.bands a (left_mem_Icc.2 hab)
  have hb := hK.bands b (right_mem_Icc.2 hab)
  obtain ⟨τa, hτa⟩ := ha.exists_isVerticalSign hp
  obtain ⟨τb, hτb⟩ := hb.exists_isVerticalSign hp
  rw [hk.eq_sum_finsum hp ha.isInteriorPoint hτa, hk'.eq_sum_finsum hp hb.isInteriorPoint hτb,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨x, hx, hxv⟩ : ∃ x ∈ Ioo (0 : ℝ) 1, ¬ IsVerticalAt o p (K a) i x ∧
      ¬ IsVerticalAt o p (K b) i x := by
    have hfin := (ha.finite_isVerticalAt_inter_Icc hp hsa i 0 1).union
      (hb.finite_isVerticalAt_inter_Icc hp hsb i 0 1)
    obtain ⟨x, hx, hxf⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff hfin).nonempty
    exact ⟨x, hx, fun h => hxf (Or.inl ⟨h, Ioo_subset_Icc_self hx⟩),
      fun h => hxf (Or.inr ⟨h, Ioo_subset_Icc_self hx⟩)⟩
  have key := hK.finsum_sub_eq hp hab hsa hsb hτa hτb hT i (by linarith : x ≤ x + 1) hxv
    ⟨fun h => hxv.1 (((hca i).isVerticalAt_add_one x).1 h),
      fun h => hxv.2 (((hcb i).isVerticalAt_add_one x).1 h)⟩
  rw [hc, ha.finsum_period hp hsa hτa (hca i) (Ioo_subset_Icc_self hx),
    hb.finsum_period hp hsb hτb (hcb i) (Ioo_subset_Icc_self hx)] at key
  linarith

end IsTurning

/-! ### The number of half twists -/

/-- The bands `g` have `k` half twists against the surface: they turn about their cores, as annuli
and Möbius bands, to bands with simple vertical points and half-twist number `k`. -/
def HasHalfTwists (o : Manifold.Orientation I M) (p : M → F) (g : Fin n → ℝ × ℝ → M) (k : ℤ) :
    Prop :=
  ∃ G : ℝ → Fin n → ℝ × ℝ → M, IsTurning o p G 0 1 ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ i, IsClosedBand (G u) i) ∧ G 0 = g ∧ HasSimpleVertical o p (G 1) ∧
      IsHalfTwistNumber o p (G 1) k

/-- **The change of the number of half twists.**  Let bands turn about fixed cores.  If the number
of times the `i`-th band passes the vertical direction grows by `c i` once round the core, then the
number of half twists falls by the sum of the `c i`. -/
theorem HasHalfTwists.eq_add {K : ℝ → Fin n → ℝ × ℝ → M} {a b : ℝ} {T : Fin n → ℝ → ℤ} {k k' : ℤ}
    (hk : HasHalfTwists o p (K a) k) (hk' : HasHalfTwists o p (K b) k') (hp : IsFibred o p)
    (hab : a ≤ b) (hK : IsTurning o p K a b) (hT : IsTimeIndex o p K a b T) {c : Fin n → ℤ}
    (hc : ∀ i s, T i (s + 1) = T i s + c i) : k = k' + ∑ i, c i := by
  obtain ⟨G, hG, hGc, hG0, hGs, hGk⟩ := hk
  obtain ⟨G', hG', hGc', hG0', hGs', hGk'⟩ := hk'
  have hm : MapsTo (fun u => a - u) (Icc (a - 1) a) (Icc 0 1) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hm' : MapsTo (fun u => u - b) (Icc b (b + 1)) (Icc 0 1) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h1 := hG.comp (by linarith) (by fun_prop) hm
  have h2 := hG'.comp (by linarith) (by fun_prop) hm'
  obtain ⟨T₁, hT₁⟩ := h1.exists_timeIndex hp (by linarith)
  obtain ⟨T₂, hT₂⟩ := h2.exists_timeIndex hp (by linarith)
  have h3 := h1.trans hK (by linarith) (by simp [hG0])
  have hT₃ := h1.isTimeIndex_trans hK (by linarith) hab (by simp [hG0]) hT₁ hT
  have hb : (fun u => if u ≤ a then G (a - u) else K u) b = G' (b - b) := by
    simp only [sub_self, hG0']
    split_ifs with h
    · rw [le_antisymm h hab, sub_self, hG0]
    · rfl
  have h4 := h3.trans h2 (by linarith) hb
  have hT₄ := h3.isTimeIndex_trans h2 (by linarith) (by linarith) hb hT₃ hT₂
  have hJa : ∀ J J' : Fin n → ℝ × ℝ → M, (if a - 1 ≤ b then if a - 1 ≤ a then G (a - (a - 1))
      else J else J') = G 1 := fun J J' => by
    rw [if_pos (by linarith), if_pos (by linarith), sub_sub_cancel]
  have hJb : ∀ J : Fin n → ℝ × ℝ → M, (if b + 1 ≤ b then J else G' (b + 1 - b)) = G' 1 :=
    fun J => by rw [if_neg (by linarith), add_sub_cancel_left]
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine h4.halfTwistNumber_eq_add hp (by linarith) hT₄ (fun i s => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · have h5 := h1.timeIndex_add_one hp (by linarith) hT₁ (fun u hu => hGc _ (hm hu) i) s
    have h6 := h2.timeIndex_add_one hp (by linarith) hT₂ (fun u hu => hGc' _ (hm' hu) i) s
    simp only [Pi.add_apply, h5, h6, hc]
    ring
  all_goals simp only [hJa, hJb]
  exacts [hGc 1 h01, hGc' 1 h01, hGs, hGs', hGk, hGk']

/-- **The number of half twists of bands does not depend on how they are turned.** -/
theorem HasHalfTwists.unique {g : Fin n → ℝ × ℝ → M} {k k' : ℤ} (hk : HasHalfTwists o p g k)
    (hk' : HasHalfTwists o p g k') (hp : IsFibred o p) : k = k' := by
  obtain ⟨G, hG, hc, rfl, -⟩ := id hk
  have hK := hG.comp (le_refl (0 : ℝ)) (r := fun _ => 0) (by fun_prop) fun _ _ => by simp
  obtain ⟨T, hT⟩ := hK.exists_timeIndex hp le_rfl
  simpa using HasHalfTwists.eq_add (K := fun _ => G 0) hk hk' hp le_rfl hK hT (c := 0) fun i s =>
    by
    simpa using hK.timeIndex_add_one hp le_rfl hT (fun _ _ => hc 0 (by simp) i) s

end Skein.Fibred
