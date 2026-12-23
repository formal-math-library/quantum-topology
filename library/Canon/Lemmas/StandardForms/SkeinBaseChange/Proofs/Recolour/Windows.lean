/-
Motions of loose data in windows around the ends of the ribbons, read in charts in front of the
coupons.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.EvalLaws.CouponContraction
import Canon.Lemmas.RibbonGraph.Tail.Legs

/-!
# Motions in windows

Loose data all whose ribbons end at coupons are moved inside short windows of the parameters
around the ends of the ribbons. In front of every coupon there is a chart of space in which the
coupon lies in the plane of first coordinate zero, and a motion is given by the coordinates of
the moving points and framings in these charts.

## Main definitions

* `StandardForms.SkeinBaseChange.IsFrontCharts`: charts in front of squares.
* `StandardForms.SkeinBaseChange.WindowMove`: a motion in windows.
* `StandardForms.SkeinBaseChange.WindowMove.shapeAt`: the moved data.

## Main results

* `StandardForms.SkeinBaseChange.exists_frontCharts`: charts in front of the coupons of loose
  data.
* `StandardForms.SkeinBaseChange.WindowMove.isLooseIsotopic`: a motion in windows is an isotopy.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

/-- Charts in front of finitely many squares: jointly injective on `W`, keeping the orientation,
with values in `N`, and equal to the squares on the plane of first coordinate zero. -/
structure IsFrontCharts {n : ℕ} (κ : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ)
    (Φ : Fin n → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (W N : Set (ℝ × ℝ × ℝ)) : Prop where
  isOpen : IsOpen W
  mem : ∀ q ∈ unitSquare, ((0 : ℝ), q) ∈ W
  contDiff : ∀ c, ContDiff ℝ ∞ (Φ c)
  eq_plaque : ∀ c q, Φ c (0, q) = κ c q
  det_pos : ∀ c, ∀ v ∈ W, 0 < det3 (fderiv ℝ (Φ c) v (1, 0, 0)) (fderiv ℝ (Φ c) v (0, 1, 0))
    (fderiv ℝ (Φ c) v (0, 0, 1))
  inj : ∀ c c', ∀ v ∈ W, ∀ v' ∈ W, Φ c v = Φ c' v' → c = c' ∧ v = v'
  mapsTo : ∀ c, MapsTo (Φ c) W N

variable {n : ℕ} {κ : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ} {Φ : Fin n → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {W N : Set (ℝ × ℝ × ℝ)}

/-- The charts in front of squares are differentiable. -/
theorem IsFrontCharts.differentiable (h : IsFrontCharts κ Φ W N) (c : Fin n) :
    Differentiable ℝ (Φ c) :=
  (h.contDiff c).differentiable (by simp)

/-- Along the plane the differential of a front chart is that of the square. -/
theorem IsFrontCharts.fderiv_plane (h : IsFrontCharts κ Φ W N) (c : Fin n) (q w : ℝ × ℝ) :
    fderiv ℝ (Φ c) (0, q) (0, w) = fderiv ℝ (κ c) q w := by
  have e : κ c = fun q => Φ c ((0 : ℝ), q) := funext fun q => (h.eq_plaque c q).symm
  have hd : HasFDerivAt (fun q : ℝ × ℝ => Φ c ((0 : ℝ), q))
      ((fderiv ℝ (Φ c) (0, q)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) q :=
    (h.differentiable c _).hasFDerivAt.comp q (hasFDerivAt_prodMk_right (0 : ℝ) q)
  rw [e, hd.fderiv]
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Charts in front of the coupons** of loose data in an open set. -/
theorem exists_frontCharts {S : Shape C} (hS : S.IsLoose) (hN : IsOpen N)
    (hSN : shapePoints S ⊆ N) :
    ∃ Φ W, IsFrontCharts S.plaque Φ W N := by
  obtain ⟨T, W, hW, hW0, hT, hT0, hdet, -, hinj, hTN⟩ := exists_squareTubes hS.plaque_contDiff
    hS.plaque_immersion hS.plaque_injective hN fun c q hq => hSN (plaque_mem_shapePoints c hq)
  let P : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))
  have hP : ∀ v, P v = (v.2.1, v.2.2, v.1) := fun v => rfl
  have hd : ∀ c v w, fderiv ℝ (fun v => T c (P v)) v w = fderiv ℝ (T c) (P v) (P w) := fun c v w => by
    rw [fderiv_fun_comp v ((hT c).differentiable (by simp) _) P.differentiableAt, P.fderiv]
    rfl
  refine ⟨fun c v => T c (P v), P ⁻¹' W, hW.preimage P.continuous, fun q hq => ?_,
    fun c => (hT c).comp P.contDiff, fun c q => ?_, fun c v hv => ?_,
    fun c c' v hv v' hv' e => ?_, fun c v hv => hTN c hv⟩
  · simpa [mem_preimage, hP] using hW0 q hq
  · simpa [hP] using hT0 c q
  · rw [hd, hd, hd]
    refine lt_of_lt_of_eq (hdet c _ hv) ?_
    simp only [det3, hP]
    ring
  · obtain ⟨rfl, e'⟩ := hinj c c' _ hv _ hv' e
    simp only [hP, Prod.mk.injEq] at e'
    exact ⟨rfl, Prod.ext e'.2.2 (Prod.ext e'.1 e'.2.1)⟩

/-- A curve with framing that a front chart carries from a curve leaving the plane of first
coordinate zero across a base of the square is attached to that base. -/
theorem IsFrontCharts.isLegAt (h : IsFrontCharts κ Φ W N) {c : Fin n} {γ ν g f : ℝ → ℝ × ℝ × ℝ}
    {e top : Bool} {x a k : ℝ} (hx : (x, level top) ∈ unitSquare)
    (hγ : γ =ᶠ[𝓝 (level e)] fun s => Φ c (g s)) (hgd : DifferentiableAt ℝ g (level e))
    (hν : ν (level e) = fderiv ℝ (Φ c) (g (level e)) (f (level e)))
    (hg : g (level e) = (0, x, level top)) (hk : 0 < k)
    (hg' : deriv g (level e) = (0, a, -outward e * (k * outward top)))
    (hf : 0 < (f (level e)).1) : IsLegAt γ ν (κ c) e top x := by
  refine ⟨?_, ⟨-outward e * a, k, hk, ?_⟩, ?_⟩
  · rw [hγ.self_of_nhds]
    show Φ c (g (level e)) = _
    rw [hg]
    exact h.eq_plaque c _
  · have hsq : outward e * outward e = 1 := by cases e <;> simp [outward]
    rw [hγ.deriv_eq, deriv_comp_space (h.differentiable c _) hgd, hg, hg', ← map_smul,
      ← h.fderiv_plane, ← h.fderiv_plane, ← map_smul, ← map_smul, ← map_add]
    congr 1
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero, mul_one, zero_add]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show -outward e * (-outward e * (k * outward top)) = k * outward top
    linear_combination (k * outward top) * hsq
  · rw [hν, hg, ← h.fderiv_plane, ← h.fderiv_plane, det3_map]
    refine mul_pos (h.det_pos c _ (h.mem _ hx)) ?_
    simpa [det3] using hf

variable {S : Shape C}

/-- A motion of loose data in windows around the ends of the ribbons. The leg of every end of a
ribbon is `leg`; in the window of radius `radius` around the end the moving point is
`Φ (point b (t, s))` and its framing the image of `frame b (t, s)`; it stands still near the
border of the window. The legs stay apart and keep off the plane of their coupon and off the
ribbons outside the windows. -/
structure WindowMove (S : Shape C) (Φ : Fin S.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (W : Set (ℝ × ℝ × ℝ)) (leg : Fin S.graph.ribbons × Bool → S.graph.Leg) where
  /-- The radius of the windows. -/
  radius : ℝ
  /-- The radius beyond which nothing moves. -/
  inner : ℝ
  /-- The coordinates of the moving points. -/
  point : Fin S.graph.ribbons × Bool → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The coordinates of the moving framings. -/
  frame : Fin S.graph.ribbons × Bool → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The places of the legs along their bases. -/
  pos : S.graph.Leg → ℝ → ℝ
  radius_pos : 0 < radius
  radius_lt : radius < 1 / 3
  inner_lt : inner < radius
  legEnd_leg : ∀ b, S.graph.legEnd (leg b) = b
  contDiffOn_point : ∀ b, ContDiffOn ℝ ∞ (point b) (univ ×ˢ Metric.ball (level b.2) radius)
  contDiffOn_frame : ∀ b, ContDiffOn ℝ ∞ (frame b) (univ ×ˢ Metric.ball (level b.2) radius)
  still : ∀ b t s, |s - level b.2| < radius → t = 0 ∨ inner ≤ |s - level b.2| →
    Φ (leg b).coupon (point b (t, s)) = S.strand b.1 s ∧
      fderiv ℝ (Φ (leg b).coupon) (point b (t, s)) (frame b (t, s)) = S.framing b.1 s
  mem : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < radius →
    point b (t, s) ∈ W
  independent : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < radius →
    LinearIndependent ℝ ![deriv (fun u => point b (t, u)) s, frame b (t, s)]
  separate : ∀ b b', ∀ t ∈ Icc (0 : ℝ) 1, (leg b).coupon = (leg b').coupon →
    ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < radius →
    ∀ s' ∈ Icc (0 : ℝ) 1, |s' - level b'.2| < radius →
      point b (t, s) = point b' (t, s') → b = b' ∧ s = s'
  plane : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < radius →
    (point b (t, s)).1 = 0 → (point b (t, s)).2 ∈ unitSquare → s = level b.2
  at_end : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1,
    point b (t, level b.2) = (0, pos (leg b) t, level (leg b).top)
  velocity : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, ∃ a k : ℝ, 0 < k ∧
    deriv (fun u => point b (t, u)) (level b.2) =
      (0, a, -outward b.2 * (k * outward (leg b).top))
  front : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (frame b (t, level b.2)).1
  pos_mem : ∀ ℓ, ∀ t ∈ Icc (0 : ℝ) 1, pos ℓ t ∈ Ioo (0 : ℝ) 1
  pos_strictMono : ∀ c top, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun i => pos ⟨c, top, i⟩ t
  avoid : ∀ b, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < radius →
    ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, radius ≤ |s'| → radius ≤ |s' - 1| →
      Φ (leg b).coupon (point b (t, s)) ≠ S.strand r' s'

namespace WindowMove

variable {Φ : Fin S.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {leg : Fin S.graph.ribbons × Bool → S.graph.Leg} (M : WindowMove S Φ W leg)

/-- The windows of the two ends of a ribbon share no parameter. -/
theorem end_eq {e e' : Bool} {s : ℝ} (h : |s - level e| < M.radius)
    (h' : |s - level e'| < M.radius) : e = e' := by
  have := M.radius_lt
  rw [abs_lt] at h h'
  cases e <;> cases e' <;> simp [level] at h h' ⊢ <;> linarith

/-- The moved core of a ribbon, at the time and the parameter `p`. -/
def strand (r : Fin S.graph.ribbons) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  open Classical in
  if h : ∃ e, |p.2 - level e| < M.radius then
    Φ (leg (r, h.choose)).coupon (M.point (r, h.choose) p)
  else S.strand r p.2

/-- The moved framing of a ribbon, at the time and the parameter `p`. -/
def framing (r : Fin S.graph.ribbons) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  open Classical in
  if h : ∃ e, |p.2 - level e| < M.radius then
    fderiv ℝ (Φ (leg (r, h.choose)).coupon) (M.point (r, h.choose) p) (M.frame (r, h.choose) p)
  else S.framing r p.2

/-- The moved data at the time `t`. -/
def shapeAt (t : ℝ) : Shape C :=
  ⟨S.graph, S.colouring, fun r s => M.strand r (t, s), fun r s => M.framing r (t, s), S.plaque⟩

/-- The moved core in a window. -/
theorem strand_of_mem {b : Fin S.graph.ribbons × Bool} {p : ℝ × ℝ}
    (hp : |p.2 - level b.2| < M.radius) :
    M.strand b.1 p = Φ (leg b).coupon (M.point b p) := by
  obtain ⟨r, e⟩ := b
  have h : ∃ e, |p.2 - level e| < M.radius := ⟨e, hp⟩
  rw [strand, dif_pos h, M.end_eq h.choose_spec hp]

/-- The moved framing in a window. -/
theorem framing_of_mem {b : Fin S.graph.ribbons × Bool} {p : ℝ × ℝ}
    (hp : |p.2 - level b.2| < M.radius) :
    M.framing b.1 p = fderiv ℝ (Φ (leg b).coupon) (M.point b p) (M.frame b p) := by
  obtain ⟨r, e⟩ := b
  have h : ∃ e, |p.2 - level e| < M.radius := ⟨e, hp⟩
  rw [framing, dif_pos h, M.end_eq h.choose_spec hp]

/-- Beyond the inner radius, and at the time zero, nothing has moved. -/
theorem strand_of_still (r : Fin S.graph.ribbons) {p : ℝ × ℝ}
    (hp : p.1 = 0 ∨ ∀ e, M.inner ≤ |p.2 - level e|) :
    M.strand r p = S.strand r p.2 ∧ M.framing r p = S.framing r p.2 := by
  by_cases h : ∃ e, |p.2 - level e| < M.radius
  · obtain ⟨e, he⟩ := h
    rw [M.strand_of_mem (b := (r, e)) he, M.framing_of_mem (b := (r, e)) he]
    exact M.still (r, e) p.1 p.2 he (hp.imp_right fun h => h e)
  · rw [strand, framing, dif_neg h, dif_neg h]
    exact ⟨rfl, rfl⟩

/-- At the time zero the data are the given ones. -/
theorem shapeAt_zero : M.shapeAt 0 = S := by
  have h1 : (fun r s => M.strand r (0, s)) = S.strand :=
    funext fun r => funext fun s => (M.strand_of_still r (p := (0, s)) (.inl rfl)).1
  have h2 : (fun r s => M.framing r (0, s)) = S.framing :=
    funext fun r => funext fun s => (M.strand_of_still r (p := (0, s)) (.inl rfl)).2
  rw [shapeAt, h1, h2]

/-- Near a parameter outside all windows nothing moves. -/
theorem eventually_still {p : ℝ × ℝ} (hp : ¬∃ e, |p.2 - level e| < M.radius) :
    ∀ᶠ p' in 𝓝 p, ∀ e, M.inner ≤ |(p' : ℝ × ℝ).2 - level e| := by
  simp only [not_exists, not_lt] at hp
  refine eventually_all.2 fun e => ?_
  have hc : Continuous fun w : ℝ × ℝ => |w.2 - level e| := by fun_prop
  filter_upwards [(hc.tendsto p).eventually (eventually_gt_nhds (M.inner_lt.trans_le (hp e)))]
    with w hw using hw.le

/-- The moved cores and framings are smooth. -/
theorem contDiff_strand (hS : S.IsLoose) (hΦ : IsFrontCharts S.plaque Φ W N)
    (r : Fin S.graph.ribbons) :
    ContDiff ℝ ∞ (M.strand r) ∧ ContDiff ℝ ∞ (M.framing r) := by
  rw [contDiff_iff_contDiffAt, contDiff_iff_contDiffAt, ← forall_and]
  intro p
  by_cases h : ∃ e, |p.2 - level e| < M.radius
  · obtain ⟨e, he⟩ := h
    have hev : ∀ᶠ p' in 𝓝 p, |(p' : ℝ × ℝ).2 - level e| < M.radius :=
      ((by fun_prop : Continuous fun w : ℝ × ℝ => |w.2 - level e|).tendsto p).eventually
        (eventually_lt_nhds he)
    have hn : univ ×ˢ Metric.ball (level e) M.radius ∈ 𝓝 p :=
      (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, by
        rw [Metric.mem_ball, Real.dist_eq]; exact he⟩
    have hpt : ContDiffAt ℝ ∞ (M.point (r, e)) p := (M.contDiffOn_point (r, e)).contDiffAt hn
    have hfr : ContDiffAt ℝ ∞ (M.frame (r, e)) p := (M.contDiffOn_frame (r, e)).contDiffAt hn
    constructor
    · refine ((hΦ.contDiff (leg (r, e)).coupon).contDiffAt.comp p hpt).congr_of_eventuallyEq ?_
      filter_upwards [hev] with p' hp' using M.strand_of_mem (b := (r, e)) hp'
    · refine ((((hΦ.contDiff (leg (r, e)).coupon).fderiv_right (m := ∞) le_rfl).contDiffAt.comp p hpt).clm_apply
        hfr).congr_of_eventuallyEq ?_
      filter_upwards [hev] with p' hp' using M.framing_of_mem (b := (r, e)) hp'
  · constructor
    · refine ((hS.strand_contDiff r).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [M.eventually_still h] with p' hp' using (M.strand_of_still r (.inr hp')).1
    · refine ((hS.framing_contDiff r).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [M.eventually_still h] with p' hp' using (M.strand_of_still r (.inr hp')).2

/-- A parameter of a ribbon lies in a window or outside all of them. -/
theorem strand_cases (r : Fin S.graph.ribbons) (t s : ℝ) :
    (∃ e, |s - level e| < M.radius ∧
        M.strand r (t, s) = Φ (leg (r, e)).coupon (M.point (r, e) (t, s))) ∨
      ((M.radius ≤ |s| ∧ M.radius ≤ |s - 1|) ∧ M.strand r (t, s) = S.strand r s) := by
  by_cases h : ∃ e, |s - level e| < M.radius
  · obtain ⟨e, he⟩ := h
    exact .inl ⟨e, he, M.strand_of_mem (b := (r, e)) (p := (t, s)) he⟩
  · refine .inr ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [level] using not_lt.1 fun hlt => h ⟨false, hlt⟩
    · simpa [level] using not_lt.1 fun hlt => h ⟨true, hlt⟩
    · rw [strand, dif_neg h]

/-- The moved legs are attached to their bases. -/
theorem isLegAt_shapeAt (hΦ : IsFrontCharts S.plaque Φ W N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ℓ : S.graph.Leg) :
    IsLegAt (fun s => M.strand (S.graph.legEnd ℓ).1 (t, s))
      (fun s => M.framing (S.graph.legEnd ℓ).1 (t, s)) (S.plaque ℓ.coupon)
      (S.graph.legEnd ℓ).2 ℓ.top (M.pos ℓ t) := by
  have hleg : leg (S.graph.legEnd ℓ) = ℓ := S.graph.legEnd_injective (M.legEnd_leg _)
  set b := S.graph.legEnd ℓ with hb
  obtain ⟨a, k, hk, hvel⟩ := M.velocity b t ht
  have hrad := M.radius_pos
  have hl : |level b.2 - level b.2| < M.radius := by simpa using hrad
  have hev : (fun s => M.strand b.1 (t, s)) =ᶠ[𝓝 (level b.2)]
      fun s => Φ ℓ.coupon (M.point b (t, s)) := by
    filter_upwards [((by fun_prop : Continuous fun u : ℝ => |u - level b.2|).tendsto _).eventually
      (eventually_lt_nhds hl)] with s hs
    rw [M.strand_of_mem (p := (t, s)) hs, hleg]
  have hn : univ ×ˢ Metric.ball (level b.2) M.radius ∈ 𝓝 (t, level b.2) :=
    (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, Metric.mem_ball_self hrad⟩
  have hd : DifferentiableAt ℝ (fun u => M.point b (t, u)) (level b.2) :=
    (((M.contDiffOn_point _).contDiffAt hn).differentiableAt (by simp)).comp
      (f := fun u : ℝ => (t, u)) _ (by fun_prop)
  rw [hleg] at hvel
  refine hΦ.isLegAt (g := fun u => M.point b (t, u)) (f := fun u => M.frame b (t, u)) (a := a)
    (k := k) ⟨Ioo_subset_Icc_self (M.pos_mem ℓ t ht), level_mem_Icc _⟩ hev hd ?_ ?_ hk hvel
    (M.front b t ht)
  · show M.framing b.1 _ = _
    rw [M.framing_of_mem (p := (t, level b.2)) hl, hleg]
  · show M.point b _ = _
    rw [M.at_end _ t ht, hleg]

/-- **Moved data are loose.** -/
theorem isLoose_shapeAt (hS : S.IsLoose) (hΦ : IsFrontCharts S.plaque Φ W N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (M.shapeAt t).IsLoose := by
  have hsmooth : ∀ r, ContDiff ℝ ∞ fun s => M.strand r (t, s) := fun r =>
    (M.contDiff_strand hS hΦ r).1.comp (contDiff_const.prodMk contDiff_id)
  refine
    { closed := hS.closed
      strand_contDiff := hsmooth
      framing_contDiff := fun r =>
        (M.contDiff_strand hS hΦ r).2.comp (contDiff_const.prodMk contDiff_id)
      plaque_contDiff := hS.plaque_contDiff
      framing_independent := ?_
      plaque_immersion := hS.plaque_immersion
      annular_periodic := ?_
      strand_injective := ?_
      plaque_injective := hS.plaque_injective
      strand_plaque := ?_
      legs_attached := ?_ }
  · intro r s hs
    show LinearIndependent ℝ ![deriv (fun s => M.strand r (t, s)) s, M.framing r (t, s)]
    by_cases h : ∃ e, |s - level e| < M.radius
    · obtain ⟨e, he⟩ := h
      have hn : univ ×ˢ Metric.ball (level e) M.radius ∈ 𝓝 (t, s) :=
        (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, by
          rw [Metric.mem_ball, Real.dist_eq]; exact he⟩
      have hd : DifferentiableAt ℝ (fun u => M.point (r, e) (t, u)) s :=
        (((M.contDiffOn_point (r, e)).contDiffAt hn).differentiableAt (by simp)).comp
          (f := fun u : ℝ => (t, u)) s (by fun_prop)
      have hev : (fun u => M.strand r (t, u)) =ᶠ[𝓝 s]
          fun u => Φ (leg (r, e)).coupon (M.point (r, e) (t, u)) := by
        filter_upwards [((by fun_prop : Continuous fun u : ℝ => |u - level e|).tendsto s).eventually
          (eventually_lt_nhds he)] with u hu using M.strand_of_mem (b := (r, e)) (p := (t, u)) hu
      rw [hev.deriv_eq, deriv_comp_space (hΦ.differentiable _ _) hd,
        M.framing_of_mem (b := (r, e)) (p := (t, s)) he]
      refine LinearIndependent.pair_iff.2 fun a c hac => ?_
      rw [← map_smul, ← map_smul, ← map_add] at hac
      exact LinearIndependent.pair_iff.1 (M.independent (r, e) t ht s hs he) a c
        (injective_of_det3_pos _ (hΦ.det_pos _ _ (M.mem (r, e) t ht s hs he))
          (hac.trans (map_zero _).symm))
    · have hev : (fun u => M.strand r (t, u)) =ᶠ[𝓝 s] S.strand r := by
        filter_upwards [((by fun_prop : Continuous fun u : ℝ => (t, u)).tendsto s).eventually
          (M.eventually_still (p := (t, s)) h)] with u hu using (M.strand_of_still r (.inr hu)).1
      rw [hev.deriv_eq, (M.strand_of_still r (p := (t, s)) (.inr
        (M.eventually_still (p := (t, s)) h).self_of_nhds)).2]
      exact hS.framing_independent r s hs
  · intro r hr
    have h := S.graph.annular_legEnd (leg (r, false))
    rw [M.legEnd_leg] at h
    exact absurd h (by
      change S.graph.annular r = true at hr
      simp [hr])
  · intro r r' s hs s' hs' heq
    change M.strand r (t, s) = M.strand r' (t, s') at heq
    rcases M.strand_cases r t s with ⟨e, he, h⟩ | ⟨⟨h0, h1⟩, h⟩ <;>
      rcases M.strand_cases r' t s' with ⟨e', he', h'⟩ | ⟨⟨h0', h1'⟩, h'⟩ <;>
      rw [h, h'] at heq
    · obtain ⟨hc, hv⟩ := hΦ.inj _ _ _ (M.mem (r, e) t ht s hs he) _
        (M.mem (r', e') t ht s' hs' he') heq
      obtain ⟨hb, hss⟩ := M.separate (r, e) (r', e') t ht hc s hs he s' hs' he' hv
      exact ⟨congrArg Prod.fst hb, .inl hss⟩
    · exact absurd heq (M.avoid (r, e) t ht s hs he r' s' hs' h0' h1')
    · exact absurd heq.symm (M.avoid (r', e') t ht s' hs' he' r s hs h0 h1)
    · exact hS.strand_injective r r' s hs s' hs' heq
  · intro r c s hs q hq heq
    change M.strand r (t, s) = S.plaque c q at heq
    rcases M.strand_cases r t s with ⟨e, he, h⟩ | ⟨⟨h0, h1⟩, h⟩ <;> rw [h] at heq
    · obtain ⟨hc, hv⟩ := hΦ.inj _ c _ (M.mem (r, e) t ht s hs he) _ (hΦ.mem q hq)
        (heq.trans (hΦ.eq_plaque c q).symm)
      obtain rfl : s = level e := M.plane (r, e) t ht s hs he (by rw [hv]) (by rw [hv]; exact hq)
      rw [M.at_end (r, e) t ht] at hv
      simp only [Prod.ext_iff] at hv
      refine ⟨e, (leg (r, e)).top, ?_, rfl, hv.2.2.symm⟩
      rw [← hc]
      have := S.graph.legEnd_mem (leg (r, e))
      rwa [M.legEnd_leg] at this
    · obtain ⟨e, top, -, rfl, -⟩ := hS.strand_plaque r c s hs q hq heq
      exfalso
      have := M.radius_pos
      cases e <;> simp [level] at h0 h1 <;> linarith
  · intro c top
    refine ⟨List.ofFn fun i => M.pos ⟨c, top, i⟩ t,
      List.sortedLT_ofFn_iff.2 (M.pos_strictMono c top t ht),
      fun x hx => ?_, List.forall₂_iff_get.2 ⟨by simp [shapeAt], fun i hi hi' => ?_⟩⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact M.pos_mem _ t ht
    · simp only [List.get_ofFn]
      exact M.isLegAt_shapeAt hΦ ht ⟨c, top, ⟨i, hi⟩⟩

/-- Moved data stay in the set that holds the data and the charts. -/
theorem shapePoints_shapeAt_subset (hΦ : IsFrontCharts S.plaque Φ W N) (hSN : shapePoints S ⊆ N)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : shapePoints (M.shapeAt t) ⊆ N := by
  rintro p (hp | hp)
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    show M.strand r (t, s) ∈ N
    rcases M.strand_cases r t s with ⟨e, he, h⟩ | ⟨-, h⟩ <;> rw [h]
    · exact hΦ.mapsTo _ (M.mem (r, e) t ht s hs he)
    · exact hSN (strand_mem_shapePoints (S := S) r hs)
  · exact hSN (Or.inr hp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {o : Manifold.Orientation I X} {ψ : ℝ × ℝ × ℝ → X}

/-- **A motion in windows is an isotopy.** -/
theorem isLooseIsotopic (hS : S.IsLoose) (hψ : IsSpaceChart o ψ N)
    (hΦ : IsFrontCharts S.plaque Φ W N) (hSN : shapePoints S ⊆ N) {T T' : InManifold C o}
    (h0 : T.figure = Figure.image I ψ (shapeFigure S))
    (h1 : T'.figure = Figure.image I ψ (shapeFigure (M.shapeAt 1))) :
    IsLooseIsotopic univ T T' := by
  let F : LooseFamily C :=
    { graph := S.graph
      colouring := S.colouring
      strand := M.strand
      framing := M.framing
      plaque := fun c p => S.plaque c p.2
      strand_contDiff := fun r => (M.contDiff_strand hS hΦ r).1
      framing_contDiff := fun r => (M.contDiff_strand hS hΦ r).2
      plaque_contDiff := fun c => (hS.plaque_contDiff c).comp contDiff_snd
      isLoose := fun t ht => M.isLoose_shapeAt hS hΦ ht }
  refine .rel _ _ ⟨ψ, N, F, hψ,
    fun t ht => ⟨M.shapePoints_shapeAt_subset hΦ hSN ht, subset_univ _⟩, ?_, h1⟩
  change T.figure = Figure.image I ψ (shapeFigure (M.shapeAt 0))
  rw [M.shapeAt_zero]
  exact h0

end WindowMove

end StandardForms.SkeinBaseChange

end
