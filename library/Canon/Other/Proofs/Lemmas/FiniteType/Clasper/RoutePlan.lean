import Canon.Other.Proofs.Lemmas.Analysis.IncreasingFixedOutside
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.BandSlide
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.BandInsert

/-!
# The plan of the band of a route

Seen from above the bundle runs along its route out to a rest beyond the disc and back, and the
line beside the arm steps across the row of the disc and back. Where the crossings lie low they
are over a short band, everywhere they are over the plan of the route.

## Main definitions

* `Canon.Clasper.RouteData.carryEnd`, `Canon.Clasper.RouteData.bandPlan`,
  `Canon.Clasper.RouteData.routePlan`;
* `Canon.Clasper.BandShape.Clock.loop`: the loops of the points, with the times of the band slide.

## Main results

* `Canon.Clasper.BandShape.exists_clock`
* `Canon.Clasper.BandShape.Clock.isTracks_loop`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (point shadow chartArcs IsArcs IsTracks)
open RouteData (leafPoint leafPoint_im_mem)

namespace RouteData

variable {M : LeafModel} (D : RouteData M)

open Classical in
/-- Where the points rest at the far end of their loops. -/
def carryEnd (q : ℂ) : ℂ :=
  if q ∈ D.bundle then ⟨q.re + D.route.phi D.Zc, 0⟩
  else if q = leafPoint (M := M) then ⟨0, -11 / 4⟩ else q

/-- The band round the legs and the path of the line beside the arm. -/
def bandPlan : Set ℂ :=
  {w | w.im = 0 ∧ w.re ∈ Icc (-1 / 2 : ℝ) 2 ∨ w.re = 0 ∧ w.im ∈ Icc (-11 / 4 : ℝ) 3}

/-- The plan of the route. -/
def routePlan : Set ℂ :=
  {w | w.re ∈ D.route.I ∧ w.im ∈ Icc D.route.L 0 ∨ w.im = 0 ∧ w.re ∈ Icc (-9 / 2 : ℝ) (29 / 10)}

lemma carryEnd_bundle {a : ℝ} (ha : a ∈ D.route.I) :
    D.carryEnd ⟨a, D.route.L⟩ = ⟨a + D.route.phi D.Zc, 0⟩ := by
  rw [carryEnd, if_pos (show (⟨a, D.route.L⟩ : ℂ) ∈ D.bundle from ⟨a, ha, rfl⟩)]

/-- Loops of the band of a route: the bundle runs in one time along the plan of the route to the
rest beyond the disc and back, the line beside the arm crosses the row only while the bundle is
away, and the other points stand. -/
structure IsBandLoop (D : RouteData M) (σ : ℂ → ℝ → ℂ) : Prop where
  rest : ∀ q ∈ D.points, q ∉ D.bundle → q ≠ leafPoint (M := M) → ∀ t, σ q t = q
  at_half : ∀ q ∈ D.points, σ q (1 / 2) = D.carryEnd q
  mem_routePlan : ∀ q ∈ D.bundle, ∀ t, σ q t ∈ D.routePlan
  arrived : ∀ q ∈ D.bundle, ∀ t, σ (leafPoint (M := M)) t ≠ leafPoint (M := M) →
    σ q t = D.carryEnd q
  coordinates : ∃ (η ρ : ℝ → ℝ) (ξ : ℝ → ℝ → ℝ),
    (∀ t, σ (leafPoint (M := M)) t = ⟨0, η t⟩ ∧
      η t ∈ Icc (-11 / 4 : ℝ) (leafPoint (M := M)).im ∧ ρ t ∈ Icc D.route.L 0) ∧
    (∀ a ∈ D.route.I, ∀ t, σ ⟨a, D.route.L⟩ t = ⟨ξ a t, ρ t⟩ ∧
      ξ a t ∈ Icc (-9 / 2 : ℝ) (29 / 10) ∧ (ξ a t ≠ a → ρ t = 0) ∧ (η t ≤ 0 → 0 < ξ a t) ∧
      ∀ a' ∈ D.route.I, a < a' → ξ a t < ξ a' t) ∧
    (∀ t, η t ≤ 0 → ρ t = 0) ∧ ρ (1 / 2) = 0

lemma carryEnd_leafPoint : D.carryEnd (leafPoint (M := M)) = ⟨0, -11 / 4⟩ := by
  rw [carryEnd, if_neg D.leafPoint_notMem_bundle, if_pos rfl]

/-- Before the window the route is west of the column. -/
theorem lt_neg_two {a u : ℝ} (ha : a ∈ D.route.I) (hu : u ≤ D.route.Za) :
    a + D.route.phi u < -2 := by
  have := D.monotoneOn_phi (hu.trans (D.Za_le_Zb.trans D.Zb_le_Zc))
    (D.Za_le_Zb.trans D.Zb_le_Zc : D.route.Za ≤ D.Zc) hu
  linarith [(D.route.covers a ha).1]

/-- From the window up to the end of the rest the route is east of the column. -/
theorem two_lt {a u : ℝ} (ha : a ∈ D.route.I) (hu : u ∈ Icc D.route.Zb D.Zd) :
    2 < a + D.route.phi u := by
  have h2 := (D.route.covers a ha).2
  rcases le_total u D.Zc with h | h
  · linarith [D.monotoneOn_phi D.Zb_le_Zc h hu.1]
  · rw [D.phi_flat u ⟨h, hu.2⟩]
    linarith [D.monotoneOn_phi D.Zb_le_Zc (mem_Iic.2 le_rfl) D.Zb_le_Zc]

/-- The far end of the loop of a line of the bundle. -/
theorem end_mem {a : ℝ} (ha : a ∈ D.route.I) :
    a + D.route.phi D.Zc ∈ Ioc (2 : ℝ) (29 / 10) :=
  ⟨D.two_lt ha ⟨D.Zb_le_Zc, D.Zc_lt_Zd.le⟩, (D.phi_mem a (.inr ha) _).2⟩

/-- The rest is within the times of the route. -/
theorem rest_subset {a : ℝ} (ha : a ∈ D.route.I) :
    D.route.zt < D.Zc ∧ D.Zd < D.route.ztop := by
  have h : ∀ u ∈ Icc D.route.Zb D.Zd, u ∈ Ioo D.route.zt D.route.ztop := fun u hu => by
    by_contra hn
    have := D.two_lt ha hu
    rw [D.route.phi_eq_zero u hn, add_zero] at this
    linarith [(D.abscissa_mem a (.inr ha)).2]
  exact ⟨(h _ ⟨D.Zb_le_Zc, D.Zc_lt_Zd.le⟩).1,
    (h _ ⟨D.Zb_le_Zc.trans D.Zc_lt_Zd.le, le_rfl⟩).2⟩

/-- The far ends of the loops are not at the other leaves of the tree. -/
theorem carryEnd_notMem {q : ℂ} (hq : q ∈ D.points \ M.S) : D.carryEnd q ∉ M.S := by
  intro h
  by_cases hb : q ∈ D.bundle
  · obtain ⟨a, ha, rfl⟩ := hb
    rw [D.carryEnd_bundle ha] at h
    obtain ⟨h1, h2⟩ := D.end_mem ha
    exact disjoint_left.1 M.others_outside h
      (.inr ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, by norm_num⟩)
  by_cases hp : q = leafPoint (M := M)
  · rw [hp, D.carryEnd_leafPoint] at h
    exact disjoint_left.1 M.others_outside h (.inr ⟨by norm_num, by norm_num⟩)
  · rw [carryEnd, if_neg hb, if_neg hp] at h
    exact hq.2 h

/-- The plan of a line of the bundle is in the plan of the route. -/
theorem curve_mem_routePlan {a : ℝ} (ha : a ∈ D.route.I) (u : ℝ) :
    (⟨a + D.route.phi u, D.route.L * (1 - D.route.kappa u)⟩ : ℂ) ∈ D.routePlan := by
  obtain ⟨h1, h2, -⟩ := D.curve_plan_mem ha u
  by_cases h : D.route.phi u = 0
  · exact .inl ⟨by simpa [h] using ha, h2⟩
  · exact .inr ⟨by simp [D.route.kappa_eq_one u h], h1⟩

end RouteData

namespace BandShape

variable {M : LeafModel} {D : RouteData M} (B : BandShape D)

/-- The height of a line of the bundle along the band. -/
def bandHeight (a u : ℝ) : ℝ := u + D.route.bump (fun _ x => -B.dip x) a u

theorem bandHeight_le (a u : ℝ) : B.bandHeight a u ≤ u := by
  classical
  simp only [bandHeight, LeafRoute.bump]
  split <;> linarith [B.dip_nonneg (a + D.route.phi u)]

/-- Where two lines of the bundle cross, the earlier one is lower. -/
theorem bandHeight_lt {a a' u u' : ℝ} (ha : a ∈ D.route.I) (hlt : u < u')
    (hx : a + D.route.phi u = a' + D.route.phi u') : B.bandHeight a u < B.bandHeight a' u' := by
  classical
  by_cases h0 : D.route.bump (fun _ x => -B.dip x) a' u' = 0
  · rw [bandHeight, bandHeight, h0, add_zero]
    exact (B.bandHeight_le a u).trans_lt hlt
  have hw' : u' ∈ Icc D.route.Za D.route.Zb := by_contra fun h => h0 (if_neg h)
  obtain ⟨η, hη, hd⟩ := B.dip_eq_zero
  have hx2 : |a' + D.route.phi u'| < 2 := by
    by_contra h
    simp only [LeafRoute.bump, if_pos hw'] at h0
    exact h0 (by rw [hd _ (by linarith [not_lt.1 h]), neg_zero])
  have hw : u ∈ Icc D.route.Za D.route.Zb := by
    refine ⟨?_, hlt.le.trans hw'.2⟩
    by_contra h
    linarith [D.lt_neg_two ha (not_le.1 h).le, (abs_lt.1 hx2).1]
  simp only [bandHeight, LeafRoute.bump, if_pos hw, if_pos hw', ← hx]
  linarith

/-- On the column a line of the bundle is at the height of the band or above the way back. -/
theorem bandHeight_column {a u : ℝ} (ha : a ∈ D.route.I) (hx : a + D.route.phi u = 0) :
    (u ∈ Icc D.route.Za D.route.Zb ∧
        B.bandHeight a u = D.route.level a + D.route.psi 0 - B.dip 0) ∨
      (D.Zd < u ∧ D.route.top < B.bandHeight a u) := by
  classical
  by_cases hw : u ∈ Icc D.route.Za D.route.Zb
  · left
    refine ⟨hw, ?_⟩
    have hl := D.route.level_eq a ha u hw
    rw [hx] at hl
    simp only [bandHeight, LeafRoute.bump, if_pos hw, hx]
    linarith
  · right
    have hd : D.Zd < u := by
      by_contra h
      rcases not_and_or.1 hw with h' | h' <;> rw [not_le] at h'
      · linarith [D.lt_neg_two ha h'.le]
      · linarith [D.two_lt ha ⟨h'.le, not_lt.1 h⟩]
    refine ⟨hd, ?_⟩
    have h := D.route.lt_outside a ha u hw (by rw [hx]; norm_num)
    simp only [bandHeight, LeafRoute.bump, if_neg hw, add_zero]
    linarith [D.route.psi_nonneg (a + D.route.phi u)]

/-- Low points of the bundle are before the route or over the band round the legs. -/
theorem bandHeight_low {a u : ℝ} (ha : a ∈ D.route.I) (h : B.bandHeight a u ≤ M.hi) :
    u < D.route.zt ∨ (⟨a + D.route.phi u, D.route.L * (1 - D.route.kappa u)⟩ : ℂ) ∈
      RouteData.bandPlan := by
  classical
  by_cases hw : u ∈ Icc D.route.Za D.route.Zb
  swap
  · simp only [bandHeight, LeafRoute.bump, if_neg hw, add_zero] at h
    exact .inl (by linarith [D.hi_lt_top, D.top_lt_zt])
  right
  set x := a + D.route.phi u with hx
  have hl := D.route.level_eq a ha u hw
  simp only [bandHeight, LeafRoute.bump, if_pos hw] at h
  have hx2 : |x| < 2 := by
    by_contra hn
    obtain ⟨η, hη, h0⟩ := B.dip_eq_zero
    rw [h0 x (by linarith [not_lt.1 hn])] at h
    linarith [D.hi_lt_top, D.top_lt_zt, (D.route.window_subset hw).1]
  have hxI : x ∈ Icc (-2 : ℝ) 2 := ⟨(abs_lt.1 hx2).1.le, (abs_lt.1 hx2).2.le⟩
  have hk := D.route.kappa_eq_one u fun h0 => by
    linarith [(D.abscissa_mem a (.inr ha)).2, hxI.1]
  refine .inl ⟨by simp [hk], ?_⟩
  rcases lt_or_ge (D.route.level a + D.route.psi x - B.dip x) M.lo with hlo | hlo
  · obtain ⟨h1, h2⟩ := B.below a ha x hxI hlo
    exact ⟨h1.le, by dsimp; linarith⟩
  · rcases B.legs a ha x hxI ⟨hlo, by linarith⟩ with ⟨hl', -⟩ | ⟨hl', -⟩ <;>
      obtain ⟨h1, h2⟩ := abs_lt.1 hl' <;> constructor <;> dsimp <;> linarith

/-- Clocks for the band slide: `r` for the bundle, which rests during the layers, `r'` for the
other lines, and a height `b` between the bottom of the band and the tree. -/
structure Clock (B : BandShape D) where
  /-- The clock of the bundle. -/
  r : ℝ → ℝ
  /-- The clock of the other lines. -/
  r' : ℝ → ℝ
  /-- A height above the bottom of the band, below the tree. -/
  b : ℝ
  contDiff_r : ContDiff ℝ ∞ r
  contDiff_r' : ContDiff ℝ ∞ r'
  deriv_r_pos : ∀ z, 0 < deriv r z
  deriv_r'_pos : ∀ z, 0 < deriv r' z
  r_outside : ∀ z ∉ Ioo (0 : ℝ) 1, r z = D.Lo + (D.Hi - D.Lo) * z
  r'_outside : ∀ z ∉ Ioo (0 : ℝ) 1, r' z = D.Lo + (D.Hi - D.Lo) * z
  r_quarter : D.route.I.Nonempty →
    r (1 / 4) = D.route.zt ∧ r (3 / 8) = D.Zc ∧ r (7 / 8) = D.Zd
  b_lt : b < M.lo
  y_le_b : ∀ u ≤ b, B.y u = (leafPoint (M := M)).im
  height_le_b : ∀ a ∈ D.route.I, D.route.level a + D.route.psi 0 - B.dip 0 ≤ b
  r'_three_eighths : r' (3 / 8) = b
  r'_half : r' (1 / 2) = (M.lo + M.hi) / 2
  r'_three_quarters : r' (3 / 4) = M.hi
  r'_seven_eighths : r' (7 / 8) = D.route.top

/-- There are clocks. -/
theorem exists_clock : Nonempty (Clock B) := by
  have hL := Lo_lt_Hi (D := D)
  have hw := sub_pos.2 hL
  set nu : ℝ → ℝ := fun u => (u - D.Lo) / (D.Hi - D.Lo)
  set tim : ℝ → ℝ := fun z => D.Lo + (D.Hi - D.Lo) * z
  have htn : ∀ u, tim (nu u) = u := fun u => by
    simp only [tim, nu, mul_div_cancel₀ _ hw.ne', add_sub_cancel]
  have hnu : StrictMono nu := fun u v h => div_lt_div_of_pos_right (by linarith) hw
  have hmem : ∀ {u}, u ∈ Ioo D.Lo D.Hi → nu u ∈ Ioo (0 : ℝ) 1 := fun {u} hu =>
    ⟨div_pos (by linarith [hu.1]) hw, (div_lt_one hw).2 (by linarith [hu.2])⟩
  have hout : ∀ {f : ℝ → ℝ}, (∀ z ∉ Ioo (0 : ℝ) 1, f z = z) →
      ∀ z ∉ Ioo (0 : ℝ) 1, tim (f z) = tim z := fun hf z hz => by rw [hf z hz]
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ z, 0 < deriv f z) →
      ContDiff ℝ ∞ (fun z => tim (f z)) ∧ ∀ z, 0 < deriv (fun z => tim (f z)) z := by
    intro f hf hf'
    refine ⟨contDiff_const.add (contDiff_const.mul hf), fun z => ?_⟩
    have := (((hf.differentiable (by simp) z).hasDerivAt.const_mul (D.Hi - D.Lo)).const_add D.Lo)
    rw [show deriv (fun z => tim (f z)) z = _ from this.deriv]
    exact mul_pos hw (hf' z)
  obtain ⟨b₀, ⟨hb₀, hb₀'⟩, hyb⟩ := B.y_foot
  obtain ⟨b, hb, hmax⟩ := ((D.finite_I.image fun a => D.route.level a + D.route.psi 0 - B.dip 0
    ).insert b₀).exists_maximalFor id _ (insert_nonempty _ _)
  have hbmax : ∀ c ∈ insert b₀ ((fun a => D.route.level a + D.route.psi 0 - B.dip 0) '' D.route.I),
      c ≤ b := fun c hc => by
    by_contra h
    exact h (hmax hc (le_of_not_ge h))
  have hblo : b < M.lo := by
    rcases hb with rfl | ⟨a, ha, rfl⟩
    exacts [hb₀', (B.bottom a ha).1]
  have hyb' : ∀ u ≤ b, B.y u = (leafPoint (M := M)).im := by
    rcases hb with rfl | ⟨a, ha, rfl⟩
    exacts [hyb, (B.bottom a ha).2]
  have hLb : D.Lo < b := hb₀.trans_le (hbmax b₀ (mem_insert _ _))
  have hlh := M.lo_lt_hi
  obtain ⟨g, hg, hg', hg0, hgp⟩ := exists_increasing_fixed_outside (l := 0) (r := 1) 3
    ![3 / 8, 1 / 2, 3 / 4, 7 / 8]
    ![nu b, nu ((M.lo + M.hi) / 2), nu M.hi, nu D.route.top]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> norm_num)
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp <;> apply hnu <;> linarith [D.hi_lt_top])
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by
      have := D.zt_le_ztop; have := D.ztop_lt; have := D.hi_lt_top; have := D.top_lt_zt
      fin_cases i <;> simp <;> apply hmem <;> constructor <;> linarith)
  obtain ⟨f, hf, hf', hf0, hfp⟩ : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z, 0 < deriv f z) ∧
      (∀ z ∉ Ioo (0 : ℝ) 1, f z = z) ∧ (D.route.I.Nonempty →
        f (1 / 4) = nu D.route.zt ∧ f (3 / 8) = nu D.Zc ∧ f (7 / 8) = nu D.Zd) := by
    rcases D.route.I.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · exact ⟨id, contDiff_id, fun z => by simp, fun _ _ => rfl, fun hne => absurd h hne.ne_empty⟩
    obtain ⟨h1, h2⟩ := D.rest_subset ha
    obtain ⟨f, hf, hf', hf0, hfp⟩ := exists_increasing_fixed_outside (l := 0) (r := 1) 2
      ![1 / 4, 3 / 8, 7 / 8] ![nu D.route.zt, nu D.Zc, nu D.Zd]
      (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> norm_num)
      (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i <;> simp <;> apply hnu <;> linarith [D.Zc_lt_Zd])
      (fun i => by fin_cases i <;> norm_num)
      (fun i => by
        have := D.Lo_lt_zt; have := D.ztop_lt; have := D.Zc_lt_Zd
        fin_cases i <;> simp <;> apply hmem <;> constructor <;> linarith)
    exact ⟨f, hf, hf', hf0, fun _ => ⟨hfp 0, hfp 1, hfp 2⟩⟩
  exact ⟨{
    r := fun z => tim (f z)
    r' := fun z => tim (g z)
    b := b
    contDiff_r := (hd hf hf').1
    contDiff_r' := (hd hg hg').1
    deriv_r_pos := (hd hf hf').2
    deriv_r'_pos := (hd hg hg').2
    r_outside := hout hf0
    r'_outside := hout hg0
    r_quarter := fun hI => by
      obtain ⟨e0, e1, e2⟩ := hfp hI
      simp only [e0, e1, e2, htn, and_self]
    b_lt := hblo
    y_le_b := hyb'
    height_le_b := fun a ha => hbmax _ (mem_insert_of_mem _ ⟨a, ha, rfl⟩)
    r'_three_eighths := by simpa [htn] using congrArg tim (hgp 0)
    r'_half := by simpa [htn] using congrArg tim (hgp 1)
    r'_three_quarters := by simpa [htn] using congrArg tim (hgp 2)
    r'_seven_eighths := by simpa [htn] using congrArg tim (hgp 3) }⟩

namespace Clock

variable {B} (c : Clock B)

theorem strictMono_r : StrictMono c.r := strictMono_of_deriv_pos c.deriv_r_pos

theorem strictMono_r' : StrictMono c.r' := strictMono_of_deriv_pos c.deriv_r'_pos

/-- A line of the bundle rests for the times of the layers and is on its row before. -/
theorem r_rest {a : ℝ} (ha : a ∈ D.route.I) {z : ℝ} :
    (z ≤ 1 / 4 → c.r z ≤ D.route.zt) ∧ (z ∈ Icc (3 / 8 : ℝ) (7 / 8) → c.r z ∈ Icc D.Zc D.Zd) := by
  obtain ⟨e0, e1, e2⟩ := c.r_quarter ⟨a, ha⟩
  exact ⟨fun h => e0 ▸ c.strictMono_r.monotone h,
    fun h => ⟨e1 ▸ c.strictMono_r.monotone h.1, e2 ▸ c.strictMono_r.monotone h.2⟩⟩

theorem y_early {z : ℝ} (hz : z ≤ 3 / 8) : B.y (c.r' z) = (leafPoint (M := M)).im :=
  c.y_le_b _ (c.r'_three_eighths ▸ c.strictMono_r'.monotone hz)

theorem y_late {z : ℝ} (hz : 7 / 8 ≤ z) : B.y (c.r' z) = (leafPoint (M := M)).im := by
  refine B.y_outside _ fun h => ?_
  linarith [h.2, c.r'_seven_eighths, c.strictMono_r'.monotone hz]

theorem y_rest {z : ℝ} (hz : z ∈ Icc (1 / 2 : ℝ) (3 / 4)) : B.y (c.r' z) = -11 / 4 := by
  refine B.y_middle _ ⟨?_, c.r'_three_quarters ▸ c.strictMono_r'.monotone hz.2⟩
  linarith [c.r'_half, c.strictMono_r'.monotone hz.1, M.lo_lt_hi]

/-- Where a line of the bundle and the line beside the arm cross in the plan, the times order
them as the heights do. -/
theorem cross {a z z' : ℝ} (ha : a ∈ D.route.I)
    (e : (⟨a + D.route.phi (c.r z), D.route.L * (1 - D.route.kappa (c.r z))⟩ : ℂ) =
      ⟨0, B.y (c.r' z')⟩) :
    (z < z' ∧ B.bandHeight a (c.r z) < c.r' z') ∨
      (z' < z ∧ c.r' z' < B.bandHeight a (c.r z)) := by
  obtain ⟨e0, e1⟩ := Complex.mk.injEq .. ▸ e
  have hk := D.route.kappa_eq_one (c.r z) fun h0 => by
    linarith [(D.abscissa_mem a (.inr ha)).2]
  rw [hk, sub_self, mul_zero] at e1
  have hy : B.y (c.r' z') ≠ (leafPoint (M := M)).im := by
    rw [← e1]
    linarith [(leafPoint_im_mem (M := M)).1]
  have h1 : 3 / 8 < z' := by
    by_contra h
    exact hy (c.y_early (not_lt.1 h))
  have h2 : z' < 7 / 8 := by
    by_contra h
    exact hy (c.y_late (not_lt.1 h))
  obtain ⟨-, q1, q2⟩ := c.r_quarter ⟨a, ha⟩
  rcases B.bandHeight_column ha e0 with ⟨hu, hH⟩ | ⟨hu, hH⟩
  · left
    have hz : z ≤ 3 / 8 := by
      by_contra h
      linarith [hu.2, c.strictMono_r (not_le.1 h), D.Zb_le_Zc]
    refine ⟨hz.trans_lt h1, ?_⟩
    linarith [c.height_le_b a ha, c.r'_three_eighths, c.strictMono_r' h1]
  · right
    have hz : 7 / 8 < z := by
      by_contra h
      linarith [c.strictMono_r.monotone (not_lt.1 h)]
    exact ⟨h2.trans hz, by linarith [c.r'_seven_eighths, c.strictMono_r' h2]⟩

open Classical in
/-- The loops of the points: the plan of the band by the clocks, from the first quarter on. -/
def loop (q : ℂ) (t : ℝ) : ℂ :=
  if q ∈ D.bundle then ⟨q.re + D.route.phi (c.r (1 / 4 + 3 / 4 * t)),
    D.route.L * (1 - D.route.kappa (c.r (1 / 4 + 3 / 4 * t)))⟩
  else if q = leafPoint (M := M) then ⟨0, B.y (c.r' (1 / 4 + 3 / 4 * t))⟩ else q

theorem loop_bundle {a : ℝ} (ha : a ∈ D.route.I) (t : ℝ) :
    c.loop ⟨a, D.route.L⟩ t = ⟨a + D.route.phi (c.r (1 / 4 + 3 / 4 * t)),
      D.route.L * (1 - D.route.kappa (c.r (1 / 4 + 3 / 4 * t)))⟩ := by
  rw [loop, if_pos (show (⟨a, D.route.L⟩ : ℂ) ∈ D.bundle from ⟨a, ha, rfl⟩)]

theorem loop_leafPoint (t : ℝ) :
    c.loop (leafPoint (M := M)) t = ⟨0, B.y (c.r' (1 / 4 + 3 / 4 * t))⟩ := by
  rw [loop, if_neg D.leafPoint_notMem_bundle, if_pos rfl]

theorem loop_other {q : ℂ} (hb : q ∉ D.bundle) (hp : q ≠ leafPoint (M := M)) (t : ℝ) :
    c.loop q t = q := by rw [loop, if_neg hb, if_neg hp]

/-- A bundle line has arrived before the line beside the arm starts, and leaves after it is
back. -/
theorem loop_bundle_of_leafPoint_moved {a : ℝ} (ha : a ∈ D.route.I) {t : ℝ}
    (h : c.loop (leafPoint (M := M)) t ≠ leafPoint (M := M)) :
    c.loop ⟨a, D.route.L⟩ t = D.carryEnd ⟨a, D.route.L⟩ := by
  have hne : B.y (c.r' (1 / 4 + 3 / 4 * t)) ≠ (leafPoint (M := M)).im := fun e =>
    h (by rw [loop_leafPoint, e]; rfl)
  have hz : 1 / 4 + 3 / 4 * t ∈ Icc (3 / 8 : ℝ) (7 / 8) :=
    ⟨le_of_not_ge fun h' => hne (c.y_early h'), le_of_not_ge fun h' => hne (c.y_late h')⟩
  have hu := (c.r_rest ha).2 hz
  have hφ := D.phi_flat _ hu
  rw [c.loop_bundle ha, D.carryEnd_bundle ha, hφ, D.route.kappa_eq_one _ fun h0 => by
    rw [hφ] at h0; linarith [(D.end_mem ha).1, (D.abscissa_mem a (.inr ha)).2]]
  simp

/-- The loops rest at the far ends during the middle third. -/
theorem loop_wait {q : ℂ} (hq : q ∈ D.points) {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    c.loop q t = D.carryEnd q := by
  rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, -⟩⟩
  · obtain ⟨a, ha, rfl⟩ := hb
    have hu := (c.r_rest ha (z := 1 / 4 + 3 / 4 * t)).2
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hφ := D.phi_flat _ hu
    rw [c.loop_bundle ha, D.carryEnd_bundle ha, hφ, D.route.kappa_eq_one _ fun h0 => by
      rw [hφ] at h0; linarith [(D.end_mem ha).1, (D.abscissa_mem a (.inr ha)).2]]
    simp
  · rw [c.loop_leafPoint, c.y_rest ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      RouteData.carryEnd, if_neg hb, if_pos rfl]
  · rw [c.loop_other hb hp, RouteData.carryEnd, if_neg hb, if_neg hp]

/-- The loops are tracks. -/
theorem isTracks_loop : IsTracks D.C' D.points c.loop := by
  have hL := D.L_lt
  have hC : ∀ w : ℂ, w.re ∈ Icc (-5 : ℝ) 7 → w.im ∈ Icc (D.route.L - 4) 4 → w ∈ D.C' :=
    fun w h1 h2 => interior_subset (D.rect_subset ⟨h1, h2⟩)
  have hlin : ContDiff ℝ ∞ fun t : ℝ => 1 / 4 + 3 / 4 * t :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hmk : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun t => (⟨f t, g t⟩ : ℂ) := fun hf hg => by
    rw [show (fun t => (⟨_, _⟩ : ℂ)) = fun t => Complex.equivRealProdCLM.symm (_, _) from rfl]
    exact Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  refine ⟨fun q hq => ?_, fun q hq t ht => ?_, fun q hq t => ?_, fun q hq q' hq' t e => ?_⟩
  · rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, -⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [funext (c.loop_bundle ha)]
      exact hmk (contDiff_const.add (D.route.contDiff_phi.comp (c.contDiff_r.comp hlin)))
        (contDiff_const.mul (contDiff_const.sub
          (D.route.contDiff_kappa.comp (c.contDiff_r.comp hlin))))
    · rw [funext c.loop_leafPoint]
      exact hmk contDiff_const (B.contDiff_y.comp (c.contDiff_r'.comp hlin))
    · rw [funext (c.loop_other hb hp)]
      exact contDiff_const
  · rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, -⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      have hu : c.r (1 / 4 + 3 / 4 * t) ∉ Ioo D.route.zt D.route.ztop := fun hm => by
        rcases not_and_or.1 ht with h | h <;> rw [not_lt] at h
        · linarith [(c.r_rest ha (z := 1 / 4 + 3 / 4 * t)).1 (by linarith), hm.1]
        · rw [c.r_outside _ fun h' => by linarith [h'.2]] at hm
          nlinarith [hm.2, D.ztop_lt, Lo_lt_Hi (D := D)]
      rw [c.loop_bundle ha, D.route.phi_eq_zero _ hu, D.route.kappa_eq_zero _ hu]
      simp
    · rw [c.loop_leafPoint]
      rcases not_and_or.1 ht with h | h <;> rw [not_lt] at h
      · rw [c.y_early (by linarith)]; rfl
      · rw [c.y_late (by linarith)]; rfl
    · exact c.loop_other hb hp t
  · rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, hS | ⟨e1, e2⟩⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [c.loop_bundle ha]
      obtain ⟨h1, h2, -⟩ := D.curve_plan_mem ha (c.r (1 / 4 + 3 / 4 * t))
      exact hC _ ⟨by linarith [h1.1], by linarith [h1.2]⟩
        ⟨by dsimp; linarith [h2.1], by dsimp; linarith [h2.2]⟩
    · rw [c.loop_leafPoint]
      obtain ⟨h1, h2⟩ := B.y_mem (c.r' (1 / 4 + 3 / 4 * t))
      exact hC _ ⟨by norm_num, by norm_num⟩ ⟨by dsimp; linarith, by
        dsimp; linarith [(leafPoint_im_mem (M := M)).2]⟩
    · rw [c.loop_other hb hp]
      exact D.C_subset (interior_subset (M.subset_interior (.inl hS)))
    · rw [c.loop_other hb hp]
      have h := D.abscissa_mem D.side (mem_insert _ _)
      exact hC q ⟨by rw [e1]; linarith [h.1], by rw [e1]; linarith [h.2]⟩
        ⟨by linarith [e2.1], by linarith [e2.2]⟩
  · have hbl : ∀ a ∈ D.route.I, c.loop ⟨a, D.route.L⟩ t ≠ c.loop (leafPoint (M := M)) t :=
      fun a ha e => by
        rw [c.loop_bundle ha, c.loop_leafPoint] at e
        rcases c.cross ha e with ⟨h, -⟩ | ⟨h, -⟩ <;> exact lt_irrefl _ h
    have hclear : ∀ q ∈ D.bundle ∪ {leafPoint (M := M)}, ∀ r ∈ D.points, r ∉ D.bundle →
        r ≠ leafPoint (M := M) → c.loop q t ≠ c.loop r t := by
      intro q hq r hr hrb hrp e
      rw [c.loop_other hrb hrp] at e
      rcases D.points_cases hr with h | ⟨-, h | ⟨-, hS | ⟨h3, h4⟩⟩⟩
      · exact hrb h
      · exact hrp h
      · refine disjoint_left.1 M.others_outside hS (e ▸ ?_)
        rcases hq with ⟨a, ha, rfl⟩ | rfl
        · rw [c.loop_bundle ha]
          exact (D.curve_plan_mem ha _).2.2
        · rw [c.loop_leafPoint]
          exact .inr ⟨by norm_num, (B.y_mem _).2.trans (leafPoint_im_mem (M := M)).2⟩
      · rcases hq with ⟨a, ha, rfl⟩ | rfl
        · rw [c.loop_bundle ha] at e
          rw [← e] at h4
          dsimp at h4
          linarith [(D.curve_plan_mem ha (c.r (1 / 4 + 3 / 4 * t))).2.1.1, h4.2]
        · rw [c.loop_leafPoint] at e
          rw [← e] at h3
          dsimp at h3
          linarith [(D.abscissa_mem D.side (mem_insert _ _)).2]
    rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, -⟩⟩ <;>
      rcases D.points_cases hq' with hb' | ⟨hb', rfl | ⟨hp', -⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      obtain ⟨a', ha', rfl⟩ := hb'
      rw [c.loop_bundle ha, c.loop_bundle ha', Complex.mk.injEq] at e
      rw [add_right_cancel e.1]
    · obtain ⟨a, ha, rfl⟩ := hb
      exact absurd e (hbl a ha)
    · exact absurd e (hclear q (.inl hb) q' hq' hb' hp')
    · obtain ⟨a, ha, rfl⟩ := hb'
      exact absurd e.symm (hbl a ha)
    · rfl
    · exact absurd e (hclear _ (.inr rfl) q' hq' hb' hp')
    · exact absurd e.symm (hclear q' (.inl hb') q hq hb hp)
    · exact absurd e.symm (hclear _ (.inr rfl) q hq hb hp)
    · rwa [c.loop_other hb hp, c.loop_other hb' hp'] at e

/-- The loops of the clocks are loops of the band. -/
theorem isBandLoop : D.IsBandLoop c.loop := by
  classical
  refine ⟨fun q _ hb hp => c.loop_other hb hp, fun q hq => c.loop_wait hq (by norm_num), ?_, ?_,
    fun t => B.y (c.r' (1 / 4 + 3 / 4 * t)),
    fun t => if D.route.I.Nonempty then
      D.route.L * (1 - D.route.kappa (c.r (1 / 4 + 3 / 4 * t))) else 0,
    fun a t => a + D.route.phi (c.r (1 / 4 + 3 / 4 * t)), fun t => ?_, fun a ha t => ?_,
    fun t ht => ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ t
    rw [c.loop_bundle ha]
    exact D.curve_mem_routePlan ha _
  · rintro _ ⟨a, ha, rfl⟩ t h
    exact c.loop_bundle_of_leafPoint_moved ha h
  · refine ⟨c.loop_leafPoint t, B.y_mem _, ?_⟩
    split_ifs with hI
    · obtain ⟨a, ha⟩ := hI
      exact (D.curve_plan_mem ha _).2.1
    · exact ⟨by linarith [D.L_lt], le_rfl⟩
  · have hI : D.route.I.Nonempty := ⟨a, ha⟩
    refine ⟨by simp only [c.loop_bundle ha, if_pos hI], (D.curve_plan_mem ha _).1, fun hne => ?_,
      fun hη => ?_, fun a' _ h => by linarith⟩
    · simp only [if_pos hI]; rw [D.route.kappa_eq_one _ fun h0 => hne (show a + _ = a by rw [h0, add_zero]), sub_self,
        mul_zero]
    · have h := c.loop_bundle_of_leafPoint_moved ha (t := t) fun e => by
        rw [c.loop_leafPoint] at e
        have := congrArg Complex.im e
        dsimp at this
        linarith [(leafPoint_im_mem (M := M)).1]
      rw [c.loop_bundle ha, D.carryEnd_bundle ha, Complex.mk.injEq] at h
      linarith [(D.end_mem ha).1, h.1]
  · split_ifs with hI
    swap
    · rfl
    obtain ⟨a, ha⟩ := hI
    have h := c.loop_bundle_of_leafPoint_moved ha (t := t) fun e => by
      rw [c.loop_leafPoint] at e
      have := congrArg Complex.im e
      dsimp at this
      linarith [(leafPoint_im_mem (M := M)).1]
    rw [c.loop_bundle ha, D.carryEnd_bundle ha, Complex.mk.injEq] at h
    exact h.2
  · split_ifs with hI
    swap
    · rfl
    obtain ⟨a, ha⟩ := hI
    have h := c.loop_wait (q := ⟨a, D.route.L⟩) (.inl (.inr ⟨a, ha, rfl⟩))
      (show (1 / 2 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) by norm_num)
    rw [c.loop_bundle ha, D.carryEnd_bundle ha, Complex.mk.injEq] at h
    exact h.2

end Clock

end BandShape

end Canon.Clasper
