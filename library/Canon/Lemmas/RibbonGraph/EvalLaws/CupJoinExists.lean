/-
The diagram of two ribbons joined by a cup near the bottom of a diagram exists.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CupJoin
import Canon.Lemmas.RibbonGraph.EvalLaws.CupSlab

/-!
# Joining two ribbons by a cup

At a site for a cup of a diagram without coupons (`RibbonGraphB.Diagram.IsCupSite`) the cup can
be put in: there is a diagram whose ribbons are the joined curve `RibbonGraphB.Diagram.joinCurve`
and the other ribbons of the given diagram.

## Main results

* `RibbonGraphB.Diagram.IsCupSite.exists_isCupJoin`: the diagram with the cup put in exists.
* `RibbonGraphB.Diagram.IsCupSite.strand_ne_cupPoint`: the cup, away from the two vertical lines,
  does not meet the given diagram.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### The cup -/

/-- Strictly between the times `-d` and `d` the cup is strictly between the two lines. -/
theorem abs_cupShift_lt {d w θ : ℝ} (hd : 0 < d) (hw : d ≤ w) (hθ : |θ| < d) :
    |cupShift d w θ| < w := by
  have key : ∀ t : ℝ, 0 ≤ t → t < d → cupShift d w t < w := by
    intro t h0 h1
    rw [cupShift_of_nonneg hd h0]
    have hS : smoothStep (d / 2) d t < 1 := by
      rcases le_or_gt t (d / 2) with h2 | h2
      · rw [smoothStep_of_le (by linarith) h2]
        exact one_pos
      · have := strictMonoOn_smoothStep (show d / 2 < d by linarith) ⟨h2.le, h1.le⟩
          ⟨by linarith, le_rfl⟩ h1
        rwa [smoothStep_of_ge (by linarith) le_rfl] at this
    have h0' := smoothStep_nonneg (d / 2) d t
    nlinarith
  obtain ⟨h1, h2⟩ := abs_lt.1 hθ
  rw [abs_lt]
  rcases le_or_gt 0 θ with h | h
  · have := monotone_cupShift hd hw h
    rw [cupShift_zero] at this
    exact ⟨by linarith, key θ h h2⟩
  · have := key (-θ) (by linarith) (by linarith)
    rw [cupShift_neg_time] at this
    exact ⟨by linarith, by linarith [cupShift_neg hd hw h]⟩

/-- The velocity of the cup. -/
theorem hasDerivAt_cupPoint (y₁ y₂ z₀ d θ : ℝ) :
    HasDerivAt (cupPoint y₁ y₂ z₀ d)
      (0, deriv (cupShift d ((y₂ - y₁) / 2)) θ, deriv (cupRise d) θ) θ := by
  have h1 : HasDerivAt (cupShift d ((y₂ - y₁) / 2)) (deriv (cupShift d ((y₂ - y₁) / 2)) θ) θ :=
    ((contDiff_cupShift d _).differentiable (by simp) θ).hasDerivAt
  have h2 : HasDerivAt (cupRise d) (deriv (cupRise d) θ) θ :=
    ((contDiff_cupRise d).differentiable (by simp) θ).hasDerivAt
  exact (hasDerivAt_const θ (1 / 2 : ℝ)).prodMk ((h1.const_add _).prodMk (h2.const_add _))

/-- The cup is an immersed curve in the plane `x = 1 / 2`: its velocity and the first coordinate
direction are linearly independent. -/
theorem linearIndependent_deriv_cupPoint {d : ℝ} (hd : 0 < d) (y₁ y₂ z₀ θ : ℝ) :
    LinearIndependent ℝ ![deriv (cupPoint y₁ y₂ z₀ d) θ, ((1 : ℝ), (0 : ℝ), (0 : ℝ))] := by
  rw [(hasDerivAt_cupPoint y₁ y₂ z₀ d θ).deriv, LinearIndependent.pair_iff]
  intro s t hst
  have h1 : t = 0 := by simpa using congrArg Prod.fst hst
  have h2 : s * deriv (cupShift d ((y₂ - y₁) / 2)) θ = 0 := by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hst
  have h3 : s * deriv (cupRise d) θ = 0 := by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
  refine ⟨?_, h1⟩
  rcases lt_trichotomy θ 0 with h | rfl | h
  · exact (mul_eq_zero.1 h3).resolve_right (deriv_cupRise_neg hd h).ne
  · rwa [(hasDerivAt_cupShift hd _ (by simpa using half_pos hd)).deriv, mul_one] at h2
  · exact (mul_eq_zero.1 h3).resolve_right (deriv_cupRise_pos hd h).ne'

/-- The cup does not meet itself. -/
theorem cupPoint_injective {y₁ y₂ z₀ d : ℝ} (hd : 0 < d) (hw : d ≤ (y₂ - y₁) / 2) :
    Function.Injective (cupPoint y₁ y₂ z₀ d) := by
  intro θ θ' h
  have h1 : (y₁ + y₂) / 2 + cupShift d ((y₂ - y₁) / 2) θ =
      (y₁ + y₂) / 2 + cupShift d ((y₂ - y₁) / 2) θ' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h2 : z₀ + cupRise d θ = z₀ + cupRise d θ' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  exact eq_of_cupShift_eq_of_cupRise_eq hd hw (add_left_cancel h1) (add_left_cancel h2)

/-! ### Parameters counted from an end -/

/-- A parameter of `[0, 1]` counted from an end is a parameter of `[0, 1]`. -/
theorem level_sub_outward_mul_mem (e : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    level e - outward e * t ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp only [level, outward, mem_Icc] <;> constructor <;> norm_num <;>
    linarith [ht.1, ht.2]

/-- A parameter counted from an end is an end only at the distances `0` and `1`. -/
theorem level_sub_outward_mul_eq_level {e e' : Bool} {t : ℝ}
    (h : level e - outward e * t = level e') : (e' = e ∧ t = 0) ∨ (e' = !e ∧ t = 1) := by
  cases e <;> cases e' <;> simp [level, outward] at h ⊢ <;> linarith

/-- A parameter counted from an end determines its distance from that end. -/
theorem level_sub_outward_mul_inj {e : Bool} {t t' : ℝ}
    (h : level e - outward e * t = level e - outward e * t') : t = t' := by
  cases e <;> simp [level, outward] at h <;> linarith

/-- A curve that near its end `e'` is a curve with a vertical end `e`, run by a change of
parameter that takes the end `e'` to the end `e`, has a vertical end. -/
theorem IsVerticalEnd.of_eventually_comp {γ ν γ' ν' : ℝ → ℝ × ℝ × ℝ} {e e' top : Bool}
    {p v : ℝ × ℝ} (h : IsVerticalEnd γ ν e top p v) {g : ℝ → ℝ}
    (hg : ContinuousAt g (level e')) (he : g (level e') = level e)
    (hm : ∀ᶠ s in 𝓝[Icc 0 1] (level e'),
      g s ∈ Icc (0 : ℝ) 1 ∧ γ' s = γ (g s) ∧ ν' s = ν (g s)) :
    IsVerticalEnd γ' ν' e' top p v := by
  have h0 := hm.self_of_nhdsWithin (level_mem_Icc e')
  refine ⟨by rw [h0.2.1, he]; exact h.1, by rw [h0.2.2, he]; exact h.2.1, ?_⟩
  have ht : Tendsto g (𝓝[Icc 0 1] (level e')) (𝓝[Icc 0 1] (level e)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hm.mono fun s hs => hs.1⟩
    have := hg.tendsto
    rw [he] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h.2.2, hm] with s hs hs'
  rw [hs'.2.1, hs'.2.2, h0.2.2, he]
  exact hs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A A' B : Boundary C}

/-- In a collar of a diagram every point of a ribbon lies over a point of the bottom. -/
theorem IsCollar.exists_mem_pts_of_strand_le {G : Diagram A B} {δ : ℝ} (h : G.IsCollar δ)
    (r : Fin G.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : (G.strand r s).2.2 ≤ δ) :
    ∃ a ∈ A.pts, (G.strand r s).1 = a.1.1 ∧ (G.strand r s).2.1 = a.1.2 := by
  let z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C := (G.strand r s,
    ((1 : ℝ) * outward (G.graph.dir r)) • deriv (G.strand r) s,
    (1 : ℝ) • G.framing r s + (0 : ℝ) • deriv (G.strand r) s, G.colouring.ribbon r)
  have hmem : z ∈ G.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  have hz' : z.1.2.2 ≤ δ := hz
  obtain ⟨-, a, ha, x, -, y, -, e1, e2, -⟩ :=
    (h.bot z hz' one_pos).1 (by rw [relevel_eq_self z rfl rfl]; exact hmem)
  exact ⟨a, ha, e1, e2⟩

/-- A ribbon with an end on a face of the cube is not an annulus. -/
theorem annular_eq_false_of_strand_level (G : Diagram A B) {ρ : Fin G.graph.ribbons} {e top : Bool}
    {p : ℝ × ℝ} (hρ : G.strand ρ (level e) = (p.1, p.2, level top)) :
    G.graph.annular ρ = false := by
  by_contra hne
  have hann : G.graph.annular ρ = true := by simpa using hne
  have := G.strand_mem_openCube ρ (level e) (level_mem_Icc e) fun e' he' =>
    absurd he'.1 (by simp [hann])
  rw [hρ] at this
  have h2 : level top ∈ Ioo (0 : ℝ) 1 := this.2
  cases top <;> simp [level] at h2

/-- Under an end of a ribbon that lies on the bottom face of a diagram without coupons there is
a point of the bottom. -/
theorem exists_mem_pts_of_strand_level (G : Diagram A B) (h0 : G.graph.coupons = 0)
    {ρ : Fin G.graph.ribbons} {e : Bool} {p : ℝ × ℝ} (hρ : G.strand ρ (level e) = (p.1, p.2, 0)) :
    ∃ a ∈ A.pts, a.1 = p := by
  have hfree : G.graph.IsFree (ρ, e) :=
    ⟨G.annular_eq_false_of_strand_level (top := false) hρ, fun c => (Fin.cast h0 c).elim0⟩
  obtain ⟨top, a, ha, -, -, hv⟩ := G.free_end (ρ, e) hfree
  have h1 := hv.1.symm.trans hρ
  simp only [Prod.mk.injEq] at h1
  have htop : top = false := by
    cases top
    · rfl
    · simp [level] at h1
  subst htop
  exact ⟨a, ha, Prod.ext h1.1 h1.2.1⟩

/-- The curves of the ribbons of a diagram with a cup put in: the joined curve, run from the far
end of the first ribbon to the far end of the second one, in the place of the first ribbon, and
the other ribbons as they are. -/
def joinStrand (G : Diagram A B) (ρ₁ ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool)
    (c₁ c₂ y₁ y₂ z₀ z₁ d : ℝ) (r : Fin G.graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  if r = ρ₁ then
    G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d (z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀))
  else G.strand r s

/-- The framings of the ribbons of a diagram with a cup put in. -/
def joinFraming (G : Diagram A B) (ρ₁ ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool)
    (c₁ c₂ z₀ z₁ d : ℝ) (r : Fin G.graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  if r = ρ₁ then G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d (z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀))
  else G.framing r s

/-- The directions of the ribbons of a diagram with a cup put in: the joined ribbon is directed
as it is run when the first ribbon is directed towards its end at the site. -/
def joinDir (G : Diagram A B) (ρ₁ : Fin G.graph.ribbons) (e₁ : Bool) (r : Fin G.graph.ribbons) :
    Bool :=
  if r = ρ₁ then G.graph.dir ρ₁ == e₁ else G.graph.dir r

/-- In the place of the first ribbon, the curve of a diagram with a cup put in is the joined curve
at the time `z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀)`. -/
theorem joinStrand_self (G : Diagram A B) (ρ₁ ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool)
    (c₁ c₂ y₁ y₂ z₀ z₁ d : ℝ) :
    G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d ρ₁ = fun s =>
      G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d (z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀)) :=
  funext fun _ => if_pos rfl

/-- In the place of the first ribbon, the framing of a diagram with a cup put in is the framing of
the joined curve at the time `z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀)`. -/
theorem joinFraming_self (G : Diagram A B) (ρ₁ ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool)
    (c₁ c₂ z₀ z₁ d : ℝ) :
    G.joinFraming ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d ρ₁ = fun s =>
      G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d (z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀)) :=
  funext fun _ => if_pos rfl

/-- A ribbon other than the first one keeps its curve when a cup is put in. -/
theorem joinStrand_of_ne {G : Diagram A B} {ρ₁ r : Fin G.graph.ribbons} (hr : r ≠ ρ₁)
    (ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool) (c₁ c₂ y₁ y₂ z₀ z₁ d : ℝ) :
    G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d r = G.strand r :=
  funext fun _ => if_neg hr

/-- A ribbon other than the first one keeps its framing when a cup is put in. -/
theorem joinFraming_of_ne {G : Diagram A B} {ρ₁ r : Fin G.graph.ribbons} (hr : r ≠ ρ₁)
    (ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool) (c₁ c₂ z₀ z₁ d : ℝ) :
    G.joinFraming ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d r = G.framing r :=
  funext fun _ => if_neg hr

/-- The curves of the ribbons of a diagram with a cup put in are smooth. -/
theorem contDiff_joinStrand (G : Diagram A B) (ρ₁ ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool)
    (c₁ c₂ y₁ y₂ z₀ z₁ d : ℝ) (r : Fin G.graph.ribbons) :
    ContDiff ℝ ∞ (G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d r) := by
  unfold joinStrand
  split_ifs
  · exact (G.contDiff_joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d).comp
      (contDiff_const.add (contDiff_id.mul contDiff_const))
  · exact G.strand_contDiff r

/-- The framings of the ribbons of a diagram with a cup put in are smooth. -/
theorem contDiff_joinFraming (G : Diagram A B) (ρ₁ ρ₂ : Fin G.graph.ribbons) (e₁ e₂ : Bool)
    (c₁ c₂ z₀ z₁ d : ℝ) (r : Fin G.graph.ribbons) :
    ContDiff ℝ ∞ (G.joinFraming ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d r) := by
  unfold joinFraming
  split_ifs
  · exact (G.contDiff_joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d).comp
      (contDiff_const.add (contDiff_id.mul contDiff_const))
  · exact G.framing_contDiff r

namespace IsCupSite

variable {G : Diagram A B} {ρ₁ ρ₂ : Fin G.graph.ribbons} {e₁ e₂ : Bool}
  {c₁ c₂ y₁ y₂ z₀ z₁ d θ : ℝ}

/-- The end of the first ribbon at the site. -/
theorem strand_level₁ (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) :
    G.strand ρ₁ (level e₁) = (1 / 2, y₁, 0) := by
  have := h.strand₁ 0 ⟨le_rfl, h.z₁_pos.le⟩
  simpa [fromBottom] using this

/-- The end of the second ribbon at the site. -/
theorem strand_level₂ (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) :
    G.strand ρ₂ (level e₂) = (1 / 2, y₂, 0) := by
  have := h.strand₂ 0 ⟨le_rfl, h.z₁_pos.le⟩
  simpa [fromBottom] using this

/-- The first ribbon of a site for a cup is not an annulus. -/
theorem annular₁ (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) :
    G.graph.annular ρ₁ = false :=
  G.annular_eq_false_of_strand_level (top := false) (p := (1 / 2, y₁)) h.strand_level₁

/-- The second ribbon of a site for a cup is not an annulus. -/
theorem annular₂ (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) :
    G.graph.annular ρ₂ = false :=
  G.annular_eq_false_of_strand_level (top := false) (p := (1 / 2, y₂)) h.strand_level₂

/-- **The cup does not meet the diagram.** Strictly between the times `-d` and `d` the cup
meets no ribbon of the given diagram. -/
theorem strand_ne_cupPoint (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (r : Fin G.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hθ : |θ| < d) :
    G.strand r s ≠ cupPoint y₁ y₂ z₀ d θ := by
  intro heq
  obtain ⟨c₀, hc₀, hcol⟩ := h.collar
  have hd := h.d_pos
  have hz : (G.strand r s).2.2 ≤ c₀ := by
    rw [heq]
    show z₀ + cupRise d θ ≤ c₀
    linarith [cupRise_le_abs hd θ, h.lt_z₁]
  obtain ⟨a, ha, e1, e2⟩ := hcol.exists_mem_pts_of_strand_le r hs hz
  rw [heq] at e1 e2
  have e1' : a.1.1 = 1 / 2 := e1.symm
  have e2' : a.1.2 = (y₁ + y₂) / 2 + cupShift d ((y₂ - y₁) / 2) θ := e2.symm
  have hlt := abs_lt.1 (abs_cupShift_lt hd h.d_le hθ)
  rcases h.between a ha e1' with h1 | h1 <;> rw [e2'] at h1 <;> linarith [hlt.1, hlt.2]

/-- The three parts of the joined curve between the far ends of the two ribbons: a point of the
first ribbon, a point of the cup strictly between the two lines, or a point of the second
ribbon. -/
theorem joinCurve_cases (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (hθ : θ ∈ Icc (z₀ - c₁) (c₂ - z₀)) :
    (θ ≤ -d ∧ (z₀ - θ) / c₁ ∈ Icc (0 : ℝ) 1 ∧
        G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ =
          G.strand ρ₁ (level e₁ - outward e₁ * ((z₀ - θ) / c₁))) ∨
      (|θ| < d ∧ G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ = cupPoint y₁ y₂ z₀ d θ) ∨
      (d ≤ θ ∧ (z₀ + θ) / c₂ ∈ Icc (0 : ℝ) 1 ∧
        G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ =
          G.strand ρ₂ (level e₂ - outward e₂ * ((z₀ + θ) / c₂))) := by
  have hd := h.d_pos
  have hc₁ : 0 < c₁ := h.z₁_pos.trans h.lt_c₁
  have hc₂ : 0 < c₂ := h.z₁_pos.trans h.lt_c₂
  rcases le_or_gt θ (-d) with h1 | h1
  · exact Or.inl ⟨h1, ⟨div_nonneg (by linarith [h.z₀_pos]) hc₁.le,
      (div_le_one hc₁).2 (by linarith [hθ.1])⟩, h.joinCurve_of_le h1⟩
  rcases le_or_gt d θ with h2 | h2
  · exact Or.inr (Or.inr ⟨h2, ⟨div_nonneg (by linarith [h.z₀_pos]) hc₂.le,
      (div_le_one hc₂).2 (by linarith [hθ.2])⟩, h.joinCurve_of_ge h2⟩)
  · exact Or.inr (Or.inl ⟨abs_lt.2 ⟨h1, h2⟩,
      h.joinCurve_of_abs_le (abs_le.2 ⟨by linarith [h.lt_z₁], by linarith [h.lt_z₁]⟩)⟩)

/-- The joined curve does not meet itself. -/
theorem injOn_joinCurve (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) :
    InjOn (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (Icc (z₀ - c₁) (c₂ - z₀)) := by
  have hc₁ : c₁ ≠ 0 := (h.z₁_pos.trans h.lt_c₁).ne'
  have hc₂ : c₂ ≠ 0 := (h.z₁_pos.trans h.lt_c₂).ne'
  intro θ hθ θ' hθ' heq
  rcases h.joinCurve_cases hθ with ⟨-, a2, a3⟩ | ⟨a1, a3⟩ | ⟨-, a2, a3⟩ <;>
    rcases h.joinCurve_cases hθ' with ⟨-, b2, b3⟩ | ⟨b1, b3⟩ | ⟨-, b2, b3⟩ <;>
    rw [a3, b3] at heq
  · have := (G.strand_injective ρ₁ ρ₁ _ _ (level_sub_outward_mul_mem e₁ a2)
      (level_sub_outward_mul_mem e₁ b2) heq).2
    rcases this with h1 | ⟨h1, -⟩
    · have := (div_left_inj' hc₁).1 (level_sub_outward_mul_inj h1)
      linarith
    · rw [h.annular₁] at h1
      exact absurd h1 (by simp)
  · exact absurd heq (h.strand_ne_cupPoint ρ₁ (level_sub_outward_mul_mem e₁ a2) b1)
  · exact absurd (G.strand_injective ρ₁ ρ₂ _ _ (level_sub_outward_mul_mem e₁ a2)
      (level_sub_outward_mul_mem e₂ b2) heq).1 h.ne
  · exact absurd heq.symm (h.strand_ne_cupPoint ρ₁ (level_sub_outward_mul_mem e₁ b2) a1)
  · exact cupPoint_injective h.d_pos h.d_le heq
  · exact absurd heq.symm (h.strand_ne_cupPoint ρ₂ (level_sub_outward_mul_mem e₂ b2) a1)
  · exact absurd (G.strand_injective ρ₂ ρ₁ _ _ (level_sub_outward_mul_mem e₂ a2)
      (level_sub_outward_mul_mem e₁ b2) heq).1 (Ne.symm h.ne)
  · exact absurd heq (h.strand_ne_cupPoint ρ₂ (level_sub_outward_mul_mem e₂ a2) b1)
  · have := (G.strand_injective ρ₂ ρ₂ _ _ (level_sub_outward_mul_mem e₂ a2)
      (level_sub_outward_mul_mem e₂ b2) heq).2
    rcases this with h1 | ⟨h1, -⟩
    · have := (div_left_inj' hc₂).1 (level_sub_outward_mul_inj h1)
      linarith
    · rw [h.annular₂] at h1
      exact absurd h1 (by simp)

/-- The joined curve does not meet the other ribbons. -/
theorem joinCurve_ne_strand (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (hθ : θ ∈ Icc (z₀ - c₁) (c₂ - z₀)) {r : Fin G.graph.ribbons} (h1 : r ≠ ρ₁) (h2 : r ≠ ρ₂)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ ≠ G.strand r s := by
  intro heq
  rcases h.joinCurve_cases hθ with ⟨-, a2, a3⟩ | ⟨a1, a3⟩ | ⟨-, a2, a3⟩ <;> rw [a3] at heq
  · exact h1 (G.strand_injective ρ₁ r _ _ (level_sub_outward_mul_mem e₁ a2) hs heq).1.symm
  · exact h.strand_ne_cupPoint r hs a1 heq.symm
  · exact h2 (G.strand_injective ρ₂ r _ _ (level_sub_outward_mul_mem e₂ a2) hs heq).1.symm

/-- The joined curve is immersed and its framing is nowhere tangent to it. -/
theorem linearIndependent_joinCurve (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (hθ : θ ∈ Icc (z₀ - c₁) (c₂ - z₀)) :
    LinearIndependent ℝ ![deriv (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) θ,
      G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d θ] := by
  have hd := h.d_pos
  have hc₁ : 0 < c₁ := h.z₁_pos.trans h.lt_c₁
  have hc₂ : 0 < c₂ := h.z₁_pos.trans h.lt_c₂
  rcases lt_or_ge θ (-d) with h1 | h1
  · -- a point of the first ribbon
    have hev : G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d =ᶠ[𝓝 θ]
        fun t => G.strand ρ₁ (level e₁ - outward e₁ * ((z₀ - t) / c₁)) := by
      filter_upwards [Iio_mem_nhds h1] with t ht using h.joinCurve_of_le (le_of_lt ht)
    have hin : HasDerivAt (fun t : ℝ => level e₁ - outward e₁ * ((z₀ - t) / c₁))
        (outward e₁ / c₁) θ := by
      have e : outward e₁ / c₁ = -(outward e₁ * (-1 / c₁)) := by ring
      rw [e]
      exact ((((hasDerivAt_id θ).const_sub z₀).div_const c₁).const_mul
        (outward e₁)).const_sub (level e₁)
    have hmem : (z₀ - θ) / c₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [h.z₀_pos]) hc₁.le, (div_le_one hc₁).2 (by linarith [hθ.1])⟩
    have hcomp : HasDerivAt (fun t => G.strand ρ₁ (level e₁ - outward e₁ * ((z₀ - t) / c₁)))
        ((outward e₁ / c₁) • deriv (G.strand ρ₁) (level e₁ - outward e₁ * ((z₀ - θ) / c₁))) θ :=
      HasDerivAt.scomp θ ((G.strand_contDiff ρ₁).differentiable (by simp) _).hasDerivAt hin
    rw [hev.deriv_eq, hcomp.deriv, h.joinFrame_of_le h1.le]
    exact Reparam.linearIndependent_smul_left
      (G.framing_independent ρ₁ _ (level_sub_outward_mul_mem e₁ hmem))
      (div_ne_zero (outward_ne_zero e₁) hc₁.ne')
  rcases le_or_gt θ d with h2 | h2
  · -- a point of the cup
    have hθ' : |θ| < z₁ - z₀ := abs_lt.2 ⟨by linarith [h.lt_z₁], by linarith [h.lt_z₁]⟩
    have hev : G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d =ᶠ[𝓝 θ] cupPoint y₁ y₂ z₀ d := by
      have hopen : IsOpen {t : ℝ | |t| < z₁ - z₀} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hθ'] with t ht using h.joinCurve_of_abs_le (le_of_lt ht)
    rw [hev.deriv_eq, h.joinFrame_of_abs_le hθ'.le]
    exact linearIndependent_deriv_cupPoint hd y₁ y₂ z₀ θ
  · -- a point of the second ribbon
    have hev : G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d =ᶠ[𝓝 θ]
        fun t => G.strand ρ₂ (level e₂ - outward e₂ * ((z₀ + t) / c₂)) := by
      filter_upwards [Ioi_mem_nhds h2] with t ht using h.joinCurve_of_ge (le_of_lt ht)
    have hin : HasDerivAt (fun t : ℝ => level e₂ - outward e₂ * ((z₀ + t) / c₂))
        (-(outward e₂ / c₂)) θ := by
      have e : -(outward e₂ / c₂) = -(outward e₂ * (1 / c₂)) := by ring
      rw [e]
      exact ((((hasDerivAt_id θ).const_add z₀).div_const c₂).const_mul
        (outward e₂)).const_sub (level e₂)
    have hmem : (z₀ + θ) / c₂ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [h.z₀_pos]) hc₂.le, (div_le_one hc₂).2 (by linarith [hθ.2])⟩
    have hcomp : HasDerivAt (fun t => G.strand ρ₂ (level e₂ - outward e₂ * ((z₀ + t) / c₂)))
        ((-(outward e₂ / c₂)) • deriv (G.strand ρ₂) (level e₂ - outward e₂ * ((z₀ + θ) / c₂)))
        θ :=
      HasDerivAt.scomp θ ((G.strand_contDiff ρ₂).differentiable (by simp) _).hasDerivAt hin
    rw [hev.deriv_eq, hcomp.deriv, h.joinFrame_of_ge h2.le]
    exact Reparam.linearIndependent_smul_left
      (G.framing_independent ρ₂ _ (level_sub_outward_mul_mem e₂ hmem))
      (neg_ne_zero.2 (div_ne_zero (outward_ne_zero e₂) hc₂.ne'))

/-- The two points of the bottom at the site. -/
theorem exists_mem_pts (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (h0 : G.graph.coupons = 0) :
    (∃ a ∈ A.pts, a.1 = (1 / 2, y₁)) ∧ ∃ a ∈ A.pts, a.1 = (1 / 2, y₂) :=
  ⟨G.exists_mem_pts_of_strand_level h0 (p := (1 / 2, y₁)) h.strand_level₁,
    G.exists_mem_pts_of_strand_level h0 (p := (1 / 2, y₂)) h.strand_level₂⟩

/-- Strictly between the far ends of the two ribbons the joined curve lies in the open cube. -/
theorem joinCurve_mem_openCube (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (h0 : G.graph.coupons = 0) (hθ : θ ∈ Ioo (z₀ - c₁) (c₂ - z₀)) :
    G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ ∈ openCube := by
  have hc₁ : 0 < c₁ := h.z₁_pos.trans h.lt_c₁
  have hc₂ : 0 < c₂ := h.z₁_pos.trans h.lt_c₂
  rcases h.joinCurve_cases ⟨hθ.1.le, hθ.2.le⟩ with ⟨a1, a2, a3⟩ | ⟨a1, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rw [a3]
  · refine G.strand_mem_openCube ρ₁ _ (level_sub_outward_mul_mem e₁ a2) fun e _ heq => ?_
    rcases level_sub_outward_mul_eq_level heq with ⟨-, h1⟩ | ⟨-, h1⟩
    · have := (div_eq_zero_iff.1 h1).resolve_right hc₁.ne'
      linarith [h.z₀_pos, h.d_pos]
    · have := (div_eq_one_iff_eq hc₁.ne').1 h1
      linarith [hθ.1]
  · obtain ⟨c₀, hc₀, hcol⟩ := h.collar
    obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := h.exists_mem_pts h0
    have hy₁ : (1 / 2, y₁) ∈ openSquare := ea ▸ A.mem_openSquare a ha
    have hy₂ : (1 / 2, y₂) ∈ openSquare := eb ▸ A.mem_openSquare b hb
    have hlt := abs_lt.1 (abs_cupShift_lt h.d_pos h.d_le a1)
    have hr0 := cupRise_nonneg h.d_pos θ
    have hr1 := cupRise_le_abs h.d_pos θ
    refine ⟨⟨⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩, ⟨?_, ?_⟩⟩,
      ⟨?_, ?_⟩⟩
    · show 0 < (y₁ + y₂) / 2 + cupShift d ((y₂ - y₁) / 2) θ
      linarith [hy₁.2.1, hlt.1]
    · show (y₁ + y₂) / 2 + cupShift d ((y₂ - y₁) / 2) θ < 1
      linarith [hy₂.2.2, hlt.2]
    · show 0 < z₀ + cupRise d θ
      linarith [h.z₀_pos]
    · show z₀ + cupRise d θ < 1
      linarith [h.lt_z₁, hcol.lt]
  · refine G.strand_mem_openCube ρ₂ _ (level_sub_outward_mul_mem e₂ a2) fun e _ heq => ?_
    rcases level_sub_outward_mul_eq_level heq with ⟨-, h1⟩ | ⟨-, h1⟩
    · have := (div_eq_zero_iff.1 h1).resolve_right hc₂.ne'
      linarith [h.z₀_pos, h.d_pos]
    · have := (div_eq_one_iff_eq hc₂.ne').1 h1
      linarith [hθ.2]

/-- The joined curve, run from the far end of the first ribbon, begins as the first ribbon
ends there. -/
theorem isVerticalEnd_joinCurve_false (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    {top : Bool} {p v : ℝ × ℝ}
    (hv : IsVerticalEnd (G.strand ρ₁) (G.framing ρ₁) (!e₁) top p v) :
    IsVerticalEnd
      (fun s => G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d (z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀)))
      (fun s => G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d (z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀)))
      false top p v := by
  have hc₁ : 0 < c₁ := h.z₁_pos.trans h.lt_c₁
  have hL : 0 < c₁ + c₂ - 2 * z₀ := by linarith [h.lt_c₁, h.lt_c₂, h.lt_z₁, h.d_pos]
  refine hv.of_eventually_comp (g := fun s =>
    level e₁ - outward e₁ * ((z₀ - (z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀))) / c₁)) ?_ ?_ ?_
  · exact Continuous.continuousAt (by fun_prop)
  · have e : (z₀ - (z₀ - c₁ + level false * (c₁ + c₂ - 2 * z₀))) / c₁ = 1 := by
      rw [show level false = 0 from rfl, zero_mul, add_zero, sub_sub_cancel, div_self hc₁.ne']
    show level e₁ - outward e₁ * ((z₀ - (z₀ - c₁ + level false * (c₁ + c₂ - 2 * z₀))) / c₁) = _
    rw [e, mul_one, level_not]
  · have hpos : level false < (c₁ - z₀ - d) / (c₁ + c₂ - 2 * z₀) :=
      div_pos (by linarith [h.lt_c₁, h.lt_z₁]) hL
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with s hs hs'
    have hs'' : s * (c₁ + c₂ - 2 * z₀) < c₁ - z₀ - d := (lt_div_iff₀ hL).1 hs'
    have hθ : z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀) ≤ -d := by linarith
    have h0 : 0 ≤ s * (c₁ + c₂ - 2 * z₀) := mul_nonneg hs.1 hL.le
    exact ⟨level_sub_outward_mul_mem e₁ ⟨div_nonneg (by linarith [h.z₀_pos, h.d_pos]) hc₁.le,
      (div_le_one hc₁).2 (by linarith)⟩, h.joinCurve_of_le hθ, h.joinFrame_of_le hθ⟩

/-- The joined curve, run to the far end of the second ribbon, ends as the second ribbon ends
there. -/
theorem isVerticalEnd_joinCurve_true (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    {top : Bool} {p v : ℝ × ℝ}
    (hv : IsVerticalEnd (G.strand ρ₂) (G.framing ρ₂) (!e₂) top p v) :
    IsVerticalEnd
      (fun s => G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d (z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀)))
      (fun s => G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d (z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀)))
      true top p v := by
  have hc₂ : 0 < c₂ := h.z₁_pos.trans h.lt_c₂
  have hL : 0 < c₁ + c₂ - 2 * z₀ := by linarith [h.lt_c₁, h.lt_c₂, h.lt_z₁, h.d_pos]
  refine hv.of_eventually_comp (g := fun s =>
    level e₂ - outward e₂ * ((z₀ + (z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀))) / c₂)) ?_ ?_ ?_
  · exact Continuous.continuousAt (by fun_prop)
  · have e : (z₀ + (z₀ - c₁ + level true * (c₁ + c₂ - 2 * z₀))) / c₂ = 1 := by
      rw [show level true = 1 from rfl, one_mul,
        show z₀ + (z₀ - c₁ + (c₁ + c₂ - 2 * z₀)) = c₂ by ring, div_self hc₂.ne']
    show level e₂ - outward e₂ * ((z₀ + (z₀ - c₁ + level true * (c₁ + c₂ - 2 * z₀))) / c₂) = _
    rw [e, mul_one, level_not]
  · have hpos : (c₁ - z₀ + d) / (c₁ + c₂ - 2 * z₀) < level true :=
      (div_lt_one hL).2 (by linarith [h.lt_c₂, h.lt_z₁])
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hpos)] with s hs hs'
    have hs'' : c₁ - z₀ + d < s * (c₁ + c₂ - 2 * z₀) := (div_lt_iff₀ hL).1 hs'
    have hθ : d ≤ z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀) := by linarith
    have h1 : s * (c₁ + c₂ - 2 * z₀) ≤ c₁ + c₂ - 2 * z₀ := by nlinarith [hs.2]
    exact ⟨level_sub_outward_mul_mem e₂ ⟨div_nonneg (by linarith [h.z₀_pos, h.d_pos]) hc₂.le,
      (div_le_one hc₂).2 (by linarith)⟩, h.joinCurve_of_ge hθ, h.joinFrame_of_ge hθ⟩

/-- At a site for a cup the length `c₁ + c₂ - 2 * z₀` of the interval of times of the joined curve
is positive. -/
theorem length_pos (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) :
    0 < c₁ + c₂ - 2 * z₀ := by
  linarith [h.lt_c₁, h.lt_c₂, h.lt_z₁, h.d_pos]

/-- The times of the joined curve over the parameters of the joined ribbon. -/
theorem time_mem_Icc (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀) ∈ Icc (z₀ - c₁) (c₂ - z₀) := by
  have hL := h.length_pos
  constructor
  · nlinarith [hs.1]
  · nlinarith [hs.2]

/-- The ribbons of the diagram with the cup put in are immersed and their framings are nowhere
tangent to them. -/
theorem linearIndependent_joinStrand (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (r : Fin G.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d r) s,
      G.joinFraming ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d r s] := by
  by_cases hr : r = ρ₁
  · subst hr
    rw [joinStrand_self, joinFraming_self]
    have hin : HasDerivAt (fun s : ℝ => z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀)) (c₁ + c₂ - 2 * z₀) s := by
      have := ((hasDerivAt_id s).mul_const (c₁ + c₂ - 2 * z₀)).const_add (z₀ - c₁)
      rwa [one_mul] at this
    have hcomp : HasDerivAt (fun s => G.joinCurve r ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d
        (z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀)))
        ((c₁ + c₂ - 2 * z₀) • deriv (G.joinCurve r ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
          (z₀ - c₁ + s * (c₁ + c₂ - 2 * z₀))) s :=
      HasDerivAt.scomp s ((G.contDiff_joinCurve r ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d).differentiable
        (by simp) _).hasDerivAt hin
    rw [hcomp.deriv]
    exact Reparam.linearIndependent_smul_left (h.linearIndependent_joinCurve (h.time_mem_Icc hs))
      h.length_pos.ne'
  · rw [joinStrand_of_ne hr, joinFraming_of_ne hr]
    exact G.framing_independent r s hs

/-- The ribbons of the diagram with the cup put in do not meet, and only annuli meet
themselves, at their ends. -/
theorem joinStrand_injective (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    {r r' : Fin G.graph.ribbons} (hr : r ≠ ρ₂) (hr' : r' ≠ ρ₂) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (heq : G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d r s =
      G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d r' s') :
    r = r' ∧ (s = s' ∨ G.graph.annular r = true ∧ |s - s'| = 1) := by
  by_cases h1 : r = ρ₁ <;> by_cases h1' : r' = ρ₁
  · subst h1
    subst h1'
    rw [joinStrand_self] at heq
    have := h.injOn_joinCurve (h.time_mem_Icc hs) (h.time_mem_Icc hs') heq
    exact ⟨rfl, Or.inl (mul_right_cancel₀ h.length_pos.ne' (add_left_cancel this))⟩
  · subst h1
    rw [joinStrand_self, joinStrand_of_ne h1'] at heq
    exact absurd heq (h.joinCurve_ne_strand (h.time_mem_Icc hs) h1' hr' hs')
  · subst h1'
    rw [joinStrand_self, joinStrand_of_ne h1] at heq
    exact absurd heq.symm (h.joinCurve_ne_strand (h.time_mem_Icc hs') h1 hr hs)
  · rw [joinStrand_of_ne h1, joinStrand_of_ne h1'] at heq
    exact G.strand_injective r r' s s' hs hs' heq

/-- Away from the ends of the ribbons that are not annuli, the ribbons of the diagram with the
cup put in lie in the open cube. -/
theorem joinStrand_mem_openCube (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (h0 : G.graph.coupons = 0) (r : Fin G.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hfree : G.graph.annular r = false → s ≠ 0 ∧ s ≠ 1) :
    G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d r s ∈ openCube := by
  by_cases hr : r = ρ₁
  · subst hr
    rw [joinStrand_self]
    obtain ⟨hs0, hs1⟩ := hfree h.annular₁
    have hL := h.length_pos
    have h0' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have h1' : s < 1 := lt_of_le_of_ne hs.2 hs1
    exact h.joinCurve_mem_openCube h0 ⟨by nlinarith, by nlinarith⟩
  · rw [joinStrand_of_ne hr]
    refine G.strand_mem_openCube r s hs fun e he => ?_
    obtain ⟨hs0, hs1⟩ := hfree he.1
    cases e
    · exact hs0
    · exact hs1

/-- The annuli of the diagram with the cup put in are closed curves. -/
theorem periodic_joinStrand (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    {r : Fin G.graph.ribbons} (hr : G.graph.annular r = true) :
    Function.Periodic (G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d r) 1 ∧
      Function.Periodic (G.joinFraming ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d r) 1 := by
  have hne : r ≠ ρ₁ := by
    rintro rfl
    rw [h.annular₁] at hr
    exact absurd hr (by simp)
  rw [joinStrand_of_ne hne, joinFraming_of_ne hne]
  exact G.annular_periodic r hr

/-- The beginning of the joined ribbon is the far end of the first ribbon. -/
theorem joinStrand_zero (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) :
    G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d ρ₁ 0 = G.strand ρ₁ (level (!e₁)) := by
  have hc₁ : 0 < c₁ := h.z₁_pos.trans h.lt_c₁
  rw [joinStrand_self]
  show G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d (z₀ - c₁ + 0 * (c₁ + c₂ - 2 * z₀)) = _
  rw [zero_mul, add_zero, h.joinCurve_of_le (by linarith [h.lt_c₁, h.lt_z₁]), fromBottom,
    sub_sub_cancel, div_self hc₁.ne', mul_one, level_not]

/-- The end of the joined ribbon is the far end of the second ribbon. -/
theorem joinStrand_one (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) :
    G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d ρ₁ 1 = G.strand ρ₂ (level (!e₂)) := by
  have hc₂ : 0 < c₂ := h.z₁_pos.trans h.lt_c₂
  rw [joinStrand_self]
  show G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d (z₀ - c₁ + 1 * (c₁ + c₂ - 2 * z₀)) = _
  rw [show z₀ - c₁ + 1 * (c₁ + c₂ - 2 * z₀) = c₂ - z₀ by ring,
    h.joinCurve_of_ge (by linarith [h.lt_c₂, h.lt_z₁]), fromBottom, add_sub_cancel,
    div_self hc₂.ne', mul_one, level_not]

/-- A point of the bottom under an end of a ribbon other than the two ends at the site is a
point of the bottom without the two points of the site. -/
theorem mem_pts_of_strand_level (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (hA' : ∀ a, a ∈ A'.pts ↔ a ∈ A.pts ∧ a.1 ≠ (1 / 2, y₁) ∧ a.1 ≠ (1 / 2, y₂))
    {r : Fin G.graph.ribbons} {e : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts)
    (hv : G.strand r (level e) = (a.1.1, a.1.2, 0)) (h1 : r = ρ₁ → e ≠ e₁)
    (h2 : r = ρ₂ → e ≠ e₂) : a ∈ A'.pts := by
  refine (hA' a).2 ⟨ha, fun ea => ?_, fun ea => ?_⟩
  · have heq : G.strand r (level e) = G.strand ρ₁ (level e₁) := by
      rw [hv, h.strand_level₁, ea]
    obtain ⟨rfl, h3⟩ := G.strand_injective r ρ₁ _ _ (level_mem_Icc e) (level_mem_Icc e₁) heq
    rcases h3 with h3 | ⟨h3, -⟩
    · exact h1 rfl (level_injective h3)
    · rw [h.annular₁] at h3
      exact absurd h3 (by simp)
  · have heq : G.strand r (level e) = G.strand ρ₂ (level e₂) := by
      rw [hv, h.strand_level₂, ea]
    obtain ⟨rfl, h3⟩ := G.strand_injective r ρ₂ _ _ (level_mem_Icc e) (level_mem_Icc e₂) heq
    rcases h3 with h3 | ⟨h3, -⟩
    · exact h2 rfl (level_injective h3)
    · rw [h.annular₂] at h3
      exact absurd h3 (by simp)

/-- The ends of the ribbons of the diagram with the cup put in that are not annuli are
vertical, over points of the two faces. -/
theorem exists_isVerticalEnd_joinStrand (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (h0 : G.graph.coupons = 0)
    (hA' : ∀ a, a ∈ A'.pts ↔ a ∈ A.pts ∧ a.1 ≠ (1 / 2, y₁) ∧ a.1 ≠ (1 / 2, y₂))
    {r : Fin G.graph.ribbons} (hr : r ≠ ρ₂) (hann : G.graph.annular r = false) (e : Bool) :
    ∃ top, ∃ a ∈ (if top then B else A').pts, G.colouring.ribbon r = a.2.2.1 ∧
      a.2.2.2 = ((e == G.joinDir ρ₁ e₁ r) == top) ∧
      IsVerticalEnd (G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d r)
        (G.joinFraming ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d r) e top a.1 a.2.1 := by
  have hfree : ∀ b : Fin G.graph.ribbons × Bool, G.graph.annular b.1 = false →
      G.graph.IsFree b := fun b hb => ⟨hb, fun c => (Fin.cast h0 c).elim0⟩
  have hmem : ∀ {r' : Fin G.graph.ribbons} {e' top : Bool}
      {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}, a ∈ (if top then B else A).pts →
      G.strand r' (level e') = (a.1.1, a.1.2, level top) → (r' = ρ₁ → e' ≠ e₁) →
      (r' = ρ₂ → e' ≠ e₂) → a ∈ (if top then B else A').pts := by
    intro r' e' top a ha hv h1 h2
    cases top
    · exact h.mem_pts_of_strand_level hA' ha hv h1 h2
    · exact ha
  by_cases h1 : r = ρ₁
  · subst h1
    rw [joinStrand_self, joinFraming_self]
    have hdir : G.joinDir r e₁ r = (G.graph.dir r == e₁) := if_pos rfl
    cases e
    · obtain ⟨top, a, ha, hcol, hsign, hv⟩ := G.free_end (r, !e₁) (hfree _ h.annular₁)
      refine ⟨top, a, hmem ha hv.1 (fun _ => by simp) (fun e => absurd e h.ne), hcol, ?_,
        h.isVerticalEnd_joinCurve_false hv⟩
      rw [hsign, hdir]
      simp only [RibbonGraphB.upward]
      cases e₁ <;> cases G.graph.dir r <;> rfl
    · obtain ⟨top, a, ha, hcol, hsign, hv⟩ := G.free_end (ρ₂, !e₂) (hfree _ h.annular₂)
      refine ⟨top, a, hmem ha hv.1 (fun e => absurd e.symm h.ne) (fun _ => by simp),
        h.colour.trans hcol, ?_, h.isVerticalEnd_joinCurve_true hv⟩
      rw [hsign, hdir, h.dir]
      simp only [RibbonGraphB.upward]
      cases e₂ <;> cases G.graph.dir ρ₂ <;> rfl
  · rw [joinStrand_of_ne h1, joinFraming_of_ne h1]
    have hdir : G.joinDir ρ₁ e₁ r = G.graph.dir r := if_neg h1
    obtain ⟨top, a, ha, hcol, hsign, hv⟩ := G.free_end (r, e) (hfree _ hann)
    exact ⟨top, a, hmem ha hv.1 (fun e => absurd e h1) (fun e => absurd e hr), hcol,
      by rw [hsign, hdir]; rfl, hv⟩

/-- Every point of the two faces is an end of a ribbon of the diagram with the cup put in. -/
theorem exists_joinStrand_level (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (hA' : ∀ a, a ∈ A'.pts ↔ a ∈ A.pts ∧ a.1 ≠ (1 / 2, y₁) ∧ a.1 ≠ (1 / 2, y₂))
    (top : Bool) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then B else A').pts) :
    ∃ r, r ≠ ρ₂ ∧ G.graph.annular r = false ∧ ∃ e,
      G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d r (level e) = (a.1.1, a.1.2, level top) := by
  have ha' : a ∈ (if top then B else A).pts := by
    cases top
    · exact ((hA' a).1 ha).1
    · exact ha
  obtain ⟨⟨r, e⟩, hfree, hb⟩ := G.boundary_covered top a ha'
  have hb' : G.strand r (level e) = (a.1.1, a.1.2, level top) := hb
  -- the two ends at the site are not over the point
  have hsite : ∀ y : ℝ, G.strand r (level e) = (1 / 2, y, 0) → y = y₁ ∨ y = y₂ → False := by
    intro y hy hy'
    rw [hb'] at hy
    simp only [Prod.mk.injEq] at hy
    have htop : top = false := by
      cases top
      · rfl
      · simp [level] at hy
    subst htop
    have ea : a.1 = (1 / 2, y) := Prod.ext hy.1 hy.2.1
    have := (hA' a).1 ha
    rcases hy' with rfl | rfl
    · exact this.2.1 ea
    · exact this.2.2 ea
  by_cases h1 : r = ρ₁
  · subst h1
    have he : e = !e₁ := by
      by_contra hne
      have : e = e₁ := by cases e <;> cases e₁ <;> simp_all
      subst this
      exact hsite y₁ h.strand_level₁ (Or.inl rfl)
    subst he
    exact ⟨r, h.ne, h.annular₁, false, by
      rw [show level false = 0 from rfl, h.joinStrand_zero, hb']⟩
  by_cases h2 : r = ρ₂
  · subst h2
    have he : e = !e₂ := by
      by_contra hne
      have : e = e₂ := by cases e <;> cases e₂ <;> simp_all
      subst this
      exact hsite y₂ h.strand_level₂ (Or.inr rfl)
    subst he
    exact ⟨ρ₁, h.ne, h.annular₁, true, by
      rw [show level true = 1 from rfl, h.joinStrand_one, hb']⟩
  · exact ⟨r, h2, hfree.1, e, by rw [joinStrand_of_ne h1]; exact hb'⟩

/-- The diagram with the cup put in at a site: its ribbons are the ribbons of the given diagram
other than the second ribbon of the site, with the joined curve in the place of the first
one. -/
def joined (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (h0 : G.graph.coupons = 0)
    (hA' : ∀ a, a ∈ A'.pts ↔ a ∈ A.pts ∧ a.1 ≠ (1 / 2, y₁) ∧ a.1 ≠ (1 / 2, y₂)) :
    Diagram A' B where
  graph :=
    { ribbons := Nat.card {r : Fin G.graph.ribbons // r ≠ ρ₂}
      coupons := 0
      dir := fun r => G.joinDir ρ₁ e₁ ((Finite.equivFin {r // r ≠ ρ₂}).symm r).1
      annular := fun r => G.graph.annular ((Finite.equivFin {r // r ≠ ρ₂}).symm r).1
      legs := fun c => c.elim0
      legs_nodup := fun c => c.elim0
      legs_disjoint := fun c => c.elim0
      annular_not_leg := fun _ _ c => c.elim0 }
  colouring :=
    ⟨fun r => G.colouring.ribbon ((Finite.equivFin {r // r ≠ ρ₂}).symm r).1, fun c => c.elim0⟩
  strand := fun r =>
    G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d ((Finite.equivFin {r // r ≠ ρ₂}).symm r).1
  framing := fun r =>
    G.joinFraming ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d ((Finite.equivFin {r // r ≠ ρ₂}).symm r).1
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    obtain ⟨r, hr, hann, e, he⟩ := h.exists_joinStrand_level hA' top ha
    refine ⟨(Finite.equivFin {r // r ≠ ρ₂} ⟨r, hr⟩, e), ⟨?_, fun c => c.elim0⟩, ?_⟩
    · show G.graph.annular ((Finite.equivFin {r // r ≠ ρ₂}).symm
        (Finite.equivFin {r // r ≠ ρ₂} ⟨r, hr⟩)).1 = false
      rw [Equiv.symm_apply_apply]
      exact hann
    · show G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d ((Finite.equivFin {r // r ≠ ρ₂}).symm
        (Finite.equivFin {r // r ≠ ρ₂} ⟨r, hr⟩)).1 (level e) = _
      rw [Equiv.symm_apply_apply]
      exact he
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ => G.contDiff_joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d _
  framing_contDiff := fun _ => G.contDiff_joinFraming ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d _
  plaque_contDiff := fun c => c.elim0
  framing_independent := fun _ _ hs => h.linearIndependent_joinStrand _ hs
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun _ hr => h.periodic_joinStrand hr
  strand_injective := by
    intro r r' s s' hs hs' heq
    obtain ⟨h1, h2⟩ := h.joinStrand_injective ((Finite.equivFin {r // r ≠ ρ₂}).symm r).2
      ((Finite.equivFin {r // r ≠ ρ₂}).symm r').2 hs hs' heq
    exact ⟨(Finite.equivFin {r // r ≠ ρ₂}).symm.injective (Subtype.ext h1), h2⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro r s hs hfree
    refine h.joinStrand_mem_openCube h0 _ hs fun hann => ⟨?_, ?_⟩
    · exact hfree false ⟨hann, fun c => c.elim0⟩
    · exact hfree true ⟨hann, fun c => c.elim0⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := fun b hb =>
    h.exists_isVerticalEnd_joinStrand h0 hA' ((Finite.equivFin {r // r ≠ ρ₂}).symm b.1).2 hb.1 b.2

/-- (JOIN) **Joining two ribbons by a cup.** At a site for a cup of a diagram without coupons the
cup can be put in. -/
theorem exists_isCupJoin (h0 : G.graph.coupons = 0)
    (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (hA' : ∀ a, a ∈ A'.pts ↔ a ∈ A.pts ∧ a.1 ≠ (1 / 2, y₁) ∧ a.1 ≠ (1 / 2, y₂)) :
    ∃ E : Diagram A' B, G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E := by
  let φ := Finite.equivFin {r : Fin G.graph.ribbons // r ≠ ρ₂}
  refine ⟨h.joined h0 hA', hA', rfl, φ ⟨ρ₁, h.ne⟩,
    { toFun := fun r => ⟨φ ⟨r.1, r.2.2⟩, fun heq =>
        r.2.1 (congrArg Subtype.val (φ.injective heq))⟩
      invFun := fun r => ⟨(φ.symm r.1).1, fun heq => r.2 (by
        rw [← φ.apply_symm_apply r.1]
        exact congrArg φ (Subtype.ext heq)), (φ.symm r.1).2⟩
      left_inv := fun r => Subtype.ext (by simp)
      right_inv := fun r => Subtype.ext (φ.apply_symm_apply _) }, ?_, ?_,
    ⟨false, ?_, fun s => ⟨?_, ?_⟩⟩,
    fun r => ⟨?_, ?_, false, ?_, fun s => ⟨?_, ?_⟩⟩⟩
  · show G.graph.annular (φ.symm (φ ⟨ρ₁, h.ne⟩)).1 = false
    rw [Equiv.symm_apply_apply]
    exact h.annular₁
  · show G.colouring.ribbon (φ.symm (φ ⟨ρ₁, h.ne⟩)).1 = _
    rw [Equiv.symm_apply_apply]
  · show G.joinDir ρ₁ e₁ (φ.symm (φ ⟨ρ₁, h.ne⟩)).1 = _
    rw [Equiv.symm_apply_apply]
    simp [joinDir]
  · show G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d (φ.symm (φ ⟨ρ₁, h.ne⟩)).1 s = _
    rw [Equiv.symm_apply_apply]
    exact if_pos rfl
  · show G.joinFraming ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d (φ.symm (φ ⟨ρ₁, h.ne⟩)).1 s = _
    rw [Equiv.symm_apply_apply]
    exact if_pos rfl
  · show G.graph.annular (φ.symm (φ ⟨r.1, r.2.2⟩)).1 = _
    rw [Equiv.symm_apply_apply]
  · show G.colouring.ribbon (φ.symm (φ ⟨r.1, r.2.2⟩)).1 = _
    rw [Equiv.symm_apply_apply]
  · show G.joinDir ρ₁ e₁ (φ.symm (φ ⟨r.1, r.2.2⟩)).1 = _
    rw [Equiv.symm_apply_apply]
    simp [joinDir, r.2.1]
  · show G.joinStrand ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d (φ.symm (φ ⟨r.1, r.2.2⟩)).1 s = _
    rw [Equiv.symm_apply_apply]
    exact if_neg r.2.1
  · show G.joinFraming ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d (φ.symm (φ ⟨r.1, r.2.2⟩)).1 s = _
    rw [Equiv.symm_apply_apply]
    exact if_neg r.2.1

end IsCupSite

end Diagram

end RibbonGraphB
