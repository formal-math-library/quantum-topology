/-
The class of the tangles of a ribbon diagram with a cup put in at a site.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CupJoin
import Canon.Lemmas.RibbonGraph.EvalLaws.CupSlab
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.TailIndep.LowDipOfDiagram
import Canon.Lemmas.RibbonGraph.TangleBridge.FlatEnds
import Canon.Lemmas.Tangle.Ribbon.SlabSplit

/-!
# The class of a diagram with a cup put in

Let `E` be a ribbon diagram without coupons obtained from the diagram `G` by joining two ribbons
at a site by a cup (`RibbonGraphB.Diagram.IsCupJoin`). Above the cup the tangles of `E` are the
tangles of `G`; below a height between the cup and the top of the vertical parts of the two
ribbons they consist of vertical strands and of the cup, so that they read as one slab there.

## Main results

* `RibbonGraphB.Diagram.IsCupJoin.mem_orientedCarrier_tangle_iff`,
  `RibbonGraphB.Diagram.IsCupJoin.mem_framing_tangle_iff`: the oriented image and the framing of
  the tangle of `E`, in terms of the ribbons of `G` and of the joined curve.
* `RibbonGraphB.Diagram.IsCupSite.exists_isComp_tangleClass`: the class of the tangles of `E` is
  the class of the slab of the cup followed by the class of the tangles of `G`.
-/

open CategoryTheory MonoidalCategory Set Filter Autonomous Autonomous.WordCat
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The parameter of the point of a ribbon at the distance `z` from its end `e`, when the ribbon
is run at the speed `c`, lies in `[0, 1]`. -/
theorem level_sub_outward_mul_mem_Icc (e : Bool) {c z : ℝ} (hc : 0 < c) (hz : z ∈ Icc 0 c) :
    level e - outward e * (z / c) ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ z / c := div_nonneg hz.1 hc.le
  have h1 : z / c ≤ 1 := (div_le_one hc).2 hz.2
  cases e <;> simp only [level, outward] <;> constructor <;> simp <;> linarith

/-- Every parameter of `[0, 1]` is the parameter of a point at a distance `z` from the end `e`
of a ribbon that is run at the speed `c`. -/
theorem exists_eq_level_sub_outward_mul (e : Bool) {c s : ℝ} (hc : 0 < c)
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ z ∈ Icc 0 c, s = level e - outward e * (z / c) := by
  cases e
  · refine ⟨c * s, ⟨mul_nonneg hc.le hs.1, by nlinarith [hs.2]⟩, ?_⟩
    simp only [level, outward]
    field_simp
    simp
  · refine ⟨c * (1 - s), ⟨mul_nonneg hc.le (by linarith [hs.2]), by nlinarith [hs.1]⟩, ?_⟩
    simp only [level, outward]
    field_simp
    simp

/-- The distance from the end is determined by the parameter. -/
theorem eq_of_level_sub_outward_mul_eq {e : Bool} {c z z' : ℝ} (hc : 0 < c)
    (h : level e - outward e * (z / c) = level e - outward e * (z' / c)) : z = z' := by
  have h1 : outward e * (z / c) = outward e * (z' / c) := by linarith
  have h2 : z / c = z' / c := mul_left_cancel₀ (outward_ne_zero e) h1
  field_simp at h2
  exact h2

/-- A parameter of `[0, 1]`, run forwards or backwards and stretched by the factor `Λ`, lies in
the interval `[p₀, p₀ + Λ]`. -/
theorem add_ite_mul_mem_Icc (rev : Bool) {p₀ Λ s : ℝ} (hΛ : 0 < Λ) (hs : s ∈ Icc (0 : ℝ) 1) :
    p₀ + (if rev then 1 - s else s) * Λ ∈ Icc p₀ (p₀ + Λ) := by
  cases rev
  · simp only [Bool.false_eq_true, if_false]
    constructor <;> nlinarith [hs.1, hs.2]
  · simp only [if_true]
    constructor <;> nlinarith [hs.1, hs.2]

/-- Every point of the interval `[p₀, p₀ + Λ]` is reached by a parameter of `[0, 1]`, run
forwards or backwards and stretched by the factor `Λ`. -/
theorem exists_add_ite_mul_eq (rev : Bool) {p₀ Λ t : ℝ} (hΛ : 0 < Λ)
    (ht : t ∈ Icc p₀ (p₀ + Λ)) :
    ∃ s ∈ Icc (0 : ℝ) 1, p₀ + (if rev then 1 - s else s) * Λ = t := by
  have h0 : 0 ≤ (t - p₀) / Λ := div_nonneg (by linarith [ht.1]) hΛ.le
  have h1 : (t - p₀) / Λ ≤ 1 := (div_le_one hΛ).2 (by linarith [ht.2])
  cases rev
  · refine ⟨(t - p₀) / Λ, ⟨h0, h1⟩, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    field_simp
    ring
  · refine ⟨1 - (t - p₀) / Λ, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [if_true]
    field_simp
    ring

/-- The velocity of a curve that is run forwards or backwards, stretched by the factor `Λ`. -/
theorem deriv_of_add_ite_mul {γ γ' : ℝ → ℝ × ℝ × ℝ} (rev : Bool)
    {p₀ Λ : ℝ} (h : ∀ s, γ' s = γ (p₀ + (if rev then 1 - s else s) * Λ)) (s : ℝ) :
    deriv γ' s = (outward (!rev) * Λ) • deriv γ (p₀ + (if rev then 1 - s else s) * Λ) := by
  cases rev
  · have h' : γ' = fun s => γ (Λ * s + p₀) := funext fun s => by
      rw [h s]
      simp [mul_comm, add_comm]
    rw [h', deriv_comp_affine]
    simp [outward, mul_comm, add_comm]
  · have h' : γ' = fun s => γ (-Λ * s + (p₀ + Λ)) := funext fun s => by
      rw [h s]
      congr 1
      simp only [if_true]
      ring
    rw [h', deriv_comp_affine]
    simp only [outward, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    congr 2
    · ring
    · ring

/-- **The oriented image of a curve run forwards or backwards.** Let the curve `γ'` be the
part of the curve `γ` over `[p₀, p₀ + Λ]`, run forwards or backwards over `[0, 1]`. Then the
rotated points of `γ'` with its rotated tangent vectors, against the direction `b` reversed
with the sense in which the curve is run, are those of that part of `γ`, against the direction
`b`. -/
theorem exists_jet_iff_of_add_ite_mul {γ γ' : ℝ → ℝ × ℝ × ℝ} (rev : Bool) {p₀ Λ : ℝ}
    (hΛ : 0 < Λ)
    (h : ∀ s, γ' s = γ (p₀ + (if rev then 1 - s else s) * Λ)) (b : Bool)
    (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
        x = (toBox (γ' s), -toBoxL ((a * outward (b != rev)) • deriv γ' s))) ↔
      ∃ t ∈ Icc p₀ (p₀ + Λ), ∃ a > (0 : ℝ),
        x = (toBox (γ t), -toBoxL ((a * outward b) • deriv γ t)) := by
  have key : ∀ a : ℝ, a * outward (b != rev) * (outward (!rev) * Λ) = a * Λ * outward b := by
    intro a
    cases b <;> cases rev <;> simp [outward]
  constructor
  · rintro ⟨s, hs, a, ha, rfl⟩
    refine ⟨_, add_ite_mul_mem_Icc rev hΛ hs, a * Λ, mul_pos ha hΛ, ?_⟩
    rw [h s, deriv_of_add_ite_mul rev h, smul_smul, key]
  · rintro ⟨t, ht, a, ha, rfl⟩
    obtain ⟨s, hs, rfl⟩ := exists_add_ite_mul_eq rev hΛ ht
    refine ⟨s, hs, a / Λ, div_pos ha hΛ, ?_⟩
    rw [h s, deriv_of_add_ite_mul rev h, smul_smul, key, div_mul_cancel₀ _ hΛ.ne']

/-- **The framing of a curve run forwards or backwards.** Let the curve `γ'` with the framing
`ν'` be the part of the curve `γ` with the framing `ν` over `[p₀, p₀ + Λ]`, run forwards or
backwards over `[0, 1]`. Then the rotated points of `γ'` with its rotated framing vectors are
those of that part of `γ`. -/
theorem exists_frame_iff_of_add_ite_mul {γ γ' ν ν' : ℝ → ℝ × ℝ × ℝ} (rev : Bool) {p₀ Λ : ℝ}
    (hΛ : 0 < Λ)
    (h : ∀ s, γ' s = γ (p₀ + (if rev then 1 - s else s) * Λ) ∧
      ν' s = ν (p₀ + (if rev then 1 - s else s) * Λ))
    (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (∃ s ∈ Icc (0 : ℝ) 1, x = (toBox (γ' s), toBoxL (ν' s))) ↔
      ∃ t ∈ Icc p₀ (p₀ + Λ), x = (toBox (γ t), toBoxL (ν t)) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, add_ite_mul_mem_Icc rev hΛ hs, by rw [(h s).1, (h s).2]⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := exists_add_ite_mul_eq rev hΛ ht
    exact ⟨s, hs, by rw [(h s).1, (h s).2]⟩

/-- The rotation into the box of tangles carries the cup of a site to the cup of the plane
`y = 0`. -/
theorem toBox_cupPoint (y₁ y₂ z₀ d θ : ℝ) :
    toBox (cupPoint y₁ y₂ z₀ d θ) = FramedTangleB.cupCurve y₁ y₂ z₀ d θ := by
  simp [toBox, cupPoint, FramedTangleB.cupCurve]

/-- The rotation into the box of tangles carries the velocities of the cup of a site to those
of the cup of the plane `y = 0`. -/
theorem toBoxL_deriv_cupPoint (y₁ y₂ z₀ d θ : ℝ) :
    toBoxL (deriv (cupPoint y₁ y₂ z₀ d) θ) = deriv (FramedTangleB.cupCurve y₁ y₂ z₀ d) θ := by
  rw [← deriv_toBox_comp ((contDiff_cupPoint y₁ y₂ z₀ d).differentiable (by simp) θ)]
  congr 1
  funext t
  exact toBox_cupPoint y₁ y₂ z₀ d t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A A' B : Boundary C}

/-- A ribbon that runs vertically from a point of the bottom face is not an annulus. -/
theorem annular_eq_false_of_fromBottom {G : Diagram A B} {ρ : Fin G.graph.ribbons} {e : Bool}
    {c y z₁ : ℝ} (hz₁ : 0 ≤ z₁) (hstr : ∀ z ∈ Icc 0 z₁, G.fromBottom ρ e c z = (1 / 2, y, z)) :
    G.graph.annular ρ = false := by
  by_contra han
  have h1 := G.strand_mem_openCube ρ (level e) (level_mem_Icc e)
    fun e' hfree => absurd hfree.1 han
  have h2 : G.strand ρ (level e) = (1 / 2, y, 0) := by
    have := hstr 0 ⟨le_rfl, hz₁⟩
    simpa [fromBottom] using this
  rw [h2] at h1
  exact lt_irrefl _ h1.2.1

/-- A point of the vertical part of a ribbon over a point of the bottom face is reached by this
ribbon only, at one parameter. -/
theorem eq_of_strand_eq_of_fromBottom {G : Diagram A B} {ρ : Fin G.graph.ribbons} {e : Bool}
    {c y z₁ : ℝ} (hc : 0 < c) (hz₁c : z₁ ≤ c)
    (hstr : ∀ z ∈ Icc 0 z₁, G.fromBottom ρ e c z = (1 / 2, y, z)) {r : Fin G.graph.ribbons}
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc 0 z₁)
    (heq : G.strand r s = (1 / 2, y, t)) : r = ρ ∧ s = level e - outward e * (t / c) := by
  have hz₁ : 0 ≤ z₁ := ht.1.trans ht.2
  have hmem := level_sub_outward_mul_mem_Icc e hc ⟨ht.1, ht.2.trans hz₁c⟩
  obtain ⟨rfl, h2⟩ := G.strand_injective r ρ s _ hs hmem (heq.trans (hstr t ht).symm)
  refine ⟨rfl, h2.resolve_right fun h3 => ?_⟩
  rw [annular_eq_false_of_fromBottom hz₁ hstr] at h3
  exact Bool.false_ne_true h3.1

/-- The points of the ribbons of a diagram in its bottom collar lie over the points of its
bottom, and the ribbons are vertical there, directed as these points. -/
theorem IsCollar.exists_point_of_le {G : Diagram A B} {c₀ : ℝ} (hcol : G.IsCollar c₀)
    {r : Fin G.graph.ribbons} {s a : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : 0 < a)
    (hle : (G.strand r s).2.2 ≤ c₀) :
    ∃ a₀ ∈ A.pts, ∃ x > (0 : ℝ), (G.strand r s).1 = a₀.1.1 ∧ (G.strand r s).2.1 = a₀.1.2 ∧
      0 ≤ (G.strand r s).2.2 ∧
      (a * outward (G.graph.dir r)) • deriv (G.strand r) s = (0, 0, x * outward a₀.2.2.2) := by
  obtain ⟨h0u, a₀, ha₀, x, hx, y, hy, e1, e2, e3, e4, e5, -⟩ :=
    (hcol.mem_figure_iff_of_le (z := (G.strand r s,
      (a * outward (G.graph.dir r)) • deriv (G.strand r) s,
      (1 : ℝ) • G.framing r s + (0 : ℝ) • deriv (G.strand r) s, G.colouring.ribbon r)) hle).1
      ⟨r, s, hs, a, ha, 1, one_pos, 0, rfl⟩
  exact ⟨a₀, ha₀, x, hx, e1, e2, h0u, Prod.ext e3 (Prod.ext e4 e5)⟩

/-- A point of a ribbon at a height of the vertical part of the ribbon `ρ` over a point of the
bottom face does not lie on this part when its ribbon is another one, or when it is the point
of `ρ` at a larger distance from the end than its height. -/
theorem strand_ne_of_fromBottom {G : Diagram A B} {ρ : Fin G.graph.ribbons} {e : Bool}
    {c y z₁ : ℝ} (hc : 0 < c) (hz₁c : z₁ ≤ c)
    (hstr : ∀ z ∈ Icc 0 z₁, G.fromBottom ρ e c z = (1 / 2, y, z)) {r : Fin G.graph.ribbons}
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hle : (G.strand r s).2.2 ≤ z₁)
    (hcase : r ≠ ρ ∨ ∃ z, (G.strand r s).2.2 < z ∧ s = level e - outward e * (z / c)) :
    G.strand r s ≠ (1 / 2, y, (G.strand r s).2.2) := by
  intro heq
  have h0 : 0 ≤ (G.strand r s).2.2 :=
    (G.mem_openSquare_and_mem_Icc_of_mem_support (G.strand_mem_support r hs)).2.1
  obtain ⟨hr, hs'⟩ := eq_of_strand_eq_of_fromBottom hc hz₁c hstr hs ⟨h0, hle⟩ heq
  rcases hcase with hne | ⟨z, hz, hsz⟩
  · exact hne hr
  · have := eq_of_level_sub_outward_mul_eq hc (hsz.symm.trans hs')
    linarith

/-- The point of the bottom under a ribbon that runs vertically from the bottom face, in a
diagram without coupons: it is directed upwards exactly when the ribbon is directed away from
this end. -/
theorem exists_point_of_fromBottom {G : Diagram A B} (h0 : G.graph.coupons = 0)
    {ρ : Fin G.graph.ribbons} {e : Bool} {c y z₁ : ℝ} (hz₁ : 0 ≤ z₁)
    (hstr : ∀ z ∈ Icc 0 z₁, G.fromBottom ρ e c z = (1 / 2, y, z)) :
    ∃ a ∈ A.pts, a.1 = (1 / 2, y) ∧ a.2.2.2 = !(G.graph.dir ρ == e) := by
  have hfree : G.graph.IsFree (ρ, e) :=
    ⟨annular_eq_false_of_fromBottom hz₁ hstr, fun c => (Fin.cast h0 c).elim0⟩
  obtain ⟨top, a, ha, -, hdir, hend, -⟩ := G.free_end (ρ, e) hfree
  have h2 : G.strand ρ (level e) = (1 / 2, y, 0) := by
    have := hstr 0 ⟨le_rfl, hz₁⟩
    simpa [fromBottom] using this
  have hend' : ((1 / 2 : ℝ), y, (0 : ℝ)) = (a.1.1, a.1.2, level top) := h2.symm.trans hend
  have htop : top = false := by
    have : (0 : ℝ) = level top := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hend'
    cases top
    · rfl
    · simp [level] at this
  subst htop
  refine ⟨a, ha, Prod.ext (congrArg Prod.fst hend').symm
    (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hend').symm, ?_⟩
  rw [hdir]
  show ((e == G.graph.dir ρ) == false) = !(G.graph.dir ρ == e)
  generalize G.graph.dir ρ = b
  cases e <;> cases b <;> rfl

section Site

variable {G : Diagram A B} {ρ₁ ρ₂ : Fin G.graph.ribbons} {e₁ e₂ : Bool}
  {c₁ c₂ y₁ y₂ z₀ z₁ d : ℝ}

namespace IsCupSite

/-- Before the time `-d` the velocity of the joined curve is that of the first ribbon, run
towards its end. -/
theorem deriv_joinCurve_of_lt (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) {θ : ℝ}
    (hθ : θ < -d) :
    deriv (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) θ =
      (outward e₁ / c₁) • deriv (G.strand ρ₁) (level e₁ - outward e₁ * ((z₀ - θ) / c₁)) := by
  have hev : G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d =ᶠ[𝓝 θ]
      fun t => G.strand ρ₁ (outward e₁ / c₁ * t + (level e₁ - outward e₁ * (z₀ / c₁))) := by
    filter_upwards [Iio_mem_nhds hθ] with t ht
    rw [h.joinCurve_of_le (le_of_lt ht)]
    show G.strand ρ₁ _ = G.strand ρ₁ _
    congr 1
    ring
  rw [hev.deriv_eq, deriv_comp_affine]
  congr 2
  ring

/-- After the time `d` the velocity of the joined curve is that of the second ribbon, run from
its end. -/
theorem deriv_joinCurve_of_gt (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) {θ : ℝ}
    (hθ : d < θ) :
    deriv (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) θ =
      (-(outward e₂ / c₂)) • deriv (G.strand ρ₂) (level e₂ - outward e₂ * ((z₀ + θ) / c₂)) := by
  have hev : G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d =ᶠ[𝓝 θ]
      fun t => G.strand ρ₂ (-(outward e₂ / c₂) * t + (level e₂ - outward e₂ * (z₀ / c₂))) := by
    filter_upwards [Ioi_mem_nhds hθ] with t ht
    rw [h.joinCurve_of_ge (le_of_lt ht)]
    show G.strand ρ₂ _ = G.strand ρ₂ _
    congr 1
    ring
  rw [hev.deriv_eq, deriv_comp_affine]
  congr 2
  ring

/-- Along the cup the velocity of the joined curve is that of the cup. -/
theorem deriv_joinCurve_of_abs_lt (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) {θ : ℝ}
    (hθ : |θ| < z₁ - z₀) :
    deriv (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) θ = deriv (cupPoint y₁ y₂ z₀ d) θ := by
  have hev : G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d =ᶠ[𝓝 θ] cupPoint y₁ y₂ z₀ d := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hθ] with t ht
    exact h.joinCurve_of_abs_le (le_of_lt ht)
  exact hev.deriv_eq

/-- Before the time `-d` the oriented image of the joined curve is that of the first ribbon:
the point of the ribbon at the distance `z > z₀ + d` from its end is reached at the time
`z₀ - z`. -/
theorem jet_joinCurve_of_lt (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) {θ z a a' : ℝ}
    (hz : z₀ + d < z) (hθ : θ = z₀ - z) (ha : a' = a * c₁) :
    (toBox (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ),
        -toBoxL ((a' * outward (G.graph.dir ρ₁ == e₁)) •
          deriv (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) θ)) =
      (toBox (G.strand ρ₁ (level e₁ - outward e₁ * (z / c₁))),
        -toBoxL ((a * outward (G.graph.dir ρ₁)) •
          deriv (G.strand ρ₁) (level e₁ - outward e₁ * (z / c₁)))) := by
  subst hθ ha
  have hlt : z₀ - z < -d := by linarith
  have hc₁ : c₁ ≠ 0 := by linarith [h.lt_c₁, h.z₁_pos]
  have e1 : a * c₁ * outward (G.graph.dir ρ₁ == e₁) * (outward e₁ / c₁) =
      a * outward (G.graph.dir ρ₁) := by
    rw [← outward_beq_mul_outward (G.graph.dir ρ₁) e₁]
    field_simp
  rw [h.joinCurve_of_le hlt.le, h.deriv_joinCurve_of_lt hlt, smul_smul, e1, sub_sub_cancel]
  rfl

/-- After the time `d` the oriented image of the joined curve is that of the second ribbon:
the point of the ribbon at the distance `z > z₀ + d` from its end is reached at the time
`z - z₀`. -/
theorem jet_joinCurve_of_gt (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) {θ z a a' : ℝ}
    (hz : z₀ + d < z) (hθ : θ = z - z₀) (ha : a' = a * c₂) :
    (toBox (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ),
        -toBoxL ((a' * outward (G.graph.dir ρ₁ == e₁)) •
          deriv (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) θ)) =
      (toBox (G.strand ρ₂ (level e₂ - outward e₂ * (z / c₂))),
        -toBoxL ((a * outward (G.graph.dir ρ₂)) •
          deriv (G.strand ρ₂) (level e₂ - outward e₂ * (z / c₂)))) := by
  subst hθ ha
  have hlt : d < z - z₀ := by linarith
  have hc₂ : c₂ ≠ 0 := by linarith [h.lt_c₂, h.z₁_pos]
  have e1 : a * c₂ * outward (G.graph.dir ρ₁ == e₁) * -(outward e₂ / c₂) =
      a * outward (G.graph.dir ρ₂) := by
    rw [← outward_beq_mul_outward (G.graph.dir ρ₂) e₂, h.dir, outward_not]
    field_simp
  rw [h.joinCurve_of_ge hlt.le, h.deriv_joinCurve_of_gt hlt, smul_smul, e1, add_sub_cancel]
  rfl

/-- Along the cup the oriented image of the joined curve is that of the cup of the plane
`y = 0`. -/
theorem jet_joinCurve_of_abs_lt (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) {θ : ℝ}
    (hθ : |θ| < z₁ - z₀) (a : ℝ) :
    (toBox (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ),
        -toBoxL ((a * outward (G.graph.dir ρ₁ == e₁)) •
          deriv (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) θ)) =
      (FramedTangleB.cupCurve y₁ y₂ z₀ d θ,
        a • (-outward (G.graph.dir ρ₁ == e₁)) •
          deriv (FramedTangleB.cupCurve y₁ y₂ z₀ d) θ) := by
  rw [h.joinCurve_of_abs_le hθ.le, h.deriv_joinCurve_of_abs_lt hθ, toBox_cupPoint, map_smul,
    toBoxL_deriv_cupPoint, ← neg_smul, smul_smul, mul_neg]

end IsCupSite

namespace IsCupJoin

variable {E : Diagram A' B}

/-- **The oriented image of the tangle of a diagram with a cup put in.** It consists of the
rotated points, with the rotated tangent vectors against the directions, of the ribbons of `G`
other than the two ribbons of the site and of the joined curve, which is run against the
direction of the first ribbon compared with its end at the site. -/
theorem mem_orientedCarrier_tangle_iff
    (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E)
    (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (hA' : A'.IsCentred) (hB : B.IsCentred)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ (E.tangle hE.coupons hA' hB).toTangleB.orientedCarrier ↔
      (∃ r, r ≠ ρ₁ ∧ r ≠ ρ₂ ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
        q = (toBox (G.strand r s),
          -toBoxL ((a * outward (G.graph.dir r)) • deriv (G.strand r) s))) ∨
      ∃ θ ∈ Icc (z₀ - c₁) (c₂ - z₀), ∃ a > (0 : ℝ),
        q = (toBox (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ),
          -toBoxL ((a * outward (G.graph.dir ρ₁ == e₁)) •
            deriv (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) θ)) := by
  obtain ⟨ρ₀, ι, -, -, ⟨rev₀, hdir₀, hstr₀⟩, hι⟩ := hE.exists_ribbons
  refine (E.hasStrands_self.mem_orientedCarrier_tangleVia hE.coupons hA' hB _ _).trans ?_
  have hΛ : 0 < c₁ + c₂ - 2 * z₀ := by linarith [h.lt_c₁, h.lt_c₂, h.lt_z₁, h.d_pos]
  have hρ₀ := exists_jet_iff_of_add_ite_mul rev₀ hΛ (fun s => (hstr₀ s).1) (G.graph.dir ρ₁ == e₁)
  rw [show z₀ - c₁ + (c₁ + c₂ - 2 * z₀) = c₂ - z₀ by ring, ← hdir₀] at hρ₀
  have hιr : ∀ (r : {r : Fin G.graph.ribbons // r ≠ ρ₁ ∧ r ≠ ρ₂})
      (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)),
      (∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), x = (toBox (E.strand (ι r) s),
        -toBoxL ((a * outward (E.graph.dir (ι r))) • deriv (E.strand (ι r)) s))) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), x = (toBox (G.strand r t),
        -toBoxL ((a * outward (G.graph.dir r)) • deriv (G.strand r) t)) := by
    intro r x
    obtain ⟨-, -, rev, hdir, hstr⟩ := hι r
    have := exists_jet_iff_of_add_ite_mul (γ := G.strand r) (γ' := E.strand (ι r)) rev one_pos
      (p₀ := 0) (fun s => by rw [(hstr s).1, mul_one, zero_add]) (G.graph.dir r) x
    rwa [zero_add, ← hdir] at this
  constructor
  · rintro ⟨r, s, hs, a, ha, rfl⟩
    by_cases hr : r = ρ₀
    · subst hr
      exact Or.inr ((hρ₀ _).1 ⟨s, hs, a, ha, rfl⟩)
    · obtain ⟨r', hr'⟩ := ι.surjective ⟨r, hr⟩
      have hr'' : (ι r').1 = r := congrArg Subtype.val hr'
      subst hr''
      obtain ⟨t, ht, a', ha', h'⟩ := (hιr r' _).1 ⟨s, hs, a, ha, rfl⟩
      exact Or.inl ⟨r'.1, r'.2.1, r'.2.2, t, ht, a', ha', h'⟩
  · rintro (⟨r, hr1, hr2, s, hs, a, ha, rfl⟩ | hq)
    · obtain ⟨s', hs', a', ha', h'⟩ := (hιr ⟨r, hr1, hr2⟩ _).2 ⟨s, hs, a, ha, rfl⟩
      exact ⟨_, s', hs', a', ha', h'⟩
    · obtain ⟨s', hs', a', ha', h'⟩ := (hρ₀ _).2 hq
      exact ⟨ρ₀, s', hs', a', ha', h'⟩

/-- **The framing of the tangle of a diagram with a cup put in.** It consists of the rotated
points, with the rotated framing vectors, of the ribbons of `G` other than the two ribbons of
the site and of the joined curve. -/
theorem mem_framing_tangle_iff (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E)
    (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (hA' : A'.IsCentred) (hB : B.IsCentred)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ (E.tangle hE.coupons hA' hB).framing ↔
      (∃ r, r ≠ ρ₁ ∧ r ≠ ρ₂ ∧ ∃ s ∈ Icc (0 : ℝ) 1,
        q = (toBox (G.strand r s), toBoxL (G.framing r s))) ∨
      ∃ θ ∈ Icc (z₀ - c₁) (c₂ - z₀),
        q = (toBox (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ),
          toBoxL (G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d θ)) := by
  obtain ⟨ρ₀, ι, -, -, ⟨rev₀, -, hstr₀⟩, hι⟩ := hE.exists_ribbons
  refine (E.hasStrands_self.mem_framing_tangleVia hE.coupons hA' hB _ _).trans ?_
  have hΛ : 0 < c₁ + c₂ - 2 * z₀ := by linarith [h.lt_c₁, h.lt_c₂, h.lt_z₁, h.d_pos]
  have hρ₀ := exists_frame_iff_of_add_ite_mul rev₀ hΛ hstr₀
  rw [show z₀ - c₁ + (c₁ + c₂ - 2 * z₀) = c₂ - z₀ by ring] at hρ₀
  have hιr : ∀ (r : {r : Fin G.graph.ribbons // r ≠ ρ₁ ∧ r ≠ ρ₂})
      (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)),
      (∃ s ∈ Icc (0 : ℝ) 1, x = (toBox (E.strand (ι r) s), toBoxL (E.framing (ι r) s))) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, x = (toBox (G.strand r t), toBoxL (G.framing r t)) := by
    intro r x
    obtain ⟨-, -, rev, -, hstr⟩ := hι r
    have := exists_frame_iff_of_add_ite_mul (γ := G.strand r) (γ' := E.strand (ι r))
      (ν := G.framing r) (ν' := E.framing (ι r)) rev one_pos (p₀ := 0)
      (fun s => by rw [(hstr s).1, (hstr s).2, mul_one, zero_add]; exact ⟨rfl, rfl⟩) x
    rwa [zero_add] at this
  constructor
  · rintro ⟨r, s, hs, rfl⟩
    by_cases hr : r = ρ₀
    · subst hr
      exact Or.inr ((hρ₀ _).1 ⟨s, hs, rfl⟩)
    · obtain ⟨r', hr'⟩ := ι.surjective ⟨r, hr⟩
      have hr'' : (ι r').1 = r := congrArg Subtype.val hr'
      subst hr''
      obtain ⟨t, ht, h'⟩ := (hιr r' _).1 ⟨s, hs, rfl⟩
      exact Or.inl ⟨r'.1, r'.2.1, r'.2.2, t, ht, h'⟩
  · rintro (⟨r, hr1, hr2, s, hs, rfl⟩ | hq)
    · obtain ⟨s', hs', h'⟩ := (hιr ⟨r, hr1, hr2⟩ _).2 ⟨s, hs, rfl⟩
      exact ⟨_, s', hs', h'⟩
    · obtain ⟨s', hs', h'⟩ := (hρ₀ _).2 hq
      exact ⟨ρ₀, s', hs', h'⟩

/-- **The low points away from the site.** A point of a ribbon of `G` in the collar that does
not lie on the vertical lines over the two points of the site lies over a point of the bottom of
the diagram with the cup put in; rotated into the box of tangles, it is a point of the vertical
strand over that point, directed as it. -/
theorem exists_point_of_le (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E)
    (hA : A.IsCentred) {c₀ : ℝ} (hcol : G.IsCollar c₀) {r : Fin G.graph.ribbons} {s a : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hle : (G.strand r s).2.2 ≤ c₀)
    (hne₁ : G.strand r s ≠ (1 / 2, y₁, (G.strand r s).2.2))
    (hne₂ : G.strand r s ≠ (1 / 2, y₂, (G.strand r s).2.2)) :
    ∃ a₀ ∈ A'.pts, (toBox (G.strand r s)).1 = a₀.1.2 ∧ (toBox (G.strand r s)).2.1 = 0 ∧
      0 ≤ (toBox (G.strand r s)).2.2 ∧
      (-toBoxL ((a * outward (G.graph.dir r)) • deriv (G.strand r) s)).1 = 0 ∧
      (-toBoxL ((a * outward (G.graph.dir r)) • deriv (G.strand r) s)).2.1 = 0 ∧
      if a₀.2.2.2 then (-toBoxL ((a * outward (G.graph.dir r)) • deriv (G.strand r) s)).2.2 < 0
      else 0 < (-toBoxL ((a * outward (G.graph.dir r)) • deriv (G.strand r) s)).2.2 := by
  obtain ⟨a₀, ha₀, x, hx, e1, e2, h0u, e3⟩ := hcol.exists_point_of_le hs ha hle
  have hc := (hA a₀ ha₀).1
  have hmem : a₀ ∈ A'.pts := by
    refine (hE.pts a₀).2 ⟨ha₀, fun h1 => hne₁ ?_, fun h2 => hne₂ ?_⟩
    · exact Prod.ext (e1.trans (congrArg Prod.fst h1))
        (Prod.ext (e2.trans (congrArg Prod.snd h1)) rfl)
    · exact Prod.ext (e1.trans (congrArg Prod.fst h2))
        (Prod.ext (e2.trans (congrArg Prod.snd h2)) rfl)
  refine ⟨a₀, hmem, e2, ?_, h0u, ?_, ?_, ?_⟩
  · show 1 / 2 - (G.strand r s).1 = 0
    rw [e1, hc, sub_self]
  · rw [e3]
    simp
  · rw [e3]
    simp
  · rw [e3]
    by_cases hd : a₀.2.2.2 = true
    · rw [if_pos hd, hd]
      simpa [outward] using hx
    · rw [if_neg hd, Bool.eq_false_iff.2 hd]
      simpa [outward] using hx

/-- A point of a ribbon of `G` that does not lie on the two vertical lines of the site, at the
heights up to `z₀ + d`, is a point of the tangle of the diagram with the cup put in. -/
theorem mem_orientedCarrier_tangle_of_strand
    (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E)
    (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (hA' : A'.IsCentred) (hB : B.IsCentred)
    {r : Fin G.graph.ribbons} {s a : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : 0 < a)
    (hne : ∀ z ∈ Icc 0 (z₀ + d), G.strand r s ≠ (1 / 2, y₁, z) ∧ G.strand r s ≠ (1 / 2, y₂, z)) :
    (toBox (G.strand r s), -toBoxL ((a * outward (G.graph.dir r)) • deriv (G.strand r) s)) ∈
      (E.tangle hE.coupons hA' hB).toTangleB.orientedCarrier := by
  rw [hE.mem_orientedCarrier_tangle_iff h hA' hB]
  have hc₁ : 0 < c₁ := by linarith [h.lt_c₁, h.z₁_pos]
  have hc₂ : 0 < c₂ := by linarith [h.lt_c₂, h.z₁_pos]
  by_cases hr1 : r = ρ₁
  · subst hr1
    obtain ⟨z, hz, rfl⟩ := exists_eq_level_sub_outward_mul e₁ hc₁ hs
    have hzz : z₀ + d < z := by
      by_contra hcon
      exact (hne z ⟨hz.1, not_lt.1 hcon⟩).1
        (h.strand₁ z ⟨hz.1, (not_lt.1 hcon).trans h.lt_z₁.le⟩)
    exact Or.inr ⟨z₀ - z, ⟨by linarith [hz.2], by linarith [h.lt_c₂, h.lt_z₁, h.d_pos]⟩,
      a * c₁, mul_pos ha hc₁, (h.jet_joinCurve_of_lt hzz rfl rfl).symm⟩
  · by_cases hr2 : r = ρ₂
    · subst hr2
      obtain ⟨z, hz, rfl⟩ := exists_eq_level_sub_outward_mul e₂ hc₂ hs
      have hzz : z₀ + d < z := by
        by_contra hcon
        exact (hne z ⟨hz.1, not_lt.1 hcon⟩).2
          (h.strand₂ z ⟨hz.1, (not_lt.1 hcon).trans h.lt_z₁.le⟩)
      exact Or.inr ⟨z - z₀, ⟨by linarith [h.lt_c₁, h.lt_z₁, h.d_pos], by linarith [hz.2]⟩,
        a * c₂, mul_pos ha hc₂, (h.jet_joinCurve_of_gt hzz rfl rfl).symm⟩
    · exact Or.inl ⟨r, hr1, hr2, s, hs, a, ha, rfl⟩

/-- A point of a ribbon of `G` that does not lie on the two vertical lines of the site, at the
heights up to `z₀ + d`, is a point of the tangle of the diagram with the cup put in, with its
framing vector. -/
theorem mem_framing_tangle_of_strand (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E)
    (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (hA' : A'.IsCentred) (hB : B.IsCentred)
    {r : Fin G.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hne : ∀ z ∈ Icc 0 (z₀ + d), G.strand r s ≠ (1 / 2, y₁, z) ∧ G.strand r s ≠ (1 / 2, y₂, z)) :
    (toBox (G.strand r s), toBoxL (G.framing r s)) ∈ (E.tangle hE.coupons hA' hB).framing := by
  rw [hE.mem_framing_tangle_iff h hA' hB]
  have hc₁ : 0 < c₁ := by linarith [h.lt_c₁, h.z₁_pos]
  have hc₂ : 0 < c₂ := by linarith [h.lt_c₂, h.z₁_pos]
  by_cases hr1 : r = ρ₁
  · subst hr1
    obtain ⟨z, hz, rfl⟩ := exists_eq_level_sub_outward_mul e₁ hc₁ hs
    have hzz : z₀ + d < z := by
      by_contra hcon
      exact (hne z ⟨hz.1, not_lt.1 hcon⟩).1
        (h.strand₁ z ⟨hz.1, (not_lt.1 hcon).trans h.lt_z₁.le⟩)
    refine Or.inr ⟨z₀ - z, ⟨by linarith [hz.2], by linarith [h.lt_c₂, h.lt_z₁, h.d_pos]⟩, ?_⟩
    rw [h.joinCurve_of_le (by linarith), h.joinFrame_of_le (by linarith), sub_sub_cancel]
    rfl
  · by_cases hr2 : r = ρ₂
    · subst hr2
      obtain ⟨z, hz, rfl⟩ := exists_eq_level_sub_outward_mul e₂ hc₂ hs
      have hzz : z₀ + d < z := by
        by_contra hcon
        exact (hne z ⟨hz.1, not_lt.1 hcon⟩).2
          (h.strand₂ z ⟨hz.1, (not_lt.1 hcon).trans h.lt_z₁.le⟩)
      refine Or.inr ⟨z - z₀, ⟨by linarith [h.lt_c₁, h.lt_z₁, h.d_pos], by linarith [hz.2]⟩, ?_⟩
      rw [h.joinCurve_of_ge (by linarith), h.joinFrame_of_ge (by linarith), add_sub_cancel]
      rfl
    · exact Or.inl ⟨r, hr1, hr2, s, hs, rfl⟩

/-- **Above the cup the tangle of the diagram with the cup put in is the tangle of `G`**: the
two tangles have the same points with directions at the heights above `z₀ + d`. -/
theorem mem_orientedCarrier_tangle_iff_of_lt
    (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E)
    (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (h0 : G.graph.coupons = 0)
    (hA : A.IsCentred) (hA' : A'.IsCentred) (hB : B.IsCentred)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : z₀ + d < q.1.2.2) :
    q ∈ (E.tangle hE.coupons hA' hB).toTangleB.orientedCarrier ↔
      q ∈ (G.tangle h0 hA hB).toTangleB.orientedCarrier := by
  have hG := G.hasStrands_self.mem_orientedCarrier_tangleVia h0 hA hB G.graph.arcEquiv
    G.graph.circleEquiv (q := q)
  have hc₁ : 0 < c₁ := by linarith [h.lt_c₁, h.z₁_pos]
  have hc₂ : 0 < c₂ := by linarith [h.lt_c₂, h.z₁_pos]
  constructor
  · intro hq'
    rw [hE.mem_orientedCarrier_tangle_iff h hA' hB] at hq'
    refine hG.2 ?_
    rcases hq' with ⟨r, -, -, s, hs, a, ha, rfl⟩ | ⟨θ, hθ, a, ha, rfl⟩
    · exact ⟨r, s, hs, a, ha, rfl⟩
    · rcases lt_or_ge θ (-d) with h1 | h1
      · exact ⟨ρ₁, _, level_sub_outward_mul_mem_Icc e₁ hc₁
          ⟨by linarith [h.z₀_pos, h.d_pos], by linarith [hθ.1]⟩, a / c₁, div_pos ha hc₁,
          h.jet_joinCurve_of_lt (z := z₀ - θ) (by linarith) (by ring) (by field_simp)⟩
      · rcases lt_or_ge d θ with h2 | h2
        · exact ⟨ρ₂, _, level_sub_outward_mul_mem_Icc e₂ hc₂
            ⟨by linarith [h.z₀_pos, h.d_pos], by linarith [hθ.2]⟩, a / c₂, div_pos ha hc₂,
            h.jet_joinCurve_of_gt (z := z₀ + θ) (by linarith) (by ring) (by field_simp)⟩
        · exfalso
          have habs : |θ| ≤ d := abs_le.2 ⟨h1, h2⟩
          have hJ := h.joinCurve_of_abs_le (habs.trans (by linarith [h.lt_z₁]))
          have hh : (toBox (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ)).2.2 =
              z₀ + cupRise d θ := by
            rw [hJ]
            rfl
          have := cupRise_le_abs h.d_pos θ
          have hq'' : z₀ + d < (toBox (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ)).2.2 := hq
          linarith
  · intro hq'
    obtain ⟨r, s, hs, a, ha, rfl⟩ := hG.1 hq'
    have hq'' : z₀ + d < (G.strand r s).2.2 := hq
    refine hE.mem_orientedCarrier_tangle_of_strand h hA' hB hs ha fun z hz =>
      ⟨fun heq => ?_, fun heq => ?_⟩
    · rw [heq] at hq''
      exact absurd hq'' (not_lt.2 hz.2)
    · rw [heq] at hq''
      exact absurd hq'' (not_lt.2 hz.2)

/-- **Above the cup the framing of the tangle of the diagram with the cup put in is that of the
tangle of `G`**: the two tangles have the same points with framing vectors at the heights above
`z₀ + d`. -/
theorem mem_framing_tangle_iff_of_lt (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E)
    (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (h0 : G.graph.coupons = 0)
    (hA : A.IsCentred) (hA' : A'.IsCentred) (hB : B.IsCentred)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : z₀ + d < q.1.2.2) :
    q ∈ (E.tangle hE.coupons hA' hB).framing ↔ q ∈ (G.tangle h0 hA hB).framing := by
  have hG := G.hasStrands_self.mem_framing_tangleVia h0 hA hB G.graph.arcEquiv
    G.graph.circleEquiv (q := q)
  have hc₁ : 0 < c₁ := by linarith [h.lt_c₁, h.z₁_pos]
  have hc₂ : 0 < c₂ := by linarith [h.lt_c₂, h.z₁_pos]
  constructor
  · intro hq'
    rw [hE.mem_framing_tangle_iff h hA' hB] at hq'
    refine hG.2 ?_
    rcases hq' with ⟨r, -, -, s, hs, rfl⟩ | ⟨θ, hθ, rfl⟩
    · exact ⟨r, s, hs, rfl⟩
    · rcases lt_or_ge θ (-d) with h1 | h1
      · refine ⟨ρ₁, _, level_sub_outward_mul_mem_Icc e₁ hc₁ (z := z₀ - θ)
          ⟨by linarith [h.z₀_pos, h.d_pos], by linarith [hθ.1]⟩, ?_⟩
        rw [h.joinCurve_of_le h1.le, h.joinFrame_of_le h1.le]
        rfl
      · rcases lt_or_ge d θ with h2 | h2
        · refine ⟨ρ₂, _, level_sub_outward_mul_mem_Icc e₂ hc₂ (z := z₀ + θ)
            ⟨by linarith [h.z₀_pos, h.d_pos], by linarith [hθ.2]⟩, ?_⟩
          rw [h.joinCurve_of_ge h2.le, h.joinFrame_of_ge h2.le]
          rfl
        · exfalso
          have habs : |θ| ≤ d := abs_le.2 ⟨h1, h2⟩
          have hJ := h.joinCurve_of_abs_le (habs.trans (by linarith [h.lt_z₁]))
          have hh : (toBox (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ)).2.2 =
              z₀ + cupRise d θ := by
            rw [hJ]
            rfl
          have := cupRise_le_abs h.d_pos θ
          have hq'' : z₀ + d < (toBox (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ)).2.2 := hq
          linarith
  · intro hq'
    obtain ⟨r, s, hs, rfl⟩ := hG.1 hq'
    have hq'' : z₀ + d < (G.strand r s).2.2 := hq
    refine hE.mem_framing_tangle_of_strand h hA' hB hs fun z hz =>
      ⟨fun heq => ?_, fun heq => ?_⟩
    · rw [heq] at hq''
      exact absurd hq'' (not_lt.2 hz.2)
    · rw [heq] at hq''
      exact absurd hq'' (not_lt.2 hz.2)

/-- **Below the top of the vertical parts the tangle of the diagram with the cup put in is
flat**: its framing vectors at the heights up to `z₁` are `(0, -1, 0)`, when the framing of `G`
is the first coordinate direction at these heights. -/
theorem framing_tangle_eq_of_le (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E)
    (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (hA' : A'.IsCentred) (hB : B.IsCentred)
    (hflat : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (G.strand r t).2.2 ≤ z₁ → G.framing r t = (1, 0, 0))
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ (E.tangle hE.coupons hA' hB).framing)
    (hle : q.1.2.2 ≤ z₁) : q.2 = (0, -1, 0) := by
  have hc₁ : 0 < c₁ := by linarith [h.lt_c₁, h.z₁_pos]
  have hc₂ : 0 < c₂ := by linarith [h.lt_c₂, h.z₁_pos]
  rw [hE.mem_framing_tangle_iff h hA' hB] at hq
  rcases hq with ⟨r, -, -, s, hs, rfl⟩ | ⟨θ, hθ, rfl⟩
  · show toBoxL (G.framing r s) = (0, -1, 0)
    rw [hflat r s hs hle]
    simp
  · show toBoxL (G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d θ) = (0, -1, 0)
    have hle' : (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ).2.2 ≤ z₁ := hle
    have key : G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d θ = (1, 0, 0) := by
      by_cases habs : |θ| ≤ z₁ - z₀
      · exact h.joinFrame_of_abs_le habs
      · rcases lt_or_ge θ 0 with hneg | hpos
        · have h2 : θ ≤ -d := by
            rw [abs_of_neg hneg] at habs
            linarith [h.lt_z₁]
          rw [h.joinFrame_of_le h2]
          rw [h.joinCurve_of_le h2] at hle'
          exact hflat ρ₁ _ (level_sub_outward_mul_mem_Icc e₁ hc₁
            ⟨by linarith [h.z₀_pos, h.d_pos], by linarith [hθ.1]⟩) hle'
        · have h2 : d ≤ θ := by
            rw [abs_of_nonneg hpos] at habs
            linarith [h.lt_z₁]
          rw [h.joinFrame_of_ge h2]
          rw [h.joinCurve_of_ge h2] at hle'
          exact hflat ρ₂ _ (level_sub_outward_mul_mem_Icc e₂ hc₂
            ⟨by linarith [h.z₀_pos, h.d_pos], by linarith [hθ.2]⟩) hle'
    rw [key]
    simp

/-- The points of the bottom of the diagram with the cup put in lie on the left of the first
point of the site or on the right of the second one. -/
theorem lt_or_lt_of_mem (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E)
    (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (hA : A.IsCentred)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A'.pts) : a.1.2 < y₁ ∨ y₂ < a.1.2 := by
  obtain ⟨haA, hne1, hne2⟩ := (hE.pts a).1 ha
  have hc := (hA a haA).1
  rcases h.between a haA hc with hle | hle
  · exact Or.inl (lt_of_le_of_ne hle fun heq => hne1 (Prod.ext hc heq))
  · exact Or.inr (lt_of_le_of_ne hle fun heq => hne2 (Prod.ext hc heq.symm))

/-- **The tangle of a diagram with a cup put in has a cup in its bottom collar.** Below a
height `ζ` between the top `z₀ + d` of the cup and the top `z₁` of the vertical parts of the
two ribbons of the site, the tangle consists of the vertical strands over the points of the
bottom, those on the left of the site and those on its right, and of the cup, which is run
against the direction of the first ribbon compared with its end at the site. -/
theorem isLowCup_tangle (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E)
    (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (hA : A.IsCentred) (hA' : A'.IsCentred)
    (hB : B.IsCentred)
    (hflat : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (G.strand r t).2.2 ≤ z₁ → G.framing r t = (1, 0, 0))
    {ζ : ℝ} (hζ : z₀ + d < ζ) (hζ' : ζ < z₁) :
    (E.tangle hE.coupons hA' hB).IsLowCup
      ((A'.pointList.filter fun a => decide (a.1.2 < y₁)).map fun a => (a.1.2, a.2.2.2))
      ((A'.pointList.filter fun a => decide (y₂ < a.1.2)).map fun a => (a.1.2, a.2.2.2))
      y₁ y₂ z₀ d ζ (-outward (G.graph.dir ρ₁ == e₁)) := by
  obtain ⟨c₀, hz₁c₀, hcol⟩ := h.collar
  have hd := h.d_pos
  have hc₁ : 0 < c₁ := by linarith [h.lt_c₁, h.z₁_pos]
  have hc₂ : 0 < c₂ := by linarith [h.lt_c₂, h.z₁_pos]
  -- the points of the two lists are the points of the bottom of `E`
  have hmemL : ∀ q : ℝ × Bool,
      q ∈ ((A'.pointList.filter fun a => decide (a.1.2 < y₁)).map fun a => (a.1.2, a.2.2.2)) ++
        ((A'.pointList.filter fun a => decide (y₂ < a.1.2)).map fun a => (a.1.2, a.2.2.2)) ↔
      ∃ a ∈ A'.pts, q = (a.1.2, a.2.2.2) := by
    intro q
    simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      A'.mem_pointList]
    constructor
    · rintro (⟨a, ⟨ha, -⟩, rfl⟩ | ⟨a, ⟨ha, -⟩, rfl⟩) <;> exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases hE.lt_or_lt_of_mem h hA ha with hlt | hlt
      · exact Or.inl ⟨a, ⟨ha, hlt⟩, rfl⟩
      · exact Or.inr ⟨a, ⟨ha, hlt⟩, rfl⟩
  have hpw : A'.pointList.Pairwise fun a a' => a.1.2 < a'.1.2 := hA'.pairwise_pointList
  refine ⟨hd, h.d_le, h.z₀_pos, hζ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ζ < 1
    linarith [hcol.lt]
  · cases (G.graph.dir ρ₁ == e₁) <;> simp [outward]
  · rw [← List.map_append, List.pairwise_map]
    refine List.pairwise_append.2 ⟨hpw.filter _, hpw.filter _, ?_⟩
    intro a ha a' ha'
    simp only [List.mem_filter, decide_eq_true_eq] at ha ha'
    show a.1.2 < a'.1.2
    linarith [ha.2, ha'.2, h.lt]
  · intro q hq
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
    obtain ⟨a, ⟨-, ha⟩, rfl⟩ := hq
    exact ha
  · intro q hq
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
    obtain ⟨a, ⟨-, ha⟩, rfl⟩ := hq
    exact ha
  · -- the oriented image below the height `ζ`
    intro p v hp
    rw [hE.mem_orientedCarrier_tangle_iff h hA' hB]
    simp only [hmemL]
    constructor
    · rintro (⟨r, hr1, hr2, s, hs, a, ha, hq⟩ | ⟨θ, hθ, a, ha, hq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        have hp' : (G.strand r s).2.2 ≤ ζ := hp
        obtain ⟨a₀, ha₀, h1, h2, h3, h4, h5, h6⟩ := hE.exists_point_of_le hA hcol hs ha
          (hp'.trans (hζ'.le.trans hz₁c₀))
          (strand_ne_of_fromBottom hc₁ h.lt_c₁.le h.strand₁ hs (hp'.trans hζ'.le) (Or.inl hr1))
          (strand_ne_of_fromBottom hc₂ h.lt_c₂.le h.strand₂ hs (hp'.trans hζ'.le) (Or.inl hr2))
        exact Or.inl ⟨(a₀.1.2, a₀.2.2.2), ⟨a₀, ha₀, rfl⟩, h1, h2, h3, h4, h5, h6⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        have hp' : (G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ).2.2 ≤ ζ := hp
        by_cases hθ' : |θ| ≤ ζ - z₀
        · have hjet := h.jet_joinCurve_of_abs_lt (lt_of_le_of_lt hθ' (by linarith)) a
          exact Or.inr ⟨θ, hθ', a, ha, (Prod.mk.inj hjet).1, (Prod.mk.inj hjet).2⟩
        · left
          rcases lt_or_ge θ 0 with hneg | hpos
          · -- a point of the first ribbon
            have hθlt : z₀ + d < z₀ - θ := by
              rw [abs_of_neg hneg] at hθ'
              linarith
            have hmem := level_sub_outward_mul_mem_Icc e₁ hc₁ (z := z₀ - θ)
              ⟨by linarith [h.z₀_pos], by linarith [hθ.1]⟩
            rw [h.joinCurve_of_le (by linarith)] at hp'
            have hp'' : (G.strand ρ₁ (level e₁ - outward e₁ * ((z₀ - θ) / c₁))).2.2 ≤ ζ := hp'
            have hjet := h.jet_joinCurve_of_lt (θ := θ) (z := z₀ - θ) (a := a / c₁) (a' := a)
              hθlt (by ring) (by field_simp)
            rw [(Prod.mk.inj hjet).1, (Prod.mk.inj hjet).2]
            obtain ⟨a₀, ha₀, h1, h2, h3, h4, h5, h6⟩ := hE.exists_point_of_le hA hcol hmem
              (div_pos ha hc₁) (hp''.trans (hζ'.le.trans hz₁c₀))
              (strand_ne_of_fromBottom hc₁ h.lt_c₁.le h.strand₁ hmem (hp''.trans hζ'.le)
                (Or.inr ⟨z₀ - θ, by
                  rw [abs_of_neg hneg] at hθ'
                  linarith, rfl⟩))
              (strand_ne_of_fromBottom hc₂ h.lt_c₂.le h.strand₂ hmem (hp''.trans hζ'.le)
                (Or.inl h.ne))
            exact ⟨(a₀.1.2, a₀.2.2.2), ⟨a₀, ha₀, rfl⟩, h1, h2, h3, h4, h5, h6⟩
          · -- a point of the second ribbon
            have hθlt : z₀ + d < z₀ + θ := by
              rw [abs_of_nonneg hpos] at hθ'
              linarith
            have hmem := level_sub_outward_mul_mem_Icc e₂ hc₂ (z := z₀ + θ)
              ⟨by linarith [h.z₀_pos], by linarith [hθ.2]⟩
            rw [h.joinCurve_of_ge (by linarith)] at hp'
            have hp'' : (G.strand ρ₂ (level e₂ - outward e₂ * ((z₀ + θ) / c₂))).2.2 ≤ ζ := hp'
            have hjet := h.jet_joinCurve_of_gt (θ := θ) (z := z₀ + θ) (a := a / c₂) (a' := a)
              hθlt (by ring) (by field_simp)
            rw [(Prod.mk.inj hjet).1, (Prod.mk.inj hjet).2]
            obtain ⟨a₀, ha₀, h1, h2, h3, h4, h5, h6⟩ := hE.exists_point_of_le hA hcol hmem
              (div_pos ha hc₂) (hp''.trans (hζ'.le.trans hz₁c₀))
              (strand_ne_of_fromBottom hc₁ h.lt_c₁.le h.strand₁ hmem (hp''.trans hζ'.le)
                (Or.inl h.ne.symm))
              (strand_ne_of_fromBottom hc₂ h.lt_c₂.le h.strand₂ hmem (hp''.trans hζ'.le)
                (Or.inr ⟨z₀ + θ, by
                  rw [abs_of_nonneg hpos] at hθ'
                  linarith, rfl⟩))
            exact ⟨(a₀.1.2, a₀.2.2.2), ⟨a₀, ha₀, rfl⟩, h1, h2, h3, h4, h5, h6⟩
    · rintro (⟨q, ⟨a₀, ha₀, rfl⟩, e1, e2, e3, e4, e5, e6⟩ | ⟨θ, hθ, k, hk, rfl, rfl⟩)
      · -- a point of a vertical strand
        obtain ⟨haA, hne1, hne2⟩ := (hE.pts a₀).1 ha₀
        obtain ⟨hA1, hA2⟩ := hA a₀ haA
        dsimp only at e1 e6
        have hx : 0 < -v.2.2 * outward a₀.2.2.2 := by
          by_cases hd : a₀.2.2.2 = true
          · rw [if_pos hd] at e6
            rw [hd]
            simpa [outward] using e6
          · rw [if_neg hd] at e6
            rw [Bool.eq_false_iff.2 hd]
            simpa [outward] using e6
        have hcolmem : (((1 / 2, p.1, p.2.2), (0, 0, -v.2.2), (1, 0, 0), a₀.2.2.1) :
            (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ A.column := by
          refine ⟨a₀, haA, -v.2.2 * outward a₀.2.2.2, hx, 1, one_pos, hA1.symm, e1, rfl, rfl, ?_,
            ?_, ?_, rfl⟩
          · show -v.2.2 = -v.2.2 * outward a₀.2.2.2 * outward a₀.2.2.2
            rw [mul_assoc, outward_mul_self, mul_one]
          · show (1 : ℝ) = 1 * a₀.2.1.1
            rw [hA2, one_mul]
          · show (0 : ℝ) = 1 * a₀.2.1.2
            rw [hA2, one_mul]
        obtain ⟨r', s, hs, a, ha, b, hb, c, hz⟩ :=
          (hcol.mem_figure_iff_of_le (hp.trans (hζ'.le.trans hz₁c₀))).2 ⟨e3, hcolmem⟩
        have hz1 : ((1 / 2 : ℝ), p.1, p.2.2) = G.strand r' s := congrArg Prod.fst hz
        have hz2 : ((0 : ℝ), (0 : ℝ), -v.2.2) =
            (a * outward (G.graph.dir r')) • deriv (G.strand r') s :=
          congrArg (fun z => z.2.1) hz
        have hpv : (p, v) = (toBox (G.strand r' s),
            -toBoxL ((a * outward (G.graph.dir r')) • deriv (G.strand r') s)) := by
          rw [← hz1, ← hz2]
          refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext ?_ (Prod.ext ?_ ?_))
          · show p.2.1 = 1 / 2 - 1 / 2
            rw [e2, sub_self]
          · show v.1 = -(0 : ℝ)
            rw [e4, neg_zero]
          · show v.2.1 = - -(0 : ℝ)
            rw [e5, neg_zero, neg_zero]
          · show v.2.2 = - -v.2.2
            rw [neg_neg]
        rw [← hE.mem_orientedCarrier_tangle_iff h hA' hB, hpv]
        refine hE.mem_orientedCarrier_tangle_of_strand h hA' hB hs ha fun z _ =>
          ⟨fun heq => hne1 ?_, fun heq => hne2 ?_⟩
        · have h1 : p.1 = y₁ := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (hz1.trans heq)
          exact Prod.ext hA1 (e1.symm.trans h1)
        · have h1 : p.1 = y₂ := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (hz1.trans heq)
          exact Prod.ext hA1 (e1.symm.trans h1)
      · -- a point of the cup
        have hθlt : |θ| < z₁ - z₀ := lt_of_le_of_lt hθ (by linarith)
        have hθ' := abs_le.1 hθ
        exact Or.inr ⟨θ, ⟨by linarith [hθ'.1, h.lt_c₁], by linarith [hθ'.2, h.lt_c₂]⟩, k, hk,
          (h.jet_joinCurve_of_abs_lt hθlt k).symm⟩
  · exact fun q hq hle => hE.framing_tangle_eq_of_le h hA' hB hflat hq (hle.trans hζ'.le)

/-- **The words of directions at a site.** The word of directions of the bottom of the diagram
with the cup put in is that of the points on the left of the site followed by that of the points
on its right; the word of the bottom of `G` has the directions of the two points of the site
between them, which are opposite. -/
theorem signs_eq (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E)
    (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (h0 : G.graph.coupons = 0)
    (hA : A.IsCentred) (hA' : A'.IsCentred) :
    A'.signs = ((A'.pointList.filter fun a => decide (a.1.2 < y₁)).map fun a => a.2.2.2) ++
        ((A'.pointList.filter fun a => decide (y₂ < a.1.2)).map fun a => a.2.2.2) ∧
      A.signs = ((A'.pointList.filter fun a => decide (a.1.2 < y₁)).map fun a => a.2.2.2) ++
        (!(G.graph.dir ρ₁ == e₁)) :: (G.graph.dir ρ₁ == e₁) ::
          ((A'.pointList.filter fun a => decide (y₂ < a.1.2)).map fun a => a.2.2.2) := by
  have hpw : A'.pointList.Pairwise fun a a' => a.1.2 < a'.1.2 := hA'.pairwise_pointList
  obtain ⟨a₁, ha₁, hp₁, hd₁⟩ := exists_point_of_fromBottom h0 h.z₁_pos.le h.strand₁
  obtain ⟨a₂, ha₂, hp₂, hd₂⟩ := exists_point_of_fromBottom h0 h.z₁_pos.le h.strand₂
  have hy₁ : a₁.1.2 = y₁ := congrArg Prod.snd hp₁
  have hy₂ : a₂.1.2 = y₂ := congrArg Prod.snd hp₂
  constructor
  · rw [← List.map_append]
    refine A'.signs_eq_map (fun a => ?_) ?_
    · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, A'.mem_pointList]
      constructor
      · rintro (⟨ha, -⟩ | ⟨ha, -⟩) <;> exact ha
      · intro ha
        rcases hE.lt_or_lt_of_mem h hA ha with hlt | hlt
        · exact Or.inl ⟨ha, hlt⟩
        · exact Or.inr ⟨ha, hlt⟩
    · refine List.pairwise_append.2 ⟨hpw.filter _, hpw.filter _, ?_⟩
      intro a ha a' ha'
      simp only [List.mem_filter, decide_eq_true_eq] at ha ha'
      linarith [ha.2, ha'.2, h.lt]
  · have e1 : ((A'.pointList.filter fun a => decide (a.1.2 < y₁)).map fun a => a.2.2.2) ++
        (!(G.graph.dir ρ₁ == e₁)) :: (G.graph.dir ρ₁ == e₁) ::
          ((A'.pointList.filter fun a => decide (y₂ < a.1.2)).map fun a => a.2.2.2) =
        ((A'.pointList.filter fun a => decide (a.1.2 < y₁)) ++ a₁ :: a₂ ::
          (A'.pointList.filter fun a => decide (y₂ < a.1.2))).map fun a => a.2.2.2 := by
      rw [List.map_append, List.map_cons, List.map_cons, hd₁, hd₂, ← h.dir]
    rw [e1]
    refine A.signs_eq_map (fun a => ?_) ?_
    · simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq,
        A'.mem_pointList]
      constructor
      · rintro (⟨ha, -⟩ | rfl | rfl | ⟨ha, -⟩)
        · exact ((hE.pts a).1 ha).1
        · exact ha₁
        · exact ha₂
        · exact ((hE.pts a).1 ha).1
      · intro ha
        by_cases h1 : a.1 = (1 / 2, y₁)
        · exact Or.inr (Or.inl (A.position_injective a ha a₁ ha₁ (h1.trans hp₁.symm)))
        · by_cases h2 : a.1 = (1 / 2, y₂)
          · exact Or.inr (Or.inr (Or.inl
              (A.position_injective a ha a₂ ha₂ (h2.trans hp₂.symm))))
          · have ha' := (hE.pts a).2 ⟨ha, h1, h2⟩
            rcases hE.lt_or_lt_of_mem h hA ha' with hlt | hlt
            · exact Or.inl ⟨ha', hlt⟩
            · exact Or.inr (Or.inr (Or.inr ⟨ha', hlt⟩))
    · refine List.pairwise_append.2 ⟨hpw.filter _, ?_, ?_⟩
      · refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, hpw.filter _⟩⟩
        · intro a' ha'
          rw [List.mem_cons] at ha'
          rcases ha' with rfl | ha'
          · rw [hy₁, hy₂]
            exact h.lt
          · simp only [List.mem_filter, decide_eq_true_eq] at ha'
            rw [hy₁]
            linarith [ha'.2, h.lt]
        · intro a' ha'
          simp only [List.mem_filter, decide_eq_true_eq] at ha'
          rw [hy₂]
          exact ha'.2
      · intro a ha a' ha'
        simp only [List.mem_filter, decide_eq_true_eq] at ha
        rw [List.mem_cons, List.mem_cons] at ha'
        rcases ha' with rfl | rfl | ha'
        · rw [hy₁]
          exact ha.2
        · rw [hy₂]
          linarith [ha.2, h.lt]
        · simp only [List.mem_filter, decide_eq_true_eq] at ha'
          linarith [ha.2, ha'.2, h.lt]

end IsCupJoin

end Site

/-- (CUP-CLASS) **The class of a diagram with a cup put in.** The class of the tangles of the
diagram `G` with a cup put in at a site is the class of the slab of the cup followed by the
class of the tangles of `G`. -/
theorem IsCupSite.exists_isComp_tangleClass {G : Diagram A B} (h0 : G.graph.coupons = 0)
    {ρ₁ ρ₂ : Fin G.graph.ribbons} {e₁ e₂ : Bool} {c₁ c₂ y₁ y₂ z₀ z₁ d : ℝ}
    (h : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) (hA : A.IsCentred) (hB : B.IsCentred)
    (hA' : A'.IsCentred)
    (hflat : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (G.strand r t).2.2 ≤ z₁ → G.framing r t = (1, 0, 0))
    {E : Diagram A' B} (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E) :
    ∃ (L R : List Bool) (s : Bool) (f : TangleB.FramedHom A'.signs A.signs),
      L.length = {a | a ∈ A'.pts ∧ a.1.2 < y₁}.ncard ∧ A'.signs = L ++ R ∧
      A.signs = L ++ s :: (!s) :: R ∧
      HEq f (TangleB.FramedHom.stacking.slabClass ⟨L, Gen.cup s, R⟩) ∧
      f.IsComp (G.tangleClass h0 hA hB) (E.tangleClass hE.coupons hA' hB) := by
  classical
  obtain ⟨c₀, hz₁c₀, hcol⟩ := h.collar
  obtain ⟨ζ₀, hζ₀, hζ₀'⟩ := exists_between h.lt_z₁
  obtain ⟨ζ, hζ, hζ'⟩ := exists_between hζ₀'
  have hcup := hE.isLowCup_tangle h hA hA' hB hflat (hζ₀.trans hζ) hζ'
  obtain ⟨hsA', hsA⟩ := hE.signs_eq h h0 hA hA'
  have hmapL : ((A'.pointList.filter fun a => decide (a.1.2 < y₁)).map
      fun a => (a.1.2, a.2.2.2)).map Prod.snd =
      (A'.pointList.filter fun a => decide (a.1.2 < y₁)).map fun a => a.2.2.2 := by
    rw [List.map_map]
    rfl
  have hmapR : ((A'.pointList.filter fun a => decide (y₂ < a.1.2)).map
      fun a => (a.1.2, a.2.2.2)).map Prod.snd =
      (A'.pointList.filter fun a => decide (y₂ < a.1.2)).map fun a => a.2.2.2 := by
    rw [List.map_map]
    rfl
  have hs : decide (0 < -outward (G.graph.dir ρ₁ == e₁)) = !(G.graph.dir ρ₁ == e₁) := by
    cases (G.graph.dir ρ₁ == e₁) <;> simp [outward]
  have hp : IsPath (S := TangleB.RibbonCat.sig) A'.signs
      [⟨((A'.pointList.filter fun a => decide (a.1.2 < y₁)).map
          fun a => (a.1.2, a.2.2.2)).map Prod.snd,
        Gen.cup (decide (0 < -outward (G.graph.dir ρ₁ == e₁))),
        ((A'.pointList.filter fun a => decide (y₂ < a.1.2)).map
          fun a => (a.1.2, a.2.2.2)).map Prod.snd⟩] A.signs := by
    refine ⟨?_, ?_⟩
    · rw [hsA', hmapL, hmapR]
      rfl
    · show _ ++ ([_, !_] ++ _) = A.signs
      rw [hsA, hmapL, hmapR, hs, Bool.not_not]
      rfl
  have hlen : (((A'.pointList.filter fun a => decide (a.1.2 < y₁)).map
      fun a => (a.1.2, a.2.2.2)).map Prod.snd).length =
      {a | a ∈ A'.pts ∧ a.1.2 < y₁}.ncard := by
    have hnd : (A'.pointList.filter fun a => decide (a.1.2 < y₁)).Nodup :=
      (hA'.pairwise_pointList.imp fun {a a'} hlt heq => by
        rw [heq] at hlt
        exact lt_irrefl _ hlt).filter _
    have hset : {a | a ∈ A'.pts ∧ a.1.2 < y₁} =
        ↑(A'.pointList.filter fun a => decide (a.1.2 < y₁)).toFinset := by
      ext a
      simp
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map,
      List.length_map]
  refine ⟨_, _, _, TangleB.FramedHom.stacking.wordClass _ hp, hlen, ?_, ?_,
    TangleB.FramedHom.stacking.model.path_singleton _ hp, ?_⟩
  · rw [hsA', hmapL, hmapR]
  · rw [hsA, hmapL, hmapR, hs, Bool.not_not]
  · refine TangleB.FramedHom.isComp_wordClass_of_isWordIn (T := E.tangle hE.coupons hA' hB)
      (T' := G.tangle h0 hA hB) rfl rfl (ζ₀ := ζ₀) (ζ := ζ) (ζ₁ := z₁)
      (by linarith [h.z₀_pos, h.d_pos]) hζ hζ' ?_ ?_ ?_ ?_ ?_ ?_
      (E.isVerticalAt_tangle_zero hE.coupons hA' hB)
      (E.isVerticalAt_tangle_height hE.coupons hA' hB)
      (E.isFlatAt_tangle_height hE.coupons hA' hB) hcup.isWordIn hp
      (TangleB.FramedHom.isClassOf_mk _ _) (TangleB.FramedHom.isClassOf_mk _ _)
    · show ζ < 1
      linarith [hcol.lt]
    · exact fun q hq => hE.mem_orientedCarrier_tangle_iff_of_lt h h0 hA hA' hB (hζ₀.trans_le hq)
    · exact fun q hq => hE.mem_framing_tangle_iff_of_lt h h0 hA hA' hB (hζ₀.trans_le hq)
    · intro q hq hlt
      obtain ⟨r, s, hs, a, ha, rfl⟩ :=
        (G.hasStrands_self.mem_orientedCarrier_tangleVia h0 hA hB _ _).1 hq
      have hlt' : (G.strand r s).2.2 < z₁ := hlt
      obtain ⟨a₀, ha₀, x, hx, e1, e2, -, e3⟩ :=
        hcol.exists_point_of_le hs ha (hlt'.le.trans hz₁c₀)
      refine ⟨?_, ?_, ?_⟩
      · show 1 / 2 - (G.strand r s).1 = 0
        rw [e1, (hA a₀ ha₀).1, sub_self]
      · rw [e3]
        simp
      · rw [e3]
        simp
    · intro q hq hlt
      obtain ⟨r, s, hs, rfl⟩ := (G.hasStrands_self.mem_framing_tangleVia h0 hA hB _ _).1 hq
      show toBoxL (G.framing r s) = (0, -1, 0)
      rw [hflat r s hs (le_of_lt hlt)]
      simp
    · exact fun q hq hlt => hE.framing_tangle_eq_of_le h hA' hB hflat hq hlt.le

end Diagram

end RibbonGraphB
