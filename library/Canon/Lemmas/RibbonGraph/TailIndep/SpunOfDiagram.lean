/-
The tangle of a ribbon diagram without coupons in which the strands of a cable are turned in the
bottom collar has a turned cable in its bottom collar.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.SpunValue
import Canon.Lemmas.Tangle.BlackboardFlat
import Canon.Lemmas.RibbonGraph.TailIndep.LowDipOfDiagram
import Canon.Lemmas.RibbonGraph.TailIndep.AgreeAbove

/-!
# A turned cable of a ribbon diagram, read in its tangle

* `RibbonGraphB.spinBand`: the vertical band of the plane `x = 1 / 2` of the cube, turned about a
  vertical axis of the plane by a phase that depends on the height; `RibbonGraphB.spinNormal`:
  the normal vector of the turned band.
* `RibbonGraphB.Diagram.isSpunCollar_tangleVia`: let `E` be a diagram without coupons with a
  collar in which its framing is flat, and let `F` be a diagram with the same graph whose
  ribbons are those of `E` with the points of the collar near the axis turned by
  `RibbonGraphB.spinBand`, framed by the normal vector of the turned band. Then the tangles of
  `F` have a turned cable in their bottom collar (`FramedTangleB.IsSpunCollar`), over the points
  of the bottom of the diagrams.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The vertical band of the plane `x = 1 / 2` of the cube turned about the vertical axis over
the point `(1 / 2, x₀)` by the phase `φ`, a function of the height: the image of the point
`(1 / 2, y, z)` lies at the height `z`, at the distance `y - x₀` from the axis in the direction
of the angle `φ z` from the second coordinate direction. The first coordinate of the point is
not used. -/
def spinBand (x₀ : ℝ) (φ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - (p.2.1 - x₀) * Real.sin (φ p.2.2), x₀ + (p.2.1 - x₀) * Real.cos (φ p.2.2), p.2.2)

/-- The normal vector of the turned band `RibbonGraphB.spinBand` at the image of a point: the
vector product of the derivatives of the band along its rows and along its columns. -/
def spinNormal (x₀ : ℝ) (φ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (φ p.2.2), Real.sin (φ p.2.2), (p.2.1 - x₀) * deriv φ p.2.2)

/-- The velocity of a curve carried along by the turned band. -/
theorem hasDerivAt_spinBand_comp {x₀ : ℝ} {φ : ℝ → ℝ} {g : ℝ → ℝ × ℝ × ℝ} {d : ℝ × ℝ × ℝ}
    {s : ℝ} (hφ : DifferentiableAt ℝ φ (g s).2.2) (hg : HasDerivAt g d s) :
    HasDerivAt (fun s => spinBand x₀ φ (g s))
      (-(d.2.1 * Real.sin (φ (g s).2.2)) -
          ((g s).2.1 - x₀) * Real.cos (φ (g s).2.2) * (deriv φ (g s).2.2 * d.2.2),
        d.2.1 * Real.cos (φ (g s).2.2) -
          ((g s).2.1 - x₀) * Real.sin (φ (g s).2.2) * (deriv φ (g s).2.2 * d.2.2), d.2.2) s := by
  have hy : HasDerivAt (fun s => (g s).2.1) d.2.1 s := hg.snd.fst
  have hz : HasDerivAt (fun s => (g s).2.2) d.2.2 s := hg.snd.snd
  have hφz : HasDerivAt (fun s => φ (g s).2.2) (deriv φ (g s).2.2 * d.2.2) s :=
    hφ.hasDerivAt.comp s hz
  have h1 : HasDerivAt (fun s => 1 / 2 - ((g s).2.1 - x₀) * Real.sin (φ (g s).2.2))
      (-(d.2.1 * Real.sin (φ (g s).2.2)) -
        ((g s).2.1 - x₀) * Real.cos (φ (g s).2.2) * (deriv φ (g s).2.2 * d.2.2)) s :=
    (((hy.sub_const x₀).mul hφz.sin).const_sub (1 / 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => x₀ + ((g s).2.1 - x₀) * Real.cos (φ (g s).2.2))
      (d.2.1 * Real.cos (φ (g s).2.2) -
        ((g s).2.1 - x₀) * Real.sin (φ (g s).2.2) * (deriv φ (g s).2.2 * d.2.2)) s :=
    (((hy.sub_const x₀).mul hφz.cos).const_add x₀).congr_deriv (by ring)
  exact h1.prodMk (h2.prodMk hz)

/-- The direction, in the box of tangles, of a curve carried along by the turned band, at a
point where the curve is vertical: the direction of the graph of the plane curve
`TangleB.Curve.spunPath` of a strand of a turned cable. -/
theorem neg_toBoxL_smul_deriv_spinBand_comp {x₀ : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {g : ℝ → ℝ × ℝ × ℝ} {s c m : ℝ} (hg : DifferentiableAt ℝ g s)
    (hc : (c • deriv g s).2.1 = 0) (hm : (c • deriv g s).2.2 = m) :
    -toBoxL (c • deriv (fun s => spinBand x₀ φ (g s)) s) =
      (-m) • ((deriv (TangleB.Curve.spunPath x₀ (g s).2.1 φ) (g s).2.2).1,
        (deriv (TangleB.Curve.spunPath x₀ (g s).2.1 φ) (g s).2.2).2, (1 : ℝ)) := by
  have hd : DifferentiableAt ℝ φ (g s).2.2 := hφ.differentiable (by simp) _
  have h1 : c * (deriv g s).2.1 = 0 := hc
  have h2 : c * (deriv g s).2.2 = m := hm
  rw [(hasDerivAt_spinBand_comp hd hg.hasDerivAt).deriv, TangleB.Curve.deriv_spunPath _ _ hd]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [toBoxL_apply, Prod.smul_mk, smul_eq_mul, Prod.neg_mk]
    linear_combination (-Real.cos (φ (g s).2.2)) * h1 +
      (((g s).2.1 - x₀) * Real.sin (φ (g s).2.2) * deriv φ (g s).2.2) * h2
  · simp only [toBoxL_apply, Prod.smul_mk, smul_eq_mul, Prod.neg_mk, neg_neg]
    linear_combination (-Real.sin (φ (g s).2.2)) * h1 -
      (((g s).2.1 - x₀) * Real.cos (φ (g s).2.2) * deriv φ (g s).2.2) * h2
  · simp only [toBoxL_apply, Prod.smul_mk, smul_eq_mul, Prod.neg_mk]
    linear_combination -h2

/-- The rotation into the box of tangles carries the turned band to the graph of the plane curve
`TangleB.Curve.spunPath` of a strand of a turned cable. -/
theorem toBox_spinBand (x₀ : ℝ) (φ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    toBox (spinBand x₀ φ p) = ((TangleB.Curve.spunPath x₀ p.2.1 φ p.2.2).1,
      (TangleB.Curve.spunPath x₀ p.2.1 φ p.2.2).2, p.2.2) := by
  simp [toBox, spinBand, TangleB.Curve.spunPath]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- A point of a ribbon in the collar of a diagram over a centred bottom lies on the vertical
line over a point of the bottom, and the ribbon is vertical there and directed as the point. -/
theorem IsCollar.exists_point {E : Diagram A B} {c₀ : ℝ} (hcol : E.IsCollar c₀)
    (hA : A.IsCentred) {r : Fin E.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hle : (E.strand r s).2.2 ≤ c₀) {a : ℝ} (ha : 0 < a) :
    ∃ a₀ ∈ A.pts, ∃ x > (0 : ℝ), 0 ≤ (E.strand r s).2.2 ∧ (E.strand r s).1 = 1 / 2 ∧
      (E.strand r s).2.1 = a₀.1.2 ∧
      (a * outward (E.graph.dir r)) • deriv (E.strand r) s = (0, 0, x * outward a₀.2.2.2) := by
  obtain ⟨h0u, a₀, ha₀, x, hx, y, hy, e1, e2, e3, e4, e5, -⟩ :=
    (hcol.mem_figure_iff_of_le (z := (E.strand r s,
      (a * outward (E.graph.dir r)) • deriv (E.strand r) s,
      (1 : ℝ) • E.framing r s + (0 : ℝ) • deriv (E.strand r) s, E.colouring.ribbon r)) hle).1
      ⟨r, s, hs, a, ha, 1, one_pos, 0, rfl⟩
  exact ⟨a₀, ha₀, x, hx, h0u, e1.trans (hA a₀ ha₀).1, e2, Prod.ext e3 (Prod.ext e4 e5)⟩

/-- Every point of the vertical line over a point of a centred bottom, in the collar of a
diagram, is a point of a ribbon, which is vertical there and directed as the point. -/
theorem IsCollar.exists_param {E : Diagram A B} {c₀ : ℝ} (hcol : E.IsCollar c₀)
    (hA : A.IsCentred) {a₀ : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha₀ : a₀ ∈ A.pts) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z ≤ c₀) {x : ℝ} (hx : 0 < x) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), E.strand r s = (1 / 2, a₀.1.2, z) ∧
      (a * outward (E.graph.dir r)) • deriv (E.strand r) s = (0, 0, x * outward a₀.2.2.2) := by
  obtain ⟨hA1, hA2⟩ := hA a₀ ha₀
  have hcolmem : (((1 / 2, a₀.1.2, z), (0, 0, x * outward a₀.2.2.2), (1, 0, 0), a₀.2.2.1) :
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ A.column := by
    refine ⟨a₀, ha₀, x, hx, 1, one_pos, hA1.symm, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
    · show (1 : ℝ) = 1 * a₀.2.1.1
      rw [hA2, one_mul]
    · show (0 : ℝ) = 1 * a₀.2.1.2
      rw [hA2, one_mul]
  obtain ⟨r, s, hs, a, ha, b, hb, c, hzz⟩ :=
    (hcol.mem_figure_iff_of_le (z := ((1 / 2, a₀.1.2, z), (0, 0, x * outward a₀.2.2.2),
      (1, 0, 0), a₀.2.2.1)) hz).2 ⟨hz0, hcolmem⟩
  exact ⟨r, s, hs, a, ha, (congrArg Prod.fst hzz).symm, (congrArg (fun z => z.2.1) hzz).symm⟩

open TangleB FramedTangleB in
/-- **A turned cable of a ribbon diagram is a turned cable of its tangles.** Let `E` be a
diagram with a collar of width `c₀` in which its framing is flat, over a centred bottom no
point of which lies at the distance `R` from the position `x₀`. Let `F` be a diagram without
coupons with the graph of `E`, the ribbons `γ` and the framings `ν`: near every parameter at
which a ribbon of `E` lies in the collar within `R` of the axis over `x₀`, the ribbon of `F` is
the ribbon of `E` turned by `spinBand x₀ φ`, with the normal vector `spinNormal x₀ φ` of the
turned band as framing vector, and near every other parameter `F` agrees with `E`. Then every
tangle of `F` has a turned cable in its bottom collar: below any height `ζ₁ < c₀` it consists
of the vertical strands over the points of the bottom farther than `R` from `x₀` and of the
cable over the other points, turned by the phase `φ`. -/
theorem isSpunCollar_tangleVia {E F : Diagram A B} (h0 : F.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) {γ ν : Fin E.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hF : F.HasStrands E.graph γ ν) {c₀ : ℝ} (hcol : E.IsCollar c₀)
    (hflat : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ≤ c₀ → E.framing r t = (1, 0, 0))
    {x₀ R ζ₁ : ℝ} {φ : ℝ → ℝ} (hR : 0 < R) (hφ : ContDiff ℝ ∞ φ) (hζ₁ : ζ₁ < c₀)
    (hspin : ∀ r t, t ∈ Icc (0 : ℝ) 1 → (E.strand r t).2.2 < c₀ →
      |(E.strand r t).2.1 - x₀| ≤ R →
      γ r =ᶠ[𝓝 t] (fun s => spinBand x₀ φ (E.strand r s)) ∧
        ν r t = spinNormal x₀ φ (E.strand r t))
    (hoff : ∀ r t, t ∈ Icc (0 : ℝ) 1 →
      ¬((E.strand r t).2.2 < c₀ ∧ |(E.strand r t).2.1 - x₀| ≤ R) →
      γ r =ᶠ[𝓝 t] E.strand r ∧ ν r t = E.framing r t)
    (hpts : ∀ a ∈ A.pts, |a.1.2 - x₀| < R ∨ R < |a.1.2 - x₀|)
    {n k : ℕ} (ea : Fin n ≃ {r : Fin F.graph.ribbons // F.graph.annular r = false})
    (ec : Fin k ≃ {r : Fin F.graph.ribbons // F.graph.annular r = true}) :
    (F.tangleVia h0 hA hB ea ec).IsSpunCollar
      ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q => decide (q.1 < x₀ - R))
      ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q => decide (|q.1 - x₀| < R))
      ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q => decide (x₀ + R < q.1))
      x₀ R φ ζ₁ := by
  have hpw : (A.pointList.map fun a => (a.1.2, a.2.2.2)).Pairwise
      fun q q' : ℝ × Bool => q.1 < q'.1 :=
    hA.pairwise_pointList.map _ fun _ _ h => h
  -- the members of the lists
  have hmemLR : ∀ q : ℝ × Bool,
      q ∈ ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q => decide (q.1 < x₀ - R)) ++
        ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter fun q => decide (x₀ + R < q.1)) ↔
      ∃ a ∈ A.pts, q = (a.1.2, a.2.2.2) ∧ R < |a.1.2 - x₀| := by
    intro q
    simp only [List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq,
      A.mem_pointList]
    constructor
    · rintro (⟨⟨a, ha, rfl⟩, h⟩ | ⟨⟨a, ha, rfl⟩, h⟩)
      · exact ⟨a, ha, rfl, lt_abs.2 (Or.inr (by linarith))⟩
      · exact ⟨a, ha, rfl, lt_abs.2 (Or.inl (by linarith))⟩
    · rintro ⟨a, ha, rfl, h⟩
      rcases lt_abs.1 h with h | h
      · exact Or.inr ⟨⟨a, ha, rfl⟩, by linarith⟩
      · exact Or.inl ⟨⟨a, ha, rfl⟩, by linarith⟩
  have hmemC : ∀ q : ℝ × Bool,
      q ∈ ((A.pointList.map fun a => (a.1.2, a.2.2.2)).filter
        fun q => decide (|q.1 - x₀| < R)) ↔
      ∃ a ∈ A.pts, q = (a.1.2, a.2.2.2) ∧ |a.1.2 - x₀| < R := by
    intro q
    simp only [List.mem_filter, List.mem_map, decide_eq_true_eq, A.mem_pointList]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h⟩
      exact ⟨a, ha, rfl, h⟩
    · rintro ⟨a, ha, rfl, h⟩
      exact ⟨⟨a, ha, rfl⟩, h⟩
  -- the low points of the ribbons of `F`
  have hlow : ∀ r s, s ∈ Icc (0 : ℝ) 1 → (γ r s).2.2 ≤ ζ₁ → ∀ a : ℝ, 0 < a →
      ∃ a₀ ∈ A.pts, ∃ x > (0 : ℝ), (E.strand r s).2.2 ∈ Icc 0 ζ₁ ∧
        (E.strand r s).1 = 1 / 2 ∧ (E.strand r s).2.1 = a₀.1.2 ∧
        (a * outward (E.graph.dir r)) • deriv (E.strand r) s = (0, 0, x * outward a₀.2.2.2) ∧
        ((|a₀.1.2 - x₀| < R ∧ γ r =ᶠ[𝓝 s] (fun s => spinBand x₀ φ (E.strand r s)) ∧
            ν r s = spinNormal x₀ φ (E.strand r s)) ∨
          (R < |a₀.1.2 - x₀| ∧ γ r =ᶠ[𝓝 s] E.strand r ∧ ν r s = (1, 0, 0))) := by
    intro r s hs hle a ha
    by_cases hz : (E.strand r s).2.2 < c₀ ∧ |(E.strand r s).2.1 - x₀| ≤ R
    · obtain ⟨h1, h2⟩ := hspin r s hs hz.1 hz.2
      have hle' : (E.strand r s).2.2 ≤ ζ₁ := by
        rw [h1.self_of_nhds] at hle
        exact hle
      obtain ⟨a₀, ha₀, x, hx, h0u, e1, e2, e⟩ := hcol.exists_point hA hs hz.1.le ha
      refine ⟨a₀, ha₀, x, hx, ⟨h0u, hle'⟩, e1, e2, e, Or.inl ⟨?_, h1, h2⟩⟩
      rcases hpts a₀ ha₀ with h | h
      · exact h
      · rw [e2] at hz
        exact absurd hz.2 (not_le.2 h)
    · obtain ⟨h1, h2⟩ := hoff r s hs hz
      have hle' : (E.strand r s).2.2 ≤ ζ₁ := by
        rw [h1.self_of_nhds] at hle
        exact hle
      obtain ⟨a₀, ha₀, x, hx, h0u, e1, e2, e⟩ :=
        hcol.exists_point hA hs (hle'.trans hζ₁.le) ha
      refine ⟨a₀, ha₀, x, hx, ⟨h0u, hle'⟩, e1, e2, e, Or.inr ⟨?_, h1, ?_⟩⟩
      · rw [e2] at hz
        exact not_le.1 fun h => hz ⟨lt_of_le_of_lt hle' hζ₁, h⟩
      · rw [h2]
        exact hflat r s hs (hle'.trans hζ₁.le)
  -- the parameters of the low points of the vertical lines over the bottom
  have hpar : ∀ a₀ ∈ A.pts, ∀ z ∈ Icc (0 : ℝ) ζ₁, ∀ x : ℝ, 0 < x →
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), E.strand r s = (1 / 2, a₀.1.2, z) ∧
        (a * outward (E.graph.dir r)) • deriv (E.strand r) s = (0, 0, x * outward a₀.2.2.2) ∧
        ((|a₀.1.2 - x₀| < R → γ r =ᶠ[𝓝 s] (fun s => spinBand x₀ φ (E.strand r s)) ∧
            ν r s = spinNormal x₀ φ (E.strand r s)) ∧
          (R < |a₀.1.2 - x₀| → γ r =ᶠ[𝓝 s] E.strand r ∧ ν r s = (1, 0, 0))) := by
    intro a₀ ha₀ z hz x hx
    obtain ⟨r, s, hs, a, ha, hP, hd⟩ :=
      hcol.exists_param hA ha₀ hz.1 (hz.2.trans hζ₁.le) hx
    refine ⟨r, s, hs, a, ha, hP, hd, fun h => ?_, fun h => ?_⟩
    · refine hspin r s hs ?_ ?_
      · rw [hP]
        exact lt_of_le_of_lt hz.2 hζ₁
      · rw [hP]
        exact h.le
    · obtain ⟨h1, h2⟩ := hoff r s hs (by
        rw [hP]
        exact fun h' => absurd h'.2 (not_le.2 h))
      refine ⟨h1, ?_⟩
      rw [h2]
      refine hflat r s hs ?_
      rw [hP]
      exact hz.2.trans hζ₁.le
  have hsign : ∀ (b : Bool) (x : ℝ), -(x * outward b) = if b then -x else x := by
    intro b x
    cases b <;> simp [outward]
  have hdiff : ∀ r s, DifferentiableAt ℝ (E.strand r) s := fun r s =>
    (E.strand_contDiff r).differentiable (by simp) s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hpw.filter _, hpw.filter _, ?_⟩,
      hpw.filter _, ?_⟩
    · intro q hq q' hq'
      simp only [List.mem_filter, decide_eq_true_eq] at hq hq'
      have := (abs_lt.1 hq'.2).1
      linarith [hq.2]
    · intro q hq q' hq'
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hq hq'
      rcases hq with hq | hq
      · linarith [hq.2, hq'.2]
      · have := (abs_lt.1 hq.2).2
        linarith [hq'.2]
  · intro q hq
    simp only [List.mem_filter, List.mem_map, decide_eq_true_eq, A.mem_pointList] at hq
    obtain ⟨⟨a, ha, rfl⟩, h⟩ := hq
    exact ⟨(A.mem_openSquare a ha).2.1, h⟩
  · intro q hq
    simp only [List.mem_filter, decide_eq_true_eq] at hq
    exact hq.2
  · intro q hq
    simp only [List.mem_filter, List.mem_map, decide_eq_true_eq, A.mem_pointList] at hq
    obtain ⟨⟨a, ha, rfl⟩, h⟩ := hq
    exact ⟨h, (A.mem_openSquare a ha).2.2⟩
  · -- the oriented image below the height `ζ₁`
    intro q hq
    rw [hF.mem_orientedCarrier_tangleVia h0 hA hB ea ec]
    constructor
    · rintro ⟨r, s, hs, a, ha, rfl⟩
      obtain ⟨a₀, ha₀, x, hx, hz, e1, e2, e, ⟨hR, h1, -⟩ | ⟨hR, h1, -⟩⟩ := hlow r s hs hq a ha
      · refine Or.inr (mem_iUnion₂.2 ⟨(a₀.1.2, a₀.2.2.2), (hmemC _).2 ⟨a₀, ha₀, rfl, hR⟩,
          (E.strand r s).2.2, hz, x, hx, ?_⟩)
        rw [h1.self_of_nhds, h1.deriv_eq, toBox_spinBand,
          neg_toBoxL_smul_deriv_spinBand_comp hφ (hdiff r s) (by rw [e]) (by rw [e]), e2, hsign]
      · refine Or.inl (mem_iUnion₂.2 ⟨(a₀.1.2, a₀.2.2.2), (hmemLR _).2 ⟨a₀, ha₀, rfl, hR⟩,
          (E.strand r s).2.2, hz, x, hx, ?_⟩)
        rw [h1.self_of_nhds, h1.deriv_eq, e, ← hsign]
        simp [toBox, e1, e2]
    · rintro (h | h)
      · obtain ⟨b, hb, z, hz, κ, hκ, rfl⟩ := mem_iUnion₂.1 h
        obtain ⟨a₀, ha₀, rfl, hR⟩ := (hmemLR b).1 hb
        obtain ⟨r, s, hs, a, ha, hP, hd, -, h2⟩ := hpar a₀ ha₀ z hz κ hκ
        obtain ⟨h1, -⟩ := h2 hR
        refine ⟨r, s, hs, a, ha, ?_⟩
        rw [h1.self_of_nhds, h1.deriv_eq, hd, hP, ← hsign]
        simp [toBox]
      · obtain ⟨b, hb, z, hz, κ, hκ, rfl⟩ := mem_iUnion₂.1 h
        obtain ⟨a₀, ha₀, rfl, hR⟩ := (hmemC b).1 hb
        obtain ⟨r, s, hs, a, ha, hP, hd, h2, -⟩ := hpar a₀ ha₀ z hz κ hκ
        obtain ⟨h1, -⟩ := h2 hR
        refine ⟨r, s, hs, a, ha, ?_⟩
        rw [h1.self_of_nhds, h1.deriv_eq, toBox_spinBand,
          neg_toBoxL_smul_deriv_spinBand_comp hφ (hdiff r s) (by rw [hd]) (by rw [hd]), hP,
          hsign]
  · -- the framing below the height `ζ₁`
    intro q hq
    rw [hF.mem_framing_tangleVia h0 hA hB ea ec]
    constructor
    · rintro ⟨r, s, hs, rfl⟩
      obtain ⟨a₀, ha₀, x, hx, hz, e1, e2, e, ⟨hR, h1, h2⟩ | ⟨hR, h1, h2⟩⟩ :=
        hlow r s hs hq 1 one_pos
      · refine Or.inr (mem_iUnion₂.2 ⟨(a₀.1.2, a₀.2.2.2), (hmemC _).2 ⟨a₀, ha₀, rfl, hR⟩,
          (E.strand r s).2.2, hz, ?_⟩)
        rw [h1.self_of_nhds, h2, toBox_spinBand, e2]
        simp [spinNormal, e2]
      · refine Or.inl (mem_iUnion₂.2 ⟨(a₀.1.2, a₀.2.2.2), (hmemLR _).2 ⟨a₀, ha₀, rfl, hR⟩,
          (E.strand r s).2.2, hz, ?_⟩)
        rw [h1.self_of_nhds, h2]
        simp [toBox, e1, e2]
    · rintro (h | h)
      · obtain ⟨b, hb, z, hz, rfl⟩ := mem_iUnion₂.1 h
        obtain ⟨a₀, ha₀, rfl, hR⟩ := (hmemLR b).1 hb
        obtain ⟨r, s, hs, a, ha, hP, hd, -, h2⟩ := hpar a₀ ha₀ z hz 1 one_pos
        obtain ⟨h1, h3⟩ := h2 hR
        refine ⟨r, s, hs, ?_⟩
        rw [h1.self_of_nhds, h3, hP]
        simp [toBox]
      · obtain ⟨b, hb, z, hz, rfl⟩ := mem_iUnion₂.1 h
        obtain ⟨a₀, ha₀, rfl, hR⟩ := (hmemC b).1 hb
        obtain ⟨r, s, hs, a, ha, hP, hd, h2, -⟩ := hpar a₀ ha₀ z hz 1 one_pos
        obtain ⟨h1, h3⟩ := h2 hR
        refine ⟨r, s, hs, ?_⟩
        rw [h1.self_of_nhds, h3, toBox_spinBand, hP]
        simp [spinNormal]

end Diagram

section Value

open Autonomous TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value with plugs does not change when the cable of a coupon is turned in the
collar.** Let `E` be a diagram without coupons and without annular ribbons, with a collar of
width `c₀` in which its framing is flat, whose bottom `A'` reads as the bottom of `D` followed
by the feet of the coupons in the order `σ₁ ++ c :: σ₂`. Let `F` be a diagram without coupons
with the graph of `E` whose ribbons are those of `E`, except that the points of the collar
within `R` of the axis over `x₀` are turned by `spinBand x₀ φ`, with the normal vector
`spinNormal x₀ φ` of the turned band as framing vector; the phase `φ` vanishes up to a height
`ε > 0` and is `k` full turns from a height `ζ₀ < c₀` on. Let the points of the bottom `A'` be
read as the points on the left of the axis, farther than `R` from it, then the points within
`R` of the axis, which are as many as the feet of `c`, then the points on the right of the
axis, the first being as many as the points of the bottom of `D` and the feet of the coupons of
`σ₁`. Then `E` and `F` have the same value with plugs. -/
theorem plugVal_eq_of_spinBand (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    {σ₁ σ₂ : List (Fin D.graph.coupons)} {c : Fin D.graph.coupons} {A' : Boundary V}
    {E F : Diagram A' B} (h0 : E.graph.coupons = 0) (h0' : F.graph.coupons = 0)
    (hann : ∀ r, E.graph.annular r = false) (hA' : A'.IsCentred) (hB : B.IsCentred)
    (hw : A'.colWord = A.colWord ++ D.footWords (σ₁ ++ c :: σ₂))
    {γ ν : Fin E.graph.ribbons → ℝ → ℝ × ℝ × ℝ} (hF : F.HasStrands E.graph γ ν) {c₀ : ℝ}
    (hcol : E.IsCollar c₀)
    (hflat : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ≤ c₀ → E.framing r t = (1, 0, 0))
    {x₀ R ε ζ₀ : ℝ} {φ : ℝ → ℝ} {k : ℤ} (hR : 0 < R) (hRx : R < x₀) (hxW : x₀ + R < 1)
    (hφ : ContDiff ℝ ∞ φ) (hε : 0 < ε) (hεζ : ε ≤ ζ₀) (hζ : ζ₀ < c₀)
    (hφ0 : ∀ z ≤ ε, φ z = 0) (hφ1 : ∀ z, ζ₀ ≤ z → φ z = k * (2 * Real.pi))
    (hspin : ∀ r t, t ∈ Icc (0 : ℝ) 1 → (E.strand r t).2.2 < c₀ →
      |(E.strand r t).2.1 - x₀| ≤ R →
      γ r =ᶠ[𝓝 t] (fun s => spinBand x₀ φ (E.strand r s)) ∧
        ν r t = spinNormal x₀ φ (E.strand r t))
    (hoff : ∀ r t, t ∈ Icc (0 : ℝ) 1 →
      ¬((E.strand r t).2.2 < c₀ ∧ |(E.strand r t).2.1 - x₀| ≤ R) →
      γ r =ᶠ[𝓝 t] E.strand r ∧ ν r t = E.framing r t)
    {P₁ P₂ P₃ : List ((ℝ × ℝ) × (ℝ × ℝ) × V × Bool)} (hP : A'.pointList = P₁ ++ (P₂ ++ P₃))
    (hP₁ : ∀ a ∈ P₁, a.1.2 < x₀ - R) (hP₂ : ∀ a ∈ P₂, |a.1.2 - x₀| < R)
    (hP₃ : ∀ a ∈ P₃, x₀ + R < a.1.2)
    (hL : P₁.length = (A.colWord ++ D.footWords σ₁).length)
    (hcab : P₂.length = (D.footWord c).length) :
    D.plugVal hθ p (σ₁ ++ c :: σ₂) E h0 hA' hB hw =
      D.plugVal hθ p (σ₁ ++ c :: σ₂) F h0' hA' hB hw := by
  have hc₀ := hcol.lt
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi _
  have hEs : E.HasStrands E.graph E.strand E.framing := ⟨rfl, fun r t => ⟨rfl, rfl⟩⟩
  have hannF : ∀ r, F.graph.annular r = false := by
    obtain ⟨e, -⟩ := hF
    rw [e]
    exact hann
  -- the strands on the left of the axis and the strands of the cable
  have hLc : ((A'.pointList.map fun a => (a.1.2, a.2.2.2)).filter
      fun q => decide (q.1 < x₀ - R)).length = P₁.length := by
    rw [hP, List.map_append, List.map_append, List.filter_append, List.filter_append,
      List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.filter_eq_nil_iff.2,
      List.append_nil, List.append_nil, List.length_map]
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      simp only [decide_eq_true_eq, not_lt]
      linarith [hP₃ a ha]
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      simp only [decide_eq_true_eq, not_lt]
      linarith [(abs_lt.1 (hP₂ a ha)).1]
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      simpa only [decide_eq_true_eq] using hP₁ a ha
  have hcable : ((A'.pointList.map fun a => (a.1.2, a.2.2.2)).filter
      fun q => decide (|q.1 - x₀| < R)).length = P₂.length := by
    rw [hP, List.map_append, List.map_append, List.filter_append, List.filter_append,
      List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.filter_eq_nil_iff.2,
      List.nil_append, List.append_nil, List.length_map]
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      simp only [decide_eq_true_eq, not_lt]
      exact (le_abs_self _).trans' (by linarith [hP₃ a ha])
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      simpa only [decide_eq_true_eq] using hP₂ a ha
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      simp only [decide_eq_true_eq, not_lt]
      exact (neg_le_abs _).trans' (by linarith [hP₁ a ha])
  have hpts : ∀ a ∈ A'.pts, |a.1.2 - x₀| < R ∨ R < |a.1.2 - x₀| := by
    intro a ha
    rw [← A'.mem_pointList, hP] at ha
    rcases List.mem_append.1 ha with h | h
    · exact Or.inr (lt_abs.2 (Or.inr (by linarith [hP₁ a h])))
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl (hP₂ a h)
      · exact Or.inr (lt_abs.2 (Or.inl (by linarith [hP₃ a h])))
  have hsp := isSpunCollar_tangleVia h0' hA' hB hF hcol hflat hR hφ
    (ζ₁ := ζ₀ + 2 * (c₀ - ζ₀) / 3) (by linarith) hspin hoff hpts F.graph.arcEquiv
    F.graph.circleEquiv
  -- the two diagrams agree above the turns
  have hagree : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      ζ₀ + (c₀ - ζ₀) / 3 ≤ (γ r s).2.2 ∨ ζ₀ + (c₀ - ζ₀) / 3 ≤ (E.strand r s).2.2 →
      γ r =ᶠ[𝓝 s] E.strand r ∧ ν r s = E.framing r s := by
    intro r s hs hor
    by_cases hz : (E.strand r s).2.2 < c₀ ∧ |(E.strand r s).2.1 - x₀| ≤ R
    · obtain ⟨h1, h2⟩ := hspin r s hs hz.1 hz.2
      have hPz : ζ₀ + (c₀ - ζ₀) / 3 ≤ (E.strand r s).2.2 := by
        rcases hor with h | h
        · rw [h1.self_of_nhds] at h
          exact h
        · exact h
      -- the parameter is not an end of the ribbon
      have hne : ∀ e : Bool, s ≠ level e := by
        rintro e rfl
        obtain ⟨top, y, -, hy, -⟩ := E.exists_free_end_of_isCentred h0 hA' hB (hann r) e
        rw [hy] at hPz hz
        cases top
        · have : ζ₀ + (c₀ - ζ₀) / 3 ≤ (0 : ℝ) := by simpa [level] using hPz
          linarith
        · have : (1 : ℝ) < c₀ := by simpa [level] using hz.1
          linarith
      have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h => hne false (by simp [level, ← h])
      have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h => hne true (by simp [level, h])
      have hc : ContinuousAt (fun s' => (E.strand r s').2.2) s :=
        (continuous_snd.comp (continuous_snd.comp
          (E.strand_contDiff r).continuous)).continuousAt
      have hev : ∀ᶠ s' in 𝓝 s, ζ₀ < (E.strand r s').2.2 ∧ (E.strand r s').2.2 < c₀ :=
        (continuousAt_const.eventually_lt hc (by linarith)).and
          (hc.eventually_lt continuousAt_const hz.1)
      refine ⟨?_, ?_⟩
      · filter_upwards [h1, hev, Ioo_mem_nhds hs0 hs1] with s' e1 e2 e3
        obtain ⟨a₀, ha₀, x, hx, h0u, f1, -, -⟩ :=
          hcol.exists_point hA' (Ioo_subset_Icc_self e3) e2.2.le one_pos
        rw [e1]
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · simp [spinBand, hφ1 _ e2.1.le, hsin, f1]
        · simp [spinBand, hφ1 _ e2.1.le, Real.cos_int_mul_two_pi]
      · have hφc : φ =ᶠ[𝓝 (E.strand r s).2.2] fun _ => (k : ℝ) * (2 * Real.pi) :=
          (eventually_gt_nhds (show ζ₀ < (E.strand r s).2.2 by linarith)).mono
            fun z hz' => hφ1 z hz'.le
        rw [h2, hflat r s hs hz.1.le]
        simp [spinNormal, hφ1 _ (show ζ₀ ≤ (E.strand r s).2.2 by linarith), hφc.deriv_eq,
          hsin, Real.cos_int_mul_two_pi]
    · exact hoff r s hs hz
  have hag := fun q hq => hF.tangleVia_agree hEs h0' h0 hA' hB hA' hB hagree F.graph.arcEquiv
    F.graph.circleEquiv E.graph.arcEquiv E.graph.circleEquiv q hq
  -- the tangle of `E` is vertical and flat in the collar
  have hv : ∀ q ∈ (E.tangle h0 hA' hB).toTangleB.orientedCarrier,
      q.1.2.2 < ζ₀ + 2 * (c₀ - ζ₀) / 3 → q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 := by
    intro q hq hlt
    obtain ⟨r, s, hs, a, ha, rfl⟩ := (hEs.mem_orientedCarrier_tangleVia h0 hA' hB _ _).1 hq
    have hlt' : (E.strand r s).2.2 < ζ₀ + 2 * (c₀ - ζ₀) / 3 := hlt
    obtain ⟨a₀, ha₀, x, hx, h0u, e1, -, e⟩ :=
      hcol.exists_point hA' hs (by linarith) ha
    rw [e]
    simp [toBox, e1]
  have hf : ∀ q ∈ (E.tangle h0 hA' hB).framing, q.1.2.2 < ζ₀ + 2 * (c₀ - ζ₀) / 3 →
      q.2 = (0, -1, 0) := by
    intro q hq hlt
    obtain ⟨r, s, hs, rfl⟩ := (hEs.mem_framing_tangleVia h0 hA' hB _ _).1 hq
    have hlt' : (E.strand r s).2.2 < ζ₀ + 2 * (c₀ - ζ₀) / 3 := hlt
    show toBoxL (E.framing r s) = (0, -1, 0)
    rw [hflat r s hs (by linarith)]
    simp
  exact plugVal_eq_of_isSpunCollar hθ p h0 h0' hannF hA' hA' hB hw hw
    ((E.isTangle_tangle h0 hA' hB).isClassOf h0 hA' hB)
    ((F.isTangle_tangle h0' hA' hB).isClassOf h0' hA' hB) rfl rfl hsp hR (by linarith) hRx hxW
    hφ hε (by linarith) (by linarith) (show ζ₀ + 2 * (c₀ - ζ₀) / 3 < 1 by linarith) hφ0
    (fun z hz => hφ1 z (by linarith)) (fun q hq => (hag q hq).1) (fun q hq => (hag q hq).2) hv hf
    ((E.hasVerticalEnds_tangleVia h0 hA' hB _ _).isVerticalAt (Or.inr rfl))
    (FramedTangleB.HasBlackboardEnds.isFlatAt (E.hasBlackboardEnds_tangleVia h0 hA' hB _ _)
      (Or.inr rfl))
    (hLc.trans hL) (hcable.trans hcab)

end Diagram

end Value

end RibbonGraphB

end
