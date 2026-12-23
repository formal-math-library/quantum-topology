/-
The unknot is a straight arc in two balls that make up the 3-sphere.
-/
import Canon.Lemmas.Published5.SphereSum.Balls
import Canon.Lemmas.Published5.SphereSum.SphereCharts

/-!
# The unknot in two balls of the 3-sphere

In the two charts `Published5.UnknotBalls.chart` of the 3-sphere the unknot
`RibbonGraphB.roundGraph` is the first axis, with opposite directions.

* `Published5.UnknotBalls.isGluing_chart`
* `Published5.UnknotBalls.isArc_chart`
-/

open Set Metric Module
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Published5.UnknotBalls

open Knot Manifold RibbonGraphB CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The 3-sphere is glued from two 3-spheres without the unit balls of the two charts. -/
theorem isGluing_chart : IsSphereSum.IsGluing (sphereOrientation 3) (sphereOrientation 3)
    (sphereOrientation 3) (chart false) (chart true) id id := by
  have hid : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (id : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).isLocalDiffeomorph
  have h0 : chart false 0 ≠ chart true 0 := by
    have h := mem_range_self (f := chart true) 0
    rw [range_chart true] at h
    exact fun h1 => h h1.symm
  refine ⟨⟨isLocalDiffeomorph_chart false, injective_chart false, preserves_chart false⟩,
    ⟨isLocalDiffeomorph_chart true, injective_chart true, preserves_chart true⟩,
    hid.isLocalDiffeomorphOn _, injOn_id _, hid.isLocalDiffeomorphOn _, injOn_id _,
    fun x _ => Orientation.preservesAt_id _ x, fun x _ => Orientation.preservesAt_id _ x, ?_, ?_,
    fun x hx => chart_eq_chart_not_inversion false hx⟩
  · rw [image_id, image_id, ← compl_inter, compl_univ_iff.2]
    exact eq_empty_iff_forall_notMem.2 fun p hp => h0 (hp.1.symm.trans hp.2)
  · rw [image_id, image_id, image_id, image_compl_eq_range_sdiff_image (injective_chart false),
      image_singleton, range_chart false, inter_comm]
    rfl

/-- The line along the first axis or against it, framed by the second axis. -/
theorem line_single {C : Type*} (X : C) {s : ℝ} (hs : s * s = 1) :
    IsSphereSum.line (some X) (s • EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      {z | ∃ t : ℝ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = ⟨EuclideanSpace.single 0 t, (s * a) • EuclideanSpace.single 0 (1 : ℝ),
          b • EuclideanSpace.single 1 (1 : ℝ) + c • EuclideanSpace.single 0 (1 : ℝ), X⟩} := by
  have key : ∀ (a b : ℝ) {t t' c c' : ℝ}, t * s = t' → c * s = c' →
      (⟨t • s • EuclideanSpace.single 0 (1 : ℝ), a • s • EuclideanSpace.single 0 (1 : ℝ),
        b • EuclideanSpace.single 1 (1 : ℝ) + c • s • EuclideanSpace.single 0 (1 : ℝ), X⟩ :
        Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
      ⟨EuclideanSpace.single 0 t', (s * a) • EuclideanSpace.single 0 (1 : ℝ),
        b • EuclideanSpace.single 1 (1 : ℝ) + c' • EuclideanSpace.single 0 (1 : ℝ), X⟩ := by
    rintro a b t _ c _ rfl rfl
    have h : ∀ x y : ℝ, x • y • EuclideanSpace.single 0 (1 : ℝ) =
        ((x * y) • EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := fun x y =>
      smul_smul x y _
    refine sigma_tangent_ext ?_ (Prod.ext ((h a s).trans (by rw [mul_comm]))
      (Prod.ext (congrArg (b • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) + ·) (h c s))
        rfl))
    ext i
    fin_cases i <;> simp
  ext z
  constructor
  · rintro ⟨Y, hY, t, a, ha, b, hb, c, rfl⟩
    obtain rfl : X = Y := Option.mem_some_iff.1 hY
    exact ⟨_, a, ha, b, hb, _, key a b rfl rfl⟩
  · rintro ⟨t, a, ha, b, hb, c, rfl⟩
    exact ⟨X, rfl, t * s, a, ha, b, hb, c * s, (key a b (by rw [mul_assoc, hs, mul_one])
      (by rw [mul_assoc, hs, mul_one])).symm⟩

/-- In both charts the points of the unknot are those of the first axis. -/
theorem chart_mem_points_iff (X : C) (d ε : Bool) {x : EuclideanSpace ℝ (Fin 3)} :
    chart ε x ∈ IsSphereSum.points (roundGraph X d).figure ↔ x = EuclideanSpace.single 0 (x 0) := by
  have hpos : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  have h : chart ε x ∈ IsSphereSum.points (roundGraph X d).figure ↔
      (chart ε x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
        (chart ε x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
    rw [show IsSphereSum.points (roundGraph X d).figure = (roundGraph X d).support from
      (roundGraph X d).support_eq_figure.symm, roundGraph_support]
    rfl
  rw [h, coe_chart]
  constructor
  · rintro ⟨h2, h3⟩
    have e1 : x 1 = 0 := by simpa [hpos] using h2
    have e2 : x 2 = 0 := by simpa [hpos] using h3
    ext i
    fin_cases i <;> simp [e1, e2]
  · intro hx
    have e1 : x 1 = 0 := by rw [hx]; simp
    have e2 : x 2 = 0 := by rw [hx]; simp
    simp [e1, e2]

/-- In both charts the unknot is the first axis of space, with opposite directions. -/
theorem isArc_chart (X : C) (d ε : Bool) :
    IsSphereSum.IsArc (chart ε) (roundGraph X d).figure (some X)
      (-sign (ε ^^ d) • EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  have hw : sign ε * -sign (ε ^^ d) = outward d := by
    cases ε <;> cases d <;> simp [sign, outward]
  have hσ := sign_mul_self ε
  have hpush : ∀ t a b c : ℝ,
      read (mfderiv (𝓡 3) (𝓡 3) (chart ε) (EuclideanSpace.single 0 t)
        ((-sign (ε ^^ d) * a) • EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) =
        (outward d * (a * (2 / (t ^ 2 + 1)))) • velocity (chart ε (EuclideanSpace.single 0 t)) ∧
      read (mfderiv (𝓡 3) (𝓡 3) (chart ε) (EuclideanSpace.single 0 t)
        (b • EuclideanSpace.single 1 (1 : ℝ) + c • EuclideanSpace.single 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3))) =
        (b * (2 / (t ^ 2 + 1))) • EuclideanSpace.single 2 1 +
          (c * (sign ε * (2 / (t ^ 2 + 1)))) •
            velocity (chart ε (EuclideanSpace.single 0 t)) := by
    intro t a b c
    have h0 := read_mfderiv_chart_single_zero ε t
    have h1 := read_mfderiv_chart_single_one ε t
    rw [read_mfderiv_chart] at h0 h1 ⊢
    rw [read_mfderiv_chart, map_smul, map_add, map_smul, map_smul, h0, h1, smul_smul, smul_smul,
      smul_smul, ← hw]
    exact ⟨by congr 1; ring, rfl⟩
  rw [IsSphereSum.IsArc, line_single X (by rw [neg_mul_neg, sign_mul_self])]
  refine ⟨Subset.antisymm ?_ ?_, fun w hw => ?_⟩
  · rintro z ⟨hz, x, hzx⟩
    obtain ⟨-, ⟨a, ha, hτ⟩, ⟨b, hb, c, hn⟩, hX⟩ := (mem_strands_iff X d).1 hz
    have hx := (chart_mem_points_iff X d ε (x := x)).1 (hzx ▸ Or.inl ⟨z, hz, rfl⟩)
    clear hz
    obtain ⟨p, τ, n, Y⟩ := z
    obtain rfl : chart ε x = p := hzx
    obtain rfl : Y = X := hX
    obtain ⟨t, rfl⟩ : ∃ t, x = EuclideanSpace.single 0 t := ⟨_, hx⟩
    have hpos : 0 < t ^ 2 + 1 := by positivity
    refine ⟨_, ⟨t, a * ((t ^ 2 + 1) / 2), by positivity, b * ((t ^ 2 + 1) / 2),
      by positivity, c * (sign ε * ((t ^ 2 + 1) / 2)), rfl⟩, ?_⟩
    obtain ⟨e1, e2⟩ := hpush t (a * ((t ^ 2 + 1) / 2)) (b * ((t ^ 2 + 1) / 2))
      (c * (sign ε * ((t ^ 2 + 1) / 2)))
    refine sigma_tangent_ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · refine read_injective _ (e1.trans (Eq.trans ?_ hτ.symm))
      congr 2
      field_simp
    · refine read_injective _ (e2.trans (Eq.trans ?_ hn.symm))
      congr 2
      · field_simp
      · field_simp
        linear_combination c * hσ
  · rintro _ ⟨_, ⟨t, a, ha, b, hb, c, rfl⟩, rfl⟩
    have hpos : 0 < t ^ 2 + 1 := by positivity
    obtain ⟨e1, e2⟩ := hpush t a b c
    refine ⟨(mem_strands_iff X d).2 ⟨?_, ⟨a * (2 / (t ^ 2 + 1)), by positivity, e1⟩,
      ⟨b * (2 / (t ^ 2 + 1)), by positivity, _, e2⟩, rfl⟩, _, rfl⟩
    show (chart ε (EuclideanSpace.single 0 t) : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
      (chart ε (EuclideanSpace.single 0 t) : EuclideanSpace ℝ (Fin 4)) 3 = 0
    rw [coe_chart]
    simp
  · exact absurd hw (by rw [show (roundGraph X d).figure.2 = ∅ from coupons_roundGraph X d]; simp)

end Published5.UnknotBalls
