/-
The lamination of the punctured plane whose only leaf is the unit circle.
-/
import Canon.Lemmas.Riemannian.HyperbolicCylinder
import Canon.Lemmas.Topology.LaminationOfHomeomorph

/-!
# The lamination by the core of a cylinder

The unit circle of the punctured plane is the support of a lamination with two charts, each
`(angle coordinate, radius - 1)` off a half-line; it has one leaf, which is closed.

* `Lamination.coreChart`, `Lamination.coreLamination`: the chart and the lamination.
* `Lamination.leaves_coreLamination`: its only leaf is the core of the cylinder.
-/

open Set Riemannian

namespace Lamination

/-- The chart `p ↦ (p₁ / (r + p₀), r - 1)` of the punctured plane off the negative half of the
first axis, `r` being the distance to the origin. -/
noncomputable def coreChart : OpenPartialHomeomorph cylinder ((Fin 1 → ℝ) × (Fin 1 → ℝ)) where
  toFun x := (![x.1 1 / (√(sqRadius x.1) + x.1 0)], ![√(sqRadius x.1) - 1])
  invFun z :=
    if hz : -1 < z.2 0 then
      ⟨!₂[(1 + z.2 0) * ((1 - z.1 0 ^ 2) / (1 + z.1 0 ^ 2)),
          (1 + z.2 0) * (2 * z.1 0 / (1 + z.1 0 ^ 2))], fun h ↦ by
        have h0 := congrArg (fun w : E2 ↦ w 0 ^ 2 + w 1 ^ 2) h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0
        have hX : (1 + z.1 0 ^ 2) ≠ 0 := by positivity
        field_simp at h0
        ring_nf at h0
        nlinarith [mul_pos (pow_pos (by linarith : (0:ℝ) < 1 + z.2 0) 2)
          (pow_pos (by positivity : (0:ℝ) < 1 + z.1 0 ^ 2) 2)]⟩
    else core 0
  source := {x | 0 < √(sqRadius x.1) + x.1 0}
  target := {z | -1 < z.2 0}
  map_source' x hx := by
    have := Real.sqrt_pos.2 (sqRadius_pos x.2)
    simpa using this
  map_target' z hz := by
    have hz' : 0 < 1 + z.2 0 := by have : -1 < z.2 0 := hz; linarith
    simp only [mem_ofPred_eq, dif_pos (show -1 < z.2 0 from hz), Matrix.cons_val_zero]
    rw [sqRadius]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hX : (0 : ℝ) < 1 + z.1 0 ^ 2 := by positivity
    rw [show ((1 + z.2 0) * ((1 - z.1 0 ^ 2) / (1 + z.1 0 ^ 2))) ^ 2 +
      ((1 + z.2 0) * (2 * z.1 0 / (1 + z.1 0 ^ 2))) ^ 2 = (1 + z.2 0) ^ 2 by field_simp; ring,
      Real.sqrt_sq hz'.le]
    have e : 1 + z.2 0 + (1 + z.2 0) * ((1 - z.1 0 ^ 2) / (1 + z.1 0 ^ 2)) =
        (1 + z.2 0) * 2 / (1 + z.1 0 ^ 2) := by field_simp; ring
    rw [e]
    positivity
  left_inv' x hx := by
    have hr := Real.sqrt_pos.2 (sqRadius_pos x.2)
    have hd : 0 < √(sqRadius x.1) + x.1 0 := hx
    have hsq : √(sqRadius x.1) ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := Real.sq_sqrt (sqRadius_pos x.2).le
    rw [dif_pos (show -1 < (![√(sqRadius x.1) - 1] : Fin 1 → ℝ) 0 by
      show -1 < √(sqRadius x.1) - 1
      linarith)]
    apply Subtype.ext
    simp only [Matrix.cons_val_zero]
    generalize √(sqRadius x.1) = r at hr hd hsq
    have hX : 1 + (x.1 1 / (r + x.1 0)) ^ 2 = 2 * r / (r + x.1 0) := by
      field_simp
      linear_combination (-1 : ℝ) * hsq
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [hX, show (1 : ℝ) + (r - 1) = r by ring]
      field_simp
      linear_combination hsq
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      rw [hX, show (1 : ℝ) + (r - 1) = r by ring]
      field_simp
      rfl
  right_inv' z hz := by
    have hz' : 0 < 1 + z.2 0 := by have : -1 < z.2 0 := hz; linarith
    have hX : (0 : ℝ) < 1 + z.1 0 ^ 2 := by positivity
    simp only [dif_pos (show -1 < z.2 0 from hz), sqRadius, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [show ((1 + z.2 0) * ((1 - z.1 0 ^ 2) / (1 + z.1 0 ^ 2))) ^ 2 +
      ((1 + z.2 0) * (2 * z.1 0 / (1 + z.1 0 ^ 2))) ^ 2 = (1 + z.2 0) ^ 2 by field_simp; ring,
      Real.sqrt_sq hz'.le]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · fin_cases i
      simp
  open_source := by
    have h0 : Continuous fun x : cylinder ↦ x.1 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h1 : Continuous fun x : cylinder ↦ x.1 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    exact isOpen_lt continuous_const ((((h0.pow 2).add (h1.pow 2)).sqrt).add h0)
  open_target := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)
  continuousOn_toFun := by
    have h0 : Continuous fun x : cylinder ↦ x.1 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h1 : Continuous fun x : cylinder ↦ x.1 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    have hr : Continuous fun x : cylinder ↦ √(sqRadius x.1) := ((h0.pow 2).add (h1.pow 2)).sqrt
    refine ContinuousOn.prodMk (continuousOn_pi.2 fun i ↦ ?_) (continuousOn_pi.2 fun i ↦ ?_)
    · fin_cases i
      exact h1.continuousOn.div (hr.add h0).continuousOn fun x hx ↦ ne_of_gt hx
    · fin_cases i
      exact (hr.sub continuous_const).continuousOn
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have hX : Continuous fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.1 0 :=
      (continuous_apply 0).comp continuous_fst
    have hY : Continuous fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2 0 :=
      (continuous_apply 0).comp continuous_snd
    have hne : ∀ z : (Fin 1 → ℝ) × (Fin 1 → ℝ), 1 + z.1 0 ^ 2 ≠ 0 := fun z ↦ by positivity
    refine ContinuousOn.congr (f := fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      (!₂[(1 + z.2 0) * ((1 - z.1 0 ^ 2) / (1 + z.1 0 ^ 2)),
        (1 + z.2 0) * (2 * z.1 0 / (1 + z.1 0 ^ 2))] : E2)) ?_ fun z hz ↦ by
      simp only [Function.comp_apply, dif_pos (show -1 < z.2 0 from hz)]
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).continuousOn
    fin_cases i
    · exact (continuous_const.add hY).mul
        ((continuous_const.sub (hX.pow 2)).div (continuous_const.add (hX.pow 2)) hne)
    · exact (continuous_const.add hY).mul
        ((continuous_const.mul hX).div (continuous_const.add (hX.pow 2)) hne)

/-- The point reflection of the punctured plane. -/
noncomputable def negCylinder : cylinder ≃ₜ cylinder :=
  (Homeomorph.neg E2).subtype fun p ↦ (neg_ne_zero (a := p)).symm

/-- The lamination of the punctured plane whose support is the unit circle, with the charts
`coreChart` and its image by the point reflection. -/
noncomputable def coreLamination : Lamination cylinder 1 1 where
  support := {x | sqRadius x.1 = 1}
  isClosed_support := by
    have h0 : Continuous fun x : cylinder ↦ x.1 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h1 : Continuous fun x : cylinder ↦ x.1 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    exact isClosed_eq ((h0.pow 2).add (h1.pow 2)) continuous_const
  atlas := {coreChart, negCylinder.toOpenPartialHomeomorph.trans coreChart}
  exists_mem_source x _ := by
    have hr := Real.sqrt_pos.2 (sqRadius_pos x.2)
    rcases le_or_gt 0 (x.1 0) with h | h
    · exact ⟨coreChart, Or.inl rfl, show 0 < √(sqRadius x.1) + x.1 0 by linarith⟩
    · refine ⟨_, Or.inr rfl, mem_univ _, ?_⟩
      show 0 < √(sqRadius (-x.1)) + (-x.1) 0
      rw [PiLp.neg_apply]
      linarith [Real.sqrt_nonneg (sqRadius (-x.1))]
  image_eq_prod φ hφ := by
    have key : coreChart '' ({x | sqRadius x.1 = 1} ∩ coreChart.source) =
        univ ×ˢ ({0} : Set (Fin 1 → ℝ)) := by
      ext z
      constructor
      · rintro ⟨x, ⟨hx, -⟩, rfl⟩
        refine ⟨mem_univ _, funext fun i ↦ ?_⟩
        fin_cases i
        show √(sqRadius x.1) - 1 = 0
        rw [show sqRadius x.1 = 1 from hx, Real.sqrt_one, sub_self]
      · rintro ⟨-, hz⟩
        have ht : z ∈ coreChart.target := by
          show -1 < z.2 0
          simp [show z.2 = 0 from hz]
        refine ⟨coreChart.symm z, ⟨?_, coreChart.map_target ht⟩, coreChart.right_inv ht⟩
        show sqRadius (coreChart.symm z).1 = 1
        have e := congrArg (fun w ↦ w.2 0) (coreChart.right_inv ht)
        change √(sqRadius (coreChart.symm z).1) - 1 = z.2 0 at e
        rw [show z.2 = 0 from hz, Pi.zero_apply, sub_eq_zero, Real.sqrt_eq_one] at e
        exact e
    rcases hφ with rfl | rfl
    · exact ⟨_, key⟩
    · refine ⟨{0}, ?_⟩
      rw [← key]
      ext z
      have hs : ∀ x : cylinder, sqRadius (negCylinder x).1 = sqRadius x.1 := fun x ↦ by
        show sqRadius (-x.1) = _
        simp [sqRadius]
      constructor
      · rintro ⟨x, ⟨hx, -, hx'⟩, rfl⟩
        exact ⟨negCylinder x, ⟨(hs x).trans hx, hx'⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        refine ⟨negCylinder.symm x, ⟨?_, mem_univ _, ?_⟩, ?_⟩
        · show sqRadius (negCylinder.symm x).1 = 1
          rw [← hs, Homeomorph.apply_symm_apply]
          exact hx
        · show negCylinder (negCylinder.symm x) ∈ coreChart.source
          rwa [Homeomorph.apply_symm_apply]
        · show coreChart (negCylinder (negCylinder.symm x)) = coreChart x
          rw [Homeomorph.apply_symm_apply]
  transverse φ hφ ψ hψ x hx y hy _ := by
    have h : ∀ φ ∈ ({coreChart, negCylinder.toOpenPartialHomeomorph.trans coreChart} :
        Set (OpenPartialHomeomorph cylinder ((Fin 1 → ℝ) × (Fin 1 → ℝ)))),
        ∀ x : cylinder, sqRadius x.1 = 1 → (φ x).2 = 0 := by
      rintro φ (rfl | rfl) x hx <;> funext i <;> fin_cases i
      · show √(sqRadius x.1) - 1 = 0
        rw [hx, Real.sqrt_one, sub_self]
      · show √(sqRadius (-x.1)) - 1 = 0
        rw [show sqRadius (-x.1) = 1 by rw [← hx]; simp [sqRadius], Real.sqrt_one, sub_self]
    rw [h ψ hψ x hx.1.1, h ψ hψ y hy.1.1]

/-- The support of `coreLamination` is the core of the cylinder. -/
theorem support_coreLamination : coreLamination.support = range core := by
  ext x
  constructor
  · intro hx
    have h : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := hx
    obtain ⟨θ, h0, h1⟩ : ∃ θ, Real.cos θ = x.1 0 ∧ Real.sin θ = x.1 1 := by
      have h1 : x.1 0 ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
      have hs : Real.sin (Real.arccos (x.1 0)) = |x.1 1| := by
        rw [Real.sin_arccos, ← Real.sqrt_sq_eq_abs]
        congr 1
        linarith
      rcases le_total 0 (x.1 1) with h2 | h2
      · exact ⟨Real.arccos (x.1 0), Real.cos_arccos h1.1 h1.2, by rw [hs, abs_of_nonneg h2]⟩
      · exact ⟨-Real.arccos (x.1 0), by rw [Real.cos_neg, Real.cos_arccos h1.1 h1.2],
          by rw [Real.sin_neg, hs, abs_of_nonpos h2, neg_neg]⟩
    refine ⟨θ, Subtype.ext ?_⟩
    ext i
    fin_cases i <;> simp [core, h0, h1]
  · rintro ⟨θ, rfl⟩
    show sqRadius (core θ).1 = 1
    simp [sqRadius, core]

/-- The lamination `coreLamination` has one leaf, the whole core: it is a closed leaf, met by
both charts. -/
theorem leaves_coreLamination : coreLamination.leaves = {range core} := by
  have h1 : core (Real.pi / 2) ∈ coreLamination.support :=
    support_coreLamination ▸ mem_range_self _
  have hplaque : ∀ x ∈ coreLamination.support,
      coreLamination.SamePlaque x (core (Real.pi / 2)) := by
    intro x hx
    obtain ⟨φ, hφ, hxφ⟩ := coreLamination.exists_mem_source x hx
    have hn : core (Real.pi / 2) ∈ φ.source := by
      rcases hφ with rfl | rfl
      · show 0 < √(sqRadius (core (Real.pi / 2)).1) + (core (Real.pi / 2)).1 0
        simp [sqRadius, core]
      · refine ⟨mem_univ _, ?_⟩
        show 0 < √(sqRadius (-(core (Real.pi / 2)).1)) + (-(core (Real.pi / 2)).1) 0
        simp [sqRadius, core]
    obtain ⟨B, hB⟩ := coreLamination.image_eq_prod φ hφ
    refine ⟨φ, hφ, ⟨hx, hxφ⟩, ⟨h1, hn⟩, ?_⟩
    have h0 : ∀ y : cylinder, sqRadius y.1 = 1 → (φ y).2 = 0 := by
      intro y hy
      funext i
      fin_cases i
      rcases hφ with rfl | rfl
      · show √(sqRadius y.1) - 1 = 0
        rw [hy, Real.sqrt_one, sub_self]
      · show √(sqRadius (-y.1)) - 1 = 0
        rw [show sqRadius (-y.1) = 1 by rw [← hy]; simp [sqRadius], Real.sqrt_one, sub_self]
    rw [h0 x hx, h0 _ h1]
  have hleaf : ∀ x ∈ coreLamination.support,
      {y | Relation.EqvGen coreLamination.SamePlaque x y} = range core := by
    intro x hx
    ext y
    rw [← support_coreLamination]
    exact ⟨fun h ↦ (mem_support_iff_of_eqvGen_samePlaque _ h).1 hx, fun hy ↦
      (Relation.EqvGen.rel _ _ (hplaque x hx)).trans _ _ _
        ((Relation.EqvGen.rel _ _ (hplaque y hy)).symm _ _)⟩
  ext ℓ
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hleaf x hx
  · rintro rfl
    exact ⟨_, h1, (hleaf _ h1).symm⟩

end Lamination
