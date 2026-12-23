import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The flat torus as a smooth oriented surface

The torus `(ℝ/ℤ)²` with its translation charts on the plane, which make it a closed oriented
smooth surface `LagrangianTorusModel.torus2`.
-/

noncomputable section

namespace LagrangianTorusModel

open Set Topology Filter Manifold
open scoped ContDiff

/-- The period `1` of `ℝ/ℤ` is positive. -/
theorem fact_period_pos : Fact ((0:ℝ) < 1) := ⟨one_pos⟩

attribute [local instance] fact_period_pos

/-- The circle `ℝ/ℤ`. -/
abbrev T := AddCircle (1:ℝ)

/-- The representative of `θ` in `[a, a + 1)`. -/
def rep (a : ℝ) (θ : T) : ℝ := (AddCircle.equivIco 1 a θ : ℝ)

/-- The representative of `θ` lies in `[a, a + 1)`. -/
lemma rep_mem (a : ℝ) (θ : T) : rep a θ ∈ Ico a (a + 1) := (AddCircle.equivIco 1 a θ).2

/-- The representative of `θ` projects back to `θ`. -/
lemma coe_rep (a : ℝ) (θ : T) : ((rep a θ : ℝ) : T) = θ :=
  (AddCircle.equivIco 1 a).symm_apply_apply θ

/-- A real number in `[a, a + 1)` is the representative of its class. -/
lemma rep_coe {a x : ℝ} (hx : x ∈ Ico a (a + 1)) : rep a (x : T) = x :=
  AddCircle.equivIco_coe_of_mem hx

/-- `θ` is not the class of `a` iff its representative is not `a`. -/
lemma rep_ne_iff {a : ℝ} {θ : T} : θ ≠ (a : T) ↔ rep a θ ≠ a := by
  constructor
  · intro h h'
    exact h (by rw [← coe_rep a θ, h'])
  · rintro h rfl
    exact h (rep_coe (left_mem_Ico.2 (by linarith)))

/-- Off the class of `a`, the representative minus `a` lies in `(0, 1)`. -/
lemma rep_sub_mem {a : ℝ} {θ : T} (h : θ ≠ (a : T)) : rep a θ - a ∈ Ioo (0:ℝ) 1 := by
  have := rep_mem a θ
  have h' := rep_ne_iff.1 h
  constructor
  · exact sub_pos.2 (lt_of_le_of_ne this.1 (Ne.symm h'))
  · linarith [this.2]

/-- A number in `(a, a + 1)` does not have the class of `a`. -/
lemma coe_ne_of_mem {a x : ℝ} (hx : x ∈ Ioo a (a + 1)) : (x : T) ≠ (a : T) := by
  rw [rep_ne_iff, rep_coe (Ioo_subset_Ico_self hx)]
  exact hx.1.ne'

/-- The representative in `[a, a + 1)` is continuous off the class of `a`. -/
lemma continuousAt_rep {a : ℝ} {θ : T} (h : θ ≠ (a : T)) : ContinuousAt (rep a) θ :=
  continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 a h)

/-- Near a point off `b`, the representative in `[b, b + 1)` is a translate. -/
lemma rep_eventuallyEq {b x : ℝ} (h : (x : T) ≠ (b : T)) :
    ∃ k : ℝ, ∀ᶠ w : ℝ in 𝓝 x, rep b (w : T) = w - k := by
  have hx : ¬ x ≡ b [PMOD (1:ℝ)] := by
    rw [AddCommGroup.modEq_iff_eq_mod_zmultiples]
    intro h'
    exact h (by simpa [QuotientAddGroup.eq_iff_sub_mem] using h')
  refine ⟨(toIcoDiv one_pos b x : ℝ), ?_⟩
  filter_upwards [eventuallyEq_toIcoDiv_nhds one_pos b hx] with w hw
  rw [rep, AddCircle.equivIco, QuotientAddGroup.equivIcoMod_coe]
  simp only [toIcoMod, hw, zsmul_eq_mul, mul_one]

/-- The cut point of the chart around `θ`: half a period before `θ`. -/
def ctr (θ : T) : ℝ := rep 0 θ - 1 / 2

/-- The representatives of `θ` in `[ctr θ, ctr θ + 1)` and `[0, 1)` agree. -/
lemma rep_ctr_eq (θ : T) : rep (ctr θ) θ = rep 0 θ := by
  have h := rep_coe (a := ctr θ) (x := rep 0 θ) ⟨by simp only [ctr]; linarith,
    by simp only [ctr]; linarith⟩
  rwa [coe_rep] at h

/-- `θ` is not the class of the cut point of its chart. -/
lemma ne_ctr (θ : T) : θ ≠ (ctr θ : T) := by
  rw [rep_ne_iff, rep_ctr_eq, ctr]
  linarith

/-- `θ` sits in the middle of its chart. -/
lemma rep_ctr (θ : T) : rep (ctr θ) θ - ctr θ = 1 / 2 := by
  rw [rep_ctr_eq, ctr]
  ring

/-- The point `(x, y)` of `ℝ²`. -/
def pt (x y : ℝ) : (EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 ![x, y]

/-- The first coordinate of `(x, y)` is `x`. -/
@[simp] lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
/-- The second coordinate of `(x, y)` is `y`. -/
@[simp] lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

/-- Two points of `ℝ²` with the same coordinates are equal. -/
lemma E2_ext {u v : (EuclideanSpace ℝ (Fin 2))} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

section Frame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The constant frame of a chart is continuous on the chart domain. -/
lemma continuousOn_frame (x₀ : M) (w : E) :
    ContinuousOn (fun x => (⟨x, (trivializationAt E (TangentSpace I) x₀).symm x w⟩ :
      TangentBundle I M)) (chartAt H x₀).source :=
  (trivializationAt E (TangentSpace I) x₀).continuousOn_symm.comp
    (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, mem_univ _⟩

/-- The constant frame of the chart at `x₀`, read at `x`, is the coordinate change. -/
lemma frame_apply {x₀ x : M} (hx : x ∈ (chartAt H x₀).source) (w : E) :
    (trivializationAt E (TangentSpace I) x₀).symm x w = tangentCoordChange I x₀ x x w := by
  rw [← Bundle.Trivialization.symmL_apply (R := ℝ) _ hx,
    TangentBundle.symmL_trivializationAt_eq_core hx]
  rfl

end Frame

/-- The standard basis of `ℝ²`. -/
def std2 : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The `2`-torus `(ℝ/ℤ)²`. -/
abbrev Y2 := T × T

/-- The translation chart of `T²` off the two circles through the class of `(a₁, a₂)`: a point
`θ` goes to the representative of `θ - a` in the open square `(0, 1)²`, so the chart is the
inverse of the translated projection `q ↦ q + a mod ℤ²` on that square.

See more: standard textbooks
Convention: each chart takes its values in `(0, 1)²`, so it is the local inverse of the projection `ℝ² → (ℝ/ℤ)²` on the square with lower corner `(a₁, a₂)` followed by the translation by `-(a₁, a₂)`, and it is named by that corner; the atlas of all of them gives the usual smooth structure. -/
def chart2 (a₁ a₂ : ℝ) : OpenPartialHomeomorph Y2 (EuclideanSpace ℝ (Fin 2)) where
  toFun p := pt (rep a₁ p.1 - a₁) (rep a₂ p.2 - a₂)
  invFun q := (((q 0 + a₁ : ℝ) : T), ((q 1 + a₂ : ℝ) : T))
  source := {p | p.1 ≠ (a₁ : T) ∧ p.2 ≠ (a₂ : T)}
  target := {q | q 0 ∈ Ioo (0:ℝ) 1 ∧ q 1 ∈ Ioo (0:ℝ) 1}
  map_source' p hp := ⟨rep_sub_mem hp.1, rep_sub_mem hp.2⟩
  map_target' q hq := ⟨coe_ne_of_mem ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
    coe_ne_of_mem ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  left_inv' p _ := by
    change ((((rep a₁ p.1 - a₁ + a₁ : ℝ) : T), ((rep a₂ p.2 - a₂ + a₂ : ℝ) : T))) = p
    simp only [sub_add_cancel, coe_rep]
  right_inv' q hq := by
    have e : ∀ (a x : ℝ), x ∈ Ioo (0:ℝ) 1 → rep a ((x + a : ℝ) : T) - a = x := fun a x hx => by
      rw [rep_coe ⟨by linarith [hx.1], by linarith [hx.2]⟩, add_sub_cancel_right]
    exact E2_ext (e a₁ _ hq.1) (e a₂ _ hq.2)
  open_source := (isOpen_compl_singleton.preimage continuous_fst).inter
    (isOpen_compl_singleton.preimage continuous_snd)
  open_target := (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  continuousOn_toFun := by
    refine continuousOn_of_forall_continuousAt fun p hp => ?_
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    · exact ((continuousAt_rep hp.1).comp continuous_fst.continuousAt).sub continuousAt_const
    · exact ((continuousAt_rep hp.2).comp continuous_snd.continuousAt).sub continuousAt_const
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.prodMk ?_ ?_)
    · exact (AddCircle.continuous_mk' 1).comp
        ((PiLp.continuous_apply 2 _ 0).add continuous_const)
    · exact (AddCircle.continuous_mk' 1).comp
        ((PiLp.continuous_apply 2 _ 1).add continuous_const)

/-- The atlas of translation charts of `T²`. -/
@[reducible] def translationCharts : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y2 where
  atlas := {e | ∃ a₁ a₂, e = chart2 a₁ a₂}
  chartAt p := chart2 (ctr p.1) (ctr p.2)
  mem_chart_source _p := ⟨ne_ctr _, ne_ctr _⟩
  chart_mem_atlas _ := ⟨_, _, rfl⟩

attribute [local instance] translationCharts

/-- Chart transitions of `T²` are, locally, translations. -/
lemma trans2_eventuallyEq (a₁ a₂ b₁ b₂ : ℝ) {z : (EuclideanSpace ℝ (Fin 2))}
    (h₂ : (chart2 a₁ a₂).symm z ∈ (chart2 b₁ b₂).source) :
    ∃ c : (EuclideanSpace ℝ (Fin 2)), ((chart2 b₁ b₂) ∘ (chart2 a₁ a₂).symm) =ᶠ[𝓝 z] fun w => w + c := by
  have hx1 : (((z 0 + a₁ : ℝ)) : T) ≠ (b₁ : T) := h₂.1
  have hx2 : (((z 1 + a₂ : ℝ)) : T) ≠ (b₂ : T) := h₂.2
  obtain ⟨k₁, hk₁⟩ := rep_eventuallyEq hx1
  obtain ⟨k₂, hk₂⟩ := rep_eventuallyEq hx2
  refine ⟨pt (a₁ - k₁ - b₁) (a₂ - k₂ - b₂), ?_⟩
  have t1 := (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).add
    continuous_const).tendsto z).eventually hk₁
  have t2 := (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).add
    continuous_const).tendsto z).eventually hk₂
  filter_upwards [t1, t2] with w hw1 hw2
  have hw1' : rep b₁ ((w 0 + a₁ : ℝ) : T) = w 0 + a₁ - k₁ := hw1
  have hw2' : rep b₂ ((w 1 + a₂ : ℝ) : T) = w 1 + a₂ - k₂ := hw2
  change pt (rep b₁ (((w 0 + a₁ : ℝ)) : T) - b₁) (rep b₂ (((w 1 + a₂ : ℝ)) : T) - b₂) = _
  rw [hw1', hw2']
  refine E2_ext ?_ ?_ <;> simp only [pt_zero, pt_one, PiLp.add_apply] <;> ring

/-- `T²` is a smooth manifold: its chart transitions are translations. -/
theorem isManifold_translationCharts : IsManifold (𝓡 2) ∞ Y2 := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a₁, a₂, rfl⟩ ⟨b₁, b₂, rfl⟩ u hu
  simp only [modelWithCornersSelf_coe, Function.id_comp, Function.comp_id,
    modelWithCornersSelf_coe_symm, range_id, inter_univ, preimage_id_eq, id_eq] at hu ⊢
  rw [OpenPartialHomeomorph.trans_source] at hu
  obtain ⟨c, hc⟩ := trans2_eventuallyEq a₁ a₂ b₁ b₂ hu.2
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq hc).contDiffWithinAt

attribute [local instance] isManifold_translationCharts

/-- The tangent coordinate changes of `T²` are the identity. -/
lemma tangentCoordChange_Y2 (x₀ x : Y2) (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source) :
    tangentCoordChange (𝓡 2) x₀ x x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [tangentCoordChange_def]
  set y := extChartAt (𝓡 2) x₀ x
  have hy : y ∈ range (𝓡 2) := by rw [modelWithCornersSelf_coe, range_id]; trivial
  have h₂ : (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).symm y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source := by
    change (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).symm (chartAt (EuclideanSpace ℝ (Fin 2)) x₀ x) ∈ _
    rw [(chartAt (EuclideanSpace ℝ (Fin 2)) x₀).left_inv hx]
    exact mem_chart_source (EuclideanSpace ℝ (Fin 2)) x
  obtain ⟨c, hc⟩ := trans2_eventuallyEq _ _ _ _ h₂
  have hf : (extChartAt (𝓡 2) x ∘ (extChartAt (𝓡 2) x₀).symm) =ᶠ[𝓝[range (𝓡 2)] y]
      fun w => w + c := by
    filter_upwards [nhdsWithin_le_nhds hc] with w hw
    exact hw
  exact (((hasFDerivAt_id y).add_const c).hasFDerivWithinAt.congr_of_eventuallyEq hf
    (hf.eq_of_nhdsWithin hy)).fderivWithin ((𝓡 2).uniqueDiffOn _ hy)

/-- The orientation of `T²`: the standard one in every chart. -/
def oY2 : TangentOrientation (𝓡 2) Y2 2 where
  toFun _ := std2.orientation
  exists_frame x₀ := by
    refine ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source, (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).open_source.mem_nhds (mem_chart_source _ x₀),
      fun i x => ⟨x, (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) x₀).symm x (std2 i)⟩,
      fun i => continuousOn_frame x₀ (std2 i), true, fun x hx => ?_⟩
    refine ⟨std2, fun i => ⟨rfl, ?_⟩, iff_of_true rfl rfl⟩
    change _ = (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) x₀).symm x (std2 i)
    rw [frame_apply hx, tangentCoordChange_Y2 x₀ x hx]
    rfl

/-- The `2`-torus `T²` as a closed oriented surface. -/
def torus2 : ClosedOrientedManifold.{0} 2 where
  carrier := Y2
  orientation := oY2

end LagrangianTorusModel
