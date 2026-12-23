/-
The product of two spheres with a Morse function, its field and its flow.
-/
import Canon.Lemmas.Manifold.HandleOrderModels

/-!
# The product of two spheres

The product `S² × S²` is flowed by the dilations of its factors in stereographic coordinates.  The
velocity field is a pseudo-gradient of a Morse function with one critical point of index zero, two
of index two and one of index four.

## Main results

* `Published5.SphereSquare`: the product of two spheres as a four-manifold.
* `Published5.SphereSquare.pseudoGradient`: the function, the field, its zeros and their indices.
-/

open Filter Set Metric Export.Manifold Manifold Manifold.HandleModels
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5

/-- The product of two spheres. -/
def SphereSquare : Type := Sn 2 × Sn 2

namespace SphereSquare

instance : TopologicalSpace SphereSquare := inferInstanceAs (TopologicalSpace (Sn 2 × Sn 2))

instance : T2Space SphereSquare := inferInstanceAs (T2Space (Sn 2 × Sn 2))

instance : CompactSpace SphereSquare := inferInstanceAs (CompactSpace (Sn 2 × Sn 2))

/-- The point with the coordinates `a` and `b`. -/
def mk (a b : Sn 2) : SphereSquare := (a, b)

/-- The first coordinate. -/
def fst (x : SphereSquare) : Sn 2 := Prod.fst x

/-- The second coordinate. -/
def snd (x : SphereSquare) : Sn 2 := Prod.snd x

@[simp] theorem fst_mk (a b : Sn 2) : (mk a b).fst = a := rfl

@[simp] theorem snd_mk (a b : Sn 2) : (mk a b).snd = b := rfl

@[simp] theorem mk_fst_snd (x : SphereSquare) : mk x.fst x.snd = x := rfl

theorem ext {x y : SphereSquare} (h : x.fst = y.fst) (h' : x.snd = y.snd) : x = y := Prod.ext h h'

theorem continuous_fst : Continuous fst := _root_.continuous_fst

theorem continuous_snd : Continuous snd := _root_.continuous_snd

/-- The coordinates of a pair, those of the first plane first. -/
def coord : (En 2 × En 2) ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![p.1 0, p.1 1, p.2 0, p.2 1]
      invFun := fun y => (WithLp.toLp 2 ![y 0, y 1], WithLp.toLp 2 ![y 2, y 3])
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp
      right_inv := fun y => by ext i; fin_cases i <;> simp }

/-- The coordinates of a pair, those of the second plane first if `b` is true. -/
def coordOf (b : Bool) : (En 2 × En 2) ≃L[ℝ] E4 :=
  bif b then (ContinuousLinearEquiv.prodComm ℝ (En 2) (En 2)).trans coord else coord

@[simp] theorem coordOf_false (y z : En 2) : coordOf false (y, z) = !₂[y 0, y 1, z 0, z 1] := rfl

@[simp] theorem coordOf_true (y z : En 2) : coordOf true (y, z) = !₂[z 0, z 1, y 0, y 1] := rfl

/-- The pair of stereographic charts from the poles `p` and `q`, with either order of the
coordinates. -/
def chart (b : Bool) (p q : Sn 2) : OpenPartialHomeomorph SphereSquare E4 :=
  ((stereo p).prod (stereo q)).trans (coordOf b).toHomeomorph.toOpenPartialHomeomorph

theorem mem_chart_source {b : Bool} {p q : Sn 2} {x : SphereSquare} :
    x ∈ (chart b p q).source ↔ x.fst ≠ p ∧ x.snd ≠ q := by
  simp [chart, stereo]
  rfl

theorem chart_apply (b : Bool) (p q : Sn 2) (x : SphereSquare) :
    chart b p q x = coordOf b (stereo p x.fst, stereo q x.snd) := rfl

theorem chart_target (b : Bool) (p q : Sn 2) : (chart b p q).target = univ := by
  simp [chart, stereo]

instance : ChartedSpace E4 SphereSquare where
  atlas := range fun i : Bool × Sn 2 × Sn 2 => chart i.1 i.2.1 i.2.2
  chartAt x := chart false (-x.fst) (-x.snd)
  mem_chart_source x := mem_chart_source.2 ⟨self_ne_neg x.fst, self_ne_neg x.snd⟩
  chart_mem_atlas x := mem_range_self (false, -x.fst, -x.snd)

theorem chartAt_eq (x : SphereSquare) : chartAt E4 x = chart false (-x.fst) (-x.snd) := rfl

instance : IsManifold (𝓡 4) ∞ SphereSquare := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨⟨b, p, q⟩, rfl⟩ ⟨⟨b', p', q'⟩, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, range_id, inter_univ, preimage_id]
  have h : ∀ a b : Sn 2, ContDiffOn ℝ ∞ (stereo b ∘ (stereo a).symm)
      ((stereo a).symm ⁻¹' (stereo b).source) := fun a b =>
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas (stereo_mem b)).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas (stereo_mem a)).mono fun y _ => by simp [stereo])
      fun y hy => hy)
  have h2 := (coordOf b').contDiff.comp_contDiffOn
    (((h p p').prodMap (h q q')).comp (coordOf b).symm.contDiff.contDiffOn
      (s := ((chart b p q).symm.trans (chart b' p' q')).source) fun y hy => ?_)
  · exact h2.congr fun y _ => rfl
  · obtain ⟨-, hy2⟩ := hy
    obtain ⟨hy3, hy4⟩ := mem_chart_source.1 hy2
    exact ⟨mem_stereo_source.2 hy3, mem_stereo_source.2 hy4⟩

theorem chart_mem (b : Bool) (p q : Sn 2) :
    chart b p q ∈ IsManifold.maximalAtlas (𝓡 4) ∞ SphereSquare :=
  IsManifold.subset_maximalAtlas (mem_range_self (b, p, q))

variable (v₁ v₂ : Sn 2)

/-- The dilations of the factors towards the poles `v₁` and `v₂`. -/
def flow (t : ℝ) (x : SphereSquare) : SphereSquare :=
  mk (sphereFlow v₁ t x.fst) (sphereFlow v₂ t x.snd)

/-- The velocity of the dilations. -/
def field : ∀ x : SphereSquare, TangentSpace (𝓡 4) x := velocity (flow v₁ v₂)

/-- The sum of the functions of the factors, each with values up to thirty. -/
def height (x : SphereSquare) : ℝ := sphereFun v₁ 30 x.fst + sphereFun v₂ 30 x.snd

/-- The weights of a pair of poles. -/
def weight (b : Bool) (p q : Sn 2) : Fin 4 → ℝ :=
  bif b then ![poleSign v₂ q, poleSign v₂ q, poleSign v₁ p, poleSign v₁ p]
    else ![poleSign v₁ p, poleSign v₁ p, poleSign v₂ q, poleSign v₂ q]

theorem flow_zero (x : SphereSquare) : flow v₁ v₂ 0 x = x := by simp [flow]

theorem isLinearIn_chart (b : Bool) {p q : Sn 2} (h1 : p = v₁ ∨ p = -v₁) (h2 : q = v₂ ∨ q = -v₂) :
    IsLinearIn (flow v₁ v₂) (chart b p q) (weight v₁ v₂ b p q) := by
  intro x hx t
  obtain ⟨hx1, hx2⟩ := mem_chart_source.1 hx
  have h1 := stereo_pole_sphereFlow v₁ h1 hx1 t
  have h2 := stereo_pole_sphereFlow v₂ h2 hx2 t
  refine ⟨mem_chart_source.2 ⟨h1.1, h2.1⟩, ?_⟩
  rw [chart_apply, chart_apply, flow, fst_mk, snd_mk, h1.2, h2.2]
  cases b <;> ext i <;> fin_cases i <;> simp [quadFlow, weight]

theorem linearCharts (x : SphereSquare) : ∃ e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ SphereSquare, ∃ w,
    x ∈ e.source ∧ IsLinearIn (flow v₁ v₂) e w := by
  obtain ⟨p, hp, hxp⟩ := exists_pole_ne v₁ x.fst
  obtain ⟨q, hq, hxq⟩ := exists_pole_ne v₂ x.snd
  exact ⟨_, chart_mem false p q, _, mem_chart_source.2 ⟨hxp, hxq⟩,
    isLinearIn_chart v₁ v₂ false hp hq⟩

theorem isMIntegralCurve_flow (x : SphereSquare) :
    IsMIntegralCurve (fun t => flow v₁ v₂ t x) (field v₁ v₂) :=
  (velocity_of_linearCharts (flow_zero v₁ v₂) (linearCharts v₁ v₂)).1 x

theorem contMDiff_height : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (height v₁ v₂) := by
  intro x
  have hs : ∀ (a : Sn 2) (F : Sn 2 → ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F →
      ContDiff ℝ ∞ (F ∘ (stereo a).symm) := fun a F hF =>
    contMDiff_iff_contDiff.1 (hF.comp (contMDiffOn_univ.1
      ((contMDiffOn_symm_of_mem_maximalAtlas (stereo_mem a)).mono fun y _ => by simp [stereo])))
  have hg : ContDiff ℝ ∞ fun y : E4 =>
      (sphereFun v₁ 30 ∘ (stereo (-x.fst)).symm) (coord.symm y).1 +
        (sphereFun v₂ 30 ∘ (stereo (-x.snd)).symm) (coord.symm y).2 :=
    ((hs (-x.fst) _ (contMDiff_sphereFun v₁ 30)).comp
      (contDiff_fst.comp coord.symm.contDiff)).add
      ((hs (-x.snd) _ (contMDiff_sphereFun v₂ 30)).comp (contDiff_snd.comp coord.symm.contDiff))
  refine (hg.contMDiff.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas (chart_mem false _ _)
    (ChartedSpace.mem_chart_source x))).congr_of_eventuallyEq ?_
  filter_upwards [(chart false (-x.fst) (-x.snd)).open_source.mem_nhds
    (ChartedSpace.mem_chart_source x)] with y hy
  obtain ⟨h1, h2⟩ := mem_chart_source.1 hy
  show height v₁ v₂ y = _
  simp only [Function.comp_apply, chart_apply, coordOf, cond_false,
    ContinuousLinearEquiv.symm_apply_apply, stereo_left_inv h1, stereo_left_inv h2]
  rfl

/-- The four pairs of poles. -/
def poles : Set SphereSquare := {x | (x.fst = v₁ ∨ x.fst = -v₁) ∧ (x.snd = v₂ ∨ x.snd = -v₂)}

/-- The dilations are the flow of a pseudo-gradient of the function.  The zeros are the pairs of
poles, of index zero, two, two and four. -/
theorem pseudoGradient :
    IsPseudoGradient 4 (height v₁ v₂) (field v₁ v₂) ∧ {p | field v₁ v₂ p = 0} = poles v₁ v₂ ∧
      morseIndexB (𝓡 4) (height v₁ v₂) (mk (-v₁) (-v₂)) = 0 ∧
      morseIndexB (𝓡 4) (height v₁ v₂) (mk v₁ (-v₂)) = 2 ∧
      morseIndexB (𝓡 4) (height v₁ v₂) (mk (-v₁) v₂) = 2 ∧
      morseIndexB (𝓡 4) (height v₁ v₂) (mk v₁ v₂) = 4 := by
  have hpole : ∀ {v p : Sn 2}, p = v ∨ p = -v → -p = v ∨ -p = -v := fun {v p} h => by
    rcases h with rfl | rfl <;> simp
  have hcard : ∀ a b : ℝ, {i : Fin 4 | (![a, a, b, b] : Fin 4 → ℝ) i < 0}.ncard =
      (if a < 0 then 2 else 0) + (if b < 0 then 2 else 0) := fun a b => by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp [ha, hb]
  refine And.imp id (And.imp id fun h3 => ⟨?_, ?_, ?_, ?_⟩) (isPseudoGradient_of_linearCharts
    (φ := flow v₁ v₂) (f := height v₁ v₂) (Z := poles v₁ v₂)
    (fun p => weight v₁ v₂ false (-p.fst) (-p.snd)) (flow_zero v₁ v₂) (linearCharts v₁ v₂)
    (contMDiff_height v₁ v₂) (fun x hx => ?_) fun p hp => ?_)
  · rw [h3 (mk (-v₁) (-v₂)) ⟨Or.inr rfl, Or.inr rfl⟩]
    refine (hcard _ _).trans ?_
    simp [poleSign, not_lt.2 zero_le_one]
  · rw [h3 (mk v₁ (-v₂)) ⟨Or.inl rfl, Or.inr rfl⟩]
    refine (hcard _ _).trans ?_
    simp [poleSign, (self_ne_neg v₁).symm, not_lt.2 zero_le_one]
  · rw [h3 (mk (-v₁) v₂) ⟨Or.inr rfl, Or.inl rfl⟩]
    refine (hcard _ _).trans ?_
    simp [poleSign, (self_ne_neg v₂).symm, not_lt.2 zero_le_one]
  · rw [h3 (mk v₁ v₂) ⟨Or.inl rfl, Or.inl rfl⟩]
    refine (hcard _ _).trans ?_
    simp [poleSign, (self_ne_neg v₁).symm, (self_ne_neg v₂).symm]
  · obtain ⟨d1, hd1, hd1', hder1⟩ := hasDerivAt_sphereFun v₁ (K := 30) (by norm_num) x.fst
    obtain ⟨d2, hd2, hd2', hder2⟩ := hasDerivAt_sphereFun v₂ (K := 30) (by norm_num) x.snd
    refine ⟨d1 + d2, ?_, hder1.add hder2⟩
    by_cases h1 : x.fst = v₁ ∨ x.fst = -v₁
    · have h2 : ¬(x.snd = v₂ ∨ x.snd = -v₂) := fun h => hx ⟨h1, h⟩
      exact add_pos_of_nonneg_of_pos hd1 (hd2' (fun h => h2 (Or.inl h)) fun h => h2 (Or.inr h))
    · exact add_pos_of_pos_of_nonneg (hd1' (fun h => h1 (Or.inl h)) fun h => h1 (Or.inr h)) hd2
  · obtain ⟨hp1, hp2⟩ := hp
    have hsign : ∀ v a : Sn 2, poleSign v a = 1 ∨ poleSign v a = -1 := fun v a => by
      unfold poleSign; split_ifs <;> simp
    refine ⟨fun i => by fin_cases i <;> exact hsign _ _, ?_,
      isLinearIn_chart v₁ v₂ false (hpole hp1) (hpole hp2), ?_⟩
    · rw [chartAt_eq, chart_apply, stereo_self, stereo_self]
      exact map_zero (coordOf false)
    · filter_upwards [(continuous_fst.tendsto p).eventually (sphereFun_eventuallyEq v₁ 30 hp1),
        (continuous_snd.tendsto p).eventually (sphereFun_eventuallyEq v₂ 30 hp2)] with x h1 h2
      rw [chartAt_eq, chart_apply, height, height, h1, h2]
      simp [weight, Fin.sum_univ_four, Fin.sum_univ_two]
      ring

end SphereSquare

end Published5
