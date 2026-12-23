/-
Pushing a surface away from its ends.
-/
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.StatementNotions.OpenModuli.CutSystem

/-!
# Pushing a surface away from its ends

The ends of a surface are strips whose outer parts are closed. Squeezing each of them along its rays
embeds the surface into the complement of the parts of large radius, and keeps the classes of arcs.

## Main results

* `StatementNotions.OpenModuli.exists_push`, `StatementNotions.OpenModuli.exists_push_invert`.
-/

open Set TopologicalSpace Manifold Metric
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- A map to the half-annulus is smooth if its coordinates are. -/
theorem contMDiffWithinAt_strip {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → halfAnnulus} {s : Set M} {x : M}
    (hf : ContMDiffWithinAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun y => (f y).1.1) s x) :
    ContMDiffWithinAt J (𝓡∂ 2) ∞ f s x := by
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  refine (((𝓡∂ 2).contMDiffOn_symm _ (mem_range_self (f x).1)).comp x hf
    fun y _ => mem_range_self (f y).1).congr (fun y _ => ?_) ?_
  · exact ((𝓡∂ 2).left_inv (f y).1).symm
  · exact ((𝓡∂ 2).left_inv (f x).1).symm

theorem contMDiff_coe_halfAnnulus :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun z : halfAnnulus => z.1.1 :=
  (𝓡∂ 2).contMDiff.comp contMDiff_subtype_val

theorem norm_pos_halfAnnulus (z : halfAnnulus) : 0 < ‖z.1.1‖ := one_pos.trans z.2.1

theorem norm_invert_aux (z : halfAnnulus) : ‖(8 / ‖z.1.1‖ ^ 2) • z.1.1‖ = 8 / ‖z.1.1‖ := by
  have h := norm_pos_halfAnnulus z
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- The inversion of the half-annulus, which exchanges its ends. -/
def invert (z : halfAnnulus) : halfAnnulus :=
  ⟨⟨(8 / ‖z.1.1‖ ^ 2) • z.1.1, mul_nonneg (by positivity) z.1.2⟩, by
    have h : 1 < ‖z.1.1‖ := z.2.1
    have h' : ‖z.1.1‖ < 8 := z.2.2
    show 1 < ‖_‖ ∧ ‖_‖ < 8
    rw [norm_invert_aux, one_lt_div (by linarith), div_lt_iff₀ (by linarith)]
    exact ⟨h', by linarith⟩⟩

theorem norm_invert (z : halfAnnulus) : ‖(invert z).1.1‖ = 8 / ‖z.1.1‖ := norm_invert_aux z

theorem invert_invert (z : halfAnnulus) : invert (invert z) = z := by
  refine Subtype.ext (Subtype.ext ?_)
  have h := (norm_pos_halfAnnulus z).ne'
  show (8 / ‖(invert z).1.1‖ ^ 2) • (8 / ‖z.1.1‖ ^ 2) • z.1.1 = z.1.1
  rw [norm_invert, smul_smul]
  convert one_smul ℝ _
  field_simp

theorem contMDiff_invert : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ invert := fun z => by
  refine contMDiffWithinAt_strip (f := invert) ?_
  have h : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) => (8 / ‖w‖ ^ 2) • w) z.1.1 := by
    have := (norm_pos_halfAnnulus z).ne'
    exact (contDiffAt_const.div (contDiff_norm_sq ℝ).contDiffAt (by positivity)).smul contDiffAt_id
  exact (h.contMDiffAt.comp z (contMDiff_coe_halfAnnulus z)).contMDiffWithinAt

theorem isLocalDiffeomorph_invert : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ invert :=
  Diffeomorph.isLocalDiffeomorph
    { toFun := invert, invFun := invert, left_inv := invert_invert, right_inv := invert_invert,
      contMDiff_toFun := contMDiff_invert, contMDiff_invFun := contMDiff_invert }

/-- Two radial squeezes that fix the points of norm at most `a > 1`, one undone and the other
applied, keep the rays and the points of norm greater than `1`. -/
private theorem squeeze_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a c : ℝ}
    (ha : 1 < a) {ψ σ φ τ : E → E} (hψσ : ∀ y, ‖y‖ < c → ψ (σ y) = y)
    (hψa : ∀ w, ‖w‖ ≤ a → ψ w = w) (hψr : ∀ w, ∃ r : ℝ, 0 < r ∧ ψ w = r • w)
    (hτφ : ∀ w, τ (φ w) = w) (hφa : ∀ w, ‖w‖ ≤ a → φ w = w)
    (hφr : ∀ w, ∃ r : ℝ, 0 < r ∧ φ w = r • w) {w : E} (h1 : 1 < ‖w‖) (hc : ‖w‖ < c) :
    1 < ‖φ (σ w)‖ ∧ ∃ r : ℝ, 0 < r ∧ φ (σ w) = r • w := by
  obtain ⟨r, hr, h⟩ := hψr (σ w)
  obtain ⟨s, hs, h'⟩ := hφr (σ w)
  rw [hψσ w hc] at h
  refine ⟨?_, s * r⁻¹, by positivity, by
    rw [h', mul_smul, (eq_inv_smul_iff₀ hr.ne').2 h.symm]⟩
  rcases le_or_gt ‖φ (σ w)‖ a with ha' | ha'
  · have h2 : σ w = φ (σ w) := by
      conv_lhs => rw [← hτφ (σ w)]
      nth_rw 1 [← hφa _ ha', hτφ]
    rw [← h2] at ha' ⊢
    rwa [← hψa _ ha', hψσ w hc]
  · exact ha.trans ha'

/-- The half-annulus can be squeezed into a smaller one, along the rays. -/
theorem exists_squeeze {b : ℝ} (h1 : 1 < b) (h8 : b < 8) : ∃ g : halfAnnulus → halfAnnulus,
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g ∧ Function.Injective g ∧ range g = {z | ‖z.1.1‖ < b} ∧
      (∃ a > 1, ∀ z, ‖z.1.1‖ ≤ a → g z = z) ∧ ∀ z, ∃ r : ℝ, 0 < r ∧ (g z).1.1 = r • z.1.1 := by
  obtain ⟨a, ha1, hab⟩ := exists_between h1
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨ψ, σ, hψ, hσ, hψ8, hσψ, hψσ, hψa, hψr⟩ :=
    Manifold.exists_radialSqueeze (E := EuclideanSpace ℝ (Fin 2)) ha0 (hab.trans h8)
  obtain ⟨φ, τ, hφ, hτ, hφb, hτφ, hφτ, hφa, hφr⟩ :=
    Manifold.exists_radialSqueeze (E := EuclideanSpace ℝ (Fin 2)) ha0 hab
  have hg : ∀ w : EuclideanSpace ℝ (Fin 2), 1 < ‖w‖ → ‖w‖ < 8 → _ := fun w h h' =>
    squeeze_aux ha1 hψσ hψa hψr hτφ hφa hφr h h'
  have hh : ∀ w : EuclideanSpace ℝ (Fin 2), 1 < ‖w‖ → ‖w‖ < b → _ := fun w h h' =>
    squeeze_aux ha1 hφτ hφa hφr hσψ hψa hψr h h'
  let g : halfAnnulus → halfAnnulus := fun z => ⟨⟨φ (σ z.1.1), by
    obtain ⟨r, hr, h⟩ := (hg _ z.2.1 z.2.2).2
    rw [h]
    exact mul_nonneg hr.le z.1.2⟩, (hg _ z.2.1 z.2.2).1, (hφb _).trans h8⟩
  let h : halfAnnulus → halfAnnulus := fun z => if hz : ‖z.1.1‖ < b then ⟨⟨ψ (τ z.1.1), by
    obtain ⟨r, hr, h⟩ := (hh _ z.2.1 hz).2
    rw [h]
    exact mul_nonneg hr.le z.1.2⟩, (hh _ z.2.1 hz).1, hψ8 _⟩ else z
  have hgb : ∀ z, ‖(g z).1.1‖ < b := fun z => hφb _
  have hhg : ∀ z, h (g z) = z := fun z => by
    rw [show h (g z) = _ from dif_pos (hgb z)]
    refine Subtype.ext (Subtype.ext ?_)
    show ψ (τ (φ (σ z.1.1))) = z.1.1
    rw [hτφ, hψσ _ z.2.2]
  have hgh : ∀ z : halfAnnulus, ‖z.1.1‖ < b → g (h z) = z := fun z hz => by
    rw [show h z = _ from dif_pos hz]
    refine Subtype.ext (Subtype.ext ?_)
    show φ (σ (ψ (τ z.1.1))) = z.1.1
    rw [hσψ, hφτ _ hz]
  refine ⟨g, fun z => ⟨⟨⟨g, h, univ, {z | ‖z.1.1‖ < b}, fun z _ => hgb z, fun _ _ => mem_univ _,
    fun z _ => hhg z, fun z hz => hgh z hz⟩, isOpen_univ, ?_, ?_, ?_⟩, mem_univ _, fun _ _ => rfl⟩,
    Function.LeftInverse.injective hhg, ?_, ⟨a, ha1, fun z hz => ?_⟩, fun z => (hg _ z.2.1 z.2.2).2⟩
  · exact isOpen_lt (by fun_prop) continuous_const
  · refine fun z _ => contMDiffWithinAt_strip ?_
    exact ContMDiffWithinAt.comp (g := φ ∘ σ) (f := fun z : halfAnnulus => z.1.1) (t := ball 0 8) z
      ((hφ.comp_contDiffOn hσ).contMDiffOn _ (mem_ball_zero_iff.2 z.2.2))
      (contMDiff_coe_halfAnnulus z).contMDiffWithinAt fun z _ => mem_ball_zero_iff.2 z.2.2
  · have key : ∀ z : halfAnnulus, ‖z.1.1‖ < b → (h z).1.1 = ψ (τ z.1.1) := fun z hz =>
      congrArg (fun y : halfAnnulus => y.1.1) (dif_pos hz)
    refine fun z hz => contMDiffWithinAt_strip (.congr ?_ key (key z hz))
    exact ContMDiffWithinAt.comp (g := ψ ∘ τ) (f := fun z : halfAnnulus => z.1.1) (t := ball 0 b) z
      ((hψ.comp_contDiffOn hτ).contMDiffOn _ (mem_ball_zero_iff.2 hz))
      (contMDiff_coe_halfAnnulus z).contMDiffWithinAt fun z hz => mem_ball_zero_iff.2 hz
  · ext z
    exact ⟨fun ⟨y, hy⟩ => hy ▸ hgb y, fun hz => ⟨h z, hgh z hz⟩⟩
  · refine Subtype.ext (Subtype.ext ?_)
    show φ (σ z.1.1) = z.1.1
    have : σ z.1.1 = z.1.1 := by
      conv_lhs => rw [← hψa _ hz, hσψ]
    rw [this, hφa _ hz]

section Spread

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {o : Type*}

open Classical in
/-- The map `f` in the strips `c`, and the identity elsewhere. -/
def spread (c : o → Strip S) (f : halfAnnulus → halfAnnulus) (x : S) : S :=
  if h : ∃ p : o × halfAnnulus, (c p.1).toFun p.2 = x then (c h.choose.1).toFun (f h.choose.2)
  else x

variable {c : o → Strip S} {f : halfAnnulus → halfAnnulus}

theorem spread_apply (hc : Function.Injective fun p : o × halfAnnulus => (c p.1).toFun p.2) (i : o)
    (z : halfAnnulus) : spread c f ((c i).toFun z) = (c i).toFun (f z) := by
  have h : ∃ p : o × halfAnnulus, (c p.1).toFun p.2 = (c i).toFun z := ⟨(i, z), rfl⟩
  have h' : h.choose = (i, z) := hc h.choose_spec
  rw [spread, dif_pos h, h']

theorem spread_of_forall_ne {x : S} (h : ∀ i z, (c i).toFun z ≠ x) : spread c f x = x :=
  dif_neg fun ⟨p, hp⟩ => h p.1 p.2 hp

/-- A map that fixes the points of small radius moves only the points of large radius. -/
theorem spread_of_notMem (hc : Function.Injective fun p : o × halfAnnulus => (c p.1).toFun p.2)
    {a : ℝ} (hf : ∀ z, ‖z.1.1‖ ≤ a → f z = z) {x : S}
    (hx : x ∉ ⋃ i, (c i).toFun '' {z | a ≤ ‖z.1.1‖}) : spread c f x = x := by
  by_cases h : ∃ i z, (c i).toFun z = x
  · obtain ⟨i, z, rfl⟩ := h
    rw [spread_apply hc, hf]
    by_contra hz
    exact hx (mem_iUnion.2 ⟨i, z, (not_le.1 hz).le, rfl⟩)
  · push Not at h
    exact spread_of_forall_ne h

variable [Finite o]

theorem continuous_spread {P : Type*} [TopologicalSpace P]
    (hc : Function.Injective fun p : o × halfAnnulus => (c p.1).toFun p.2) {a : ℝ}
    (hcl : ∀ i, IsClosed ((c i).toFun '' {z | a ≤ ‖z.1.1‖})) {f : P → halfAnnulus → halfAnnulus}
    (hf : Continuous fun q : P × halfAnnulus => f q.1 q.2)
    (hfa : ∀ p z, ‖z.1.1‖ ≤ a → f p z = z) : Continuous fun q : P × S => spread c (f q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨p, x⟩ => ?_
  by_cases h : ∃ i z, (c i).toFun z = x
  · obtain ⟨i, z, rfl⟩ := h
    have he : Topology.IsOpenEmbedding (c i).toFun :=
      .of_continuous_injective_isOpenMap (c i).isLocalDiffeomorph.contMDiff.continuous
        (c i).injective (c i).isLocalDiffeomorph.isOpenMap
    refine (((Topology.IsOpenEmbedding.id (X := P)).prodMap he).continuousAt_iff (x := (p, z))).1
      (((he.continuous.comp hf).continuousAt).congr (.of_forall fun q => ?_))
    exact (spread_apply hc i q.2).symm
  · push Not at h
    have hK : IsClosed (⋃ i, (c i).toFun '' {z | a ≤ ‖z.1.1‖}) := isClosed_iUnion_of_finite hcl
    have hx : x ∉ ⋃ i, (c i).toFun '' {z | a ≤ ‖z.1.1‖} := fun hx => by
      obtain ⟨i, z, -, hz⟩ := mem_iUnion.1 hx
      exact h i z hz
    refine continuousAt_snd.congr ?_
    filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds (x := (p, x)) hx] with q hq
    exact (spread_of_notMem hc (hfa q.1) hq).symm

theorem isLocalDiffeomorph_spread
    (hc : Function.Injective fun p : o × halfAnnulus => (c p.1).toFun p.2) {a : ℝ}
    (hcl : ∀ i, IsClosed ((c i).toFun '' {z | a ≤ ‖z.1.1‖}))
    (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hfa : ∀ z, ‖z.1.1‖ ≤ a → f z = z) :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (spread c f) := fun x => by
  by_cases h : ∃ i z, (c i).toFun z = x
  · obtain ⟨i, z, rfl⟩ := h
    refine isLocalDiffeomorphAt_of_comp_right ((c i).isLocalDiffeomorph z) ?_
    rw [show spread c f ∘ (c i).toFun = (c i).toFun ∘ f from funext fun z => spread_apply hc i z]
    exact IsLocalDiffeomorphAt.comp (hf := hf z) (hg := (c i).isLocalDiffeomorph _)
  · push Not at h
    have hK : IsClosed (⋃ i, (c i).toFun '' {z | a ≤ ‖z.1.1‖}) := isClosed_iUnion_of_finite hcl
    have hx : x ∉ ⋃ i, (c i).toFun '' {z | a ≤ ‖z.1.1‖} := fun hx => by
      obtain ⟨i, z, -, hz⟩ := mem_iUnion.1 hx
      exact h i z hz
    refine ((Diffeomorph.refl (𝓡∂ 2) S ∞).isLocalDiffeomorph x).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact spread_of_notMem hc hfa hy

end Spread

/-- The half-annulus deforms along the rays to any map that keeps the rays. -/
private theorem exists_deformation {g : halfAnnulus → halfAnnulus} (hg : Continuous g)
    (hgr : ∀ z, ∃ r : ℝ, 0 < r ∧ (g z).1.1 = r • z.1.1) :
    ∃ f : unitInterval → halfAnnulus → halfAnnulus,
      (Continuous fun q : unitInterval × halfAnnulus => f q.1 q.2) ∧
      (∀ z, f 0 z = z) ∧ (∀ z, f 1 z = g z) ∧ (∀ t z, g z = z → f t z = z) ∧
      ∀ t z, z ∈ (𝓡∂ 2).boundary halfAnnulus → f t z ∈ (𝓡∂ 2).boundary halfAnnulus := by
  have key : ∀ (t : unitInterval) (z : halfAnnulus), ∃ r : ℝ, 0 < r ∧
      (1 - t : ℝ) • z.1.1 + (t : ℝ) • (g z).1.1 = r • z.1.1 ∧ 1 < ‖r • z.1.1‖ ∧
        ‖r • z.1.1‖ < 8 := fun t z => by
    obtain ⟨r, hr, h⟩ := hgr z
    have h1 := (g z).2
    have h2 := z.2
    change 1 < ‖(g z).1.1‖ ∧ ‖(g z).1.1‖ < 8 at h1
    change 1 < ‖z.1.1‖ ∧ ‖z.1.1‖ < 8 at h2
    have ht0 := t.2.1
    have ht1 := t.2.2
    rw [h, norm_smul, Real.norm_of_nonneg hr.le] at h1
    have hp : 0 < 1 - (t : ℝ) + t * r := by
      rcases ht0.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · nlinarith [mul_pos h0 hr]
    refine ⟨1 - t + t * r, hp, by rw [h, add_smul, mul_smul], ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hp.le, add_mul, mul_assoc]
    exact convex_Ioo (1 : ℝ) 8 h2 h1 (sub_nonneg.2 ht1) ht0 (sub_add_cancel _ _)
  refine ⟨fun t z => ⟨⟨(1 - t : ℝ) • z.1.1 + (t : ℝ) • (g z).1.1, ?_⟩, ?_⟩, ?_, fun z => ?_,
    fun z => ?_, fun t z hz => ?_, fun t z hz => ?_⟩
  · obtain ⟨r, hr, h, -⟩ := key t z
    rw [h]
    exact mul_nonneg hr.le z.1.2
  · obtain ⟨r, hr, h, h'⟩ := key t z
    have : 1 < ‖(1 - t : ℝ) • z.1.1 + (t : ℝ) • (g z).1.1‖ ∧
        ‖(1 - t : ℝ) • z.1.1 + (t : ℝ) • (g z).1.1‖ < 8 := by rwa [h]
    exact this
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  · exact Subtype.ext (Subtype.ext (by simp))
  · exact Subtype.ext (Subtype.ext (by simp))
  · exact Subtype.ext (Subtype.ext (by simp [hz, ← add_smul]))
  · obtain ⟨r, hr, h, h'⟩ := key t z
    rw [ModelWithCorners.boundary_open, mem_preimage, euclideanHalfSpace_mem_boundary_iff] at hz ⊢
    show ((1 - t : ℝ) • z.1.1 + (t : ℝ) • (g z).1.1) 0 = 0
    rw [h]
    simp [hz]

section Push

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {o : Type*}
  [Finite o] {c : o → Strip S}

/-- A surface can be pushed away from its ends, beyond the radius `b` of each of the strips `c`.
This does not change the classes of arcs. -/
theorem exists_push (hc : Function.Injective fun p : o × halfAnnulus => (c p.1).toFun p.2)
    (hcl : ∀ i, ∀ r > 1, IsClosed ((c i).toFun '' {z | r ≤ ‖z.1.1‖})) {b : ℝ} (h1 : 1 < b)
    (h8 : b < 8) : ∃ (s : S → S) (hs : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ s),
      Function.Injective s ∧ range s = (⋃ i, (c i).toFun '' {z | b ≤ ‖z.1.1‖})ᶜ ∧
        ∀ A, mapArcs hs A = A := by
  obtain ⟨g, hg, hinj, hr, ⟨a, ha, hga⟩, hgr⟩ := exists_squeeze h1 h8
  obtain ⟨f, hf, hf0, hf1, hfa, hfb⟩ := exists_deformation hg.contMDiff.continuous hgr
  have hs := isLocalDiffeomorph_spread hc (fun i => hcl i a ha) hg hga
  refine ⟨spread c g, hs, fun x y hxy => ?_, ?_, fun A => ?_⟩
  · by_cases hx : ∃ i z, (c i).toFun z = x <;> by_cases hy : ∃ i z, (c i).toFun z = y
    · obtain ⟨i, z, rfl⟩ := hx
      obtain ⟨j, w, rfl⟩ := hy
      rw [spread_apply hc, spread_apply hc] at hxy
      obtain ⟨rfl, h⟩ := Prod.ext_iff.1 (@hc (i, g z) (j, g w) hxy)
      rw [hinj h]
    · obtain ⟨i, z, rfl⟩ := hx
      push Not at hy
      rw [spread_apply hc, spread_of_forall_ne hy] at hxy
      exact (hy _ _ hxy).elim
    · obtain ⟨j, w, rfl⟩ := hy
      push Not at hx
      rw [spread_apply hc, spread_of_forall_ne hx] at hxy
      exact (hx _ _ hxy.symm).elim
    · push Not at hx hy
      rwa [spread_of_forall_ne hx, spread_of_forall_ne hy] at hxy
  · ext x
    simp only [mem_range, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    constructor
    · rintro ⟨y, rfl⟩ i z hz h
      by_cases hy : ∃ i z, (c i).toFun z = y
      · obtain ⟨j, w, rfl⟩ := hy
        rw [spread_apply hc] at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (@hc (i, z) (j, g w) h)
        exact not_lt.2 hz (show ‖(g w).1.1‖ < b from hr.le (mem_range_self w))
      · push Not at hy
        rw [spread_of_forall_ne hy] at h
        exact hy _ _ h
    · intro h
      by_cases hx : ∃ i z, (c i).toFun z = x
      · obtain ⟨i, z, rfl⟩ := hx
        obtain ⟨w, rfl⟩ := hr.ge (show ‖z.1.1‖ < b from not_le.1 fun hz => h i z hz rfl)
        exact ⟨_, spread_apply hc i w⟩
      · push Not at hx
        exact ⟨x, spread_of_forall_ne hx⟩
  · refine Eq.trans ?_ (ArcClass.map_id A)
    have hF := continuous_spread hc (fun i => hcl i a ha) hf fun t z hz => hfa t z (hga z hz)
    refine (ArcClass.map_eq_map_of_homotopy ⟨_, hF⟩ (fun x => ?_) (fun x => ?_) ?_ A).symm
    · by_cases hx : ∃ i z, (c i).toFun z = x
      · obtain ⟨i, z, rfl⟩ := hx
        exact (spread_apply hc i z).trans (congrArg _ (hf0 z))
      · push Not at hx
        exact spread_of_forall_ne hx
    · show spread c (f 1) x = spread c g x
      rw [show f 1 = g from funext hf1]
    · intro t x hx
      by_cases hx' : ∃ i z, (c i).toFun z = x
      · obtain ⟨i, z, rfl⟩ := hx'
        have h := (c i).isLocalDiffeomorph.preimage_boundary (by simp)
        show spread c (f t) _ ∈ _
        rw [spread_apply hc]
        exact h.ge (hfb t z (h.le hx))
      · push Not at hx'
        show spread c (f t) _ ∈ _
        rwa [spread_of_forall_ne hx']

/-- A surface can be pushed away from the ends where the radii of the strips `c` are small. -/
theorem exists_push_invert (hc : Function.Injective fun p : o × halfAnnulus => (c p.1).toFun p.2)
    (hcl : ∀ i, ∀ r < 8, IsClosed ((c i).toFun '' {z | ‖z.1.1‖ ≤ r})) {b : ℝ} (h1 : 1 < b)
    (h8 : b < 8) : ∃ (s : S → S) (hs : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ s),
      Function.Injective s ∧ range s = (⋃ i, (c i).toFun '' {z | ‖z.1.1‖ ≤ b})ᶜ ∧
        ∀ A, mapArcs hs A = A := by
  have key : ∀ i, ∀ r > 0, (c i).toFun ∘ invert '' {z | 8 / r ≤ ‖z.1.1‖} =
      (c i).toFun '' {z | ‖z.1.1‖ ≤ r} := fun i r hr => by
    rw [image_comp, Set.image_eq_preimage_of_inverse invert_invert invert_invert]
    congr 1
    ext z
    have := norm_pos_halfAnnulus z
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, norm_invert, div_le_div_iff_of_pos_left] <;>
      linarith
  have h := exists_push (c := fun i => ⟨(c i).toFun ∘ invert, fun x => IsLocalDiffeomorphAt.comp
      (hf := isLocalDiffeomorph_invert x) (hg := (c i).isLocalDiffeomorph _),
      (c i).injective.comp (Function.LeftInverse.injective invert_invert)⟩)
    (fun p q h => ?_) (fun i r hr => ?_) (b := 8 / b) ?_ ?_
  · simpa only [key _ b (by linarith)] using h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (@hc (p.1, invert p.2) (q.1, invert q.2) h)
    exact Prod.ext h1 (Function.LeftInverse.injective invert_invert h2)
  · have := hcl i (8 / r) (by rw [div_lt_iff₀] <;> linarith)
    rwa [← key i _ (by positivity), div_div_cancel₀ (by norm_num)] at this
  · rw [one_lt_div] <;> linarith
  · rw [div_lt_iff₀] <;> linarith

end Push

end StatementNotions.OpenModuli
