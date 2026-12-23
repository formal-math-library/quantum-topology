import Canon.Lemmas.Topology.CircleFamily
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth changes of charts of a circle bundle

A circle bundle over a smooth manifold has charts which change into each other by homeomorphisms of
the circles that depend continuously on the base point. After a turn that depends smoothly on the
base point, such a homeomorphism or its reflection is covered by an increasing homeomorphism of the
line. The averages of these, with the weights of a partition of unity, are homeomorphisms of the
circles again, and they change the charts into charts which differ by turns and reflections that
depend smoothly on the base point.

## Main definitions and results

* `Manifold.IsCircleTube`: a chart of a circle bundle over an open set.
* `Manifold.exists_circle_approx`: a smooth function to the circle near a continuous one.
* `Manifold.IsCircleTube.exists_change`: the change of two charts, covered by maps of the line.
* `Manifold.exists_smooth_circleTubes`: charts with smooth changes.
-/

open Set Function Filter Topology Complex
open scoped Manifold ContDiff

namespace Manifold

/-- A continuous family of maps of the line to the circle lifts to the line, with any continuous
choice of initial values. -/
theorem _root_.Circle.exists_continuous_lift {A : Type*} [TopologicalSpace A] {h : A × ℝ → Circle}
    (hh : Continuous h) {l₀ : A → ℝ} (hl₀ : Continuous l₀)
    (h0 : ∀ a, Circle.exp (l₀ a) = h (a, 0)) :
    ∃ l : A × ℝ → ℝ, Continuous l ∧ (∀ a, l (a, 0) = l₀ a) ∧ ∀ q, Circle.exp (l q) = h q := by
  let H : C(unitInterval × (A × ℝ), Circle) := ⟨fun q => h (q.2.1, q.1 * q.2.2), by fun_prop⟩
  let f : C(A × ℝ, ℝ) := ⟨fun q => l₀ q.1, by fun_prop⟩
  have hH : ∀ q, H (0, q) = Circle.exp (f q) := fun q => by simp [H, f, h0]
  set L := Circle.isCoveringMap_exp.liftHomotopy H f hH with hL
  have hLe : ∀ s q, Circle.exp (L (s, q)) = H (s, q) := fun s q =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f hH) (s, q)
  refine ⟨fun q => L (1, q), L.continuous.comp (Continuous.prodMk_right 1), fun a => ?_,
    fun q => by simp [hLe, H]⟩
  have h1 : (fun s : unitInterval => L (s, (a, 0))) = fun _ => l₀ a :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (L.continuous.comp (Continuous.prodMk_left _))
      continuous_const (funext fun s => by simp [hLe, H, h0]) 0
      (Circle.isCoveringMap_exp.liftHomotopy_zero H f hH (a, 0))
  exact congrFun h1 1

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

/-- The direction of a complex number that is not zero. -/
theorem coe_circle_exp_arg {z : ℂ} (hz : z ≠ 0) : (Circle.exp (arg z) : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (by simpa using hz), Circle.coe_exp, mul_comm]
  exact norm_mul_exp_arg_mul_I z

variable (I) in
/-- A continuous function to the circle on an open set is near one with smooth logarithms. -/
theorem exists_circle_approx {W : Set X} (hW : IsOpen W) {κ : X → Circle}
    (hκ : ContinuousOn κ W) :
    ∃ κ' : X → Circle, (∀ b ∈ W, ((κ b / κ' b : Circle) : ℂ) ∈ slitPlane) ∧
      ∀ b ∈ W, ∃ θ : X → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ θ b ∧ ∀ᶠ y in 𝓝 b, Circle.exp (θ y) = κ' y := by
  classical
  let U : TopologicalSpace.Opens X := ⟨W, hW⟩
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace U := hW.locallyCompactSpace
  have hκU : Continuous fun x : U => (κ x : ℂ) :=
    continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.1 hκ)
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) I
    (t := fun x : U => Metric.ball (κ x : ℂ) 1) (fun x => convex_ball _ _) fun x =>
      ⟨κ x, (hκU.continuousAt.eventually (Metric.ball_mem_nhds _ one_pos)).mono fun y hy => by
        rwa [Metric.mem_ball_comm]⟩
  let f : X → ℂ := fun b => if h : b ∈ W then g ⟨b, h⟩ else 1
  have hfg : ∀ x : U, f x = g x := fun x => dif_pos x.2
  have hfs : ∀ b ∈ W, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f b := fun b hb =>
    (contMDiffAt_subtype_iff (U := U) (x := ⟨b, hb⟩)).1
      ((g.contMDiff ⟨b, hb⟩).congr_of_eventuallyEq (Eventually.of_forall hfg))
  have hre : ∀ b ∈ W, 0 < (f b / κ b).re := fun b hb => by
    have h1 : ‖f b / κ b - 1‖ < 1 := by
      have h2 := hg ⟨b, hb⟩
      rw [← hfg, Metric.mem_ball, dist_eq_norm] at h2
      rwa [div_sub_one (Circle.coe_ne_zero _), norm_div, Circle.norm_coe, div_one]
    have := (abs_re_le_norm (f b / κ b - 1)).trans_lt h1
    rw [sub_re, one_re, abs_lt] at this
    linarith
  have hf0 : ∀ b ∈ W, f b ≠ 0 := fun b hb h => by simpa [h] using hre b hb
  refine ⟨fun b => Circle.exp (arg (f b)), fun b hb => ?_, fun b hb => ?_⟩
  · have h1 : ((κ b / Circle.exp (arg (f b)) : Circle) : ℂ) = ‖f b‖ * (f b / κ b)⁻¹ := by
      rw [Circle.coe_div, coe_circle_exp_arg (hf0 b hb)]
      have := hf0 b hb
      field_simp
    rw [h1]
    refine Or.inl ?_
    rw [re_ofReal_mul, inv_re]
    have h2 := hre b hb
    have h3 : 0 < normSq (f b / κ b) := normSq_pos.2 fun h => by simp [h] at h2
    have := norm_pos_iff.2 (hf0 b hb)
    positivity
  · refine ⟨fun y => arg (f y / f b) + arg (f b), ?_, ?_⟩
    · have h1 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => f y / f b) b := by
        exact (contDiff_id.div_const (f b)).contMDiff.contMDiffAt.comp b (hfs b hb)
      have h2 : ContDiffAt ℝ ∞ arg (f b / f b) := by
        rw [div_self (hf0 b hb)]
        exact (imCLM.contDiff.contDiffAt.comp (1 : ℂ)
          ((contDiffAt_log one_mem_slitPlane).restrict_scalars ℝ)).congr_of_eventuallyEq
            (Eventually.of_forall fun z => (log_im z).symm)
      exact (h2.contMDiffAt.comp b h1).add contMDiffAt_const
    · filter_upwards [hW.mem_nhds hb] with y hy
      refine Circle.ext ?_
      rw [Circle.exp_add, Circle.coe_mul, coe_circle_exp_arg (hf0 b hb),
        coe_circle_exp_arg (hf0 y hy), coe_circle_exp_arg (div_ne_zero (hf0 y hy) (hf0 b hb))]
      have h1 := hf0 b hb
      have h2 := hf0 y hy
      rw [norm_div, ofReal_div]
      have h3 : (‖f b‖ : ℂ) ≠ 0 := by simpa using h1
      have h4 : (‖f y‖ : ℂ) ≠ 0 := by simpa using h2
      field_simp

variable {P V V' : Type*} [TopologicalSpace P] [TopologicalSpace V] [TopologicalSpace V']

/-- The tube `φ` is the part of `π` over the open set `range c`, a product with the circle. -/
structure IsCircleTube (π : P → X) (φ : V × Circle → P) (c : V → X) : Prop where
  /-- The tube is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding φ
  /-- Its base is an open part of the target. -/
  isOpenEmbedding_base : IsOpenEmbedding c
  /-- The fibres are the vertical circles. -/
  apply_eq : ∀ a, π (φ a) = c a.1
  /-- The tube is the whole preimage. -/
  mem_range : ∀ x v, π x = c v → x ∈ range φ

variable {π : P → X} {φ : V × Circle → P} {c : V → X} {φ' : V' × Circle → P} {c' : V' → X}

variable (I) in
/-- **The change of two tubes** on the circles they share: after a turn which has smooth
logarithms it is covered by an increasing map of the line, up to orientation. -/
theorem IsCircleTube.exists_change (h : IsCircleTube π φ c) (h' : IsCircleTube π φ' c') :
    ∃ (κ : X → Circle) (σ : V → ℤ) (l : V × ℝ → ℝ),
      (∀ b ∈ range c ∩ range c', ∃ θ : X → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ θ b ∧
        ∀ᶠ y in 𝓝 b, Circle.exp (θ y) = κ y) ∧
      (∀ v t, l (v, t + 2 * Real.pi) = l (v, t) + 2 * Real.pi) ∧
      (∀ v, StrictMono fun t => l (v, t)) ∧
      ∀ v w, c v = c' w → (σ v = 1 ∨ σ v = -1) ∧ (∀ᶠ u in 𝓝 v, σ u = σ v) ∧
        (∀ t, ContinuousAt l (v, t)) ∧
        ∀ t, φ (v, Circle.exp t) = φ' (w, κ (c v) * Circle.exp (σ v * l (v, t))) := by
  classical
  let A := {v // c v ∈ range c'}
  have hAo : IsOpen {v | c v ∈ range c'} :=
    h'.isOpenEmbedding_base.isOpen_range.preimage h.isOpenEmbedding_base.continuous
  have hT : ∀ a : A × Circle, φ (a.1, a.2) ∈ range φ' := fun a => by
    obtain ⟨w, hw⟩ := a.1.2
    exact h'.mem_range _ w ((h.apply_eq _).trans hw.symm)
  choose T hT using hT
  have hTc : Continuous T := h'.isOpenEmbedding.isEmbedding.continuous_iff.2
    ((h.isOpenEmbedding.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)).congr fun a => (hT a).symm)
  have hT1 : ∀ a, c' (T a).1 = c a.1 := fun a => by rw [← h'.apply_eq, hT, h.apply_eq]
  have hTi : ∀ (a : A) u u', (T (a, u)).2 = (T (a, u')).2 → u = u' := fun a u u' huu => by
    have h1 : T (a, u) = T (a, u') := Prod.ext (h'.isOpenEmbedding_base.injective
      ((hT1 (a, u)).trans (hT1 (a, u')).symm)) huu
    have h2 := hT (a, u)
    rw [h1, hT] at h2
    exact (congrArg Prod.snd (h.isOpenEmbedding.injective h2)).symm
  -- the angle of the section `1` of the first tube in the second, and a smooth one near it
  let κ₀ : X → Circle := extend c (fun v => if hv : c v ∈ range c' then (T (⟨v, hv⟩, 1)).2 else 1) 1
  have hκ₀ : ∀ a : A, κ₀ (c a) = (T (a, 1)).2 := fun a =>
    (h.isOpenEmbedding_base.injective.extend_apply _ _ _).trans (dif_pos a.2)
  have hκ₀c : ContinuousOn κ₀ (range c ∩ range c') := by
    rintro _ ⟨⟨v, rfl⟩, hv⟩
    refine (h.isOpenEmbedding_base.continuousAt_iff.1 ?_).continuousWithinAt
    refine (hAo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨v, hv⟩ : A))).1 ?_
    exact ((continuous_snd.comp (hTc.comp (Continuous.prodMk_left 1))).congr
      fun a => (hκ₀ a).symm).continuousAt
  obtain ⟨κ, hκs, hκ⟩ := exists_circle_approx I
    (h.isOpenEmbedding_base.isOpen_range.inter h'.isOpenEmbedding_base.isOpen_range) hκ₀c
  have hκc : Continuous fun a : A => κ (c a) := continuous_iff_continuousAt.2 fun a => by
    obtain ⟨θ, hθ, hθe⟩ := hκ (c a) ⟨mem_range_self _, a.2⟩
    have h1 : ContinuousAt κ (c a) :=
      (Circle.exp.continuous.continuousAt.comp hθ.continuousAt).congr hθe
    exact ContinuousAt.comp (f := fun a : A => c a) h1
      (h.isOpenEmbedding_base.continuous.comp continuous_subtype_val).continuousAt
  obtain ⟨L, hL, hL0, hLe⟩ := Circle.exists_continuous_lift
    (h := fun q : A × ℝ => (T (q.1, Circle.exp q.2)).2 / κ (c q.1))
    ((continuous_snd.comp (hTc.comp (continuous_fst.prodMk
      (Circle.exp.continuous.comp continuous_snd)))).div' (hκc.comp continuous_fst))
    (l₀ := fun a => arg ((κ₀ (c a) / κ (c a) : Circle) : ℂ))
    (continuous_iff_continuousAt.2 fun a => (continuousAt_arg (hκs _ ⟨mem_range_self _, a.2⟩)).comp
      (f := fun a : A => ((κ₀ (c a) / κ (c a) : Circle) : ℂ)) (continuous_subtype_val.comp
        (((continuous_snd.comp (hTc.comp (Continuous.prodMk_left 1))).congr
          fun a => (hκ₀ a).symm).div' hκc)).continuousAt)
    fun a => by rw [Circle.exp_arg, hκ₀, Circle.exp_zero]
  -- its direction
  have hk : ∀ a : A, ∃ k : ℤ, ∀ t, L (a, t + 2 * Real.pi) = L (a, t) + k * (2 * Real.pi) :=
    fun a => Circle.exists_int_of_exp_eq_exp (l := fun t => L (a, t + 2 * Real.pi))
      (hL.comp (continuous_const.prodMk (continuous_id.add continuous_const)))
      (hL.comp (Continuous.prodMk_right a)) fun t => by simp [hLe]
  choose k hk using hk
  have hLi : ∀ a x y, Circle.exp (L (a, x)) = Circle.exp (L (a, y)) →
      Circle.exp x = Circle.exp y := fun a x y hxy => by
    rw [hLe, hLe] at hxy
    exact hTi a _ _ (div_left_injective hxy)
  have hk1 : ∀ a, k a = 1 ∨ k a = -1 := fun a => Circle.eq_one_or_neg_one_of_injective
    (hL.comp (Continuous.prodMk_right a)) (hk a) (hLi a)
  have hk2 : ∀ a, (k a : ℝ) * k a = 1 := fun a => by rcases hk1 a with h | h <;> simp [h]
  have hkc : Continuous k := by
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    refine (((hL.comp (Continuous.prodMk_left (2 * Real.pi))).sub
      (hL.comp (Continuous.prodMk_left 0))).div_const (2 * Real.pi)).congr fun a => ?_
    have := hk a 0
    rw [zero_add] at this
    simp only [Pi.sub_apply, comp_apply]
    rw [this]
    field_simp
    ring
  refine ⟨κ, fun v => if hv : c v ∈ range c' then k ⟨v, hv⟩ else 1,
    fun q => if hv : c q.1 ∈ range c' then k ⟨q.1, hv⟩ * L (⟨q.1, hv⟩, q.2) else q.2, hκ,
    fun v t => ?_, fun v => ?_, fun v w hvw => ?_⟩
  · by_cases hv : c v ∈ range c'
    · simp only [dif_pos hv, hk]
      linear_combination (2 * Real.pi) * hk2 ⟨v, hv⟩
    · simp only [dif_neg hv]
  · by_cases hv : c v ∈ range c'
    · simp only [dif_pos hv]
      refine Circle.strictMono_of_injective ((continuous_const (y := (k ⟨v, hv⟩ : ℝ))).mul
        (hL.comp (Continuous.prodMk_right (⟨v, hv⟩ : A)))) (fun x => ?_) fun x y hxy => ?_
      · simp only [hk]
        linear_combination (2 * Real.pi) * hk2 ⟨v, hv⟩
      · refine hLi ⟨v, hv⟩ x y ?_
        rcases hk1 ⟨v, hv⟩ with h | h <;> simpa [h, Circle.exp_neg] using hxy
    · simp only [dif_neg hv]
      exact strictMono_id
  · have hv : c v ∈ range c' := ⟨w, hvw.symm⟩
    simp only [dif_pos hv]
    refine ⟨hk1 _, ?_, fun t => ?_, fun t => ?_⟩
    · rw [← hAo.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨v, hv⟩, eventually_map]
      filter_upwards [((isOpen_discrete {k ⟨v, hv⟩}).preimage hkc).mem_nhds rfl] with u hu
      exact (dif_pos u.2).trans hu
    · have he : IsOpenEmbedding (Prod.map (Subtype.val : A → V) (id : ℝ → ℝ)) :=
        hAo.isOpenEmbedding_subtypeVal.prodMap .id
      refine (he.continuousAt_iff (x := (⟨v, hv⟩, t))).1 (Continuous.continuousAt ?_)
      refine ((Int.cast_continuous.comp (hkc.comp continuous_fst)).mul hL).congr fun q => ?_
      simp only [comp_apply, Prod.map, dif_pos q.1.2]
      rfl
    · obtain ⟨a, ha⟩ : ∃ a : A, a = ⟨v, hv⟩ := ⟨_, rfl⟩
      have h1 : T (a, Circle.exp t) = (w, κ (c v) * Circle.exp (k a * (k a * L (a, t)))) := by
        refine Prod.ext (h'.isOpenEmbedding_base.injective ((hT1 _).trans (by rw [ha, hvw]))) ?_
        rw [← mul_assoc, hk2, one_mul, hLe, ha, mul_div_cancel]
      rw [← ha, ← h1, hT, ha]

/-- **Smooth changes of charts of a circle bundle.** Let `φ i` be charts of circle bundles over open
sets which contain, within `s`, the supports of a partition of unity `ρ`. Some homeomorphisms `K i`
over the base, the identity where `ρ i` is one, turn them into charts that change into each other
by turns and reflections of the circles which depend smoothly on the base point. -/
theorem exists_smooth_circleTubes {ι : Type*} {V : ι → Type*} [∀ i, TopologicalSpace (V i)]
    {φ : ∀ i, V i × Circle → P} {c : ∀ i, V i → X} (h : ∀ i, IsCircleTube π (φ i) (c i))
    (ρ : SmoothPartitionOfUnity ι I X univ) {s : Set X} (hcs : ∀ i, range (c i) ⊆ s)
    (hρ : ∀ i, tsupport (ρ i) ∩ s ⊆ range (c i)) :
    ∃ K : ∀ i, V i × Circle ≃ₜ V i × Circle, (∀ i a, (K i a).1 = a.1) ∧
      (∀ i a, ρ i (c i a.1) = 1 → K i a = a) ∧
      ∀ i j v w, c i v = c j w → ∃ (θ : X → ℝ) (ε : ℤ), ContMDiffAt I 𝓘(ℝ, ℝ) ∞ θ (c i v) ∧
        (ε = 1 ∨ ε = -1) ∧ ∀ᶠ b in 𝓝 (c i v), ∀ v' w', c i v' = b → c j w' = b →
          ∀ u, φ i (K i (v', u)) = φ j (K j (w', Circle.exp (θ b) * u ^ ε)) := by
  classical
  have key : ∀ i m, ∃ (κ : X → Circle) (σ : V i → ℤ) (l : V i × ℝ → ℝ),
      ((∀ b ∈ range (c i) ∩ range (c m), ∃ θ : X → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ θ b ∧
        ∀ᶠ y in 𝓝 b, Circle.exp (θ y) = κ y) ∧
      (∀ v t, l (v, t + 2 * Real.pi) = l (v, t) + 2 * Real.pi) ∧
      (∀ v, StrictMono fun t => l (v, t)) ∧
      ∀ v w, c i v = c m w → (σ v = 1 ∨ σ v = -1) ∧ (∀ᶠ u in 𝓝 v, σ u = σ v) ∧
        (∀ t, ContinuousAt l (v, t)) ∧
        ∀ t, φ i (v, Circle.exp t) = φ m (w, κ (c i v) * Circle.exp (σ v * l (v, t)))) ∧
      (i = m → ∀ q, l q = q.2) := by
    intro i m
    by_cases him : i = m
    · subst him
      refine ⟨1, 1, Prod.snd, ⟨fun b _ => ⟨0, contMDiffAt_const, by simp⟩, fun _ _ => rfl,
        fun _ => strictMono_id, fun v w hvw => ⟨Or.inl rfl, by simp, fun t => continuousAt_snd,
          fun t => ?_⟩⟩, fun _ _ => rfl⟩
      obtain rfl := (h i).isOpenEmbedding_base.injective hvw
      simp
    · obtain ⟨κ, σ, l, hl⟩ := (h i).exists_change I (h m)
      exact ⟨κ, σ, l, hl, fun h => absurd h him⟩
  choose κ σ l hl hli using key
  have hmem : ∀ i v m, m ∈ ρ.fintsupport (c i v) → ∃ w, c i v = c m w := fun i v m hm => by
    obtain ⟨w, hw⟩ := hρ m ⟨(ρ.mem_fintsupport_iff _ m).1 hm, hcs i (mem_range_self v)⟩
    exact ⟨w, hw.symm⟩
  -- the averaged lift
  let A : ∀ i, V i × ℝ → ℝ := fun i q => ∑ m ∈ ρ.finsupport (c i q.1), ρ m (c i q.1) * l i m q
  have hA : ∀ i v (S : Finset ι), ρ.finsupport (c i v) ⊆ S → ∀ t,
      A i (v, t) = ∑ m ∈ S, ρ m (c i v) * l i m (v, t) := fun i v S hS t =>
    Finset.sum_subset hS fun m _ hm => by
      rw [ρ.mem_finsupport, notMem_support] at hm
      rw [hm, zero_mul]
  have hAc : ∀ i, Continuous (A i) := fun i => continuous_iff_continuousAt.2 fun q => by
    have hc := (h i).isOpenEmbedding_base.continuous
    refine ContinuousAt.congr (f := fun q' : V i × ℝ =>
      ∑ m ∈ ρ.fintsupport (c i q.1), ρ m (c i q'.1) * l i m q') ?_ ?_
    · refine tendsto_finsetSum _ fun m hm => ?_
      obtain ⟨w, hw⟩ := hmem i q.1 m hm
      exact ((ρ m).2.continuous.comp (hc.comp continuous_fst)).continuousAt.mul
        (((hl i m).2.2.2 q.1 w hw).2.2.1 q.2)
    · filter_upwards [(hc.comp continuous_fst).continuousAt.eventually
        (ρ.eventually_finsupport_subset (c i q.1))] with q' hq'
      exact (hA i q'.1 _ hq' q'.2).symm
  have hAp : ∀ i v t, A i (v, t + 2 * Real.pi) = A i (v, t) + 2 * Real.pi := fun i v t => by
    simp only [A, (hl i _).2.1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      ρ.sum_finsupport _ (mem_univ _), one_mul]
  have hAm : ∀ i v, StrictMono fun t => A i (v, t) := fun i v s t hst => by
    obtain ⟨m, hm, hpos⟩ : ∃ m ∈ ρ.finsupport (c i v), 0 < ρ m (c i v) := by
      by_contra! hle
      linarith [ρ.sum_finsupport _ (mem_univ (c i v)), Finset.sum_nonpos hle]
    exact Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (((hl i j).2.2.1 v).monotone hst.le) (ρ.nonneg _ _))
      ⟨m, hm, mul_lt_mul_of_pos_left ((hl i m).2.2.1 v hst) hpos⟩
  have hH : ∀ i, ∃ K : V i × Circle ≃ₜ V i × Circle,
      (∀ v t, K (v, Circle.exp t) = (v, Circle.exp (A i (v, t)))) ∧ ∀ q, (K q).1 = q.1 := by
    intro i
    have : T2Space (V i) := (h i).isOpenEmbedding_base.isEmbedding.t2Space
    have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
    have : LocallyCompactSpace (V i) := (h i).isOpenEmbedding_base.locallyCompactSpace
    exact Circle.exists_homeomorph_prod (hAc i) (hAp i) (hAm i)
  choose K hK hK1 using hH
  refine ⟨fun i => (K i).symm, fun i a => ?_, fun i a ha => ?_, fun i j v₀ w₀ hvw => ?_⟩
  · rw [← hK1, Homeomorph.apply_symm_apply]
  · obtain ⟨v, u⟩ := a
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [Homeomorph.symm_apply_eq, hK]
    have h0 : ∀ m ∈ ρ.finsupport (c i v), m ≠ i → ρ m (c i v) = 0 := by
      intro m hm hmi
      have hi : i ∈ ρ.finsupport (c i v) := by
        rw [ρ.mem_finsupport, mem_support, ha]
        exact one_ne_zero
      have h1 := ρ.sum_finsupport _ (mem_univ (c i v))
      rw [← Finset.add_sum_erase _ _ hi, ha, add_eq_left] at h1
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ρ.nonneg _ _).1 h1 m
        (Finset.mem_erase.2 ⟨hmi, hm⟩)
    have h1 : A i (v, t) = t := by
      rw [hA i v {i} (fun m hm => ?_), Finset.sum_singleton, ha, one_mul, hli i i rfl]
      by_contra hmi
      exact (ρ.mem_finsupport _).1 hm (h0 m hm fun h => hmi (Finset.mem_singleton.2 h))
    rw [h1]
  -- near a common point the two averages differ by a smooth function
  have hinv : ∀ i, V i → ∃ g : X → V i, (∀ v, g (c i v) = v) ∧ ∀ v, ContinuousAt g (c i v) :=
    fun i v => by
      have : Nonempty (V i) := ⟨v⟩
      let e := (h i).isOpenEmbedding_base.toOpenPartialHomeomorph (c i)
      exact ⟨e.symm, fun v => e.left_inv (mem_univ v), fun v => e.continuousAt_symm (by simp [e])⟩
  obtain ⟨iv, hiv, hivc⟩ := hinv i v₀
  obtain ⟨jw, hjw, hjwc⟩ := hinv j w₀
  obtain ⟨θ₀, hθ₀, hθ₀e⟩ := (hl i j).1 (c i v₀) ⟨mem_range_self _, w₀, hvw.symm⟩
  obtain ⟨hε, hεv, hlc, -⟩ := (hl i j).2.2.2 v₀ w₀ hvw
  generalize hεd : σ i j v₀ = ε at *
  have hε2 : (ε : ℝ) * ε = 1 := by rcases hε with h | h <;> simp [h]
  have hterm : ∀ m ∈ ρ.fintsupport (c i v₀), ∃ g : X → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ g (c i v₀) ∧
      ∀ᶠ b in 𝓝 (c i v₀), ∀ v w, c i v = b → c j w = b → ∀ t,
        l i m (v, t) = g b + ε * l j m (w, θ₀ b + ε * l i j (v, t)) := by
    intro m hm
    obtain ⟨x, hx⟩ := hmem i v₀ m hm
    obtain ⟨θ₁, hθ₁, hθ₁e⟩ := (hl i m).1 (c i v₀) ⟨mem_range_self _, x, hx.symm⟩
    obtain ⟨θ₂, hθ₂, hθ₂e⟩ := (hl j m).1 (c i v₀) ⟨⟨w₀, hvw.symm⟩, x, hx.symm⟩
    obtain ⟨h₁, h₁v, h₁c, -⟩ := (hl i m).2.2.2 v₀ x hx
    obtain ⟨h₂, h₂w, h₂c, -⟩ := (hl j m).2.2.2 w₀ x (hvw ▸ hx)
    generalize hs₁ : σ i m v₀ = s₁ at *
    generalize hs₂ : σ j m w₀ = s₂ at *
    let F : X → ℝ := fun b => θ₁ b + s₁ * l i m (iv b, 0) -
      (θ₂ b + s₂ * l j m (jw b, θ₀ b + ε * l i j (iv b, 0)))
    have hFc : ContinuousAt F (c i v₀) := by
      have hc : ∀ {f : V i × ℝ → ℝ}, (∀ t, ContinuousAt f (v₀, t)) →
          ContinuousAt (fun b => f (iv b, 0)) (c i v₀) := fun {f} hf =>
        ContinuousAt.comp (f := fun b => (iv b, (0 : ℝ))) (by rw [hiv]; exact hf 0)
          ((hivc v₀).prodMk continuousAt_const)
      refine (hθ₁.continuousAt.add (continuousAt_const.mul (hc h₁c))).sub
        (hθ₂.continuousAt.add (continuousAt_const.mul ?_))
      refine ContinuousAt.comp (f := fun b => (jw b, θ₀ b + ε * l i j (iv b, 0))) (g := l j m) ?_
        (ContinuousAt.prodMk (by rw [hvw]; exact hjwc w₀)
          (hθ₀.continuousAt.add (continuousAt_const.mul (hc hlc))))
      rw [show jw (c i v₀) = w₀ by rw [hvw, hjw]]
      exact h₂c _
    have hn : ∀ᶠ b in 𝓝 (c i v₀), ∀ v w, c i v = b → c j w = b → ∃ n : ℤ, ∀ t,
        θ₁ b + s₁ * l i m (v, t) =
          θ₂ b + s₂ * l j m (w, θ₀ b + ε * l i j (v, t)) + n * (2 * Real.pi) := by
      have e₁ := (hivc v₀).eventually (p := fun u => σ i m u = s₁) (by rwa [hiv])
      have e₂ := (hvw ▸ hjwc w₀ : ContinuousAt jw (c i v₀)).eventually (p := fun u => σ j m u = s₂)
        (by rwa [show jw (c i v₀) = w₀ by rw [hvw, hjw]])
      have e₃ := (hivc v₀).eventually (p := fun u => σ i j u = ε) (by rwa [hiv])
      filter_upwards [hθ₀e, hθ₁e, hθ₂e, e₁, e₂, e₃,
        (h m).isOpenEmbedding_base.isOpen_range.mem_nhds ⟨x, hx.symm⟩]
      rintro b a₀ a₁ a₂ b₁ b₂ b₃ ⟨y, hy⟩ v w rfl hw
      rw [hiv] at b₁ b₃
      rw [← hw, hjw] at b₂
      obtain ⟨-, -, k₁, m₁⟩ := (hl i m).2.2.2 v y hy.symm
      obtain ⟨-, -, k₂, m₂⟩ := (hl j m).2.2.2 w y (hw.trans hy.symm)
      obtain ⟨-, -, k₃, m₃⟩ := (hl i j).2.2.2 v w hw.symm
      have hc : ∀ {k : ι} {f : V k × ℝ → ℝ} {u : V k}, (∀ t, ContinuousAt f (u, t)) →
          Continuous fun t => f (u, t) := fun {k f u} hf => continuous_iff_continuousAt.2 fun t =>
        ContinuousAt.comp (f := fun t => (u, t)) (hf t) (Continuous.prodMk_right u).continuousAt
      refine Circle.exists_int_of_exp_eq_exp (continuous_const.add (continuous_const.mul (hc k₁)))
        (continuous_const.add (continuous_const.mul ((hc k₂).comp
          (continuous_const.add (continuous_const.mul (hc k₃)))))) fun t => ?_
      have e := (m₁ t).symm.trans (m₃ t)
      rw [← a₀, b₃, ← Circle.exp_add, m₂, hw, ← a₁, ← a₂, b₁, b₂, ← Circle.exp_add,
        ← Circle.exp_add] at e
      exact congrArg Prod.snd ((h m).isOpenEmbedding.injective e)
    obtain ⟨n₀, hn₀⟩ := hn.self_of_nhds v₀ w₀ rfl hvw.symm
    have hs₁2 : (s₁ : ℝ) * s₁ = 1 := by rcases h₁ with h | h <;> simp [h]
    have hs₂2 : (s₂ : ℝ) * s₂ = 1 := by rcases h₂ with h | h <;> simp [h]
    have hs : (s₁ : ℝ) = s₂ * ε := by
      have hp : ∀ y, l j m (w₀, y + ε * (2 * Real.pi)) = l j m (w₀, y) + ε * (2 * Real.pi) := by
        intro y
        rcases hε with rfl | rfl
        · simpa using (hl j m).2.1 w₀ y
        · have := (hl j m).2.1 w₀ (y - 2 * Real.pi)
          rw [sub_add_cancel] at this
          push_cast
          rw [show y + -1 * (2 * Real.pi) = y - 2 * Real.pi by ring]
          linarith
      have e := hn₀ (0 + 2 * Real.pi)
      rw [(hl i m).2.1, (hl i j).2.1, mul_add, ← add_assoc, mul_add (ε : ℝ), ← add_assoc (θ₀ _),
        hp, hn₀ 0] at e
      exact mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by linear_combination e)
    refine ⟨fun b => s₁ * (θ₂ b - θ₁ b + n₀ * (2 * Real.pi)),
      contMDiffAt_const.mul ((hθ₂.sub hθ₁).add contMDiffAt_const), ?_⟩
    filter_upwards [hn, hFc.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < 2 * Real.pi))]
    rintro b hb hbF v w rfl hw t
    obtain ⟨n, hn⟩ := hb v w rfl hw
    have hnn : n = n₀ := by
      have e₁ : F (c i v) = n * (2 * Real.pi) := by
        simp only [F, hiv, show jw (c i v) = w by rw [← hw, hjw], hn 0]
        ring
      have e₂ : F (c i v₀) = n₀ * (2 * Real.pi) := by
        simp only [F, hiv, show jw (c i v₀) = w₀ by rw [hvw, hjw], hn₀ 0]
        ring
      rw [Real.dist_eq, e₁, e₂, ← sub_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_lt_iff_lt_one_left (by positivity)] at hbF
      have : |n - n₀| < 1 := by exact_mod_cast hbF
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)
    have e := hn t
    rw [hnn] at e
    linear_combination s₁ * e - (l i m (v, t)) * hs₁2 +
      (l j m (w, θ₀ (c i v) + ε * l i j (v, t))) * (s₂ * hs + ε * hs₂2)
  choose! g hg hgl using hterm
  refine ⟨fun b => -ε * ∑ m ∈ ρ.fintsupport (c i v₀), ρ m b * g m b, ε, ?_, hε, ?_⟩
  · exact contMDiffAt_const.mul (contMDiffAt_finsetSum fun m hm =>
      ((ρ m).2.contMDiffAt).mul (hg m hm))
  · have hev : ∀ᶠ b in 𝓝 (c i v₀), ∀ m ∈ ρ.fintsupport (c i v₀), ∀ v w, c i v = b → c j w = b →
        ∀ t, l i m (v, t) = g m b + ε * l j m (w, θ₀ b + ε * l i j (v, t)) :=
      (Finset.eventually_all _).2 hgl
    filter_upwards [hev, hθ₀e, ρ.eventually_finsupport_subset (c i v₀),
      (hivc v₀).eventually (p := fun u => σ i j u = ε) (by rwa [hiv])]
    rintro b hb hθb hS hσ v w rfl hw u
    rw [hiv] at hσ
    obtain ⟨t, ht⟩ := Circle.exp_surjective ((K i).symm (v, u)).2
    have hv : (K i).symm (v, u) = (v, Circle.exp t) :=
      Prod.ext (by rw [← hK1, Homeomorph.apply_symm_apply]) ht.symm
    have hu : Circle.exp (A i (v, t)) = u := by
      have := hK i v t
      rw [← hv, Homeomorph.apply_symm_apply] at this
      exact (congrArg Prod.snd this).symm
    have hAA : A i (v, t) = ∑ m ∈ ρ.fintsupport (c i v₀), ρ m (c i v) * g m (c i v) +
        ε * A j (w, θ₀ (c i v) + ε * l i j (v, t)) := by
      rw [hA i v _ hS, hA j w _ (hw ▸ hS), hw, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hb m hm v w rfl hw]
      ring
    have hw' : (K j).symm (w, Circle.exp (-ε * ∑ m ∈ ρ.fintsupport (c i v₀),
        ρ m (c i v) * g m (c i v)) * u ^ ε) =
        (w, Circle.exp (θ₀ (c i v) + ε * l i j (v, t))) := by
      rw [Homeomorph.symm_apply_eq, hK, ← hu, ← Circle.exp_intCast_mul, ← Circle.exp_add]
      congr 2
      linear_combination ε * hAA + (A j (w, θ₀ (c i v) + ε * l i j (v, t))) * hε2
    rw [hv, hw', ((hl i j).2.2.2 v w hw.symm).2.2.2, hσ, ← hθb, ← Circle.exp_add]

end Manifold
