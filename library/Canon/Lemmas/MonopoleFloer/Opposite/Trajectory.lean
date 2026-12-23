/-
The trajectories of monopole Floer theory run backwards.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Flow
import Canon.MonopoleFloer.Count

/-!
# Trajectories and the opposite orientation

For opposite data the flow on the blow-up runs backwards.  So the critical classes correspond to
each other, with boundary stable and boundary unstable ones exchanged, and the trajectories from `a`
to `b` are those from `b` to `a` run backwards, with the same regularity and dimension.

## Main definitions

* `MonopoleFloer.reversePath`, `MonopoleFloer.reverseTangent`: paths of points and of variations run
  backwards.
* `MonopoleFloer.AreOpposite.classEquiv`: the correspondence of critical classes.

## Main results

* `MonopoleFloer.AreOpposite.isTrajectory`: trajectories.
* `MonopoleFloer.AreOpposite.isAdmissiblePerturbation`: regular perturbations.
* `MonopoleFloer.AreOpposite.parity_rigidTrajectories`,
  `MonopoleFloer.AreOpposite.parity_rigidReducibleTrajectories`: the counts of trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace MonopoleFloer

section Turn

variable {Y : Type*}

/-- The path of points run backwards, read in the opposite frame. -/
def reversePath (γ : ℝ → BlownUp Y) (t : ℝ) : BlownUp Y := oppositePoint (γ (-t))

/-- The path of variations run backwards, read in the opposite frame. -/
def reverseTangent (v : ℝ → Tangent Y) (t : ℝ) : Tangent Y := oppositeTangent (v (-t))

/-- A path run backwards twice. -/
@[simp]
theorem reversePath_reversePath (γ : ℝ → BlownUp Y) : reversePath (reversePath γ) = γ := by
  funext t
  simp [reversePath]

/-- A path is determined by the one run backwards. -/
theorem reversePath_injective : Function.Injective (reversePath (Y := Y)) :=
  Function.LeftInverse.injective reversePath_reversePath

/-- A path of variations run backwards twice. -/
@[simp]
theorem reverseTangent_reverseTangent (v : ℝ → Tangent Y) :
    reverseTangent (reverseTangent v) = v := by
  funext t
  simp [reverseTangent]

/-- Variations inside the boundary. -/
theorem reverseTangent_mem {v : ℝ → Tangent Y} (hv : v ∈ boundaryVariations) :
    reverseTangent v ∈ boundaryVariations := fun t => hv (-t)

/-- The derivative in time of a path run backwards. -/
theorem tangentTimeDeriv_reverseTangent (v : ℝ → Tangent Y) (t : ℝ) :
    tangentTimeDeriv (reverseTangent v) t = -oppositeTangent (tangentTimeDeriv v (-t)) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · show deriv (fun s => -(v (-s)).1 y k) t = - -deriv (fun s => (v s).1 y k) (-t)
    rw [deriv.fun_neg, deriv_comp_neg fun s => (v s).1 y k]
  · exact deriv_comp_neg (fun s => (v s).2.1) t
  · exact deriv_comp_neg (fun s => (v s).2.2 y) t

end Turn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Smooth paths stay smooth. -/
theorem IsSmoothTangentPath.reverseTangent [IsManifold (𝓡 3) ∞ Y] {v : ℝ → Tangent Y}
    (hv : IsSmoothTangentPath v) : IsSmoothTangentPath (reverseTangent v) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact ⟨⟨(hv.1.1.comp h1).neg, hv.1.2.comp h1⟩, hv.2.comp contDiff_neg⟩

variable {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {q q' : Field Y → Field Y}

/-- Iterated derivatives of the opposite function. -/
theorem iteratedFrameDeriv_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : List (Fin 3)) (f : Y → V) :
    iteratedFrameDeriv e w (-f) = -iteratedFrameDeriv e w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext y
    show frameDeriv e i (iteratedFrameDeriv e w (-f)) y =
      -frameDeriv e i (iteratedFrameDeriv e w f) y
    rw [ih, frameDeriv, mfderiv_neg]
    rfl

namespace AreOpposite

variable (h : AreOpposite e e' u u' q q')
include h

/-- Iterated derivatives along the frames. -/
theorem iteratedFrameDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : List (Fin 3)) (f : Y → V) : MonopoleFloer.iteratedFrameDeriv e' w f =
      (-1 : ℝ) ^ w.length • MonopoleFloer.iteratedFrameDeriv e w f := by
  induction w with
  | nil => exact (one_smul ℝ f).symm
  | cons i w ih =>
    funext y
    show Manifold.frameDeriv e' i (MonopoleFloer.iteratedFrameDeriv e' w f) y =
      (-1 : ℝ) ^ (w.length + 1) • Manifold.frameDeriv e i (MonopoleFloer.iteratedFrameDeriv e w f) y
    rw [ih, h.frameDeriv]
    rcases neg_one_pow_eq_or ℝ w.length with h1 | h1
    · rw [pow_succ, h1, one_smul, one_mul, neg_one_smul]
    · rw [pow_succ, h1, Manifold.frameDeriv, neg_one_smul, mfderiv_neg, neg_one_mul, neg_neg,
        one_smul]
      exact neg_neg _

/-- Smooth limits along the opposite frame. -/
theorem tendsSmoothly {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l l' : Filter ℝ}
    (hl : Tendsto Neg.neg l' l) {f : ℝ → Y → V} {g : Y → V} (hf : TendsSmoothly e l f g) :
    TendsSmoothly e' l' (fun t => f (-t)) g := fun w ε hε => by
  filter_upwards [hl.eventually (hf w ε hε)] with t ht x
  have h1 := ht x
  rw [h.iteratedFrameDeriv, h.iteratedFrameDeriv, Pi.smul_apply, Pi.smul_apply, ← smul_sub,
    norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact h1

/-- Limits of points. -/
theorem tendsToPoint {l l' : Filter ℝ} (hl : Tendsto Neg.neg l' l) {γ : ℝ → BlownUp Y}
    {c : BlownUp Y} (hc : TendsToPoint e l γ c) :
    TendsToPoint e' l' (reversePath γ) (oppositePoint c) := by
  refine ⟨fun w ε hε => ?_, hc.2.1.comp hl, h.tendsSmoothly hl hc.2.2⟩
  filter_upwards [h.tendsSmoothly hl hc.1 w ε hε] with t ht x
  have h1 := ht x
  show ‖MonopoleFloer.iteratedFrameDeriv e' w (-(γ (-t)).form) x -
    MonopoleFloer.iteratedFrameDeriv e' w (-c.form) x‖ < ε
  rwa [iteratedFrameDeriv_neg, iteratedFrameDeriv_neg, Pi.neg_apply, Pi.neg_apply, ← neg_sub',
    norm_neg]

/-- Limits of variations. -/
theorem tendsToTangent {l l' : Filter ℝ} (hl : Tendsto Neg.neg l' l) {v : ℝ → Tangent Y}
    {w : Tangent Y} (hw : TendsToTangent e l v w) :
    TendsToTangent e' l' (MonopoleFloer.reverseTangent v) (oppositeTangent w) := by
  refine ⟨fun k ε hε => ?_, hw.2.1.comp hl, h.tendsSmoothly hl hw.2.2⟩
  filter_upwards [h.tendsSmoothly hl hw.1 k ε hε] with t ht x
  have h1 := ht x
  show ‖MonopoleFloer.iteratedFrameDeriv e' k (-(v (-t)).1) x -
    MonopoleFloer.iteratedFrameDeriv e' k (-w.1) x‖ < ε
  rwa [iteratedFrameDeriv_neg, iteratedFrameDeriv_neg, Pi.neg_apply, Pi.neg_apply, ← neg_sub',
    norm_neg]

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)

/-- The class of a critical point read in the opposite frame. -/
def classMap (a : CriticalClass he u q) : CriticalClass he' u' q' :=
  Quot.map (fun c => ⟨oppositePoint c.1, h.isCriticalPoint he he' c.2⟩)
    (fun c c' ⟨g, hg, hc⟩ => ⟨g, hg, by rw [h.gauge he he', ← hc]⟩) a

/-- Reading a class in the opposite frame twice changes nothing. -/
theorem classMap_classMap (a : CriticalClass he u q) :
    h.symm.classMap he' he (h.classMap he he' a) = a := by
  obtain ⟨c, rfl⟩ := Quot.exists_rep a
  exact congrArg (Quot.mk _) (Subtype.ext (oppositePoint_oppositePoint c.1))

/-- The critical classes for opposite data correspond to each other. -/
@[simps]
def classEquiv : CriticalClass he u q ≃ CriticalClass he' u' q' where
  toFun := h.classMap he he'
  invFun := h.symm.classMap he' he
  left_inv := h.classMap_classMap he he'
  right_inv := h.symm.classMap_classMap he' he

/-- Representatives of corresponding classes. -/
theorem isRepresentedBy {a : CriticalClass he u q} {c : BlownUp Y}
    (hc : a.IsRepresentedBy he u q c) :
    (h.classMap he he' a).IsRepresentedBy he' u' q' (oppositePoint c) := by
  obtain ⟨hc, rfl⟩ := hc
  exact ⟨h.isCriticalPoint he he' hc, rfl⟩

/-- Irreducible classes correspond to irreducible ones. -/
theorem mem_irreducibleClasses {a : CriticalClass he u q} (ha : a ∈ irreducibleClasses he u q) :
    h.classMap he he' a ∈ irreducibleClasses he' u' q' := by
  obtain ⟨c, hc, hr⟩ := ha
  exact ⟨_, h.isRepresentedBy he he' hc, hr⟩

/-- Boundary stable classes correspond to boundary unstable ones. -/
theorem mem_unstableClasses {a : CriticalClass he u q} (ha : a ∈ stableClasses he u q) :
    h.classMap he he' a ∈ unstableClasses he' u' q' := by
  obtain ⟨c, hc, hr, hs⟩ := ha
  exact ⟨_, h.isRepresentedBy he he' hc, hr, by rw [h.rate he he']; exact neg_neg_of_pos hs⟩

/-- Boundary unstable classes correspond to boundary stable ones. -/
theorem mem_stableClasses {a : CriticalClass he u q} (ha : a ∈ unstableClasses he u q) :
    h.classMap he he' a ∈ stableClasses he' u' q' := by
  obtain ⟨c, hc, hr, hs⟩ := ha
  exact ⟨_, h.isRepresentedBy he he' hc, hr, by rw [h.rate he he']; exact neg_pos_of_neg hs⟩

/-- **Trajectories** run backwards. -/
theorem isTrajectory {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) :
    IsTrajectory he' u' q' (h.classMap he he' b) (h.classMap he he' a) (reversePath γ) := by
  obtain ⟨h1, h2, h3, ⟨c, hc, hcγ⟩, d, hd, hdγ⟩ := hγ
  refine ⟨h1.reverseTangent, fun t => h.isConfiguration he (h2 _), fun t => ?_,
    ⟨_, h.isRepresentedBy he he' hd, h.tendsToPoint tendsto_neg_atBot_atTop hdγ⟩,
    _, h.isRepresentedBy he he' hc, h.tendsToPoint tendsto_neg_atTop_atBot hcγ⟩
  have h4 := tangentTimeDeriv_reverseTangent (coordinates γ) t
  rw [h3] at h4
  refine h4.trans ?_
  rw [reversePath, h.blownGradient he he', neg_neg]
  exact Prod.ext (neg_neg _) (neg_neg _)

/-- The linearised flow equation. -/
theorem linearisedFlow (γ : ℝ → BlownUp Y) (v : ℝ → Tangent Y) (t : ℝ) :
    MonopoleFloer.linearisedFlow he' u' q' (reversePath γ) (MonopoleFloer.reverseTangent v) t =
      -oppositeTangent (MonopoleFloer.linearisedFlow he u q γ v (-t)) := by
  have h1 := h.hessian he he' (γ (-t)) (v (-t))
  rw [MonopoleFloer.linearisedFlow, tangentTimeDeriv_reverseTangent]
  refine (congrArg _ h1).trans ?_
  rw [← neg_add]
  exact congrArg Neg.neg (Prod.ext (neg_add _ _).symm rfl)

include he in
/-- Variations along a path. -/
theorem isTangentAlong {γ : ℝ → BlownUp Y} {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v) :
    IsTangentAlong e' (reversePath γ) (MonopoleFloer.reverseTangent v) :=
  ⟨hv.1.reverseTangent, fun _ => h.isTangent he (hv.2 _)⟩

/-- Decaying variations. -/
theorem isDecaying {γ : ℝ → BlownUp Y} {v : ℝ → Tangent Y} (hv : IsDecaying he u γ v) :
    IsDecaying he' u' (reversePath γ) (MonopoleFloer.reverseTangent v) := by
  obtain ⟨h1, ⟨c, w, hc, hw, hv⟩, d, z, hd, hz, hv'⟩ := hv
  exact ⟨h.isTangentAlong he h1,
    ⟨_, _, h.tendsToPoint tendsto_neg_atBot_atTop hd, h.isOrbitTangent he he' hz,
      h.tendsToTangent tendsto_neg_atBot_atTop hv'⟩,
    _, _, h.tendsToPoint tendsto_neg_atTop_atBot hc, h.isOrbitTangent he he' hw,
      h.tendsToTangent tendsto_neg_atTop_atBot hv⟩

/-- Solutions of the linearised flow equation. -/
theorem linearisedFlow_eq_zero {γ : ℝ → BlownUp Y} {v : ℝ → Tangent Y}
    (hv : MonopoleFloer.linearisedFlow he u q γ v = 0) :
    MonopoleFloer.linearisedFlow he' u' q' (reversePath γ) (MonopoleFloer.reverseTangent v) =
      0 := by
  funext t
  rw [h.linearisedFlow he he', hv]
  exact Prod.ext (by simp [oppositeTangent]) (by simp [oppositeTangent])

/-- **The dimension** of moduli spaces. -/
theorem hasDimensionWithin {T : Set (ℝ → Tangent Y)}
    (hT : ∀ v ∈ T, MonopoleFloer.reverseTangent v ∈ T) {γ : ℝ → BlownUp Y} {n : ℕ}
    (hn : HasDimensionWithin he u q T γ n) :
    HasDimensionWithin he' u' q' T (reversePath γ) n := by
  obtain ⟨v, hv, hw⟩ := hn
  refine ⟨fun i => MonopoleFloer.reverseTangent (v i), fun i => ⟨hT _ (hv i).1,
    h.isDecaying he he' (hv i).2.1, h.linearisedFlow_eq_zero he he' (hv i).2.2⟩,
    fun w hwT hwd hwf => ?_⟩
  have h1 := h.symm.isDecaying he' he hwd
  have h2 := h.symm.linearisedFlow_eq_zero he' he hwf
  rw [reversePath_reversePath] at h1 h2
  let L : Tangent Y →ₗ[ℝ] Tangent Y :=
    { toFun := oppositeTangent
      map_add' := fun v w => Prod.ext (neg_add v.1 w.1) rfl
      map_smul' := fun c v => Prod.ext (smul_neg c v.1).symm rfl }
  have hL (x : Fin n → ℝ) (f : Y → ℝ) (t : ℝ) :
      ∑ i, x i • MonopoleFloer.reverseTangent (v i) t +
        MonopoleFloer.gaugeDirection he' u' (reversePath γ t) f =
      oppositeTangent (∑ i, x i • v i (-t) + MonopoleFloer.gaugeDirection he u (γ (-t)) f) := by
    rw [reversePath, h.gaugeDirection he he']
    show ∑ i, x i • L (v i (-t)) + L _ = L _
    rw [map_add, map_sum]
    simp only [map_smul]
  have h3 (x : Fin n → ℝ) (f : Y → ℝ) :
      (∀ t, MonopoleFloer.reverseTangent w t =
        ∑ i, x i • v i t + MonopoleFloer.gaugeDirection he u (γ t) f) ↔
      ∀ t, w t = ∑ i, x i • MonopoleFloer.reverseTangent (v i) t +
        MonopoleFloer.gaugeDirection he' u' (reversePath γ t) f := by
    refine ⟨fun hx t => ?_, fun hx t => ?_⟩
    · rw [hL, ← hx, MonopoleFloer.reverseTangent, neg_neg, oppositeTangent_oppositeTangent]
    · rw [MonopoleFloer.reverseTangent, hx, hL, neg_neg, oppositeTangent_oppositeTangent]
  simpa only [h3] using hw _ (hT _ hwT) h1 h2

/-- **Regular trajectories.** -/
theorem isRegularWithin {T : Set (ℝ → Tangent Y)}
    (hT : ∀ v ∈ T, MonopoleFloer.reverseTangent v ∈ T) (hT' : ∀ v ∈ T, -v ∈ T)
    {γ : ℝ → BlownUp Y} (hr : IsRegularWithin he u q T γ) :
    IsRegularWithin he' u' q' T (reversePath γ) := by
  intro w hwT hwt ⟨R, hR⟩
  have h1 := h.symm.isTangentAlong he' hwt
  rw [reversePath_reversePath] at h1
  have h2 : IsTangentAlong e γ (-MonopoleFloer.reverseTangent w) := by
    refine ⟨⟨⟨h1.1.1.1.neg, h1.1.1.2.neg⟩, h1.1.2.neg⟩, fun t => ⟨⟨(h1.2 t).1.1.neg,
      (h1.2 t).1.2.neg⟩, ?_⟩⟩
    have h3 := (h1.2 t).2
    simp only [Pi.neg_apply, Prod.snd_neg, inner_neg_right, integral_neg, neg_eq_zero]
    exact h3
  obtain ⟨v, hvT, hv, hvw⟩ := hr _ (hT' _ (hT _ hwT)) h2 ⟨R, fun t ht => by
    rw [Pi.neg_apply, MonopoleFloer.reverseTangent, hR (-t) (by rwa [abs_neg])]
    simp [oppositeTangent]⟩
  refine ⟨_, hT _ hvT, h.isDecaying he he' hv, funext fun t => ?_⟩
  rw [h.linearisedFlow he he', hvw, Pi.neg_apply, MonopoleFloer.reverseTangent, neg_neg]
  simp [oppositeTangent]

/-- Regular points of moduli spaces. -/
theorem isRegularAt {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hr : IsRegularAt he u q a b γ) :
    IsRegularAt he' u' q' (h.classMap he he' b) (h.classMap he he' a) (reversePath γ) := by
  refine ⟨fun hab => h.isRegularWithin he he' (fun _ => reverseTangent_mem)
    (fun v hv t => neg_eq_zero.2 (hv t)) (hr.1 ?_), fun hab => h.isRegularWithin he he'
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (hr.2 fun hab' => hab
        ⟨h.mem_stableClasses he he' hab'.2, h.mem_unstableClasses he he' hab'.1⟩)⟩
  have h1 := h.symm.mem_stableClasses he' he hab.2
  have h2 := h.symm.mem_unstableClasses he' he hab.1
  rw [h.classMap_classMap] at h1 h2
  exact ⟨h1, h2⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Flat connections. -/
theorem hasFlatConnection (hf : HasFlatConnection he u) : HasFlatConnection he' u' := by
  obtain ⟨a, ha, hf⟩ := hf
  exact ⟨-a, ha.neg, (h.starCurvature he he' a).trans hf⟩

/-- **Regular perturbations.** -/
theorem isAdmissiblePerturbation (hq : IsAdmissiblePerturbation he u q) :
    IsAdmissiblePerturbation he' u' q' := by
  refine ⟨fun c hc => ?_, fun a b γ hγ => ?_, fun hf c hc hr => ?_⟩
  · have h1 := h.isNondegenerate he he' (hq.1 _ (h.symm.isCriticalPoint he' he hc))
    rwa [oppositePoint_oppositePoint] at h1
  · have h1 := h.isRegularAt he he' (hq.2.1 _ _ _ (h.symm.isTrajectory he' he hγ))
    rwa [reversePath_reversePath, h.symm.classMap_classMap he' he,
      h.symm.classMap_classMap he' he] at h1
  · exact hq.2.2 (fun hf' => hf (h.hasFlatConnection he he' hf')) _
      (h.symm.isCriticalPoint he' he hc) hr

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Paths which are constant up to gauge. -/
theorem isConstantModuloGauge {γ : ℝ → BlownUp Y} (hγ : IsConstantModuloGauge (e := e) he u γ) :
    IsConstantModuloGauge (e := e') he' u' (reversePath γ) := fun t => by
  obtain ⟨g, hg, h1⟩ := hγ (-t)
  exact ⟨g, hg, by rw [reversePath, reversePath, neg_zero, h1, h.gauge he he']⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Classes of paths. -/
theorem reversePath_mem_unparametrisedOrbit {γ γ' : ℝ → BlownUp Y}
    (hγ : γ' ∈ unparametrisedOrbit he u γ) :
    reversePath γ' ∈ unparametrisedOrbit he' u' (reversePath γ) := by
  obtain ⟨s, g, hg, rfl⟩ := hγ
  refine ⟨-s, g, hg, funext fun t => ?_⟩
  show oppositePoint ((γ (-t + s)).gauge he u g) = (oppositePoint (γ (-(t + -s)))).gauge he' u' g
  rw [h.gauge he he', neg_add, neg_neg]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The class of a path run backwards. -/
theorem unparametrisedOrbit (γ : ℝ → BlownUp Y) :
    MonopoleFloer.unparametrisedOrbit he' u' (reversePath γ) =
      reversePath '' MonopoleFloer.unparametrisedOrbit he u γ := by
  refine Subset.antisymm (fun γ' hγ' => ⟨_, ?_, reversePath_reversePath γ'⟩) ?_
  · have h1 := h.symm.reversePath_mem_unparametrisedOrbit he' he hγ'
    rwa [reversePath_reversePath] at h1
  · rintro _ ⟨γ', hγ', rfl⟩
    exact h.reversePath_mem_unparametrisedOrbit he he' hγ'

/-- Rigid trajectories run backwards. -/
theorem image_mem_rigidTrajectories {a b : CriticalClass he u q} {P : Set (ℝ → BlownUp Y)}
    (hP : P ∈ rigidTrajectories he u q a b) :
    reversePath '' P ∈ rigidTrajectories he' u' q' (h.classMap he he' b) (h.classMap he he' a) := by
  obtain ⟨γ, h1, h2, h3, rfl⟩ := hP
  refine ⟨reversePath γ, h.isTrajectory he he' h1, fun h4 => h2 ?_,
    h.hasDimensionWithin he he' (fun _ _ => mem_univ _) h3, (h.unparametrisedOrbit he he' γ).symm⟩
  have h5 := h.symm.isConstantModuloGauge he' he h4
  rwa [reversePath_reversePath] at h5

/-- Rigid reducible trajectories run backwards. -/
theorem image_mem_rigidReducibleTrajectories {a b : CriticalClass he u q}
    {P : Set (ℝ → BlownUp Y)} (hP : P ∈ rigidReducibleTrajectories he u q a b) :
    reversePath '' P ∈
      rigidReducibleTrajectories he' u' q' (h.classMap he he' b) (h.classMap he he' a) := by
  obtain ⟨γ, h1, h2, hr, h3, rfl⟩ := hP
  refine ⟨reversePath γ, h.isTrajectory he he' h1, fun h4 => h2 ?_, fun t => hr (-t),
    h.hasDimensionWithin he he' (fun _ => reverseTangent_mem) h3,
    (h.unparametrisedOrbit he he' γ).symm⟩
  have h5 := h.symm.isConstantModuloGauge he' he h4
  rwa [reversePath_reversePath] at h5

/-- **The number of rigid trajectories** does not change when they run backwards. -/
theorem parity_rigidTrajectories (a b : CriticalClass he u q) :
    parity (rigidTrajectories he' u' q' (h.classMap he he' b) (h.classMap he he' a)) =
      parity (rigidTrajectories he u q a b) := by
  refine congrArg Nat.cast (Set.ncard_congr (fun P _ => reversePath '' P) (fun P hP => ?_)
    (fun P Q _ _ hPQ => image_injective.2 reversePath_injective hPQ)
    fun P hP => ⟨_, h.image_mem_rigidTrajectories he he' hP, by simp [image_image]⟩)
  have h1 := h.symm.image_mem_rigidTrajectories he' he hP
  rwa [h.classMap_classMap, h.classMap_classMap] at h1

/-- **The number of rigid reducible trajectories** does not change when they run backwards. -/
theorem parity_rigidReducibleTrajectories (a b : CriticalClass he u q) :
    parity (rigidReducibleTrajectories he' u' q' (h.classMap he he' b) (h.classMap he he' a)) =
      parity (rigidReducibleTrajectories he u q a b) := by
  refine congrArg Nat.cast (Set.ncard_congr (fun P _ => reversePath '' P) (fun P hP => ?_)
    (fun P Q _ _ hPQ => image_injective.2 reversePath_injective hPQ)
    fun P hP => ⟨_, h.image_mem_rigidReducibleTrajectories he he' hP, by simp [image_image]⟩)
  have h1 := h.symm.image_mem_rigidReducibleTrajectories he' he hP
  rwa [h.classMap_classMap, h.classMap_classMap] at h1

end AreOpposite

end MonopoleFloer
