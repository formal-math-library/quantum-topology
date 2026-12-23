/-
The trajectories of monopole Floer theory for two fields which give the same spin-c structure.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Gauge
import Canon.Lemmas.MonopoleFloer.Conjugate.Flow

/-!
# Trajectories for conjugate data

Right multiplication of the spinors carries the critical classes and the trajectories for one field
to those for a conjugate field, with the same regularity and dimension.

## Main definition

* `MonopoleFloer.AreConjugate.classEquiv`: the correspondence of critical classes.

## Main results

* `MonopoleFloer.AreConjugate.isTrajectory`: trajectories.
* `MonopoleFloer.AreConjugate.isAdmissiblePerturbation`: regular perturbations.
* `MonopoleFloer.AreConjugate.image_mem_rigidTrajectories`,
  `MonopoleFloer.AreConjugate.image_mem_cutTrajectories`: the trajectories which are counted.
-/

open Filter Manifold MeasureTheory Quaternion FurtherProofs.MonopoleKnot SeibergWitten Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace MonopoleFloer

section Linear

variable {Y : Type*} {g : Y → ℍ[ℝ]}

/-- Conjugate variations add up. -/
theorem conjugateTangent_add (v w : Tangent Y) :
    conjugateTangent g (v + w) = conjugateTangent g v + conjugateTangent g w :=
  Prod.ext rfl (Prod.ext rfl (funext fun y => add_mul (v.2.2 y) (w.2.2 y) (g y)))

/-- Conjugates of multiples. -/
theorem conjugateTangent_smul (s : ℝ) (v : Tangent Y) :
    conjugateTangent g (s • v) = s • conjugateTangent g v :=
  Prod.ext rfl (Prod.ext rfl (funext fun y => smul_mul_assoc s (v.2.2 y) (g y)))

/-- The conjugate of the variation zero. -/
theorem conjugateTangent_zero : conjugateTangent g 0 = 0 :=
  Prod.ext rfl (Prod.ext rfl (funext fun y => zero_mul (g y)))

/-- The derivative in time of conjugate variations. -/
theorem tangentTimeDeriv_conjugateTangent (hg : ∀ y, normSq (g y) = 1) (v : ℝ → Tangent Y) (t : ℝ) :
    tangentTimeDeriv (conjugateTangent g ∘ v) t = conjugateTangent g (tangentTimeDeriv v t) :=
  Prod.ext rfl (Prod.ext rfl (funext fun y => deriv_mul_right_of_normSq_eq_one (hg y) _ t))

end Linear

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {g : Y → ℍ[ℝ]}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {q q' : Field Y → Field Y} {c : BlownUp Y}
  {γ : ℝ → BlownUp Y} {v : ℝ → Tangent Y} {l : Filter ℝ}

/-- The velocity of the conjugate path. -/
theorem tangentTimeDeriv_conjugatePoint (hg : ∀ y, normSq (g y) = 1) (γ : ℝ → BlownUp Y) (t : ℝ) :
    tangentTimeDeriv (coordinates (conjugatePoint he g u ∘ γ)) t =
      conjugateTangent g (tangentTimeDeriv (coordinates γ) t) :=
  Prod.ext (funext fun _ => funext fun _ => deriv_add_const _)
    (Prod.ext rfl (funext fun y => deriv_mul_right_of_normSq_eq_one (hg y) _ t))

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Conjugates of smooth paths of variations. -/
theorem IsSmoothTangentPath.conjugateTangent (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hv : IsSmoothTangentPath v) : IsSmoothTangentPath (conjugateTangent g ∘ v) :=
  ⟨hv.1.conjugateVariation hg, hv.2⟩

/-- Right multiplication by a smooth function preserves smooth limits. -/
theorem TendsSmoothly.mul_right [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3)
      (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    {f : ℝ → Y → ℍ[ℝ]} {f₀ : Y → ℍ[ℝ]} (hf : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f t))
    (hf₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f₀) (h : TendsSmoothly e l f f₀) :
    TendsSmoothly e l (fun t y => f t y * g y) fun y => f₀ y * g y :=
  tendsSmoothly_clm_apply he hf hf₀ ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp hg) h

namespace AreConjugate

variable (h : AreConjugate he g u u' q q')
include h

/-- **Limits of conjugate points.** -/
theorem tendsToPoint [CompactSpace Y] (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))
    (hc : IsSmoothField (c.form, c.spinor)) (hl : TendsToPoint e l γ c) :
    TendsToPoint e l (conjugatePoint he g u ∘ γ) (conjugatePoint he g u c) := by
  have h1 := contMDiff_conjugationForm h.contMDiff_direction h.contMDiff
  exact ⟨tendsSmoothly_add he (fun t => (hγ t).1) (fun _ => h1) hc.1 h1 hl.1
    fun w ε hε => .of_forall fun t y => by simpa using hε, hl.2.1,
    hl.2.2.mul_right he h.contMDiff (fun t => (hγ t).2) hc.2⟩

/-- Limits of conjugate variations. -/
theorem tendsToTangent [CompactSpace Y] {w : Tangent Y}
    (hv : ∀ t, IsSmoothField ((v t).1, (v t).2.2)) (hw : IsSmoothField (w.1, w.2.2))
    (hl : TendsToTangent e l v w) :
    TendsToTangent e l (conjugateTangent g ∘ v) (conjugateTangent g w) :=
  ⟨hl.1, hl.2.1, hl.2.2.mul_right he h.contMDiff (fun t => (hv t).2) hw.2⟩

/-- Paths which are constant up to gauge. -/
theorem isConstantModuloGauge (hγ : IsConstantModuloGauge (e := e) he u γ) :
    IsConstantModuloGauge (e := e) he u' (conjugatePoint he g u ∘ γ) := fun t => by
  obtain ⟨θ, hθ, h1⟩ := hγ t
  exact ⟨θ, hθ, by rw [Function.comp_apply, Function.comp_apply, h1, h.gauge]⟩

/-- The conjugate path, carried back. -/
theorem conjugatePoint_comp_conjugatePoint (γ : ℝ → BlownUp Y) :
    conjugatePoint he (fun y => star (g y)) u' ∘ conjugatePoint he g u ∘ γ = γ :=
  funext fun t => h.conjugatePoint_conjugatePoint (γ t)

/-- The conjugate path of variations, carried back. -/
theorem conjugateTangent_comp_conjugateTangent (v : ℝ → Tangent Y) :
    conjugateTangent (fun y => star (g y)) ∘ conjugateTangent g ∘ v = v :=
  funext fun t => conjugateTangent_star h.normSq_eq_one (v t)

/-- Conjugate paths are equal for equal paths only. -/
theorem injective_conjugatePoint_comp :
    Function.Injective fun γ : ℝ → BlownUp Y => conjugatePoint he g u ∘ γ :=
  Function.LeftInverse.injective (g := fun γ => conjugatePoint he (fun y => star (g y)) u' ∘ γ)
    h.conjugatePoint_comp_conjugatePoint

/-- The orbit of the conjugate path. -/
theorem gaugeOrbit (γ : ℝ → BlownUp Y) :
    MonopoleFloer.gaugeOrbit (e := e) he u' (conjugatePoint he g u ∘ γ) =
      (conjugatePoint he g u ∘ ·) '' MonopoleFloer.gaugeOrbit (e := e) he u γ := by
  ext δ
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨_, ⟨θ, hθ, rfl⟩, funext fun t => (h.gauge θ (γ t)).symm⟩
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨θ, hθ, funext fun t => (h.gauge θ (γ t)).symm⟩

/-- The orbit of the conjugate path, with the translations of time. -/
theorem unparametrisedOrbit (γ : ℝ → BlownUp Y) :
    MonopoleFloer.unparametrisedOrbit he u' (conjugatePoint he g u ∘ γ) =
      (conjugatePoint he g u ∘ ·) '' MonopoleFloer.unparametrisedOrbit he u γ := by
  ext δ
  have h1 (s : ℝ) := h.gaugeOrbit fun t => γ (t + s)
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨δ, hδ, rfl⟩ := (h1 s).subset hs
    exact ⟨δ, ⟨s, hδ⟩, rfl⟩
  · rintro ⟨δ, ⟨s, hs⟩, rfl⟩
    exact ⟨s, (h1 s).superset ⟨δ, hs, rfl⟩⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The class of the conjugate critical points. -/
def classMap (a : CriticalClass he u q) : CriticalClass he u' q' :=
  Quot.map (fun c => ⟨conjugatePoint he g u c.1, h.isCriticalPoint c.2⟩)
    (fun c c' ⟨θ, hθ, hc⟩ => ⟨θ, hθ, by rw [h.gauge, ← hc]⟩) a

/-- The conjugate class, carried back. -/
theorem classMap_classMap (a : CriticalClass he u q) : h.symm.classMap (h.classMap a) = a := by
  obtain ⟨c, rfl⟩ := Quot.exists_rep a
  exact congrArg (Quot.mk _) (Subtype.ext (h.conjugatePoint_conjugatePoint c.1))

/-- A class, carried back and forth. -/
theorem classMap_symm_classMap (a : CriticalClass he u' q') :
    h.classMap (h.symm.classMap a) = a := by
  simpa only [star_star] using h.symm.classMap_classMap a

/-- The critical classes for conjugate data correspond to each other. -/
@[simps]
def classEquiv : CriticalClass he u q ≃ CriticalClass he u' q' where
  toFun := h.classMap
  invFun := h.symm.classMap
  left_inv := h.classMap_classMap
  right_inv := h.classMap_symm_classMap

/-- Representatives of corresponding classes. -/
theorem isRepresentedBy {a : CriticalClass he u q} (hc : a.IsRepresentedBy he u q c) :
    (h.classMap a).IsRepresentedBy he u' q' (conjugatePoint he g u c) := by
  obtain ⟨hc, rfl⟩ := hc
  exact ⟨h.isCriticalPoint hc, rfl⟩

/-- Boundary stable classes. -/
theorem mem_stableClasses {a : CriticalClass he u q} (ha : a ∈ stableClasses he u q) :
    h.classMap a ∈ stableClasses he u' q' := by
  obtain ⟨c, hc, hr, hs⟩ := ha
  exact ⟨_, h.isRepresentedBy hc, hr, by rwa [h.rate hc.1.1.1]⟩

/-- Boundary unstable classes. -/
theorem mem_unstableClasses {a : CriticalClass he u q} (ha : a ∈ unstableClasses he u q) :
    h.classMap a ∈ unstableClasses he u' q' := by
  obtain ⟨c, hc, hr, hs⟩ := ha
  exact ⟨_, h.isRepresentedBy hc, hr, by rwa [h.rate hc.1.1.1]⟩

/-- Variations along a path. -/
theorem isTangentAlong (hv : IsTangentAlong e γ v) :
    IsTangentAlong e (conjugatePoint he g u ∘ γ) (conjugateTangent g ∘ v) :=
  ⟨hv.1.conjugateTangent h.contMDiff, fun t => h.isTangent (hv.2 t)⟩

/-- The linearised flow equation. -/
theorem linearisedFlow (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))
    (hv : ∀ t, IsSmoothField ((v t).1, (v t).2.2)) :
    MonopoleFloer.linearisedFlow he u' q' (conjugatePoint he g u ∘ γ) (conjugateTangent g ∘ v) =
      conjugateTangent g ∘ MonopoleFloer.linearisedFlow he u q γ v := by
  funext t
  exact (congrArg₂ (· + ·) (tangentTimeDeriv_conjugateTangent h.normSq_eq_one v t)
    (h.hessian (hγ t) (hv t))).trans (conjugateTangent_add _ _).symm

variable [CompactSpace Y] {a b : CriticalClass he u q}

/-- **Trajectories.** -/
theorem isTrajectory (hγ : IsTrajectory he u q a b γ) :
    IsTrajectory he u' q' (h.classMap a) (h.classMap b) (conjugatePoint he g u ∘ γ) := by
  obtain ⟨h1, h2, h3, ⟨c, hc, hcγ⟩, d, hd, hdγ⟩ := hγ
  refine ⟨⟨h1.1.conjugateField h.contMDiff_direction h.contMDiff, h1.2⟩,
    fun t => h.isConfiguration (h2 t), fun t => ?_,
    ⟨_, h.isRepresentedBy hc, h.tendsToPoint (fun t => (h2 t).1) hc.1.1.1 hcγ⟩,
    _, h.isRepresentedBy hd, h.tendsToPoint (fun t => (h2 t).1) hd.1.1.1 hdγ⟩
  rw [tangentTimeDeriv_conjugatePoint h.normSq_eq_one, h3, Function.comp_apply,
    h.blownGradient (h2 t).1, ← neg_one_smul ℝ, conjugateTangent_smul, neg_one_smul]

/-- Decaying variations. -/
theorem isDecaying (hγ : IsTrajectory he u q a b γ) (hv : IsDecaying he u γ v) :
    IsDecaying he u' (conjugatePoint he g u ∘ γ) (conjugateTangent g ∘ v) := by
  have hs (t : ℝ) := (hγ.2.1 t).1
  have key {l : Filter ℝ} [l.NeBot] {c₀ : BlownUp Y} (hc₀ : IsConfiguration e c₀)
      (h₀ : TendsToPoint e l γ c₀)
      (h1 : ∃ c w, TendsToPoint e l γ c ∧ IsOrbitTangent he u c w ∧ TendsToTangent e l v w) :
      ∃ c w, TendsToPoint e l (conjugatePoint he g u ∘ γ) c ∧ IsOrbitTangent he u' c w ∧
        TendsToTangent e l (conjugateTangent g ∘ v) w := by
    obtain ⟨c, w, h1, h2, h3⟩ := h1
    obtain rfl := h1.unique h₀
    refine ⟨_, _, h.tendsToPoint hs hc₀.1 h1, h.isOrbitTangent h2,
      h.tendsToTangent (fun t => (hv.1.2 t).1) ?_ h3⟩
    obtain ⟨f, hf, rfl⟩ := h2
    exact isSmoothField_gaugeDirection he h.contMDiff_direction hc₀.1 hf
  obtain ⟨c, hc, h1⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h2⟩ := hγ.2.2.2.2
  exact ⟨h.isTangentAlong hv.1, key hc.1.1 h1 hv.2.1, key hc'.1.1 h2 hv.2.2⟩

/-- **The dimension** of moduli spaces. -/
theorem hasDimensionWithin {T : Set (ℝ → Tangent Y)}
    (hT : ∀ k : Y → ℍ[ℝ], ∀ v ∈ T, conjugateTangent k ∘ v ∈ T) (hγ : IsTrajectory he u q a b γ)
    {n : ℕ} (hn : HasDimensionWithin he u q T γ n) :
    HasDimensionWithin he u' q' T (conjugatePoint he g u ∘ γ) n := by
  obtain ⟨v, hv, hw⟩ := hn
  have hγ' := h.isTrajectory hγ
  refine ⟨fun i => conjugateTangent g ∘ v i, fun i => ⟨hT _ _ (hv i).1, h.isDecaying hγ (hv i).2.1,
    ?_⟩, fun w hwT hwd hwf => ?_⟩
  · rw [h.linearisedFlow (fun t => (hγ.2.1 t).1) fun t => ((hv i).2.1.1.2 t).1, (hv i).2.2]
    exact funext fun t => conjugateTangent_zero
  · have h1 := h.symm.isDecaying hγ' hwd
    have h2 := h.symm.linearisedFlow (fun t => (hγ'.2.1 t).1) fun t => (hwd.1.2 t).1
    rw [h.conjugatePoint_comp_conjugatePoint] at h1 h2
    rw [hwf, show conjugateTangent (fun y => star (g y)) ∘ (0 : ℝ → Tangent Y) = 0 from
      funext fun t => conjugateTangent_zero] at h2
    let L : Tangent Y →ₗ[ℝ] Tangent Y := ⟨⟨conjugateTangent g, conjugateTangent_add⟩,
      conjugateTangent_smul⟩
    have hL (x : Fin n → ℝ) (f : Y → ℝ) (t : ℝ) :
        ∑ i, x i • conjugateTangent g (v i t) +
          MonopoleFloer.gaugeDirection he u' (conjugatePoint he g u (γ t)) f =
        conjugateTangent g (∑ i, x i • v i t + MonopoleFloer.gaugeDirection he u (γ t) f) := by
      rw [h.gaugeDirection]
      change ∑ i, x i • L (v i t) + L _ = L _
      rw [map_add, map_sum]
      simp only [map_smul]
    have h3 (x : Fin n → ℝ) (f : Y → ℝ) :
        (∀ t, (conjugateTangent (fun y => star (g y)) ∘ w) t =
          ∑ i, x i • v i t + MonopoleFloer.gaugeDirection he u (γ t) f) ↔
        ∀ t, w t = ∑ i, x i • (conjugateTangent g ∘ v i) t +
          MonopoleFloer.gaugeDirection he u' ((conjugatePoint he g u ∘ γ) t) f := by
      refine forall_congr' fun t => ?_
      refine Iff.trans ?_ (Eq.congr_right (hL x f t)).symm
      constructor
      · intro h4
        have h5 := conjugateTangent_star h.symm.normSq_eq_one (w t)
        simp only [star_star] at h5
        rw [← h5]
        exact congrArg _ h4
      · intro h4
        rw [Function.comp_apply, h4, conjugateTangent_star h.normSq_eq_one]
    simpa only [h3] using hw _ (hT _ _ hwT) h1 h2

/-- **Regular trajectories.** -/
theorem isRegularWithin {T : Set (ℝ → Tangent Y)}
    (hT : ∀ k : Y → ℍ[ℝ], ∀ v ∈ T, conjugateTangent k ∘ v ∈ T) (hγ : IsTrajectory he u q a b γ)
    (hr : IsRegularWithin he u q T γ) :
    IsRegularWithin he u' q' T (conjugatePoint he g u ∘ γ) := by
  intro w hwT hwt ⟨R, hR⟩
  have h1 := h.symm.isTangentAlong hwt
  rw [h.conjugatePoint_comp_conjugatePoint] at h1
  obtain ⟨v, hvT, hv, hvw⟩ := hr _ (hT _ _ hwT) h1 ⟨R, fun t ht => by
    rw [Function.comp_apply, hR t ht, conjugateTangent_zero]⟩
  refine ⟨_, hT _ _ hvT, h.isDecaying hγ hv, ?_⟩
  rw [h.linearisedFlow (fun t => (hγ.2.1 t).1) fun t => (hv.1.2 t).1, hvw]
  simpa only [star_star] using h.symm.conjugateTangent_comp_conjugateTangent w

/-- Regular points of moduli spaces. -/
theorem isRegularAt (hγ : IsTrajectory he u q a b γ) (hr : IsRegularAt he u q a b γ) :
    IsRegularAt he u' q' (h.classMap a) (h.classMap b) (conjugatePoint he g u ∘ γ) := by
  refine ⟨fun hab => h.isRegularWithin (fun k v hv t => hv t) hγ (hr.1 ?_),
    fun hab => h.isRegularWithin (fun _ _ _ => mem_univ _) hγ (hr.2 fun hab' => hab
      ⟨h.mem_stableClasses hab'.1, h.mem_unstableClasses hab'.2⟩)⟩
  have h1 := h.symm.mem_stableClasses hab.1
  have h2 := h.symm.mem_unstableClasses hab.2
  rw [h.classMap_classMap] at h1 h2
  exact ⟨h1, h2⟩

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- Flat connections. -/
theorem hasFlatConnection (hf : HasFlatConnection he u) : HasFlatConnection he u' := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨a + conjugationForm he u g, ha.add
    (contMDiff_conjugationForm h.contMDiff_direction h.contMDiff), funext fun y => ?_⟩
  exact (starCurvature_conjugateField (x := (a, 0)) h.contMDiff_direction h.field_ne_zero
    h.contMDiff h.normSq_eq_one h.imQ_direction (ha.mdifferentiableAt (by simp))).trans
      (congrFun hf y)

/-- **Regular perturbations.** -/
theorem isAdmissiblePerturbation (hq : IsAdmissiblePerturbation he u q) :
    IsAdmissiblePerturbation he u' q' := by
  have h0 (c : BlownUp Y) : conjugatePoint he g u
      (conjugatePoint he (fun y => star (g y)) u' c) = c := by
    simpa only [star_star] using h.symm.conjugatePoint_conjugatePoint c
  refine ⟨fun c hc => ?_, fun a b γ hγ => ?_, fun hf c hc hr => ?_⟩
  · exact h0 c ▸ h.isNondegenerate (hq.1 _ (h.symm.isCriticalPoint hc))
  · have h1 := h.isRegularAt (h.symm.isTrajectory hγ) (hq.2.1 _ _ _ (h.symm.isTrajectory hγ))
    rw [h.classMap_symm_classMap, h.classMap_symm_classMap] at h1
    exact (funext fun t => h0 (γ t) :
      conjugatePoint he g u ∘ conjugatePoint he (fun y => star (g y)) u' ∘ γ = γ) ▸ h1
  · exact hq.2.2 (fun hf' => hf (h.hasFlatConnection hf')) _ (h.symm.isCriticalPoint hc) hr

/-- **Rigid trajectories.** -/
theorem image_mem_rigidTrajectories {P : Set (ℝ → BlownUp Y)}
    (hP : P ∈ rigidTrajectories he u q a b) : (conjugatePoint he g u ∘ ·) '' P ∈
      rigidTrajectories he u' q' (h.classMap a) (h.classMap b) := by
  obtain ⟨γ, h1, h2, h3, rfl⟩ := hP
  refine ⟨_, h.isTrajectory h1, fun h4 => h2 ?_,
    h.hasDimensionWithin (fun _ _ _ => mem_univ _) h1 h3, (h.unparametrisedOrbit γ).symm⟩
  exact h.conjugatePoint_comp_conjugatePoint γ ▸ h.symm.isConstantModuloGauge h4

/-- **The trajectories which a section cuts out.** -/
theorem image_mem_cutTrajectories {σ σ' : BlownUp Y → ℂ}
    (hσ : ∀ c, σ' (conjugatePoint he g u c) = σ c) {P : Set (ℝ → BlownUp Y)}
    (hP : P ∈ cutTrajectories he u q σ a b) : (conjugatePoint he g u ∘ ·) '' P ∈
      cutTrajectories he u' q' σ' (h.classMap a) (h.classMap b) := by
  obtain ⟨γ, h1, h2, h3, rfl⟩ := hP
  exact ⟨_, h.isTrajectory h1, h.hasDimensionWithin (fun _ _ _ => mem_univ _) h1 h2,
    (hσ _).trans h3, (h.gaugeOrbit γ).symm⟩

end AreConjugate

end MonopoleFloer
