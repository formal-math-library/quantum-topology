import Canon.Other.Proofs.FiniteType.Goussarov.ProperVassiliev
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Basic
import Canon.Other.Proofs.Lemmas.Knot.ProperImmersion
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Small deformations of proper immersions of one-manifolds

A smooth family of curves through the components of a singular link with arcs consists, near the
parameter of the link, of proper immersions. Their only coincidences are the double points of the
link at which the parameter does not separate the branches at first order.

## Main results

* `Canon.IsImmersionDeformation.eventually_isProperImmersionFamily`: nearby members are
  proper immersions;
* `Canon.IsImmersionDeformation.eventually_isSame_or_doublePoint`: their coincidences.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {c a : ℕ}

/-- The parameters of a component: all numbers for a circle, `[0, 1]` for an arc. -/
abbrev componentDomain : Fin c ⊕ Fin a → Set ℝ :=
  Sum.elim (fun _ => univ) fun _ => Icc 0 1

variable (J) in
/-- The derivative of a curve within a set of parameters, as a vector of the model space read in
the chart at the point. -/
abbrev velocityWithin (γ : ℝ → M) (s : Set ℝ) (t : ℝ) : E :=
  mfderivWithin 𝓘(ℝ) J γ s t (1 : ℝ)

/-- Within the whole line the derivative of a curve is its velocity. -/
theorem velocityWithin_univ (γ : ℝ → M) (t : ℝ) :
    velocityWithin J γ univ t = curveVelocity J γ t := by
  show (mfderivWithin 𝓘(ℝ) J γ univ t (1 : ℝ) : E) = (mfderiv 𝓘(ℝ) J γ t (1 : ℝ) : E)
  rw [mfderivWithin_univ]

variable (J) in
/-- The differential at `y` of the preferred chart at `x`. -/
abbrev chartDifferential (x y : M) : E →L[ℝ] E :=
  mfderiv J 𝓘(ℝ, E) (extChartAt J x) y

namespace ComponentParam

variable {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M} {p q r : ComponentParam c a}

/-- A parameter is valid when it lies in the domain of its component. -/
theorem isValid_iff : p.IsValid ↔ p.2 ∈ componentDomain p.1 := by
  obtain ⟨i | i, t⟩ := p <;> simp [IsValid]

/-- Velocities of circles and arcs are derivatives within the domain of the component. -/
theorem velocity_eq_mfderivWithin (p : ComponentParam c a) :
    p.velocity J circle arc =
      velocityWithin J (p.curve circle arc) (componentDomain p.1) p.2 := by
  obtain ⟨i | i, t⟩ := p
  · exact (velocityWithin_univ (circle i) t).symm
  · rfl

/-- Naming the same point is symmetric. -/
theorem IsSame.symm (h : p.IsSame q) : q.IsSame p := by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  obtain ⟨rfl, h⟩ := h
  refine ⟨rfl, ?_⟩
  rcases i with i | i
  · obtain ⟨k, hk⟩ := h
    refine ⟨-k, ?_⟩
    simp only at hk ⊢
    push_cast
    linarith
  · exact Eq.symm h

/-- Naming the same point is transitive. -/
theorem IsSame.trans (h : p.IsSame q) (h' : q.IsSame r) : p.IsSame r := by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  obtain ⟨l, u⟩ := r
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, h'⟩ := h'
  refine ⟨rfl, ?_⟩
  rcases i with i | i
  · obtain ⟨k, hk⟩ := h
    obtain ⟨k', hk'⟩ := h'
    refine ⟨k + k', ?_⟩
    simp only at hk hk' ⊢
    push_cast
    linarith
  · exact Eq.trans h' h

/-- Every parameter names the same point as one with number in `[0, 1]`. -/
theorem exists_isSame_mem_Icc (hp : p.IsValid) :
    ∃ q : ComponentParam c a, q.IsValid ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ p.IsSame q := by
  obtain ⟨i | i, t⟩ := p
  · refine ⟨(Sum.inl i, Int.fract t), trivial, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      rfl, -⌊t⌋, ?_⟩
    simp [Int.fract, sub_eq_add_neg]
  · exact ⟨(Sum.inr i, t), hp, hp, rfl, rfl⟩

omit [TopologicalSpace M] in
/-- Periodic circles have one point for parameters that name the same point. -/
theorem IsSame.point_eq (hper : ∀ i, Periodic (circle i) 1) (h : p.IsSame q) :
    p.point circle arc = q.point circle arc := by
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  obtain ⟨rfl, h⟩ := h
  rcases i with i | i
  · obtain ⟨k, hk⟩ := h
    simp only at hk
    subst hk
    show circle i s = circle i (s + k)
    simpa using ((hper i).int_mul k s).symm
  · simp only [Sum.elim_inr] at h
    subst h
    rfl

end ComponentParam

omit [TopologicalSpace M] in
/-- The curve of a parameter in a family given component by component. -/
theorem componentParam_curve_split {Λ : Type*} (F : Fin c ⊕ Fin a → Λ × ℝ → M) (l : Λ)
    (p : ComponentParam c a) :
    p.curve (fun i t => F (Sum.inl i) (l, t)) (fun i t => F (Sum.inr i) (l, t)) =
      fun t => F p.1 (l, t) := by
  obtain ⟨i | i, t⟩ := p <;> rfl

/-- The velocity of a curve at a point is its derivative in the chart at that point. -/
theorem hasDerivWithinAt_extChartAt_self {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) J γ s t) :
    HasDerivWithinAt (extChartAt J (γ t) ∘ γ) (velocityWithin J γ s t) s t := by
  have h := hγ.hasMFDerivWithinAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id_eq, preimage_id, modelWithCornersSelf_coe,
    range_id, inter_univ] at h
  exact HasFDerivWithinAt.hasDerivWithinAt (f' := (mfderivWithin 𝓘(ℝ) J γ s t : ℝ →L[ℝ] E)) h

variable [IsManifold J ∞ M]

/-- In a chart the derivative of a curve is the differential of the chart at the velocity. -/
theorem hasDerivWithinAt_extChartAt {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) J γ s t) {x : M} (hx : γ t ∈ (extChartAt J x).source) :
    HasDerivWithinAt (extChartAt J x ∘ γ)
      (chartDifferential J x (γ t) (velocityWithin J γ s t)) s t := by
  rw [extChartAt_source] at hx
  have h := ((mdifferentiableAt_extChartAt (I := J) hx).hasMFDerivAt.comp_hasMFDerivWithinAt t
    hγ.hasMFDerivWithinAt)
  exact HasFDerivWithinAt.hasDerivWithinAt
    (f' := (chartDifferential J x (γ t)).comp (mfderivWithin 𝓘(ℝ) J γ s t : ℝ →L[ℝ] E))
    (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h)

omit [IsManifold J ∞ M] in
/-- Vectors tangent to the boundary at a point form a closed set. -/
theorem isClosed_setOf_isTangentToBoundary (x : M) :
    IsClosed {v : E | IsTangentToBoundary J x v} := by
  unfold IsTangentToBoundary
  simp only [tangentConeAt_def]
  exact isClosed_setOfPred_clusterPt

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- A deformation of components: curves `F k (l, ·)` that depend smoothly on a parameter `l` near
`z`, where they are the given components, and that for parameters in `P` are periodic on circles
and keep the ends and the points on the boundary. Smoothness is asked on open sets `U k` that
contain the parameters `z` and those in `P` along the whole component. -/
structure IsImmersionDeformation (J : ModelWithCorners ℝ E H) (circle : Fin c → ℝ → M)
    (arc : Fin a → ℝ → M) (U : Fin c ⊕ Fin a → Set (Λ × ℝ)) (P : Set Λ) (z : Λ)
    (F : Fin c ⊕ Fin a → Λ × ℝ → M) : Prop where
  isOpen : ∀ k, IsOpen (U k)
  mem : ∀ k, ∀ t ∈ componentDomain k, (z, t) ∈ U k
  subset : ∀ k, ∀ l ∈ P, ∀ t ∈ componentDomain k, (l, t) ∈ U k
  smooth : ∀ k, ContMDiffOn 𝓘(ℝ, Λ × ℝ) J ∞ (F k) (U k ∩ univ ×ˢ componentDomain k)
  periodic : ∀ i, ∀ l ∈ P, Periodic (fun t => F (Sum.inl i) (l, t)) 1
  centre : ∀ p : ComponentParam c a, p.IsValid → F p.1 (z, p.2) = p.point circle arc
  boundary : ∀ l ∈ P, ∀ p : ComponentParam c a, p.IsValid →
    (J.IsBoundaryPoint (F p.1 (l, p.2)) ↔ J.IsBoundaryPoint (p.point circle arc))
  ends : ∀ l ∈ P, ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), F (Sum.inr i) (l, t) = arc i t

namespace IsImmersionDeformation

variable {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M} {U : Fin c ⊕ Fin a → Set (Λ × ℝ)}
  {P : Set Λ} {z : Λ} {F : Fin c ⊕ Fin a → Λ × ℝ → M}

omit [IsManifold J ∞ M] in
/-- A member of a deformation is smooth along each component. -/
theorem contMDiffOn_curve (h : IsImmersionDeformation J circle arc U P z F) {l : Λ}
    {k : Fin c ⊕ Fin a} (hl : ∀ t ∈ componentDomain k, (l, t) ∈ U k) :
    ContMDiffOn 𝓘(ℝ) J ∞ (fun t => F k (l, t)) (componentDomain k) :=
  (h.smooth k).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
    fun t ht => ⟨hl t ht, mem_univ _, ht⟩

omit [IsManifold J ∞ M] in
/-- A member of a deformation is differentiable along a component where it is smooth. -/
theorem mdifferentiableWithinAt_curve (h : IsImmersionDeformation J circle arc U P z F) {l : Λ}
    {k : Fin c ⊕ Fin a} {t : ℝ} (hl : (l, t) ∈ U k) (ht : t ∈ componentDomain k) :
    MDifferentiableWithinAt 𝓘(ℝ) J (fun s => F k (l, s)) (componentDomain k) t := by
  have hg : ContMDiffWithinAt 𝓘(ℝ, Λ × ℝ) J ∞ (F k) (univ ×ˢ componentDomain k) (l, t) :=
    ((h.smooth k) (l, t) ⟨hl, mem_univ _, ht⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds ((h.isOpen k).mem_nhds hl)) self_mem_nhdsWithin)
  exact (hg.comp t (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt.contMDiffWithinAt
    fun s hs => ⟨mem_univ _, hs⟩).mdifferentiableWithinAt (by simp)

omit [IsManifold J ∞ M] in
/-- The curve of a deformation at its centre is the given component. -/
theorem eqOn_centre (h : IsImmersionDeformation J circle arc U P z F) (k : Fin c ⊕ Fin a) :
    EqOn (fun t => F k (z, t)) (Sum.elim circle arc k) (componentDomain k) :=
  fun t ht => h.centre (k, t) (ComponentParam.isValid_iff.2 ht)

omit [IsManifold J ∞ M] in
/-- The velocities at the centre are those of the components. -/
theorem velocityWithin_centre (h : IsImmersionDeformation J circle arc U P z F)
    (k : Fin c ⊕ Fin a) {t : ℝ} (ht : t ∈ componentDomain k) :
    velocityWithin J (fun s => F k (z, s)) (componentDomain k) t =
      velocityWithin J (Sum.elim circle arc k) (componentDomain k) t := by
  show mfderivWithin 𝓘(ℝ) J (fun s => F k (z, s)) (componentDomain k) t (1 : ℝ) =
    mfderivWithin 𝓘(ℝ) J (Sum.elim circle arc k) (componentDomain k) t (1 : ℝ)
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1)
    (mfderivWithin_congr (h.eqOn_centre k) (h.eqOn_centre k ht))

omit [IsManifold J ∞ M] in
/-- Points named by two parameters that name the same point agree in a deformation. -/
theorem eq_of_isSame (h : IsImmersionDeformation J circle arc U P z F) {l : Λ} (hl : l ∈ P)
    {p q : ComponentParam c a} (hpq : p.IsSame q) : F p.1 (l, p.2) = F q.1 (l, q.2) := by
  have := hpq.point_eq (arc := fun i t => F (Sum.inr i) (l, t))
    (circle := fun i t => F (Sum.inl i) (l, t)) fun i => h.periodic i l hl
  simpa only [ComponentParam.point, componentParam_curve_split] using this

/-- Near a parameter a deformation has, in a chart at a nearby point, smooth coordinates on a
convex window. -/
theorem exists_window (h : IsImmersionDeformation J circle arc U P z F) (k : Fin c ⊕ Fin a) {t₀ : ℝ}
    (ht₀ : t₀ ∈ componentDomain k) {x : M} (hx : F k (z, t₀) ∈ (extChartAt J x).source) :
    ∃ r > (0 : ℝ),
      let W := Metric.ball z r ×ˢ (componentDomain k ∩ Icc (t₀ - r) (t₀ + r))
      W ⊆ U k ∩ univ ×ˢ componentDomain k ∧ MapsTo (F k) W (extChartAt J x).source ∧
        ContDiffOn ℝ ∞ (extChartAt J x ∘ F k) W ∧ UniqueDiffOn ℝ W ∧ Convex ℝ W ∧
        W ∈ 𝓝[univ ×ˢ componentDomain k] (z, t₀) := by
  have hc : ContinuousWithinAt (F k) (U k ∩ univ ×ˢ componentDomain k) (z, t₀) :=
    (h.smooth k).continuousOn _ ⟨h.mem k t₀ ht₀, mem_univ _, ht₀⟩
  have hU : U k ∩ univ ×ˢ componentDomain k ∈ 𝓝[univ ×ˢ componentDomain k] (z, t₀) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds ((h.isOpen k).mem_nhds (h.mem k t₀ ht₀)))
      self_mem_nhdsWithin
  have hev : ∀ᶠ y in 𝓝[univ ×ˢ componentDomain k] (z, t₀),
      y ∈ U k ∩ univ ×ˢ componentDomain k ∧ F k y ∈ (extChartAt J x).source :=
    eventually_and.2 ⟨hU, nhdsWithin_le_iff.2 hU
      (hc.eventually ((isOpen_extChartAt_source (I := J) x).mem_nhds hx))⟩
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨r₀ / 2, half_pos hr₀, ?_⟩
  intro W
  have hW : ∀ y ∈ W, y ∈ U k ∩ univ ×ˢ componentDomain k ∧ F k y ∈ (extChartAt J x).source := by
    rintro ⟨l, t⟩ ⟨hl, ht, htr⟩
    refine hsub ⟨?_, mem_univ _, ht⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by linarith [Metric.mem_ball.1 hl],
      lt_of_le_of_lt (show dist t t₀ ≤ r₀ / 2 from
        abs_sub_le_iff.2 ⟨by linarith [htr.2], by linarith [htr.1]⟩) (by linarith)⟩
  have hI : UniqueDiffOn ℝ (componentDomain k ∩ Icc (t₀ - r₀ / 2) (t₀ + r₀ / 2)) ∧
      Convex ℝ (componentDomain k ∩ Icc (t₀ - r₀ / 2) (t₀ + r₀ / 2)) := by
    rcases k with i | i
    · simp only [Sum.elim_inl, univ_inter]
      exact ⟨uniqueDiffOn_Icc (by linarith), convex_Icc _ _⟩
    · simp only [Sum.elim_inr, Icc_inter_Icc]
      exact ⟨uniqueDiffOn_Icc (max_lt (lt_min one_pos (by linarith [ht₀.1]))
        (lt_min (by linarith [ht₀.2]) (by linarith))), convex_Icc _ _⟩
  refine ⟨fun y hy => (hW y hy).1, fun y hy => (hW y hy).2, ?_,
    Metric.isOpen_ball.uniqueDiffOn.prod hI.1, (convex_ball z _).prod hI.2, ?_⟩
  · refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := J) (x := x) (n := ∞)).comp
      ((h.smooth k).mono fun y hy => (hW y hy).1) fun y hy => ?_)
    simpa only [extChartAt_source, mem_preimage] using (hW y hy).2
  · refine mem_nhdsWithin.2 ⟨Metric.ball z (r₀ / 2) ×ˢ Ioo (t₀ - r₀ / 2) (t₀ + r₀ / 2),
      Metric.isOpen_ball.prod isOpen_Ioo, ⟨Metric.mem_ball_self (half_pos hr₀),
        by constructor <;> linarith⟩, fun y hy => ⟨hy.1.1, hy.2.2, Ioo_subset_Icc_self hy.1.2⟩⟩

/-- In a window the derivative along the component is the velocity read in the chart. -/
theorem fderivWithin_window (h : IsImmersionDeformation J circle arc U P z F) {k : Fin c ⊕ Fin a}
    {x : M} {V : Set Λ} {I : Set ℝ} {l : Λ} (hI : I ⊆ componentDomain k)
    (hW : V ×ˢ I ⊆ U k ∩ univ ×ˢ componentDomain k)
    (hsrc : MapsTo (F k) (V ×ˢ I) (extChartAt J x).source)
    (hg : ContDiffOn ℝ ∞ (extChartAt J x ∘ F k) (V ×ˢ I)) {t : ℝ} (hl : l ∈ V)
    (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t) :
    fderivWithin ℝ (extChartAt J x ∘ F k) (V ×ˢ I) (l, t) (0, 1) =
      chartDifferential J x (F k (l, t))
        (velocityWithin J (fun s => F k (l, s)) (componentDomain k) t) := by
  have hd : HasDerivWithinAt (fun s : ℝ => (l, s)) ((0, 1) : Λ × ℝ) I t :=
    (hasDerivWithinAt_const t I l).prodMk (hasDerivWithinAt_id t I)
  have h1 := (hg.differentiableOn (by simp) (l, t) ⟨hl, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
    t hd fun s hs => ⟨hl, hs⟩
  have h2 : HasDerivWithinAt (fun s => extChartAt J x (F k (l, s)))
      (chartDifferential J x (F k (l, t))
        (velocityWithin J (fun s => F k (l, s)) (componentDomain k) t)) I t :=
    (hasDerivWithinAt_extChartAt (h.mdifferentiableWithinAt_curve
      (hW (show (l, t) ∈ V ×ˢ I from ⟨hl, ht⟩)).1 (hI ht)) (hsrc ⟨hl, ht⟩)).mono hI
  exact hu.eq_deriv I h1 h2

/-- Near each parameter of the centre nearby members have velocities, the centre's one being
non-zero, and pass no point twice. -/
theorem eventually_local_embedded (h : IsImmersionDeformation J circle arc U P z F)
    (hS : IsProperImmersionFamily J circle arc) (k : Fin c ⊕ Fin a) {t₀ : ℝ}
    (ht₀ : t₀ ∈ componentDomain k) :
    (∀ᶠ y : Λ × ℝ in 𝓝 (z, t₀), y.2 ∈ componentDomain k →
      velocityWithin J (fun s => F k (y.1, s)) (componentDomain k) y.2 ≠ 0) ∧
    ∀ᶠ y : Λ × ℝ × ℝ in 𝓝 (z, t₀, t₀), y.2.1 ∈ componentDomain k → y.2.2 ∈ componentDomain k →
      F k (y.1, y.2.1) = F k (y.1, y.2.2) → y.2.1 = y.2.2 := by
  set x := F k (z, t₀)
  obtain ⟨r, hr, hsub, hsrc, hg, hu, hconv, hnhds⟩ :=
    h.exists_window k ht₀ (mem_extChartAt_source (I := J) x)
  set I := componentDomain k ∩ Icc (t₀ - r) (t₀ + r)
  set W := Metric.ball z r ×ˢ I
  set g := extChartAt J x ∘ F k
  set L := fderivWithin ℝ g W (z, t₀)
  have hz : (z, t₀) ∈ W := ⟨Metric.mem_ball_self hr, ht₀, by constructor <;> linarith⟩
  have hIu : ∀ t ∈ I, UniqueDiffWithinAt ℝ I t := fun t ht => by
    have := hu (z, t) ⟨hz.1, ht⟩
    rcases k with i | i
    · simpa [I] using uniqueDiffOn_Icc (by linarith : t₀ - r < t₀ + r) t ht.2
    · simp only [I, Sum.elim_inr, Icc_inter_Icc] at ht ⊢
      exact uniqueDiffOn_Icc (max_lt (lt_min one_pos (by linarith [ht₀.1]))
        (lt_min (by linarith [ht₀.2]) (by linarith))) t ht
  have hv : L (0, 1) ≠ 0 := by
    rw [show L (0, 1) = _ from h.fderivWithin_window inter_subset_left hsub hsrc hg hz.1 hz.2
      (hIu _ hz.2)]
    have he : velocityWithin J (fun s => F k (z, s)) (componentDomain k) t₀ =
        velocityWithin J (Sum.elim circle arc k) (componentDomain k) t₀ :=
      h.velocityWithin_centre k ht₀
    intro h0
    have h1 := Skein.injective_mfderiv_extChartAt (hsrc hz) (h0.trans (map_zero _).symm)
    rw [he] at h1
    rcases k with i | i
    · refine hS.circle_velocity i t₀ ?_
      exact (velocityWithin_univ (J := J) (circle i) t₀).symm.trans h1
    · exact hS.arc_velocity i t₀ ht₀ h1
  have hcont : ContinuousWithinAt (fun y => fderivWithin ℝ g W y) W (z, t₀) :=
    hg.continuousOn_fderivWithin hu (by simp) _ hz
  refine ⟨?_, ?_⟩
  · have h' : ∀ᶠ y in 𝓝[W] (z, t₀), fderivWithin ℝ g W y (0, 1) ≠ 0 :=
      ((hcont.clm_apply continuousWithinAt_const).eventually (isOpen_ne.mem_nhds hv))
    have h'' : ∀ᶠ y in 𝓝[univ ×ˢ componentDomain k] (z, t₀),
        y ∈ W ∧ fderivWithin ℝ g W y (0, 1) ≠ 0 :=
      eventually_and.2 ⟨hnhds, nhdsWithin_le_iff.2 hnhds h'⟩
    filter_upwards [eventually_nhdsWithin_iff.1 h''] with y hy ht h0
    obtain ⟨hyW, hne⟩ := hy ⟨mem_univ _, ht⟩
    refine hne ?_
    rw [h.fderivWithin_window inter_subset_left hsub hsrc hg hyW.1 hyW.2 (hIu _ hyW.2), h0,
      map_zero]
  · obtain ⟨ε, hε, hεv⟩ : ∃ ε > 0, ε < ‖L (0, 1)‖ :=
      ⟨‖L (0, 1)‖ / 2, half_pos (norm_pos_iff.2 hv), half_lt_self (norm_pos_iff.2 hv)⟩
    obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhdsWithin_iff.1
      (hcont.eventually (Metric.ball_mem_nhds _ hε))
    have hWδ : Convex ℝ (Metric.ball (z, t₀) δ ∩ W) := (convex_ball _ _).inter hconv
    have hkey : ∀ y ∈ Metric.ball (z, t₀) δ ∩ W, ∀ y' ∈ Metric.ball (z, t₀) δ ∩ W,
        ‖g y' - g y - L (y' - y)‖ ≤ ε * ‖y' - y‖ := fun y hy y' hy' =>
      hWδ.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun w hw => ((hg.differentiableOn (by simp)) w hw.2).hasFDerivWithinAt.mono
          inter_subset_right)
        (fun w hw => by simpa [dist_eq_norm] using (Metric.mem_ball.1 (hδW hw)).le) hy hy'
    have h₁ : ∀ᶠ y : Λ × ℝ in 𝓝 (z, t₀), y.2 ∈ componentDomain k →
        y ∈ Metric.ball (z, t₀) δ ∩ W := by
      filter_upwards [Metric.ball_mem_nhds _ hδ, eventually_nhdsWithin_iff.1 hnhds] with y hy hy' ht
      exact ⟨hy, hy' ⟨mem_univ _, ht⟩⟩
    have hπ₁ : Tendsto (fun y : Λ × ℝ × ℝ => (y.1, y.2.1)) (𝓝 (z, t₀, t₀)) (𝓝 (z, t₀)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
    have hπ₂ : Tendsto (fun y : Λ × ℝ × ℝ => (y.1, y.2.2)) (𝓝 (z, t₀, t₀)) (𝓝 (z, t₀)) :=
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
    filter_upwards [hπ₁.eventually h₁, hπ₂.eventually h₁] with y hy hy' ht ht' he
    have := hkey _ (hy ht) _ (hy' ht')
    rw [show g (y.1, y.2.2) = g (y.1, y.2.1) from congrArg (extChartAt J x) he.symm, sub_self,
      zero_sub, norm_neg, show ((y.1, y.2.2) - (y.1, y.2.1) : Λ × ℝ) =
        (y.2.2 - y.2.1) • ((0 : Λ), (1 : ℝ)) by simp, map_smul, norm_smul, norm_smul] at this
    by_contra hne
    have hpos : 0 < ‖y.2.2 - y.2.1‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
    have h01 : ‖((0 : Λ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [h01, mul_one] at this
    nlinarith [mul_lt_mul_of_pos_left hεv hpos]

/-- Nearby members of a deformation of a proper immersion are proper immersions. -/
theorem eventually_isProperImmersionFamily (h : IsImmersionDeformation J circle arc U P z F)
    (hS : IsProperImmersionFamily J circle arc) :
    ∀ᶠ l in 𝓝[P] z, IsProperImmersionFamily J (fun i t => F (Sum.inl i) (l, t))
      fun i t => F (Sum.inr i) (l, t) := by
  have hv : ∀ k, ∀ᶠ l in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ componentDomain k →
      velocityWithin J (fun s => F k (l, s)) (componentDomain k) t ≠ 0 := fun k => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    by_cases ht : t ∈ componentDomain k
    · exact (h.eventually_local_embedded hS k ht).1
    · rcases k with i | i
      · exact absurd (mem_univ t) ht
      · filter_upwards [continuous_snd.continuousAt.eventually_mem
          (isClosed_Icc.isOpen_compl.mem_nhds ht)] with y hy h'
        exact absurd h' hy
  have hend : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), ∀ᶠ l in 𝓝[P] z,
      ¬IsTangentToBoundary J (F (Sum.inr i) (l, t))
        (velocityWithin J (fun s => F (Sum.inr i) (l, s)) (Icc 0 1) t) := by
    intro i t ht
    have hI : t ∈ componentDomain (c := c) (Sum.inr i) := by
      rcases ht with rfl | rfl <;> simp
    set x := arc i t
    have hx : F (Sum.inr i) (z, t) = x := h.eqOn_centre _ hI
    obtain ⟨r, hr, hsub, hsrc, hg, hu, -, -⟩ :=
      h.exists_window (Sum.inr i) hI (x := x) (hx.symm ▸ mem_extChartAt_source (I := J) x)
    set I := componentDomain (c := c) (Sum.inr i) ∩ Icc (t - r) (t + r)
    set W := Metric.ball z r ×ˢ I
    set g := extChartAt J x ∘ F (Sum.inr i)
    have htI : t ∈ I := ⟨hI, by constructor <;> linarith⟩
    have hIu : UniqueDiffWithinAt ℝ I t := by
      simp only [I, Sum.elim_inr, Icc_inter_Icc] at htI ⊢
      exact uniqueDiffOn_Icc (max_lt (lt_min one_pos (by linarith [hI.1]))
        (lt_min (by linarith [hI.2]) (by linarith))) t htI
    have hval : ∀ l ∈ Metric.ball z r, F (Sum.inr i) (l, t) = x →
        fderivWithin ℝ g W (l, t) (0, 1) =
          velocityWithin J (fun s => F (Sum.inr i) (l, s)) (Icc 0 1) t := fun l hl he => by
      have hd : HasDerivWithinAt (fun s : ℝ => (l, s)) ((0, 1) : Λ × ℝ) I t :=
        (hasDerivWithinAt_const t I l).prodMk (hasDerivWithinAt_id t I)
      have h1 := ((hg.differentiableOn (by simp)) (l, t) ⟨hl, htI⟩).hasFDerivWithinAt
        |>.comp_hasDerivWithinAt t hd fun s hs => ⟨hl, hs⟩
      have h2 := (hasDerivWithinAt_extChartAt_self
        (h.mdifferentiableWithinAt_curve (hsub (show (l, t) ∈ W from ⟨hl, htI⟩)).1 hI)).mono
        (inter_subset_left : I ⊆ componentDomain (c := c) (Sum.inr i))
      simp only [he] at h2
      exact hIu.eq_deriv I h1 h2
    have hne : fderivWithin ℝ g W (z, t) (0, 1) ∉ {v : E | IsTangentToBoundary J x v} := by
      rw [hval z (Metric.mem_ball_self hr) hx]
      exact (h.velocityWithin_centre (Sum.inr i) hI).symm ▸ hS.arc_transverse i t ht
    have hc : ContinuousWithinAt (fun l : Λ => fderivWithin ℝ g W (l, t) (0, 1))
        (Metric.ball z r) z :=
      (((hg.continuousOn_fderivWithin hu (by simp)).clm_apply continuousOn_const).comp
        (continuous_id.prodMk continuous_const).continuousOn fun l hl => ⟨hl, htI⟩) z
        (Metric.mem_ball_self hr)
    have hev : ∀ᶠ l in 𝓝 z, fderivWithin ℝ g W (l, t) (0, 1) ∉
        {v : E | IsTangentToBoundary J x v} :=
      (hc.continuousAt (Metric.ball_mem_nhds z hr)).eventually
        ((isClosed_setOf_isTangentToBoundary x).isOpen_compl.mem_nhds hne)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr),
      nhdsWithin_le_nhds hev] with l hlP hl hl'
    rw [h.ends l hlP i t ht]
    intro hT
    refine hl' ?_
    rw [hval l hl (h.ends l hlP i t ht)]
    exact hT
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_all.2 hv),
    eventually_all.2 fun i => (eventually_all_finite (toFinite _)).2 (hend i)] with l hlP hvel htan
  have hlU := fun k => h.subset k l hlP
  refine ⟨fun i => contMDiffOn_univ.1 (h.contMDiffOn_curve (hlU (Sum.inl i))),
    fun i => h.periodic i l hlP, fun i t => ?_, fun i t => ?_,
    fun i => h.contMDiffOn_curve (hlU (Sum.inr i)), fun i t ht => hvel (Sum.inr i) t ht ht,
    fun i t ht => ?_, htan⟩
  · have hp : Periodic (fun s : ℝ => F (Sum.inl i) (l, s)) 1 := h.periodic i l hlP
    have heq : (fun s => F (Sum.inl i) (l, s)) =
        (fun s => F (Sum.inl i) (l, s)) ∘ fun s => s - ⌊t⌋ := funext fun s => by
      simpa using ((hp.int_mul ⌊t⌋).sub_eq s).symm
    have h1 := hvel (Sum.inl i) (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      (mem_univ _)
    simp only [componentDomain, Sum.elim_inl, velocityWithin_univ] at h1
    have e : (curveVelocity J ((fun s => F (Sum.inl i) (l, s)) ∘ fun s => s - (⌊t⌋ : ℝ)) t : E) =
        (deriv (fun s => s - (⌊t⌋ : ℝ)) t) •
          (curveVelocity J (fun s => F (Sum.inl i) (l, s)) (t - ⌊t⌋) : E) :=
      curveVelocity_comp (((contMDiffOn_univ.1 (h.contMDiffOn_curve (hlU (Sum.inl i))))
        (t - ⌊t⌋)).mdifferentiableAt (by simp)) (by fun_prop)
    rw [deriv_sub_const, deriv_id'', one_smul, ← heq] at e
    intro h0
    exact h1 (e.symm.trans h0)
  · rw [J.isInteriorPoint_iff_not_isBoundaryPoint, h.boundary l hlP (Sum.inl i, t) trivial,
      ← J.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hS.circle_interior i t
  · exact (h.boundary l hlP (Sum.inr i, t) ht).trans (hS.arc_boundary i t ht)

variable [T2Space M] [FiniteDimensional ℝ Λ]

/-- The coincidences of nearby members: at each double point a functional of the parameter
separates the two branches at first order, and there is a coincidence only where it vanishes. -/
theorem eventually_isSame_or_doublePoint {S : SingularProperLink J M c a}
    (h : IsImmersionDeformation J S.circle S.arc U P z F) (φ : S.doublePoints → Λ →L[ℝ] ℝ)
    (e : S.doublePoints → Λ) (hφe : ∀ x, φ x (e x) = 1) (hφz : ∀ x, φ x z = 0)
    (hfix : ∀ (x : S.doublePoints) (p q : ComponentParam c a), p.IsValid → q.IsValid →
      p.point S.circle S.arc = x → q.point S.circle S.arc = x → ¬p.IsSame q →
        ∀ᶠ w in 𝓝 z, φ x w = 0 → F p.1 (w, p.2) = F q.1 (w, q.2))
    (hsep : ∀ (x : S.doublePoints) (p q : ComponentParam c a), p.IsValid → q.IsValid →
      p.point S.circle S.arc = x → q.point S.circle S.arc = x → ¬p.IsSame q →
        LinearIndependent ℝ ![p.velocity J S.circle S.arc, q.velocity J S.circle S.arc,
          velocityWithin J (fun u : ℝ => F p.1 (z + u • e x, p.2)) univ 0 -
            velocityWithin J (fun u : ℝ => F q.1 (z + u • e x, q.2)) univ 0]) :
    ∀ᶠ l in 𝓝[P] z, ∀ p q : ComponentParam c a, p.IsValid → q.IsValid →
      F p.1 (l, p.2) = F q.1 (l, q.2) → p.IsSame q ∨
        ∃ x : S.doublePoints, φ x l = 0 ∧ p.point S.circle S.arc = x ∧
          q.point S.circle S.arc = x := by
  suffices hb : ∀ k k' : Fin c ⊕ Fin a, ∀ᶠ l in 𝓝 z, ∀ s ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      s.1 ∈ componentDomain k → s.2 ∈ componentDomain k' → l ∈ P → F k (l, s.1) = F k' (l, s.2) →
        ComponentParam.IsSame (k, s.1) (k', s.2) ∨ ∃ x : S.doublePoints, φ x l = 0 ∧
          ComponentParam.point S.circle S.arc (k, s.1) = x ∧
            ComponentParam.point S.circle S.arc (k', s.2) = x by
    filter_upwards [nhdsWithin_le_nhds (eventually_all.2 fun k => eventually_all.2 (hb k)),
      self_mem_nhdsWithin] with l hl hlP p q hp hq hpq
    obtain ⟨p', hp', hpI, hpp'⟩ := ComponentParam.exists_isSame_mem_Icc hp
    obtain ⟨q', hq', hqI, hqq'⟩ := ComponentParam.exists_isSame_mem_Icc hq
    rcases hl p'.1 q'.1 (p'.2, q'.2) ⟨hpI, hqI⟩ (ComponentParam.isValid_iff.1 hp')
      (ComponentParam.isValid_iff.1 hq')
      hlP ((h.eq_of_isSame hlP hpp').symm.trans (hpq.trans (h.eq_of_isSame hlP hqq'))) with hs | hx
    · exact Or.inl (hpp'.trans (hs.trans hqq'.symm))
    · obtain ⟨x, hx, hxp, hxq⟩ := hx
      exact Or.inr ⟨x, hx,
        (hpp'.point_eq S.isProperImmersionFamily.circle_periodic).trans hxp,
        (hqq'.point_eq S.isProperImmersionFamily.circle_periodic).trans hxq⟩
  intro k k'
  refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
  rintro ⟨t, t'⟩ -
  by_cases ht : t ∈ componentDomain k
  swap
  · rcases k with i | i
    · exact absurd (mem_univ t) ht
    · filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually_mem
        (isClosed_Icc.isOpen_compl.mem_nhds ht)] with y hy h'
      exact absurd h' hy
  by_cases ht' : t' ∈ componentDomain k'
  swap
  · rcases k' with i | i
    · exact absurd (mem_univ t') ht'
    · filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually_mem
        (isClosed_Icc.isOpen_compl.mem_nhds ht')] with y hy _ h'
      exact absurd h' hy
  have hπ₁ : Tendsto (fun y : Λ × ℝ × ℝ => (y.1, y.2.1)) (𝓝 (z, t, t')) (𝓝 (z, t)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
  have hπ₂ : Tendsto (fun y : Λ × ℝ × ℝ => (y.1, y.2.2)) (𝓝 (z, t, t')) (𝓝 (z, t')) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
  have hpv : ComponentParam.IsValid ((k, t) : ComponentParam c a) :=
    ComponentParam.isValid_iff.2 ht
  have hqv : ComponentParam.IsValid ((k', t') : ComponentParam c a) :=
    ComponentParam.isValid_iff.2 ht'
  by_cases hne : F k (z, t) = F k' (z, t')
  swap
  · obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation hne
    have hA' : ∀ᶠ y : Λ × ℝ in 𝓝 (z, t), y ∈ U k → y.2 ∈ componentDomain k → F k y ∈ A :=
      (eventually_nhdsWithin_iff.1 (((h.smooth k).continuousOn _
        ⟨h.mem k t ht, mem_univ _, ht⟩).eventually (hA.mem_nhds hxA))).mono
        fun y hy h1 h2 => hy ⟨h1, mem_univ _, h2⟩
    have hB' : ∀ᶠ y : Λ × ℝ in 𝓝 (z, t'), y ∈ U k' → y.2 ∈ componentDomain k' → F k' y ∈ B :=
      (eventually_nhdsWithin_iff.1 (((h.smooth k').continuousOn _
        ⟨h.mem k' t' ht', mem_univ _, ht'⟩).eventually (hB.mem_nhds hxB))).mono
        fun y hy h1 h2 => hy ⟨h1, mem_univ _, h2⟩
    filter_upwards [hπ₁.eventually hA', hπ₂.eventually hB',
      hπ₁.eventually_mem ((h.isOpen k).mem_nhds (h.mem k t ht)),
      hπ₂.eventually_mem ((h.isOpen k').mem_nhds (h.mem k' t' ht'))] with y hy hy' hU hU' h1 h2 _ he
    exact absurd (he ▸ hy' hU' h2) (disjoint_left.1 hAB (hy hU h1))
  by_cases hsame : ComponentParam.IsSame ((k, t) : ComponentParam c a) (k', t')
  · obtain ⟨rfl, hk⟩ := hsame
    rcases k with i | i
    · obtain ⟨m, hm⟩ := hk
      simp only at hm
      have hshift : Tendsto (fun y : Λ × ℝ × ℝ => (y.1, y.2.1, y.2.2 - m)) (𝓝 (z, t, t'))
          (𝓝 (z, t, t)) := by
        have hc : Continuous fun y : Λ × ℝ × ℝ => (y.1, y.2.1, y.2.2 - m) := by fun_prop
        simpa [hm] using hc.tendsto (z, t, t')
      filter_upwards [hshift.eventually
          (h.eventually_local_embedded S.isProperImmersionFamily (Sum.inl i) ht).2]
        with y hy h1 h2 hlP he
      refine Or.inl ⟨rfl, m, ?_⟩
      have hper : F (Sum.inl i) (y.1, y.2.2 - m) = F (Sum.inl i) (y.1, y.2.2) := by
        simpa using ((h.periodic i y.1 hlP).int_mul m).sub_eq y.2.2
      linarith [hy h1 (mem_univ _) (he.trans hper.symm)]
    · simp only [Sum.elim_inr] at hk
      subst hk
      filter_upwards [(h.eventually_local_embedded S.isProperImmersionFamily (Sum.inr i) ht).2]
        with y hy h1 h2 _ he
      exact Or.inl ⟨rfl, (hy h1 h2 he).symm⟩
  -- a double point
  have hpt : ComponentParam.point S.circle S.arc ((k, t) : ComponentParam c a) =
      ComponentParam.point S.circle S.arc (k', t') := by
    rw [← h.centre (k, t) hpv, ← h.centre (k', t') hqv]
    exact hne
  set x : S.doublePoints := ⟨_, (Set.Finite.mem_toFinset _).2
    ⟨(k, t), (k', t'), hpv, hqv, hsame, rfl, hpt.symm⟩⟩
  have hxv : ComponentParam.point S.circle S.arc ((k, t) : ComponentParam c a) = (x : M) := rfl
  have hint : J.IsInteriorPoint (x : M) := S.interior_of_double _ _ hpv hqv hpt hsame
  have hin : ∀ (l : Fin c ⊕ Fin a) (s : ℝ) (hs : s ∈ componentDomain l),
      ComponentParam.point S.circle S.arc ((l, s) : ComponentParam c a) = (x : M) →
        componentDomain l ∈ 𝓝 s := by
    intro l s hs hxs
    rcases l with i | i
    · exact univ_mem
    · have hb : ¬J.IsBoundaryPoint (S.arc i s) :=
        (J.isInteriorPoint_iff_not_isBoundaryPoint _).1 ((show S.arc i s = _ from hxs) ▸ hint)
      rw [S.isProperImmersionFamily.arc_boundary i s hs, not_or] at hb
      exact Icc_mem_nhds (lt_of_le_of_ne hs.1 (Ne.symm hb.1)) (lt_of_le_of_ne hs.2 hb.2)
  have hcd : ∀ (l : Fin c ⊕ Fin a) (s : ℝ) (hs : s ∈ componentDomain l),
      ComponentParam.point S.circle S.arc ((l, s) : ComponentParam c a) = (x : M) →
        ContDiffAt ℝ ∞ (extChartAt J (x : M) ∘ F l) (z, s) ∧
        fderiv ℝ (extChartAt J (x : M) ∘ F l) (z, s) (0, 1) =
          ComponentParam.velocity J S.circle S.arc ((l, s) : ComponentParam c a) ∧
        fderiv ℝ (extChartAt J (x : M) ∘ F l) (z, s) (e x, 0) =
          velocityWithin J (fun u : ℝ => F l (z + u • e x, s)) univ 0 := by
    intro l s hs hxs
    have hF : F l (z, s) = (x : M) := (h.centre (l, s) (ComponentParam.isValid_iff.2 hs)).trans hxs
    have hFat : ContMDiffAt 𝓘(ℝ, Λ × ℝ) J ∞ (F l) (z, s) :=
      (h.smooth l).contMDiffAt (inter_mem ((h.isOpen l).mem_nhds (h.mem l s hs))
        (prod_mem_nhds univ_mem (hin l s hs hxs)))
    have hg : ContDiffAt ℝ ∞ (extChartAt J (x : M) ∘ F l) (z, s) :=
      contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (I := J) (n := ∞) (x := (x : M))
        (by rw [hF]; exact mem_chart_source H _)).comp _ hFat)
    have hD := (hg.differentiableAt (by simp)).hasFDerivAt
    refine ⟨hg, ?_, ?_⟩
    · have h1 := hD.comp_hasDerivAt s ((hasDerivAt_const s z).prodMk (hasDerivAt_id s))
      have h2 := hasDerivWithinAt_extChartAt_self
        (h.mdifferentiableWithinAt_curve (h.mem l s hs) hs)
      rw [show F l (z, s) = (x : M) from hF] at h2
      rw [(h2.hasDerivAt (hin l s hs hxs)).unique h1 |>.symm,
        ComponentParam.velocity_eq_mfderivWithin]
      exact h.velocityWithin_centre l hs
    · have hline : HasDerivAt (fun u : ℝ => (z + u • e x, s)) ((e x, 0) : Λ × ℝ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (e x)).const_add z).prodMk
          (hasDerivAt_const (0 : ℝ) s)
      have h1 := (show HasFDerivAt (extChartAt J (x : M) ∘ F l) _ (z + (0 : ℝ) • e x, s) by
        simpa using hD).comp_hasDerivAt 0 hline
      have hm : MDifferentiableWithinAt 𝓘(ℝ) J (fun u : ℝ => F l (z + u • e x, s)) univ 0 := by
        refine (((show ContMDiffAt 𝓘(ℝ, Λ × ℝ) J ∞ (F l) (z + (0 : ℝ) • e x, s) by
          simpa using hFat).comp (0 : ℝ) (ContDiff.contMDiff (by fun_prop)).contMDiffAt)
          ).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt
      have h2 := hasDerivWithinAt_extChartAt_self hm
      simp only [zero_smul, add_zero, hF] at h2
      exact ((hasDerivWithinAt_univ.1 h2).unique h1).symm
  obtain ⟨hg, hgv, hge⟩ := hcd k t ht hxv
  obtain ⟨hg', hgv', hge'⟩ := hcd k' t' ht' hpt.symm
  set g := extChartAt J (x : M) ∘ F k
  set g' := extChartAt J (x : M) ∘ F k'
  let π : Λ →L[ℝ] Λ := ContinuousLinearMap.id ℝ Λ - (φ x).smulRight (e x)
  let P₁ : Λ × ℝ × ℝ →L[ℝ] Λ × ℝ := (ContinuousLinearMap.fst ℝ Λ _).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Λ _))
  let P₂ : Λ × ℝ × ℝ →L[ℝ] Λ × ℝ := (ContinuousLinearMap.fst ℝ Λ _).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Λ _))
  let L : Λ × ℝ × ℝ →L[ℝ] Λ × E := (π.comp (ContinuousLinearMap.fst ℝ Λ _)).prod
    ((fderiv ℝ g (z, t)).comp P₁ - (fderiv ℝ g' (z, t')).comp P₂)
  set Ψ : Λ × ℝ × ℝ → Λ × E := fun y => (π y.1, g (y.1, y.2.1) - g' (y.1, y.2.2))
  have hΨ : HasStrictFDerivAt Ψ L (z, t, t') :=
    (π.comp (ContinuousLinearMap.fst ℝ Λ _)).hasStrictFDerivAt.prodMk
      (((hg.hasStrictFDerivAt (by simp)).comp (z, t, t') P₁.hasStrictFDerivAt).sub
        ((hg'.hasStrictFDerivAt (by simp)).comp (z, t, t') P₂.hasStrictFDerivAt))
  have hL : Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨dl, b, b'⟩ := v
    simp only [L, P₁, P₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_apply,
      Prod.mk_eq_zero] at hv
    obtain ⟨hw, hv⟩ := hv
    have hdl : dl = φ x dl • e x := by simpa [π, sub_eq_zero] using hw
    rw [show ((dl, b) : Λ × ℝ) = φ x dl • (e x, (0 : ℝ)) + b • ((0 : Λ), (1 : ℝ)) by
        simpa using hdl,
      show ((dl, b') : Λ × ℝ) = φ x dl • (e x, (0 : ℝ)) + b' • ((0 : Λ), (1 : ℝ)) by
        simpa using hdl] at hv
    simp only [map_add, map_smul, hgv, hgv', hge, hge'] at hv
    have := Fintype.linearIndependent_iff.1 (hsep x (k, t) (k', t') hpv hqv hxv hpt.symm hsame)
      ![b, -b', φ x dl] (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, smul_sub, neg_smul]
        rw [← hv]
        abel)
    have h0 := this 0
    have h1 := this 1
    have h2 := this 2
    simp at h0 h1 h2
    rw [hdl, h2, zero_smul, h0, h1]
    rfl
  have hinj := eventually_injective_of_hasStrictFDerivAt hΨ hL
  have hπc : Continuous fun y : Λ × ℝ × ℝ => (y, (π y.1, t, t')) := by fun_prop
  have hπz : π z = z := by simp [π, hφz x]
  have hlim : Tendsto (fun y : Λ × ℝ × ℝ => (y, (π y.1, t, t'))) (𝓝 (z, t, t'))
      (𝓝 ((z, t, t'), (z, t, t'))) := by
    simpa [hπz] using hπc.tendsto (z, t, t')
  have hfix' : ∀ᶠ y : Λ × ℝ × ℝ in 𝓝 (z, t, t'),
      φ x (π y.1) = 0 → F k (π y.1, t) = F k' (π y.1, t') := by
    have hc : Tendsto (fun y : Λ × ℝ × ℝ => π y.1) (𝓝 (z, t, t')) (𝓝 z) := by
      simpa [hπz, Function.comp_def] using (π.continuous.comp continuous_fst).tendsto (z, t, t')
    exact hc.eventually (hfix x (k, t) (k', t') hpv hqv hxv hpt.symm hsame)
  filter_upwards [hlim.eventually hinj, hfix'] with y hy hyf h1 h2 _ he
  have hφπ : φ x (π y.1) = 0 := by simp [π, hφe x]
  have hππ : π (π y.1) = π y.1 := by
    conv_lhs => rw [show π (π y.1) = π y.1 - φ x (π y.1) • e x from rfl, hφπ, zero_smul, sub_zero]
  have heq := hy (by simp [Ψ, hππ, g, g', he, hyf hφπ])
  obtain ⟨h₁, h₂, h₃⟩ : y.1 = π y.1 ∧ y.2.1 = t ∧ y.2.2 = t' := by
    simpa [Prod.ext_iff] using heq
  exact Or.inr ⟨x, by rw [h₁]; exact hφπ, by rw [h₂], by rw [h₃]; exact hpt.symm⟩

end IsImmersionDeformation

end Canon
