import Canon.Lemmas.Manifold3.SeifertBlocks.Coordinates
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.PullbackBilinearSection
import Canon.Lemmas.Manifold3.SeifertBlocks.CircleField
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The connection form and the fibre-stretched metrics of Seifert blocks

For positive multiplicities `β i` the connection form of the chart and the cone metric of the base
extend over the cores of the solid tori: a smooth one-form with value `1` on the generator of the
circle action and smooth metrics in which the fibres have length `2π ε`.

## Main results

* `Manifold3.SeifertBlocks.contactForm`, `Manifold3.SeifertBlocks.contactMetric`: the form and the
  metrics.
* `Manifold3.SeifertBlocks.contactForm_chart`, `contactBilin_chart`, `contactForm_torus`,
  `contactBilin_torus`: their pull-backs to the chart and to the solid tori.
* `Manifold3.SeifertBlocks.isSmoothForm_contactForm`: the form is smooth.
* `Manifold3.SeifertBlocks.contactBilin_circleField`, `contactBilin_stretch`: the form is dual to
  the generator, and the metrics differ along it.
-/

open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- The chart and the solid tori as one family. -/
def blockMap (B : SeifertBlocks o α β a b) : Option (Fin 3) → ℝ × ℂ → M :=
  fun k => k.elim B.chart B.torus

/-- A preimage of a point in the chart, or on the core of a solid torus. -/
def blockSource (B : SeifertBlocks o α β a b) (x : M) : Option (Fin 3) × (ℝ × ℂ) :=
  open Classical in
  if h : ∃ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) ∧ B.chart p = x then (none, h.choose)
  else if h' : ∃ q : Fin 3 × ℝ, B.torus q.1 (q.2, 0) = x then
    (some h'.choose.1, (h'.choose.2, 0))
  else (none, 0)

/-- The inverse of the differential of the block map at the chosen preimage. -/
def coframe (B : SeifertBlocks o α β a b) (x : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.blockMap (B.blockSource x).1) (B.blockSource x).2 :
    ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).inverse

/-- The connection form in the coordinates of a block. -/
def blockForm (α β : Fin 3 → ℤ) : Option (Fin 3) × (ℝ × ℂ) → (ℝ × ℂ →L[ℝ] ℝ) :=
  fun q => q.1.elim (chartForm α β q.2.2) (coreForm β)

/-- The metric in the coordinates of a block. -/
def blockMetric (α β b : Fin 3 → ℤ) (ε : ℝ) :
    Option (Fin 3) × (ℝ × ℂ) → (ℝ × ℂ →L[ℝ] ℝ × ℂ →L[ℝ] ℝ) :=
  fun q => q.1.elim (chartMetric α β ε q.2.2) fun i => coreMetric β b i ε q.2.2

/-- The connection form. -/
def contactForm (B : SeifertBlocks o α β a b) (x : M) : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
      ((blockForm α β (B.blockSource x)).comp (B.coframe x))

/-- The bilinear form of the metric with fibres of length `2π ε`. -/
def contactBilin (B : SeifertBlocks o α β a b) (ε : ℝ) (x : M) :
    TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
  show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
    (blockMetric α β b ε (B.blockSource x)).bilinearComp (B.coframe x) (B.coframe x)

variable (B : SeifertBlocks o α β a b)

/-- The value of the connection form. -/
theorem contactForm_apply (x : M) (v : TangentSpace (𝓡 3) x) :
    B.contactForm x ![v] = blockForm α β (B.blockSource x) (B.coframe x v) :=
  rfl

/-- The value of the bilinear form of the metric. -/
theorem contactBilin_apply (ε : ℝ) (x : M) (v w : TangentSpace (𝓡 3) x) :
    B.contactBilin ε x v w =
      blockMetric α β b ε (B.blockSource x) (B.coframe x v) (B.coframe x w) :=
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- A periodic map has periodic differentials. -/
private theorem mfderiv_eq_of_shift {T : ℝ × ℂ → M} {p c : ℝ × ℂ}
    (h : ∀ᶠ q in 𝓝 p, T (q + c) = T q)
    (hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (p + c)) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (p + c) := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q => q + c) p
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) :=
    ((hasFDerivAt_id p).add_const c).hasMFDerivAt
  have h2 : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T ∘ fun q => q + c) p :=
    (EventuallyEq.mfderiv_eq (f₁ := T ∘ fun q => q + c) (f := T) h).symm
  rw [h2, mfderiv_comp p hT hd.mdifferentiableAt, hd.mfderiv]
  exact ContinuousLinearMap.comp_id _

omit [IsManifold (𝓡 3) ∞ M] in
/-- The inverse of a bijective differential inverts it. -/
private theorem inverse_mfderiv_apply {T : ℝ × ℂ → M} {p : ℝ × ℂ}
    (hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ T p) (u : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).inverse
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p u) = u := by
  have h : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p).inverse (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p u) = u := by
    rw [← hT.mfderivToContinuousLinearEquiv_coe (by simp), ContinuousLinearMap.inverse_equiv]
    exact ContinuousLinearEquiv.symm_apply_apply _ u
  exact h

variable (hβ : ∀ i, 0 < β i)

include hβ in
/-- The coframe at a point of the chart. -/
theorem exists_blockSource_chart {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    (∃ φ, B.blockSource (B.chart p) = (none, (φ, p.2))) ∧
      ∀ u : ℝ × ℂ, B.coframe (B.chart p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p u) = u := by
  have h : ∃ q : ℝ × ℂ, q.2 ∈ ({0, 1}ᶜ : Set ℂ) ∧ B.chart q = B.chart p := ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hs⟩ : ∃ q : ℝ × ℂ, q.2 ∈ ({0, 1}ᶜ : Set ℂ) ∧
      B.blockSource (B.chart p) = (none, q) ∧ B.chart q = B.chart p :=
    ⟨h.choose, h.choose_spec.1, by rw [blockSource, dif_pos h], h.choose_spec.2⟩
  obtain ⟨hz, k, hk⟩ := (B.chart_eq_iff hβ q.1 p.1 hq hp).1 hs.2
  refine ⟨⟨q.1, by rw [hs.1, ← hz]⟩, fun u => ?_⟩
  have hqp : q + (-((k : ℝ) * (2 * Real.pi)), 0) = p :=
    Prod.ext (by simp only [Prod.fst_add]; linarith) (by simpa using hz)
  have hd : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart q : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p := by
    rw [← hqp]
    refine mfderiv_eq_of_shift ?_ ?_
    · filter_upwards [((toFinite _).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hq]
        with r hr
      refine (B.chart_eq_iff hβ _ r.1 (by simpa using hr) hr).2 ⟨by simp, -k, ?_⟩
      simp
    · rw [hqp]
      exact (B.contMDiffAt_chart hβ hp).mdifferentiableAt (by simp)
  rw [coframe, hs.1]
  change (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart q : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).inverse _ = u
  rw [hd]
  exact inverse_mfderiv_apply (B.isLocalDiffeomorphAt_chart hβ hp) u

include hβ in
/-- The coframe at a point of a core. -/
theorem exists_blockSource_core (i : Fin 3) (t : ℝ) :
    (∃ t', B.blockSource (B.torus i (t, 0)) = (some i, (t', 0))) ∧
      ∀ u : ℝ × ℂ, B.coframe (B.torus i (t, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, 0) u) = u := by
  have h : ¬∃ q : ℝ × ℂ, q.2 ∈ ({0, 1}ᶜ : Set ℂ) ∧ B.chart q = B.torus i (t, 0) :=
    fun ⟨q, hq, he⟩ => B.torus_zero_ne_chart hβ i t q.1 hq he.symm
  have h' : ∃ q : Fin 3 × ℝ, B.torus q.1 (q.2, 0) = B.torus i (t, 0) := ⟨(i, t), rfl⟩
  obtain ⟨⟨j, t'⟩, hs, he⟩ : ∃ q : Fin 3 × ℝ,
      B.blockSource (B.torus i (t, 0)) = (some q.1, (q.2, 0)) ∧
        B.torus q.1 (q.2, 0) = B.torus i (t, 0) :=
    ⟨h'.choose, by rw [blockSource, dif_neg h, dif_pos h'], h'.choose_spec⟩
  obtain ⟨rfl, -, k, hk⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 he
  refine ⟨⟨t', hs⟩, fun u => ?_⟩
  have hqp : ((t', 0) : ℝ × ℂ) + (-((k : ℝ) * (2 * Real.pi)), 0) = (t, 0) :=
    Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp)
  have hd : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus j) (t', 0) :
        ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus j) (t, 0) := by
    rw [← hqp]
    refine mfderiv_eq_of_shift ?_ ((B.contMDiff_torus j).mdifferentiableAt (by simp))
    exact Eventually.of_forall fun r =>
      (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, by simp, -k, by simp⟩
  rw [coframe, hs]
  change (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus j) (t', 0) :
    ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).inverse _ = u
  rw [hd]
  exact inverse_mfderiv_apply (B.isLocalDiffeomorph_torus j (t, 0)) u

include hβ in
/-- **The connection form in the chart.** -/
theorem contactForm_chart {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (u : ℝ × ℂ) :
    B.contactForm (B.chart p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p u] =
      chartForm α β p.2 u := by
  obtain ⟨⟨φ, hs⟩, hc⟩ := B.exists_blockSource_chart hβ hp
  rw [contactForm_apply, hs, hc]
  rfl

include hβ in
/-- **The metric in the chart.** -/
theorem contactBilin_chart (ε : ℝ) {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (u u' : ℝ × ℂ) :
    B.contactBilin ε (B.chart p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p u)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p u') = chartMetric α β ε p.2 u u' := by
  obtain ⟨⟨φ, hs⟩, hc⟩ := B.exists_blockSource_chart hβ hp
  rw [contactBilin_apply, hs, hc, hc]
  rfl

include hβ in
/-- Near a point of a solid torus off the core, the torus factors through the chart. -/
theorem exists_torus_factor (i : Fin 3) {p : ℝ × ℂ} (hw : p.2 ≠ 0) (hw' : ‖p.2‖ < 1 / 2) :
    ∃ (q : ℝ × ℂ) (D : ℝ × ℂ →L[ℝ] ℝ × ℂ), q.2 ∈ ({0, 1}ᶜ : Set ℂ) ∧
      B.torus i p = B.chart q ∧
      (∀ u, (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) p u : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart q (D u)) ∧
      (chartForm α β q.2).comp D = coreForm β i ∧
      ∀ ε, (chartMetric α β ε q.2).bilinearComp D D = coreMetric β b i ε p.2 := by
  obtain ⟨t, w⟩ := p
  obtain ⟨κ, D, hκ, hD, h0, h1, hf, hg⟩ := exists_cuspTransition (α := α) B.det hβ i (t := t) hw hw'
  have hq : (κ (t, w)).2 ∈ ({0, 1}ᶜ : Set ℂ) := by simp [h0, h1]
  have he : ∀ᶠ r in 𝓝 (t, w), B.torus i r = (B.chart ∘ κ) r := by
    filter_upwards [hκ] with r ⟨u, θ, hu, hr, hk⟩
    rw [show r = (r.1, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) from Prod.ext rfl hr,
      B.torus_eq_chart hβ i r.1 hu.le θ, comp_apply, ← hr, Prod.mk.eta, hk]
  refine ⟨κ (t, w), D, hq, he.self_of_nhds, fun u => ?_, hf, hg⟩
  have hm := mfderiv_comp_apply (t, w) ((B.contMDiffAt_chart hβ hq).mdifferentiableAt (by simp))
    hD.hasMFDerivAt.mdifferentiableAt u
  rw [hD.hasMFDerivAt.mfderiv] at hm
  refine Eq.trans ?_ hm
  exact congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L u)
    (EventuallyEq.mfderiv_eq (f₁ := B.torus i) (f := B.chart ∘ κ) he)

include hβ in
/-- **The connection form in the solid tori.** -/
theorem contactForm_torus (i : Fin 3) {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 2) (u : ℝ × ℂ) :
    B.contactForm (B.torus i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) p u] =
      coreForm β i u := by
  obtain ⟨t, w⟩ := p
  rcases eq_or_ne w 0 with rfl | hw
  · obtain ⟨⟨t', hs⟩, hc⟩ := B.exists_blockSource_core hβ i t
    rw [contactForm_apply, hs, hc]
    rfl
  · obtain ⟨q, D, hq, hx, hd, hf, -⟩ := B.exists_torus_factor hβ i (p := (t, w)) hw hp
    have h := (B.contactForm_chart hβ hq (D u)).trans (congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L u) hf :)
    rw [← h, hd u]
    exact congrArg (fun x : M => (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from
      B.contactForm x) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart q (D u)]) hx

include hβ in
/-- **The metric in the solid tori.** -/
theorem contactBilin_torus (ε : ℝ) (i : Fin 3) {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 2) (u u' : ℝ × ℂ) :
    B.contactBilin ε (B.torus i p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) p u)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) p u') = coreMetric β b i ε p.2 u u' := by
  obtain ⟨t, w⟩ := p
  rcases eq_or_ne w 0 with rfl | hw
  · obtain ⟨⟨t', hs⟩, hc⟩ := B.exists_blockSource_core hβ i t
    rw [contactBilin_apply, hs, hc, hc]
    rfl
  · obtain ⟨q, D, hq, hx, hd, -, hg⟩ := B.exists_torus_factor hβ i (p := (t, w)) hw hp
    have h := (B.contactBilin_chart hβ ε hq (D u) (D u')).trans
      (congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ × ℂ →L[ℝ] ℝ => L u u') (hg ε) :)
    rw [← h, hd u, hd u']
    exact congrArg (fun x : M => (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)
      →L[ℝ] ℝ from B.contactBilin ε x) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart q (D u))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart q (D u'))) hx

/-- The metric of the chart depends smoothly on the point. -/
theorem contDiffAt_chartMetric (hβ : ∀ i, β i ≠ 0) (ε : ℝ) {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => chartMetric α β ε q.2) p := by
  obtain ⟨h0, h1⟩ : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
  have hf : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => chartForm α β q.2) p :=
    contDiffAt_const.add (((contDiffAt_connectionForm h0 h1).comp p contDiffAt_snd).clm_comp
      contDiffAt_const)
  have : IsBoundedSMul ℝ (ℝ × ℂ →L[ℝ] ℝ × ℂ →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
      ContinuousLinearMap.toNormedSpace
  exact (((Manifold.contDiff_bilinearComp_self (E := ℝ × ℂ) (F := ℝ)).contDiffAt.comp p
    (contDiffAt_const.prodMk hf)).const_smul (ε ^ 2)).add
      ((((contDiffAt_baseDensity hβ h0 h1).comp p contDiffAt_snd).pow 2).smul contDiffAt_const)

/-- The metric of a solid torus depends smoothly on the point. -/
theorem contDiff_coreMetric (i : Fin 3) (ε : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => coreMetric β b i ε q.2 := by
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℂ => coreHorizontal β b i q.2 := by
    unfold coreHorizontal
    fun_prop
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => (planeInner, coreHorizontal β b i q.2) :=
    contDiff_const.prodMk hh
  exact contDiff_const.add (ContDiff.comp
    (g := fun p : (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) × (ℝ × ℂ →L[ℝ] ℂ) => p.1.bilinearComp p.2 p.2)
    (f := fun q : ℝ × ℂ => (planeInner, coreHorizontal β b i q.2))
    Manifold.contDiff_bilinearComp_self h1)

include hβ in
/-- A point is in the chart or near a core. -/
theorem forall_blocks {P : M → Prop}
    (hc : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → P (B.chart p))
    (ht : ∀ i t, P (B.torus i (t, 0))) (x : M) : P x := by
  rcases B.exists_eq_chart_or_core hβ x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  exacts [hc (φ, z) hz, ht i t]

/-- The open set near a core on which the torus is used. -/
theorem eventually_norm_lt (t : ℝ) :
    ∀ᶠ q : ℝ × ℂ in 𝓝 (t, 0), ‖q.2‖ < 1 / 2 :=
  continuousAt_snd.norm.eventually_lt_const (by simp)

include hβ in
/-- **The connection form is smooth.** -/
theorem isSmoothForm_contactForm : IsSmoothForm (𝓡 3) B.contactForm := by
  refine isSmoothForm_of_forall_contDiffWithinAt (B.forall_blocks hβ (fun p hp => ?_) fun i t => ?_)
  · obtain ⟨h0, h1⟩ : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
    refine contDiffWithinAt_formInChart_of_pullback (B.isLocalDiffeomorphAt_chart hβ hp)
      (G := fun q => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℂ) ℝ (0 : Fin 1)
        (chartForm α β q.2)) ?_ ?_
    · exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℝ)
        (0 : Fin 1)).contDiff).contDiffAt.comp p (contDiffAt_const.add
          (((contDiffAt_connectionForm h0 h1).comp p contDiffAt_snd).clm_comp contDiffAt_const))
    · filter_upwards [((toFinite _).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hp]
        with q hq
      refine ContinuousAlternatingMap.ext fun v => ?_
      exact B.contactForm_chart hβ hq (v 0)
  · refine contDiffWithinAt_formInChart_of_pullback (B.isLocalDiffeomorph_torus i (t, 0))
      (G := fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℂ) ℝ (0 : Fin 1)
        (coreForm β i)) contDiffAt_const ?_
    filter_upwards [eventually_norm_lt t] with q hq
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact B.contactForm_torus hβ i hq (v 0)

include hβ in
/-- The bilinear form of the metric is a smooth section. -/
theorem contMDiff_contactBilin (ε : ℝ) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ,
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∞
      fun x : M => TotalSpace.mk'
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) x
        (B.contactBilin ε x) := by
  refine B.forall_blocks hβ (fun p hp => ?_) fun i t => ?_
  · refine contMDiffAt_bilinearSection_of_pullback (B.isLocalDiffeomorphAt_chart hβ hp)
      (contDiffAt_chartMetric (α := α) (fun i => (hβ i).ne') ε hp) ?_
    filter_upwards [((toFinite _).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hp]
      with q hq u u'
    exact B.contactBilin_chart hβ ε hq u u'
  · refine contMDiffAt_bilinearSection_of_pullback (B.isLocalDiffeomorph_torus i (t, 0))
      (contDiff_coreMetric (β := β) (b := b) i ε).contDiffAt ?_
    filter_upwards [eventually_norm_lt t] with q hq u u'
    exact B.contactBilin_torus hβ ε i hq u u'

/-- The bilinear form of the metric is symmetric. -/
theorem contactBilin_symm (ε : ℝ) (x : M) (v w : TangentSpace (𝓡 3) x) :
    B.contactBilin ε x v w = B.contactBilin ε x w v := by
  rw [contactBilin_apply, contactBilin_apply]
  rcases h : B.blockSource x with ⟨_ | i, q⟩ <;>
    simp [blockMetric, chartMetric, coreMetric, mul_comm, real_inner_comm]

include hβ in
/-- The bilinear form of the metric is positive. -/
theorem contactBilin_pos {ε : ℝ} (hε : ε ≠ 0) :
    ∀ (x : M) (v : TangentSpace (𝓡 3) x), v ≠ 0 → 0 < B.contactBilin ε x v v := by
  refine B.forall_blocks hβ (fun p hp v hv => ?_) fun i t v hv => ?_
  · obtain ⟨u, rfl⟩ : ∃ u : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p u = v :=
      (B.bijective_mfderiv_chart hβ hp).2 v
    obtain ⟨h0, h1⟩ : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
    rw [B.contactBilin_chart hβ ε hp]
    have hd := baseDensity_pos hβ h0 h1
    rcases eq_or_ne (u : ℝ × ℂ).2 0 with h | h
    · have h' : (u : ℝ × ℂ).1 ≠ 0 := fun h' => hv (by
        rw [show u = (0 : ℝ × ℂ) from Prod.ext h' h]; exact map_zero _)
      simp [chartMetric, chartForm, h]
      exact mul_pos (by positivity) (mul_self_pos.2 h')
    · simp [chartMetric]
      have h2 := norm_pos_iff.2 h
      nlinarith [mul_self_nonneg (chartForm α β p.2 (u : ℝ × ℂ)), sq_nonneg ε,
        mul_pos (pow_pos hd 2) (pow_pos h2 2)]
  · have hb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, 0)) :=
      ((B.isLocalDiffeomorph_torus i (t, 0)).mfderivToContinuousLinearEquiv (by simp)).bijective
    obtain ⟨u, rfl⟩ : ∃ u : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, 0) u = v :=
      hb.2 v
    rw [B.contactBilin_torus hβ ε i (p := (t, 0)) (by simp)]
    have hne : (β i : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hβ i).ne'
    rcases eq_or_ne (u : ℝ × ℂ).2 0 with h | h
    · have h' : (u : ℝ × ℂ).1 ≠ 0 := fun h' => hv (by
        rw [show u = (0 : ℝ × ℂ) from Prod.ext h' h]; exact map_zero _)
      simp [coreMetric, coreForm, coreHorizontal, h]
      exact mul_pos (by positivity) (mul_self_pos.2 (mul_ne_zero (inv_ne_zero hne) h'))
    · simp [coreMetric, coreHorizontal]
      have h2 := norm_pos_iff.2 h
      nlinarith [mul_self_nonneg (coreForm β i (u : ℝ × ℂ)), sq_nonneg ε, pow_pos h2 2]

/-- **The metric with fibres of length `2π ε`.** -/
def contactMetric {ε : ℝ} (hε : ε ≠ 0) :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x) where
  inner := B.contactBilin ε
  symm := B.contactBilin_symm ε
  pos := B.contactBilin_pos hβ hε
  isVonNBounded x := isVonNBounded_setOf_posDef_lt_one
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from B.contactBilin ε x)
    (B.contactBilin_pos hβ hε x)
  contMDiff := B.contMDiff_contactBilin hβ ε

/-- The inner products of the metric are the values of the bilinear form. -/
theorem contactMetric_inner {ε : ℝ} (hε : ε ≠ 0) (x : M) :
    (B.contactMetric hβ hε).inner x = B.contactBilin ε x :=
  rfl

/-- The metrics differ along the connection form only. -/
theorem contactBilin_stretch (ε : ℝ) (x : M) (v w : TangentSpace (𝓡 3) x) :
    B.contactBilin ε x v w = B.contactBilin 1 x v w +
      (ε ^ 2 - 1) * (B.contactForm x ![v] * B.contactForm x ![w]) := by
  rw [contactBilin_apply, contactBilin_apply, contactForm_apply, contactForm_apply]
  rcases h : B.blockSource x with ⟨_ | i, q⟩ <;>
    simp [blockMetric, blockForm, chartMetric, coreMetric] <;> ring

include hβ in
/-- The generator in the chart. -/
theorem circleField_chart {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    B.circleField (B.chart p) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p ((1, 0) : ℝ × ℂ) := by
  have hc : (fun s => B.circleAction s (B.chart p)) = B.chart ∘ fun s : ℝ => (p.1 + s, p.2) :=
    funext fun s => B.circleAction_chart hβ s p.1 hp
  rw [circleField, hc]
  exact mfderiv_comp_one (((hasDerivAt_id (0 : ℝ)).const_add p.1).prodMk (hasDerivAt_const 0 p.2))
    (by simp) ((B.contMDiffAt_chart hβ hp).mdifferentiableAt (by simp))

include hβ in
/-- **The connection form is dual to the generator.** -/
theorem contactBilin_circleField (ε : ℝ) :
    ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      B.contactBilin ε x (B.circleField x) v = ε ^ 2 * B.contactForm x ![v] := by
  refine B.forall_blocks hβ (fun p hp v => ?_) fun i t v => ?_
  · obtain ⟨u, rfl⟩ : ∃ u : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p u = v :=
      (B.bijective_mfderiv_chart hβ hp).2 v
    rw [B.circleField_chart hβ hp, B.contactBilin_chart hβ ε hp, B.contactForm_chart hβ hp]
    simp [chartMetric, chartForm]
  · have hb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, 0)) :=
      ((B.isLocalDiffeomorph_torus i (t, 0)).mfderivToContinuousLinearEquiv (by simp)).bijective
    obtain ⟨u, rfl⟩ : ∃ u : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, 0) u = v :=
      hb.2 v
    have hne : (β i : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hβ i).ne'
    rw [B.circleField_torus i, B.contactBilin_torus hβ ε i (p := (t, 0)) (by simp),
      B.contactForm_torus hβ i (p := (t, 0)) (by simp)]
    simp [coreMetric, coreForm, coreHorizontal, hne]

include hβ in
/-- The connection form is `1` on the generator. -/
theorem contactForm_circleField :
    ∀ x : M, B.contactForm x ![B.circleField x] = 1 := by
  refine B.forall_blocks hβ (fun p hp => ?_) fun i t => ?_
  · rw [B.circleField_chart hβ hp, B.contactForm_chart hβ hp]
    simp [chartForm]
  · have hne : (β i : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hβ i).ne'
    rw [B.circleField_torus i, B.contactForm_torus hβ i (p := (t, 0)) (by simp)]
    simp [coreForm, hne]

end Manifold3.SeifertBlocks
