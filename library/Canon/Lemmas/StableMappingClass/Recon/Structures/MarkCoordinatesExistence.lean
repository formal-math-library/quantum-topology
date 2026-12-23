/-
Fields of coordinates at the marks exist over compact sets of framed curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Structures.MarkCoordinates
import Canon.Lemmas.StableMappingClass.Recon.Structures.MarkReading

/-!
# Existence of fields of coordinates at the marks

A compact set of framed curves is covered by finitely many charts with coordinates at the marks.
The readings averaged by the weights vanish at the marks, send the vectors to one and are smooth
along holomorphically framed families; on small tubes round the sections they are injective.

## Main definitions

* `StableMappingClass.Recon.MarkChart.average`: the averaged reading.
* `StableMappingClass.Recon.MarkChart.nearMark`: the points that go into given sets of the charts.
* `StableMappingClass.Recon.MarkChart.tube`: the tubes round the sections.

## Main results

* `StableMappingClass.Recon.exists_markCoordinates`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- Differentials of sums of functions. -/
theorem hasMFDerivAt_sum_fun {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {ι : Type*}
    (s : Finset ι) {f : ι → M → ℂ} {f' : ι → ℂ →L[ℝ] ℂ} {x : M}
    (h : ∀ i ∈ s, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f i) x (f' i)) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => ∑ i ∈ s, f i y) x (∑ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hasMFDerivAt_const (0 : ℂ) x
  | insert i s hi ih =>
    have e₁ : (fun y => ∑ k ∈ insert i s, f k y) = f i + fun y => ∑ k ∈ s, f k y :=
      funext fun y => Finset.sum_insert hi
    have e₂ : ∑ k ∈ insert i s, f' k = f' i + ∑ k ∈ s, f' k := Finset.sum_insert hi
    rw [e₁]
    refine (congrArg (HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) _ x) e₂).mpr ?_
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

namespace MarkChart

variable {g n d : ℕ} {B : BallFamilyData g n d} {v : Framing B}

/-- The tube of a radius round the section, in the fibred chart. -/
def tube (a : MarkChart g n d) (r : ℝ) (j : Fin n) : Set a.family.total :=
  ((a.fibred j).source ∩ a.family.proj ⁻¹' ball 0 1 ∩
      (fun x => a.family.sect j (a.family.proj x)) ⁻¹' (a.fibred j).source) ∩
    (fun x => ‖(a.fibred j x).1 - (a.fibred j (a.family.sect j (a.family.proj x))).1‖) ⁻¹' Iio r

/-- The tube is open. -/
theorem isOpen_tube (a : MarkChart g n d) (r : ℝ) (j : Fin n) : IsOpen (a.tube r j) := by
  have hs : ContinuousOn (fun x => a.family.sect j (a.family.proj x))
      ((a.fibred j).source ∩ a.family.proj ⁻¹' ball 0 1) :=
    (a.family.isSection_sect j).1.continuousOn.comp a.family.continuous_proj.continuousOn
      fun _ h => h.2
  have ho := hs.isOpen_inter_preimage ((a.fibred j).open_source.inter
    (isOpen_ball.preimage a.family.continuous_proj)) (a.fibred j).open_source
  exact (((continuous_fst.comp_continuousOn (a.fibred j).continuousOn).mono fun _ h => h.1.1).sub
    (continuous_fst.comp_continuousOn ((a.fibred j).continuousOn.comp (hs.mono inter_subset_left)
      fun _ h => h.2))).norm.isOpen_inter_preimage ho isOpen_Iio

/-- It contains the marks over the chart. -/
theorem mark_mem_tube (a : MarkChart g n d) {r : ℝ} (hr : 0 < r) (j : Fin n)
    {q : BallBase d × (Fin n → ℂˣ)} (hq : q ∈ a.params) :
    a.family.incl q.1 ((a.family.curve q.1).mark j) ∈ a.tube r j := by
  refine ⟨⟨⟨a.mark_mem j q hq, ?_⟩, ?_⟩, ?_⟩
  · change a.family.proj _ ∈ ball (0 : Fin d → ℂ) 1
    rw [a.family.proj_incl]
    exact q.1.2
  all_goals simp only [mem_preimage, a.family.proj_incl, ← (a.family.isFibre_incl q.1).2.2.2.2 j]
  · exact a.mark_mem j q hq
  · simpa using hr

/-- Points in shrinking tubes over converging parameters tend to the mark. -/
theorem tendsto_of_mem_tube (a : MarkChart g n d) {j : Fin n} {q : ℕ → BallBase d × (Fin n → ℂˣ)}
    {q₀ : BallBase d × (Fin n → ℂˣ)} (hq₀ : q₀ ∈ a.params) (hq : Tendsto q atTop (𝓝 q₀))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) {x : ℕ → a.family.total}
    (hx : ∀ m, x m ∈ a.tube (r m) j) (hp : ∀ m, a.family.proj (x m) = (q m).1) :
    Tendsto x atTop (𝓝 (a.family.incl q₀.1 ((a.family.curve q₀.1).mark j))) := by
  set y₀ := a.family.incl q₀.1 ((a.family.curve q₀.1).mark j)
  have hy₀ : y₀ ∈ (a.fibred j).source := a.mark_mem j q₀ hq₀
  have hb : Tendsto (fun m => (q m).1) atTop (𝓝 q₀.1) := (continuous_fst.tendsto _).comp hq
  have hs : Tendsto (fun m => (a.fibred j (a.family.sect j ((q m).1 : Fin d → ℂ))).1) atTop
      (𝓝 (a.fibred j y₀).1) := by
    have h := (continuous_fst.tendsto _).comp (((a.fibred j).continuousAt hy₀).tendsto.comp
      (((a.family.continuous_incl_mark j).tendsto q₀.1).comp hb))
    simp only [comp_def, (a.family.isFibre_incl _).2.2.2.2 j] at h
    exact h
  have h1 : Tendsto (fun m => (a.fibred j (x m)).1) atTop (𝓝 (a.fibred j y₀).1) := by
    have h0 : Tendsto (fun m => (a.fibred j (x m)).1 -
        (a.fibred j (a.family.sect j ((q m).1 : Fin d → ℂ))).1) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m => by
        have h := (hx m).2
        rw [mem_preimage, mem_Iio, hp m] at h
        exact h.le) hr
    simpa using h0.add hs
  have h2 : Tendsto (fun m => a.fibred j (x m)) atTop (𝓝 (a.fibred j y₀)) := by
    have hsnd : ∀ m, (a.fibred j (x m)).2 = ((q m).1 : Fin d → ℂ) := fun m =>
      ((a.isFibredChartAt j).snd_eq _ (hx m).1.1.1).trans (hp m)
    refine Prod.tendsto_iff _ _ |>.2 ⟨h1, ?_⟩
    rw [show (a.fibred j y₀).2 = (q₀.1 : Fin d → ℂ) from
      ((a.isFibredChartAt j).snd_eq _ hy₀).trans (a.family.proj_incl _ _)]
    simp only [hsnd]
    exact (continuous_subtype_val.tendsto _).comp hb
  have h3 := ((a.fibred j).tendsto_symm hy₀).comp h2
  exact h3.congr fun m => (a.fibred j).left_inv (hx m).1.1.1

/-- One summand of the average along a family: its weight and weighted reading are smooth, and
the points near the mark go into a given set. -/
theorem exists_smooth_term (hn : 0 < n) (hg : 2 < 2 * g + n)
    (hS : HasRigidSlices g (n + 1) (d + 1)) (a : MarkChart g n d) (hv : v.IsHolomorphic)
    {j : Fin n} {D : Set a.family.total} (hD : IsOpen D)
    (hDm : ∀ q ∈ a.params, a.family.incl q.1 ((a.family.curve q.1).mark j) ∈ D) (b₀ : BallBase d)
    (t₀ : Fin n → ℂˣ) :
    ∃ (Ω : Set ((Fin n → ℂ) × B.total)) (F : (Fin n → ℂ) × B.total → ℝ)
      (G : (Fin n → ℂ) × B.total → ℂ), IsOpen Ω ∧
      ((fun i => (t₀ i : ℂ)), B.incl b₀ ((B.curve b₀).mark j)) ∈ Ω ∧
      ContMDiffOn (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) 𝓘(ℝ, ℝ) ∞ F Ω ∧
      ContMDiffOn (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) 𝓘(ℝ, ℂ) ∞ G Ω ∧
      ∀ (b : BallBase d) (t : Fin n → ℂˣ) (y : (B.curve b).carrier),
        ((fun i => (t i : ℂ)), B.incl b y) ∈ Ω →
          a.weight (t • v.classMap b) = F ((fun i => (t i : ℂ)), B.incl b y) ∧
          F ((fun i => (t i : ℂ)), B.incl b y) • a.reading ((v.scale t).framedCurve b) j y =
            F ((fun i => (t i : ℂ)), B.incl b y) • G ((fun i => (t i : ℂ)), B.incl b y) ∧
          ∀ q ∈ a.supportParams, ∀ e,
            IsFramedIso ((v.scale t).framedCurve b) ((a.framing.scale q.2).framedCurve q.1) e →
              a.family.incl q.1 (e.toEquiv y) ∈ D := by
  by_cases h₀ : t₀ • v.classMap b₀ ∈ a.classAt '' a.supportParams
  · obtain ⟨q₀, hq₀, hcl⟩ := h₀
    obtain ⟨Ω, F, G, η, hR, hmem⟩ :=
      exists_readsBy hn hg hS a hv (a.supportParams_subset hq₀) hcl.symm j
    have hsub : Ω ∩ (fun p => η p.2) ⁻¹' D ⊆ Ω := inter_subset_left
    refine ⟨Ω ∩ (fun p => η p.2) ⁻¹' D, F, G,
      hR.continuousOn_point.isOpen_inter_preimage hR.isOpen hD, ⟨hmem, ?_⟩,
      hR.contMDiffOn_weight.mono hsub, hR.contMDiffOn_reading.mono hsub, fun b t y hy => ?_⟩
    · obtain ⟨q, hq, e, he, hη, -, -⟩ := hR.formula b₀ t₀ _ hmem
      have hm : e.toEquiv ((B.curve b₀).mark j) = (a.family.curve q.1).mark j := (he.1.2 j).symm
      change η (B.incl b₀ ((B.curve b₀).mark j)) ∈ D
      rw [← hη]
      exact (congrArg (a.family.incl q.1) hm).symm ▸ hDm q hq
    · obtain ⟨q, hq, e, he, hη, hF, hG⟩ := hR.formula b t y hy.1
      refine ⟨hF, by rw [hG], fun q' hq' e' he' => ?_⟩
      obtain rfl : q' = q := a.injOn_classAt (a.supportParams_subset hq') hq
        (FramedModuli.mk_eq_mk_iff.2 ⟨_, he'.symm.trans he⟩)
      rw [show e'.toEquiv y = e.toEquiv y from he'.unique hn hg he y]
      exact hη ▸ hy.2
  · obtain ⟨O, hO, hOo, hmO⟩ := _root_.eventually_nhds_iff.1
      ((v.continuous_smul_classMap.tendsto (b₀, t₀)).eventually
        ((a.isClosed_image_supportParams hn hg).isOpen_compl.mem_nhds h₀))
    refine ⟨(fun p => (B.proj p.2, p.1)) ⁻¹' (framedParams '' O), fun _ => 0, fun _ => 0,
      ((isOpenEmbedding_params _ _).isOpenMap O hOo).preimage
        ((B.continuous_proj.comp continuous_snd).prodMk continuous_fst),
      ⟨(b₀, t₀), hmO, Prod.ext (B.proj_incl _ _).symm rfl⟩, contMDiffOn_const, contMDiffOn_const,
      fun b t y hy => ?_⟩
    have hout : t • v.classMap b ∉ a.classAt '' a.supportParams := by
      obtain ⟨p, hp, hpe⟩ := hy
      obtain rfl : p = (b, t) :=
        (isOpenEmbedding_params _ _).injective (hpe.trans (Prod.ext (B.proj_incl b y) rfl))
      exact hO _ hp
    refine ⟨not_not.1 fun hne => ?_, by simp, fun q hq e he => ?_⟩
    · obtain ⟨q, hq, h⟩ := a.exists_of_weight_ne_zero hne
      exact hout ⟨q, hq, h⟩
    · exact absurd ⟨q, hq, (FramedModuli.mk_eq_mk_iff.2 ⟨e, he⟩).symm⟩ hout

/-- A function of scalars and fibred coordinates with nonzero derivative along the fibre is
injective near a point together with the scalars and the parameter. -/
theorem exists_injOn_of_fibre_deriv {f : (Fin n → ℂ) × (ℂ × (Fin d → ℂ)) → ℂ}
    {z₀ : (Fin n → ℂ) × (ℂ × (Fin d → ℂ))} (hf : ContDiffAt ℝ ∞ f z₀)
    (hne : ∀ c : ℂ, fderiv ℝ f z₀ (0, (c, 0)) = 0 → c = 0) :
    ∃ S ∈ 𝓝 z₀, InjOn (fun z => (z.1, (f z, z.2.2))) S := by
  let L : (Fin n → ℂ) × (ℂ × (Fin d → ℂ)) →L[ℝ] (Fin n → ℂ) × (ℂ × (Fin d → ℂ)) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
    ((fderiv ℝ f z₀).prod ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hL : HasStrictFDerivAt (fun z => (z.1, (f z, z.2.2))) L z₀ :=
    hasStrictFDerivAt_fst.prodMk ((hf.hasStrictFDerivAt (by simp)).prodMk
      ((hasStrictFDerivAt_snd (p := z₀.2)).comp z₀ (hasStrictFDerivAt_snd (p := z₀))))
  have hinj : Injective L.toLinearMap := (injective_iff_map_eq_zero _).2 fun z hz => by
    obtain ⟨h1, h2, h3⟩ : z.1 = 0 ∧ fderiv ℝ f z₀ z = 0 ∧ z.2.2 = 0 :=
      ⟨congrArg Prod.fst hz, congrArg (fun w => w.2.1) hz, congrArg (fun w => w.2.2) hz⟩
    have he : z = (0, (z.2.1, 0)) := Prod.ext h1 (Prod.ext rfl h3)
    rw [he] at h2
    rw [he, hne _ h2]
    rfl
  let e : ((Fin n → ℂ) × (ℂ × (Fin d → ℂ))) ≃L[ℝ] (Fin n → ℂ) × (ℂ × (Fin d → ℂ)) :=
    (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have he : HasStrictFDerivAt (fun z => (z.1, (f z, z.2.2)))
      (e : (Fin n → ℂ) × (ℂ × (Fin d → ℂ)) →L[ℝ] (Fin n → ℂ) × (ℂ × (Fin d → ℂ))) z₀ :=
    hL.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  exact ⟨_, he.eventually_left_inverse, fun x hx y hy hxy =>
    hx.symm.trans ((congrArg _ hxy).trans hy)⟩

variable {ι : Type*} [Fintype ι] (a : ι → MarkChart g n d)

/-- The readings of the charts averaged by their weights. -/
def average (X : FramedCurve g n) (j : Fin n) (y : X.curve.carrier) : ℂ :=
  ∑ i, ((a i).weight (FramedModuli.mk X) / ∑ k, (a k).weight (FramedModuli.mk X)) •
    (a i).reading X j y

omit [Fintype ι] in
/-- The points of a framed curve which the isomorphisms to the curves of the charts carry into
given sets. -/
def nearMark (D : ∀ i, Fin n → Set (a i).family.total) (X : FramedCurve g n) (j : Fin n) :
    Set X.curve.carrier :=
  {y | ∀ i, ∀ q ∈ (a i).supportParams, ∀ e,
    IsFramedIso X (((a i).framing.scale q.2).framedCurve q.1) e →
      (a i).family.incl q.1 (e.toEquiv y) ∈ D i j}

variable {a}

/-- Isomorphisms preserve the average. -/
theorem average_iso {X Y : FramedCurve g n}
    {e : RiemannSurface.Biholomorph X.curve.carrier Y.curve.carrier} (he : IsFramedIso X Y e)
    (j : Fin n) (y : X.curve.carrier) : average a Y j (e.toEquiv y) = average a X j y := by
  simp only [average, ← FramedModuli.mk_eq_mk_iff.2 ⟨e, he⟩, reading_iso he]

omit [Fintype ι] in
/-- Isomorphisms preserve the points near the marks. -/
theorem mem_nearMark_iso {D : ∀ i, Fin n → Set (a i).family.total} {X Y : FramedCurve g n}
    {e : RiemannSurface.Biholomorph X.curve.carrier Y.curve.carrier} (he : IsFramedIso X Y e)
    (j : Fin n) (y : X.curve.carrier) :
    e.toEquiv y ∈ nearMark a D Y j ↔ y ∈ nearMark a D X j := by
  refine ⟨fun h i q hq e' he' => ?_, fun h i q hq e' he' => h i q hq _ (he.trans he')⟩
  have h' := h i q hq _ (he.symm.trans he')
  rwa [show (biholTrans (biholSymm e) e').toEquiv (e.toEquiv y) = e'.toEquiv y from
    congrArg e'.toEquiv (e.toEquiv.symm_apply_apply y)] at h'

/-- Where some weight is positive the average vanishes at the mark. -/
theorem average_mark (hn : 0 < n) (hg : 2 < 2 * g + n) (X : FramedCurve g n) (j : Fin n) :
    average a X j (X.curve.mark j) = 0 :=
  Finset.sum_eq_zero fun i _ => by
    by_cases h : (a i).weight (FramedModuli.mk X) = 0
    · rw [h, zero_div, zero_smul]
    · obtain ⟨q, hq, hX⟩ := (a i).exists_of_weight_ne_zero h
      obtain ⟨e, he⟩ := FramedModuli.mk_eq_mk_iff.1 hX.symm
      rw [reading_mark hn hg ((a i).supportParams_subset hq) he, smul_zero]

/-- **The average sends the vector to one.** -/
theorem hasMFDerivAt_average (hn : 0 < n) (hg : 2 < 2 * g + n) (X : FramedCurve g n)
    (hX : 0 < ∑ k, (a k).weight (FramedModuli.mk X)) (j : Fin n) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (average a X j) (X.curve.mark j)
      (ContinuousLinearMap.mul ℝ ℂ (X.vector j)⁻¹) := by
  set M : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (X.vector j)⁻¹
  set c : ι → ℝ :=
    fun i => (a i).weight (FramedModuli.mk X) / ∑ k, (a k).weight (FramedModuli.mk X)
  have hM : M = ∑ i, c i • M := by
    rw [← Finset.sum_smul, ← Finset.sum_div, div_self hX.ne', one_smul]
  rw [hM]
  refine hasMFDerivAt_sum_fun _ fun i _ => ?_
  by_cases h : (a i).weight (FramedModuli.mk X) = 0
  · have hc : c i = 0 := by simp [c, h]
    have e₁ : (fun y => c i • (a i).reading X j y) = fun _ => (0 : ℂ) := funext fun y => by
      rw [hc, zero_smul]
    have e₂ : c i • M = 0 := by rw [hc]; exact zero_smul ℝ M
    change HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => c i • (a i).reading X j y) (X.curve.mark j)
      (c i • M)
    rw [e₁, e₂]
    exact hasMFDerivAt_const (0 : ℂ) _
  · obtain ⟨q, hq, hqX⟩ := (a i).exists_of_weight_ne_zero h
    obtain ⟨e, he⟩ := FramedModuli.mk_eq_mk_iff.1 hqX.symm
    exact (hasMFDerivAt_reading hn hg ((a i).supportParams_subset hq) he j).const_smul (c i)

/-- **The average is smooth along holomorphically framed families.** -/
theorem exists_smooth_average (hn : 0 < n) (hg : 2 < 2 * g + n)
    (hS : HasRigidSlices g (n + 1) (d + 1)) (a : ι → MarkChart g n d) (hv : v.IsHolomorphic)
    {j : Fin n} {D : ∀ i, Fin n → Set (a i).family.total} (hD : ∀ i, IsOpen (D i j))
    (hDm : ∀ i, ∀ q ∈ (a i).params,
      (a i).family.incl q.1 (((a i).family.curve q.1).mark j) ∈ D i j)
    {b₀ : BallBase d} {t₀ : Fin n → ℂˣ} (h₀ : 0 < ∑ i, (a i).weight (t₀ • v.classMap b₀)) :
    ∃ (W : Set ((Fin n → ℂ) × B.total)) (ζ : (Fin n → ℂ) × B.total → ℂ), IsOpen W ∧
      ((fun i => (t₀ i : ℂ)), B.incl b₀ ((B.curve b₀).mark j)) ∈ W ∧
      ContMDiffOn (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) 𝓘(ℝ, ℂ) ∞ ζ W ∧
      ∀ (b : BallBase d) (t : Fin n → ℂˣ) (y : (B.curve b).carrier),
        ((fun i => (t i : ℂ)), B.incl b y) ∈ W →
          y ∈ nearMark a D ((v.scale t).framedCurve b) j ∧
            average a ((v.scale t).framedCurve b) j y = ζ ((fun i => (t i : ℂ)), B.incl b y) := by
  choose Ω F G hΩ hmem hF hG hterm using fun i =>
    exists_smooth_term hn hg hS (a i) hv (hD i) (hDm i) b₀ t₀
  have hΩall : IsOpen (⋂ i, Ω i) := isOpen_iInter_of_finite hΩ
  have hFG : ContMDiffOn (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ))
      𝓘(ℝ, (ι → ℝ) × (ι → ℂ)) ∞ (fun p => ((fun i => F i p), fun i => G i p)) (⋂ i, Ω i) :=
    (contMDiffOn_pi_space.2 fun i => (hF i).mono (iInter_subset _ i)).prodMk_space
      (contMDiffOn_pi_space.2 fun i => (hG i).mono (iInter_subset _ i))
  have hS' : IsOpen {z : (ι → ℝ) × (ι → ℂ) | ∑ i, z.1 i ≠ 0} :=
    isOpen_ne.preimage (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst)
  have hquot : ContDiffOn ℝ ∞ (fun z : (ι → ℝ) × (ι → ℂ) => ∑ i, (z.1 i / ∑ k, z.1 k) • z.2 i)
      {z | ∑ i, z.1 i ≠ 0} :=
    ContDiffOn.sum fun i _ =>
      (((contDiff_apply ℝ ℝ i).comp contDiff_fst).contDiffOn.div
        (ContDiff.sum fun k _ => (contDiff_apply ℝ ℝ k).comp contDiff_fst).contDiffOn
        fun _ h => h).smul ((contDiff_apply ℝ ℂ i).comp contDiff_snd).contDiffOn
  refine ⟨(⋂ i, Ω i) ∩ (fun p => ((fun i => F i p), fun i => G i p)) ⁻¹' {z | ∑ i, z.1 i ≠ 0},
    fun p => ∑ i, (F i p / ∑ k, F k p) • G i p,
    hFG.continuousOn.isOpen_inter_preimage hΩall hS', ⟨mem_iInter.2 hmem, ?_⟩,
    hquot.contMDiffOn.comp (hFG.mono inter_subset_left) (fun p hp => hp.2), fun b t y hy => ?_⟩
  · change ∑ i, F i _ ≠ 0
    simp only [← (hterm _ b₀ t₀ _ (hmem _)).1]
    exact h₀.ne'
  have h := fun i => hterm i b t y (mem_iInter.1 hy.1 i)
  refine ⟨fun i q hq e he => (h i).2.2 q hq e he, ?_⟩
  change ∑ i, ((a i).weight (t • v.classMap b) / ∑ k, (a k).weight (t • v.classMap b)) •
      (a i).reading ((v.scale t).framedCurve b) j y = _
  simp only [fun k => (h k).1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_inv_mul, mul_smul, (h i).2.1, ← mul_smul]

/-- **The average is injective on thin tubes** over a compact set where some weight is positive. -/
theorem exists_injOn_average (hn : 0 < n) (hg : 2 < 2 * g + n)
    (hS : HasRigidSlices g (n + 1) (d + 1)) (a : ι → MarkChart g n d)
    {K : Set (FramedModuli g n)} (hK : IsCompact K)
    (hKw : ∀ z ∈ K, 0 < ∑ i, (a i).weight z) :
    ∃ r > (0 : ℝ), ∀ X, FramedModuli.mk X ∈ K → ∀ j,
      InjOn (average a X j) (nearMark a (fun i => (a i).tube r) X j) := by
  have := firstCountableTopology_params d n
  have := FramedModuli.t2Space (g := g) hn hg
  by_contra hne
  simp only [not_exists, not_and, not_forall, InjOn] at hne
  choose X hXK j y hy y' hy' hyy hyne using
    fun m : ℕ => hne (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hi : ∀ m, ∃ i, (a i).weight (FramedModuli.mk (X m)) ≠ 0 := fun m => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hKw _ (hXK m)).ne'
    exact ⟨i, hi⟩
  choose ix hix using hi
  obtain ⟨i, j₀, hfreq⟩ : ∃ i j₀, ∃ᶠ m in atTop, ix m = i ∧ j m = j₀ := by
    by_contra h
    simp only [not_exists, not_frequently] at h
    obtain ⟨m, hm⟩ := (eventually_all.2 fun i => eventually_all.2 fun j₀ => h i j₀).exists
    exact hm (ix m) (j m) ⟨rfl, rfl⟩
  obtain ⟨φ, hφ, hφi⟩ := extraction_of_frequently_atTop hfreq
  set B := (a i).family
  set v := (a i).framing
  choose q hq hqX using fun m => (a i).exists_of_weight_ne_zero
    ((hφi m).1 ▸ hix (φ m) : (a i).weight (FramedModuli.mk (X (φ m))) ≠ 0)
  choose e he using fun m => FramedModuli.mk_eq_mk_iff.1 (hqX m).symm
  obtain ⟨q₀, hq₀, ψ, hψ, hlim⟩ := (a i).isCompact_supportParams.tendsto_subseq hq
  set σ : ℕ → ℕ := fun m => φ (ψ m)
  have hσ : StrictMono σ := hφ.comp hψ
  have hK₀ : q₀.2 • v.classMap q₀.1 ∈ K := by
    refine hK.isClosed.mem_of_tendsto ((v.continuous_smul_classMap.tendsto q₀).comp hlim)
      (Eventually.of_forall fun m => ?_)
    change (a i).classAt (q (ψ m)) ∈ K
    rw [hqX]
    exact hXK _
  set t₀ : Fin n → ℂ := fun l => (q₀.2 l : ℂ)
  set y₀ := B.incl q₀.1 ((B.curve q₀.1).mark j₀)
  set Φ := (a i).fibred j₀
  have hy₀ : y₀ ∈ Φ.source := (a i).mark_mem j₀ q₀ ((a i).supportParams_subset hq₀)
  obtain ⟨W, ζ, hWo, hW₀, hζs, hζ⟩ := exists_smooth_average hn hg hS a (v := v)
    (a i).isHolomorphic (j := j₀) (D := fun i => (a i).tube 1) (fun k => isOpen_tube _ 1 j₀)
    (fun k q hq => mark_mem_tube _ one_pos j₀ hq) (hKw _ hK₀)
  -- in fibred coordinates
  set f : (Fin n → ℂ) × (ℂ × (Fin d → ℂ)) → ℂ := fun z => ζ (z.1, Φ.symm z.2)
  set z₀ : (Fin n → ℂ) × (ℂ × (Fin d → ℂ)) := (t₀, Φ y₀)
  have hfs : ContDiffAt ℝ ∞ f z₀ := by
    have hs := contMDiffOn_real_of_mdifferentiableOn Φ.open_target
      ((a i).isFibredChartAt j₀).mdifferentiableOn_symm
    have hpair : ContMDiffAt 𝓘(ℝ, (Fin n → ℂ) × (ℂ × (Fin d → ℂ)))
        (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) ∞ (fun z => (z.1, Φ.symm z.2)) z₀ :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        ((hs.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hy₀))).comp z₀
          contDiff_snd.contMDiff.contMDiffAt)
    refine ContMDiffAt.contDiffAt (ContMDiffAt.comp z₀ (hζs.contMDiffAt ?_) hpair)
    change W ∈ 𝓝 (t₀, Φ.symm (Φ y₀))
    rw [Φ.left_inv hy₀]
    exact hWo.mem_nhds hW₀
  have hne : ∀ c : ℂ, fderiv ℝ f z₀ (0, (c, 0)) = 0 → c = 0 := by
    intro c hc
    set Xo := (v.scale q₀.2).framedCurve q₀.1
    set m₀ := (B.curve q₀.1).mark j₀
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl q₀.1) m₀ :=
      ((((a i).isFibredChartAt j₀).mdifferentiableOn _ hy₀).mdifferentiableAt
        (Φ.open_source.mem_nhds hy₀)).comp _ ((B.isFibre_incl q₀.1).1 _)
    obtain ⟨R, hR⟩ : ∃ R : ℂ →L[ℂ] ℂ × (Fin d → ℂ),
        R = mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (Φ ∘ B.incl q₀.1) m₀ := ⟨_, rfl⟩
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => f (t₀, Φ (B.incl q₀.1 y))) m₀
        (((fderiv ℝ f z₀).comp (ContinuousLinearMap.inr ℝ (Fin n → ℂ) (ℂ × (Fin d → ℂ)))).comp
          (R.restrictScalars ℝ)) :=
      ((hfs.differentiableAt (by simp)).hasFDerivAt.comp (Φ y₀)
        (hasFDerivAt_prodMk_right t₀ (Φ y₀))).hasMFDerivAt.comp (f := Φ ∘ B.incl q₀.1) m₀
        (hasMFDerivAt_real hd hR)
    have hev : (fun y => f (t₀, Φ (B.incl q₀.1 y))) =ᶠ[𝓝 m₀] average a Xo j₀ := by
      have hc : Continuous fun y => (t₀, B.incl q₀.1 y) :=
        continuous_const.prodMk (B.isFibre_incl q₀.1).1.continuous
      filter_upwards [hc.continuousAt.eventually_mem (hWo.mem_nhds hW₀),
        (B.isFibre_incl q₀.1).1.continuous.continuousAt.eventually_mem
          (Φ.open_source.mem_nhds hy₀)] with y hyW hys
      simp only [f, Φ.left_inv hys]
      exact ((hζ q₀.1 q₀.2 y hyW).2).symm
    have huniq := hasMFDerivAt_unique (hcomp.congr_of_eventuallyEq hev.symm)
      (hasMFDerivAt_average hn hg Xo (hKw _ hK₀) j₀)
    have hval := DFunLike.congr_fun huniq (c • v.vector q₀.1 j₀)
    have hRv : R (c • v.vector q₀.1 j₀) = (c, 0) := by
      rw [R.map_smul, show R (v.vector q₀.1 j₀) = ((1 : ℂ), (0 : Fin d → ℂ)) from
        hR ▸ (a i).vector_eq j₀ q₀ ((a i).supportParams_subset hq₀), Prod.smul_mk, smul_zero,
        smul_eq_mul, mul_one]
    have hval' : fderiv ℝ f z₀ (0, R (c • v.vector q₀.1 j₀)) =
        ((q₀.2 j₀ : ℂ) * v.vector q₀.1 j₀)⁻¹ * (c • v.vector q₀.1 j₀) := hval
    rw [hRv, hc, smul_eq_mul] at hval'
    have h := hval'.symm
    simpa [v.vector_ne q₀.1 j₀, (q₀.2 j₀).ne_zero] using h
  obtain ⟨S, hS₀, hSinj⟩ := exists_injOn_of_fibre_deriv hfs hne
  -- the pairs of points
  set tq : ℕ → Fin n → ℂ := fun m l => ((q (ψ m)).2 l : ℂ)
  set x : (∀ m, (X m).curve.carrier) → ℕ → B.total :=
    fun u m => B.incl (q (ψ m)).1 ((e (ψ m)).toEquiv (u (σ m)))
  have hxlim : ∀ u : ∀ m, (X m).curve.carrier,
      (∀ m : ℕ, u m ∈ nearMark a (fun i => (a i).tube (1 / ((m : ℝ) + 1))) (X m) (j m)) →
      Tendsto (x u) atTop (𝓝 y₀) := fun u hu =>
    (a i).tendsto_of_mem_tube ((a i).supportParams_subset hq₀) hlim
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop) (fun m => by
        have h := hu (σ m) i _ (hq (ψ m)) _ (he (ψ m))
        rwa [(hφi (ψ m)).2] at h) fun m => B.proj_incl _ _
  have htq : Tendsto tq atTop (𝓝 t₀) :=
    tendsto_pi_nhds.2 fun l => ((Units.continuous_val.comp
      (continuous_apply (A := fun _ : Fin n => ℂˣ) l)).tendsto q₀.2).comp
      ((continuous_snd.tendsto q₀).comp hlim)
  have hz : ∀ u, Tendsto (x u) atTop (𝓝 y₀) → ∀ᶠ m in atTop,
      (tq m, Φ (x u m)) ∈ S ∧ x u m ∈ Φ.source ∧ (tq m, x u m) ∈ W := fun u hu => by
    refine ((htq.prodMk_nhds ((Φ.continuousAt hy₀).tendsto.comp hu)).eventually hS₀).and
      ((hu.eventually_mem (Φ.open_source.mem_nhds hy₀)).and ?_)
    exact (htq.prodMk_nhds hu).eventually_mem (hWo.mem_nhds hW₀)
  obtain ⟨m, ⟨h1, h2, h3⟩, h1', h2', h3'⟩ := ((hz y (hxlim y hy)).and (hz y' (hxlim y' hy'))).exists
  have havg : ∀ u, (tq m, x u m) ∈ W → average a (X (σ m)) j₀ (u (σ m)) = ζ (tq m, x u m) :=
    fun u hu => (average_iso (he (ψ m)) j₀ (u (σ m))).symm.trans (hζ _ _ _ hu).2
  have heq : average a (X (σ m)) j₀ (y (σ m)) = average a (X (σ m)) j₀ (y' (σ m)) := by
    have h := hyy (σ m)
    rwa [(hφi (ψ m)).2] at h
  have hfeq : ∀ u, x u m ∈ Φ.source → f (tq m, Φ (x u m)) = ζ (tq m, x u m) := fun u hu => by
    simp only [f, Φ.left_inv hu]
  have hsnd : ∀ u, x u m ∈ Φ.source → (Φ (x u m)).2 = ((q (ψ m)).1 : Fin d → ℂ) := fun u hu =>
    (((a i).isFibredChartAt j₀).snd_eq _ hu).trans (B.proj_incl _ _)
  have hxx := hSinj h1 h1' (Prod.ext rfl (Prod.ext
    ((hfeq y h2).trans ((havg y h3).symm.trans
      (heq.trans ((havg y' h3').trans (hfeq y' h2').symm))))
    ((hsnd y h2).trans (hsnd y' h2').symm)))
  refine hyne (σ m) ((e (ψ m)).toEquiv.injective ((B.isFibre_incl _).2.1 ?_))
  exact Φ.injOn h2 h2' (congrArg Prod.snd hxx)

end MarkChart

variable {g n d : ℕ}

/-- **Fields of coordinates at the marks exist** over every compact set of framed curves. -/
theorem exists_markCoordinates (hn : 0 < n) (hg : 2 < 2 * g + n) (hS : HasRigidSlices g n d)
    (hS' : HasRigidSlices g (n + 1) (d + 1)) {K : Set (FramedModuli g n)} (hK : IsCompact K) :
    Nonempty (MarkCoordinates d K) := by
  choose c hc using exists_markChart hn hg hS
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover (fun x => {z | 0 < (c x).weight z}) fun x _ => hc x
  set a : s → MarkChart g n d := fun x => c x
  have hKw : ∀ z ∈ K, 0 < ∑ i, (a i).weight z := fun z hz => by
    obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.1 (hs hz)
    exact Finset.sum_pos' (fun i _ => (a i).weight_nonneg z) ⟨⟨x, hx⟩, Finset.mem_univ _, hxz⟩
  obtain ⟨r, hr, hinj⟩ := MarkChart.exists_injOn_average hn hg hS' a hK hKw
  exact ⟨{
    coord := MarkChart.average a
    dom := MarkChart.nearMark a fun i => (a i).tube r
    coord_iso := fun he j y => MarkChart.average_iso he j y
    mem_dom_iso := fun he j y => MarkChart.mem_nearMark_iso he j y
    mark_mem := fun X _ j i q hq e he => by
      rw [← he.1.2 j]
      exact (a i).mark_mem_tube hr j ((a i).supportParams_subset hq)
    coord_mark := fun X _ j => MarkChart.average_mark hn hg X j
    injOn := hinj
    hasMFDerivAt := fun X hX j => MarkChart.hasMFDerivAt_average hn hg X (hKw _ hX) j
    smooth := fun B v hv b t hbt j =>
      MarkChart.exists_smooth_average hn hg hS' a hv (D := fun i => (a i).tube r)
        (fun i => (a i).isOpen_tube r j) (fun i q hq => (a i).mark_mem_tube hr j hq)
        (hKw _ hbt) }⟩

end StableMappingClass.Recon
