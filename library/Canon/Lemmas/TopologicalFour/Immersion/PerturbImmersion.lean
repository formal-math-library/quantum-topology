/-
Smooth maps of manifolds of at most half the dimension are approximated by immersions.
-/
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.TopologicalFour.Immersion.GenericImmersion
import Canon.Lemmas.TopologicalFour.Immersion.StableImmersion
import Canon.Lemmas.TopologicalFour.Immersion.PushStable
import Canon.Lemmas.TopologicalFour.Immersion.SupportedHomotopy
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Perturbing a map to an immersion

Let `f : A → M` be a smooth map of manifolds, possibly with boundary, with
`2 dim A ≤ dim M`, and let `K` be a compact set of interior points of `A` which `f` sends to
interior points of `M`.  Then a small homotopy supported in a given neighbourhood of `K` ends at
a map which is an immersion on `K`, and stays one on any compact set where `f` already is one.

## Main results

* `TopologicalFour.injective_mfderiv_of_leftInverse`: a map with a differentiable left inverse
  has injective differential.
* `TopologicalFour.exists_supportedHomotopy_injective_mfderiv`: the perturbation.
-/

open Set Filter Function Metric MeasureTheory Module
open scoped Manifold ContDiff Topology

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A]
  [ChartedSpace HA A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A map which has a differentiable left inverse near a point has injective differential
there. -/
theorem injective_mfderiv_of_leftInverse {f : A → M} {g : M → A} {x : A}
    (hg : MDiffAt g (f x)) (hf : MDiffAt f x) (h : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    Injective (mfderiv IA IM f x) := by
  have h1 := mfderiv_comp x hg hf
  rw [(Filter.EventuallyEq.mfderiv_eq (I := IA) (I' := IA) (f₁ := g ∘ f) (f := id) h :
    mfderiv IA IA (g ∘ f) x = mfderiv IA IA id x), mfderiv_id] at h1
  intro u v huv
  have hu : ∀ w, w = mfderiv IM IA g (f x) (mfderiv IA IM f x w) := fun w =>
    congrArg (fun L : TangentSpace IA x →L[ℝ] TangentSpace IA x => L w) h1
  rw [hu u, hu v, huv]

variable [FiniteDimensional ℝ EA] [IsManifold IA ∞ A]
  [IsManifold IM ∞ M] [T2Space A]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The inductive step: one chart of each manifold. -/
theorem IsSupportedHomotopy.exists_injective_mfderiv_chart (hdim : 2 * finrank ℝ V ≤ finrank ℝ P)
    {c : OpenPartialHomeomorph A V} (hc : c.target = univ)
    (hco : ContMDiffOn IA 𝓘(ℝ, V) ∞ c c.source) (hci : ContMDiff 𝓘(ℝ, V) IA ∞ c.symm)
    {e : OpenPartialHomeomorph M P} (he : e.target = univ)
    (heo : ContMDiffOn IM 𝓘(ℝ, P) ∞ e e.source) (hei : ContMDiff 𝓘(ℝ, P) IM ∞ e.symm)
    {O : Set (A × M)} (hO : IsOpen O) {S : Set A} (hS : c.symm '' closedBall 0 2 ⊆ S)
    {f : A → M} {H : ℝ × A → M} (hH : IsSupportedHomotopy IA IM O S f H)
    (hHe : ∀ t, ∀ x ∈ c.symm '' closedBall 0 2, H (t, x) ∈ e.source)
    {L : Set A} (hL : IsCompact L)
    (hLi : ∀ x ∈ L, Injective (mfderiv IA IM (fun y => H (1, y)) x)) {Inv : (A → M) → Prop}
    (hInv : ∀ D : (V →L[ℝ] P) × A → P, ContMDiff (𝓘(ℝ, V →L[ℝ] P).prod IA) 𝓘(ℝ, P) ∞ D →
      (∀ x, D (0, x) = 0) → (∀ l, ∀ x ∉ c.symm '' closedBall 0 2, D (l, x) = 0) →
      ∀ᶠ l in 𝓝 (0 : V →L[ℝ] P), Inv (chartPush e (fun x => H (1, x)) fun x => D (l, x))) :
    ∃ H' : ℝ × A → M, IsSupportedHomotopy IA IM O S f H' ∧ Inv (fun y => H' (1, y)) ∧
      ∀ x ∈ L ∪ c.symm '' closedBall 0 1, Injective (mfderiv IA IM (fun y => H' (1, y)) x) := by
  have : IsManifold IA 1 A := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold IM 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ρ, hρ, hρ1, hρ0⟩ := exists_bump_chart hc hco
  set C := c.symm '' closedBall (0 : V) 2 with hCdef
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).image_of_continuousOn hci.continuous.continuousOn
  have hCs : C ⊆ c.source := by
    rintro _ ⟨v, -, rfl⟩
    exact c.map_target (hc ▸ mem_univ v)
  set D : (V →L[ℝ] P) × A → P := fun q => ρ q.2 • q.1 (c q.2) with hDdef
  have hD : ContMDiff (𝓘(ℝ, V →L[ℝ] P).prod IA) 𝓘(ℝ, P) ∞ D := by
    intro q
    by_cases hq : q.2 ∈ c.source
    · exact ((hρ.comp contMDiff_snd) q).smul
        ((contMDiffAt_fst (p := q)).clm_apply
          ((hco.contMDiffAt (c.open_source.mem_nhds hq)).comp q contMDiffAt_snd))
    · refine (contMDiffAt_const (c := (0 : P))).congr_of_eventuallyEq ?_
      filter_upwards [(hC.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        fun h => hq (hCs h)] with r hr
      simp [hDdef, hρ0 r.2 hr]
  set f₁ : A → M := fun x => H (1, x)
  have hf₁ : ContMDiff IA IM ∞ f₁ := hH.contMDiff_end
  set g : V → P := fun v => e (f₁ (c.symm v)) with hgdef
  have hgU : ∀ v ∈ ball (0 : V) 2, f₁ (c.symm v) ∈ e.source := fun v hv =>
    hHe 1 _ ⟨v, ball_subset_closedBall hv, rfl⟩
  have hg : ContDiffOn ℝ ∞ g (ball (0 : V) 2) :=
    (heo.comp (hf₁.comp hci).contMDiffOn hgU).contDiffOn
  borelize (V →L[ℝ] P)
  have hgen := ae_forall_injective_fderiv_add (Measure.addHaar : Measure (V →L[ℝ] P)) hdim
    (U := ball (0 : V) 2) (f := g) fun v hv =>
      ((hg.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).differentiableOn
        (by simp)).differentiableAt (isOpen_ball.mem_nhds hv)
  have hpush := hH.eventually_chartPush heo hei hO hC hS hHe hD (fun x => by simp [hDdef])
    fun l x hx => by simp [hDdef, hρ0 x hx]
  set G : (V →L[ℝ] P) × A → M := chartPush e (fun q => f₁ q.2) D
  have hG : ContMDiff (𝓘(ℝ, V →L[ℝ] P).prod IA) IM ∞ G :=
    contMDiff_chartPush heo hei (hf₁.comp contMDiff_snd) hD (K := univ ×ˢ C)
      (isClosed_univ.prod hC.isClosed) (fun q hq => hHe 1 _ hq.2)
      fun q hq => by simp [hDdef, hρ0 q.2 fun h => hq ⟨mem_univ _, h⟩]
  have hG0 : (fun y => G (0, y)) = f₁ :=
    funext fun y => chartPush_of_eq_zero e _ (by simp [hDdef])
  have hstab : ∀ᶠ l in 𝓝 (0 : V →L[ℝ] P),
      ∀ x ∈ L, Injective (mfderiv IA IM (fun y => G (l, y)) x) :=
    eventually_forall_injective_mfderiv (hG.of_le (by simp)) hL fun x hx => by
      rw [hG0]; exact hLi x hx
  obtain ⟨l, ⟨⟨⟨H', hH', hH'1⟩, hlL⟩, hlI⟩, hl⟩ :=
    mem_closure_iff_nhds.1 (Measure.dense_of_ae hgen 0) _ ((hpush.and hstab).and
      (hInv D hD (fun x => by simp [hDdef]) fun l x hx => by simp [hDdef, hρ0 x hx]))
  have hend : (fun y => H' (1, y)) = fun y => G (l, y) := funext hH'1
  refine ⟨H', hH', (funext hH'1 : (fun y => H' (1, y)) = _) ▸ hlI, ?_⟩
  rintro x (hx | ⟨v, hv, rfl⟩)
  · rw [hend]
    exact hlL x hx
  rw [hend]
  set F : A → M := fun y => G (l, y)
  have hF : MDiffAt F (c.symm v) :=
    ((hG.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)) _
  have hv2 : v ∈ ball (0 : V) (3 / 2) := closedBall_subset_ball (by norm_num) hv
  have hve : ∀ᶠ w in 𝓝 v, e (F (c.symm w)) = g w + l w := by
    filter_upwards [isOpen_ball.mem_nhds hv2] with w hw
    have hws : c.symm w ∈ c.source := c.map_target (hc ▸ mem_univ w)
    have hcw : c (c.symm w) = w := c.right_inv (hc ▸ mem_univ w)
    refine (chart_chartPush he (f := fun q : (V →L[ℝ] P) × A => f₁ q.2) D
      (x := (l, c.symm w)) (hgU w (ball_subset_ball (by norm_num) hw))).2.trans ?_
    simp [hDdef, hgdef, hcw, hρ1 _ hws (by rwa [hcw])]
  have hgl : HasFDerivAt (fun w => g w + l w) (fderiv ℝ g v + l) v :=
    ((hg.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hv2))).differentiableAt
      (by simp)).hasFDerivAt.add l.hasFDerivAt
  -- near `c.symm v` the pushed map is `e.symm`, the sum in coordinates, and `c`
  have hvs : c.symm v ∈ c.source := c.map_target (hc ▸ mem_univ v)
  have hcv : c (c.symm v) = v := c.right_inv (hc ▸ mem_univ v)
  have hFe : F (c.symm v) ∈ e.source :=
    (chart_chartPush he (f := fun q : (V →L[ℝ] P) × A => f₁ q.2) D (x := (l, c.symm v))
      (hgU v (ball_subset_ball (by norm_num) hv2))).1
  have hkey : F =ᶠ[𝓝 (c.symm v)] e.symm ∘ (fun w => g w + l w) ∘ c := by
    have hcont : ContinuousAt c (c.symm v) := c.continuousAt hvs
    rw [← hcv] at hve
    filter_upwards [c.open_source.mem_nhds hvs,
      (hG.continuous.comp (Continuous.prodMk_right l)).continuousAt.eventually_mem
        (e.open_source.mem_nhds hFe), hcont.eventually hve] with y hys hye hy
    rw [c.left_inv hys] at hy
    rw [Function.comp_apply, Function.comp_apply, ← hy]
    exact (e.left_inv hye).symm
  have hmid : MDiffAt (fun w => g w + l w) v := hgl.differentiableAt.mdifferentiableAt
  have hcd : MDiffAt c (c.symm v) :=
    (hco.contMDiffAt (c.open_source.mem_nhds hvs)).mdifferentiableAt (by simp)
  have hinner : MDiffAt ((fun w => g w + l w) ∘ c) (c.symm v) := by
    rw [← hcv] at hmid
    exact hmid.comp _ hcd
  rw [hkey.mfderiv_eq, mfderiv_comp _ (hei.mdifferentiable (by simp) _) hinner]
  have h1 : Injective (mfderiv 𝓘(ℝ, P) IM e.symm (g (c (c.symm v)) + l (c (c.symm v)))) := by
    refine injective_mfderiv_of_leftInverse (g := e) ?_ (hei.mdifferentiable (by simp) _)
      (Eventually.of_forall fun w => e.right_inv (he ▸ mem_univ w))
    exact (heo.contMDiffAt
      (e.open_source.mem_nhds (e.map_target (he ▸ mem_univ _)))).mdifferentiableAt (by simp)
  have h2 : Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, P) (fun w => g w + l w) (c (c.symm v))) := by
    rw [hcv, mfderiv_eq_fderiv, hgl.fderiv]
    exact hl v (ball_subset_ball (by norm_num) hv2)
  have h3 : Injective (mfderiv IA 𝓘(ℝ, V) c (c.symm v)) :=
    injective_mfderiv_of_leftInverse (g := c.symm) (hci.mdifferentiable (by simp) _) hcd
      (Filter.mem_of_superset (c.open_source.mem_nhds hvs) fun y hy => c.left_inv hy)
  rw [mfderiv_comp _ (by rwa [hcv]) hcd]
  exact h1.comp (h2.comp h3)

/-- **Immersions are dense below half the dimension.**  A compact set of interior points sent to
interior points becomes one of immersion after a small homotopy supported near it, which keeps
a given compact set of immersion. -/
theorem exists_supportedHomotopy_injective_mfderiv [FiniteDimensional ℝ EM]
    (hdim : 2 * finrank ℝ EA ≤ finrank ℝ EM) {f : A → M} (hf : ContMDiff IA IM ∞ f)
    {O : Set (A × M)} (hO : IsOpen O) (hfO : ∀ x, (x, f x) ∈ O) {S : Set A} (hS : IsOpen S)
    {K : Set A} (hK : IsCompact K) (hKS : K ⊆ S) (hKi : ∀ x ∈ K, IA.IsInteriorPoint x)
    (hKf : ∀ x ∈ K, IM.IsInteriorPoint (f x))
    {L : Set A} (hL : IsCompact L) (hLi : ∀ x ∈ L, Injective (mfderiv IA IM f x))
    {Inv : (A → M) → Prop} (hInv : IsPushStable IA IM S Inv) (hI : Inv f) :
    ∃ H : ℝ × A → M, IsSupportedHomotopy IA IM O S f H ∧ Inv (fun y => H (1, y)) ∧
      ∀ x ∈ L ∪ K, Injective (mfderiv IA IM (fun y => H (1, y)) x) := by
  let a : EuclideanSpace ℝ (Fin (finrank ℝ EA)) ≃L[ℝ] EA :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let b : EuclideanSpace ℝ (Fin (finrank ℝ EM)) ≃L[ℝ] EM :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  have hpt : ∀ x ∈ K, ∃ (c : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin (finrank ℝ EA))))
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ EM)))),
      x ∈ c.source ∧ c x = 0 ∧ c.source ⊆ S ∩ f ⁻¹' e.source ∧ c.target = univ ∧
      ContMDiffOn IA 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EA))) ∞ c c.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EA))) IA ∞ c.symm ∧ e.target = univ ∧
      ContMDiffOn IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) ∞ e e.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) IM ∞ e.symm ∧
      ∀ y ∈ e.source, IM.IsInteriorPoint y := by
    intro x hx
    obtain ⟨e, hxe, -, -, het, heo, hei, heint⟩ :=
      Manifold.exists_openPartialHomeomorph_of_isInteriorPoint b (hKf x hx) univ_mem
    obtain ⟨c, hxc, hc0, hcs, hct, hco, hci, -⟩ :=
      Manifold.exists_openPartialHomeomorph_of_isInteriorPoint a (hKi x hx)
        ((hS.inter (hf.continuous.isOpen_preimage _ e.open_source)).mem_nhds ⟨hKS hx, hxe⟩)
    exact ⟨c, e, hxc, hc0, hcs, hct, hco, hci, het, heo, hei, heint⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨_, isSupportedHomotopy_refl hf hfO, hI, by simpa using hLi⟩
  obtain ⟨c₀, e₀, -⟩ := hpt x₀ hx₀
  have := Nonempty.intro c₀
  have := Nonempty.intro e₀
  choose! c e hxc hc0 hcs hct hco hci het heo hei heint using hpt
  obtain ⟨T, hTK, hcover⟩ := hK.elim_nhds_subcover
    (fun x => (c x).source ∩ c x ⁻¹' ball 0 1) fun x hx =>
      ((c x).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxc x hx, by simp [hc0 x hx]⟩
  have key : ∀ T : Finset A, (∀ x ∈ T, x ∈ K) → ∀ O : Set (A × M), IsOpen O → (∀ x, (x, f x) ∈ O) →
      ∃ H : ℝ × A → M, IsSupportedHomotopy IA IM O S f H ∧ Inv (fun y => H (1, y)) ∧
        ∀ x ∈ L ∪ ⋃ i ∈ T, (c i).symm '' closedBall 0 1,
          Injective (mfderiv IA IM (fun y => H (1, y)) x) := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty =>
      intro _ O _ hfO
      exact ⟨_, isSupportedHomotopy_refl hf hfO, hI, by simpa using hLi⟩
    | insert i T hiT ih =>
      intro hT O hO hfO
      have hi : i ∈ K := hT i (Finset.mem_insert_self i T)
      set C := (c i).symm '' closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ EA))) 2
      have hC : IsCompact C :=
        (isCompact_closedBall _ _).image_of_continuousOn (hci i hi).continuous.continuousOn
      have hCs : C ⊆ (c i).source := by
        rintro _ ⟨v, -, rfl⟩
        exact (c i).map_target (hct i hi ▸ mem_univ v)
      -- graphs which keep the compact set in the chart
      set O' : Set (A × M) := O ∩ ((Prod.fst ⁻¹' C)ᶜ ∪ Prod.snd ⁻¹' (e i).source)
      have hO' : IsOpen O' := hO.inter ((hC.isClosed.preimage continuous_fst).isOpen_compl.union
        ((e i).open_source.preimage continuous_snd))
      obtain ⟨H, hH, hHI, hHi⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx)) O' hO' fun x =>
        ⟨hfO x, (em (x ∈ C)).symm.imp id fun h => (hcs i hi (hCs h)).2⟩
      have hball : IsCompact (L ∪ ⋃ j ∈ T, (c j).symm '' closedBall 0 1) :=
        hL.union <| T.finite_toSet.isCompact_biUnion fun j hj =>
          (isCompact_closedBall _ _).image_of_continuousOn
            (hci j (hT j (Finset.mem_insert_of_mem hj))).continuous.continuousOn
      obtain ⟨H', hH', hH'I, hH'i⟩ := hH.exists_injective_mfderiv_chart
        (by simpa using hdim) (hct i hi) (hco i hi) (hci i hi) (het i hi) (heo i hi) (hei i hi)
        hO' (fun x hx => (hcs i hi (hCs hx)).1) (fun t x hx =>
          (hH.graph_mem t x).2.resolve_left fun h => h hx) hball hHi
        (fun D hD hD0 hDC => hInv (e i) (het i hi) (heo i hi) (hei i hi) (heint i hi) C hC
          (fun x hx => (hcs i hi (hCs hx)).1) _ hH.contMDiff_end
          (fun x hx => (hH.graph_mem 1 x).2.resolve_left fun h => h hx) _ D hD hD0 hDC hHI)
      refine ⟨H', hH'.mono inter_subset_left Subset.rfl, hH'I, fun x hx => hH'i x ?_⟩
      rw [Finset.set_biUnion_insert] at hx
      rcases hx with hx | hx | hx
      exacts [Or.inl (Or.inl hx), Or.inr hx, Or.inl (Or.inr hx)]
  obtain ⟨H, hH, hHI, hi⟩ := key T hTK O hO hfO
  refine ⟨H, hH, hHI, fun x hx => hi x (hx.imp id fun h => ?_)⟩
  obtain ⟨i, hiT, hxs, hxb⟩ := mem_iUnion₂.1 (hcover h)
  exact mem_iUnion₂.2 ⟨i, hiT, c i x, ball_subset_closedBall hxb, (c i).left_inv hxs⟩

end TopologicalFour
