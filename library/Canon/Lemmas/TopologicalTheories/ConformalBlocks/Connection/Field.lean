/-
A meromorphic vector field on a curve with points gives data for the duality.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Duality
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Velocity
import Canon.Lemmas.StableMappingClass.Moduli.Covers.OrderFiniteness
import Canon.TopologicalTheories.ConformalBlocks.BergmanConnection
import Mathlib.Geometry.Manifold.Complex

/-!
# The data of a meromorphic vector field

On a compact curve with points and coordinates, a field of real tangent vectors whose speed in
the holomorphic charts is holomorphic off the points maps forms to functions: `η ↦ η(V)`.  With
its expansions `ℓ` and the normalised differentials of the second kind at the points it gives
data for the residue duality, the forms without periods and poles being zero.

## Main results

* `FarTopology.ConformalBlocks.mul_mem_expansions_of_form`: forms go to functions.
* `FarTopology.ConformalBlocks.exists_isFieldData`: the data.
-/

open Set Filter Topology HahnSeries
open CFT.InsertionData (powerTuples)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A coordinate takes the points next to one point to the numbers next to its value. -/
theorem tendsto_apply_nhdsNE {Y : Type*} [TopologicalSpace Y] (φ : OpenPartialHomeomorph Y ℂ)
    {x : Y} (hx : x ∈ φ.source) : Tendsto φ (𝓝[≠] x) (𝓝[≠] φ x) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨(φ.continuousAt hx).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hx), self_mem_nhdsWithin]
    with y hy (hy0 : y ≠ x) heq
  exact hy0 (φ.injOn hy hx heq)

section Functions

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*}
  (P : CFT.InsertionData X ι)

/-- A function eventually equal to a constant next to a point expands by that constant. -/
theorem eq_single_of_eventuallyEq {i : ι} {f : X → ℂ} {c : LaurentSeries ℂ}
    (hc : c.IsExpansionAtZero (f ∘ (P.coord i).symm)) {a : ℂ}
    (h : ∀ᶠ y in 𝓝[≠] P.point i, f y = a) : c = single (0 : ℤ) a := by
  refine hc.eq_series ((LaurentSeries.isExpansionAtZero_monomial 0 a).of_eventuallyEq ?_)
  have ht := tendsto_symm_nhdsNE (P.coord i) (zero_mem_coord_target P i)
  rw [coord_symm_zero_eq_point P i] at ht
  filter_upwards [ht.eventually h] with s hs
  simp [hs]

/-- A function with a constant expansion is constant next to the point. -/
theorem eventuallyEq_of_eq_single {i : ι} {f : X → ℂ} {c : LaurentSeries ℂ}
    (hc : c.IsExpansionAtZero (f ∘ (P.coord i).symm)) {a : ℂ} (h : c = single (0 : ℤ) a) :
    ∀ᶠ y in 𝓝[≠] P.point i, f y = a := by
  subst h
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f ((P.coord i).symm s) = a := by
    filter_upwards [hc, LaurentSeries.isExpansionAtZero_monomial 0 a] with s hs hs'
    simpa using hs.unique hs'
  have ht := tendsto_apply_nhdsNE (P.coord i) (P.2 i).2.1
  rw [(P.2 i).2.2] at ht
  filter_upwards [ht.eventually h1, mem_nhdsWithin_of_mem_nhds
    ((P.coord i).open_source.mem_nhds (P.2 i).2.1)] with y hy hys
  rwa [(P.coord i).left_inv hys] at hy

variable [Fintype ι]

/-- **A function with power series at the points is constant on the components.** -/
theorem exists_eq_single_of_mem_powerTuples [CompactSpace X] {h : ι → LaurentSeries ℂ}
    (hE : h ∈ P.expansions) (hP : h ∈ powerTuples ι) :
    ∃ F : X → ℂ, IsLocallyConstant F ∧ ∀ i, h i = single (0 : ℤ) (F (P.point i)) := by
  classical
  obtain ⟨f, hf, hexp⟩ := hE
  choose A hA hfA _ using fun i => (hexp i).exists_eq_zpow_mul (N := 0) (hP i)
  let F : X → ℂ := fun y => if h : y ∈ range P.point then A h.choose 0 else f y
  have hoff : ∀ y ∉ range P.point, F y = f y := fun y hy => dif_neg hy
  have hnear : ∀ i, F =ᶠ[𝓝 (P.point i)] fun y => A i (P.coord i y) := fun i => by
    have h1 : ∀ᶠ y in 𝓝[≠] P.point i, F y = A i (P.coord i y) := by
      have ht := tendsto_apply_nhdsNE (P.coord i) (P.2 i).2.1
      rw [(P.2 i).2.2] at ht
      filter_upwards [ht.eventually (hfA i), mem_nhdsWithin_of_mem_nhds
          ((P.coord i).open_source.mem_nhds (P.2 i).2.1),
        eventually_notMem_of_finite (finite_range P.point) (P.point i)] with y hy hys hoffy
      rw [zpow_zero, one_mul, Function.comp_apply, (P.coord i).left_inv hys] at hy
      rw [hoff y hoffy, hy]
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with y hy
    by_cases hyi : y = P.point i
    · subst hyi
      have hmem : P.point i ∈ range P.point := ⟨i, rfl⟩
      simp only [F, dif_pos hmem]
      rw [P.point_injective hmem.choose_spec, (P.2 i).2.2]
    · exact hy hyi
  have hFd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := fun x => by
    by_cases hx : x ∈ range P.point
    · obtain ⟨i, rfl⟩ := hx
      refine (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (P.point i) (g := A i) (f := P.coord i) ?_ ?_
        ).congr_of_eventuallyEq (hnear i)
      · rw [(P.2 i).2.2]
        exact mdifferentiableAt_iff_differentiableAt.2 (hA i).differentiableAt
      · exact ((contMDiffOn_of_mem_maximalAtlas (P.2 i).1).contMDiffAt
          ((P.coord i).open_source.mem_nhds (P.2 i).2.1)).mdifferentiableAt (by simp)
    · refine (hf x hx).congr_of_eventuallyEq ?_
      filter_upwards [(finite_range P.point).isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hoff y hy
  refine ⟨F, hFd.isLocallyConstant, fun i => eq_single_of_eventuallyEq P (hexp i) ?_⟩
  filter_upwards [eventually_notMem_of_finite (finite_range P.point) (P.point i),
    ((hFd.isLocallyConstant.eventually_eq (P.point i)).filter_mono nhdsWithin_le_nhds)]
    with y hy hy'
  rw [← hoff y hy, hy']

omit [Fintype ι] in
open scoped Classical in
/-- **The indicator of a component is a function.** -/
theorem indicator_mem_expansions (x : X) :
    (fun j => (single (0 : ℤ) (if P.point j ∈ connectedComponent x then (1 : ℂ) else 0) :
      LaurentSeries ℂ)) ∈ P.expansions := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  set F : X → ℂ := fun y => if y ∈ connectedComponent x then 1 else 0
  have hc : ∀ y, ∀ᶠ z in 𝓝 y, F z = F y := fun y => by
    by_cases hy : y ∈ connectedComponent x
    · filter_upwards [isOpen_connectedComponent.mem_nhds hy] with z hz
      simp [F, hy, hz]
    · filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hy] with z hz
      simp [F, hy, show z ∉ connectedComponent x from hz]
  refine ⟨F, fun p _ => (mdifferentiableAt_const (c := F p)).congr_of_eventuallyEq (hc p),
    fun j => ?_⟩
  refine (LaurentSeries.isExpansionAtZero_monomial 0 _).of_eventuallyEq ?_
  have ht := tendsto_symm_nhdsNE (P.coord j) (zero_mem_coord_target P j)
  rw [coord_symm_zero_eq_point P j] at ht
  filter_upwards [ht.eventually ((hc _).filter_mono nhdsWithin_le_nhds)] with s hs
  simp only [zpow_zero, mul_one, Function.comp_apply, hs, F]

/-- A function holomorphic off the points with expansions there is meromorphic. -/
theorem meromorphicOn_of_expansions {f : X → ℂ} {c : ι → LaurentSeries ℂ}
    (hf : ∀ p ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p)
    (hc : ∀ i, (c i).IsExpansionAtZero (f ∘ (P.coord i).symm)) :
    RiemannSurface.MeromorphicOn f univ := by
  classical
  intro x _
  by_cases hx : x ∈ range P.point
  · obtain ⟨i, rfl⟩ := hx
    have hχ := P.analyticAt_coord_chart_symm i
    have h0 : (P.coord i ∘ (chartAt ℂ (P.point i)).symm) (chartAt ℂ (P.point i) (P.point i)) =
        0 := by
      rw [Function.comp_apply, (chartAt ℂ (P.point i)).left_inv (mem_chart_source ℂ _),
        (P.2 i).2.2]
    refine ((show MeromorphicAt (f ∘ (P.coord i).symm) ((P.coord i ∘ (chartAt ℂ (P.point i)).symm)
      (chartAt ℂ (P.point i) (P.point i))) by
        rw [h0]; exact (hc i).meromorphicAt).comp_analyticAt hχ).congr ?_
    have hs := (chartAt ℂ (P.point i)).continuousAt_symm (mem_chart_target ℂ (P.point i))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.preimage_mem_nhds
      (show (P.coord i).source ∈ 𝓝 _ by
        rw [(chartAt ℂ (P.point i)).left_inv (mem_chart_source ℂ _)]
        exact (P.coord i).open_source.mem_nhds (P.2 i).2.1))] with w hw
    simp only [Function.comp_apply]
    rw [(P.coord i).left_inv hw]
  · exact (StableMappingClass.Moduli.analyticAt_comp_symm ⟨_, chart_mem_atlas ℂ x⟩
      (mem_chart_target ℂ x) (by
        rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
        filter_upwards [(finite_range P.point).isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact hf y hy)).meromorphicAt

/-- **A function with its only pole at one point**, not constant at a given point of the
component. -/
theorem exists_pole_of_mem_connectedComponent [DecidableEq ι] [CompactSpace X] {i b : ι}
    (hib : P.point b ∈ connectedComponent (P.point i)) :
    ∃ g ∈ P.expansions, (∀ k ≠ b, ∀ n < 0, (g k).coeff n = 0) ∧
      ∃ n : ℤ, n ≠ 0 ∧ (g i).coeff n ≠ 0 := by
  set W := P.expansions ⊔ powerTuples ι
  have := P.finite_quotient_expansions_sup_powerTuples
  set d := Module.finrank ℂ ((ι → LaurentSeries ℂ) ⧸ W)
  obtain ⟨a, ha, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.1
    (fun h : LinearIndependent ℂ (fun k : Fin (d + 1) =>
        W.mkQ (Connection.monomialAt b (-((k : ℤ) + 1)))) => by
      have := h.fintype_card_le_finrank
      simp [d] at this)
  have ha' : (∑ k, a k • Connection.monomialAt b (-((k : ℤ) + 1))) ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [map_smul, Submodule.mkQ_apply] using ha
  obtain ⟨F, hF, p, hp, he⟩ := Submodule.mem_sup.1 ha'
  have hcoef : ∀ j, ∀ n < 0, (F j).coeff n =
      ∑ k : Fin (d + 1), a k * (Connection.monomialAt b (-((k : ℤ) + 1)) j).coeff n := by
    intro j n hn
    have h1 : ((F + p) j).coeff n = _ := congrArg (fun t => (t j).coeff n) he
    simp only [Pi.add_apply, coeff_add, hp j n hn, add_zero, Finset.sum_apply, Pi.smul_apply,
      HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at h1
    exact h1
  refine ⟨F, hF, fun j hj n hn => ?_, ?_⟩
  · rw [hcoef j n hn]
    exact Finset.sum_eq_zero fun k _ => by simp [Connection.monomialAt, hj]
  have hb : (F b).coeff (-((k₀ : ℤ) + 1)) ≠ 0 := by
    rw [hcoef b _ (by omega), Finset.sum_eq_single k₀ (fun k _ hk => by
        rw [Connection.monomialAt, Pi.single_eq_same,
          coeff_single_of_ne (fun h => hk (Fin.ext (by omega))), mul_zero])
      (fun h => absurd (Finset.mem_univ k₀) h)]
    simpa [Connection.monomialAt] using hk₀
  by_contra! hall
  have hi : F i = single (0 : ℤ) ((F i).coeff 0) := HahnSeries.ext (funext fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [hall n hn, coeff_single_of_ne hn])
  obtain ⟨f, hf, hexp⟩ := hF
  set c := (F i).coeff 0
  set f' : X → ℂ := fun y => f y - c
  have hmer : RiemannSurface.MeromorphicOn f' univ := fun x hx =>
    (meromorphicOn_of_expansions P hf hexp x hx).sub (MeromorphicAt.const c _)
  have htop : ∀ {x : X}, RiemannSurface.order f' x = ⊤ ↔ ∀ᶠ y in 𝓝[≠] x, f y = c := by
    intro x
    rw [RiemannSurface.order, meromorphicOrderAt_eq_top_iff]
    constructor <;> intro h
    · filter_upwards [(tendsto_apply_nhdsNE (chartAt ℂ x) (mem_chart_source ℂ x)).eventually h,
        mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))]
        with y hy hys
      simpa [f', (chartAt ℂ x).left_inv hys, sub_eq_zero] using hy
    · have hs : Tendsto (chartAt ℂ x).symm (𝓝[≠] chartAt ℂ x x) (𝓝[≠] x) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h1 := ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)).tendsto
          rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        · filter_upwards [mem_nhdsWithin_of_mem_nhds
            ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)), self_mem_nhdsWithin]
            with w hw (hne : w ≠ chartAt ℂ x x) heq
          exact hne (by rw [← (chartAt ℂ x).right_inv hw, heq])
      filter_upwards [hs.eventually h] with w hw
      simp [f', hw]
  have hxi := htop.2 (eventuallyEq_of_eq_single P (hexp i) hi)
  have hxb := htop.1 (StableMappingClass.Moduli.order_eq_top_of_mem_connectedComponent hmer hxi hib)
  apply hb
  rw [eq_single_of_eventuallyEq P (hexp b) hxb, coeff_single_of_ne (by omega)]

end Functions

section Field

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*} [Fintype ι] (P : CFT.InsertionData X ι)
  {V : ∀ y : X, TangentSpace (𝓡 2) y}

omit [Fintype ι] in
/-- A holomorphic form on a holomorphic field is a holomorphic function. -/
theorem mdifferentiableAt_apply_field {U : Set X} (hU : IsOpen U) {η : CovectorField X}
    (hη : IsHolomorphicFormOn η U) {x : X} (hx : x ∈ U)
    (hV : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y => coordinateDifferential (chartAt ℂ x) y (V y)) x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => η y (V y)) x := by
  obtain ⟨g, hg, he⟩ := hη.exists_analyticAt hU
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) x) ⟨mem_chart_source ℂ x, hx⟩
  refine (((mdifferentiableAt_iff_differentiableAt.2 hg.differentiableAt).comp x
    (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) (mem_chart_source ℂ x))).mul
    hV).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  exact hy (V y)

/-- **Forms go to functions.**  The value of a form holomorphic off the points on the field is a
function holomorphic off the points, expanded by the product of the expansions. -/
theorem mul_mem_expansions_of_form {η : CovectorField X}
    (hη : IsHolomorphicFormOn η (range P.point)ᶜ) {d ℓ : ι → LaurentSeries ℂ}
    (hd : ∀ i, IsFormExpansion η (P.coord i) (d i))
    (hV : ∀ x ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y => coordinateDifferential (chartAt ℂ x) y (V y)) x)
    (hℓ : ∀ i, (ℓ i).IsExpansionAtZero fun s =>
      coordinateDifferential (P.coord i) ((P.coord i).symm s) (V ((P.coord i).symm s))) :
    (∀ x ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => η y (V y)) x) ∧
      (∀ i, ((ℓ * d) i).IsExpansionAtZero ((fun y => η y (V y)) ∘ (P.coord i).symm)) ∧
        ℓ * d ∈ P.expansions := by
  have h1 : ∀ x ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => η y (V y)) x :=
    fun x hx => mdifferentiableAt_apply_field (finite_range P.point).isClosed.isOpen_compl hη hx
      (hV x hx)
  have h2 : ∀ i, ((ℓ * d) i).IsExpansionAtZero ((fun y => η y (V y)) ∘ (P.coord i).symm) :=
    fun i => by
      obtain ⟨f, hf, he⟩ := hd i
      refine ((hℓ i).mul_series hf).of_eventuallyEq ?_
      have h0 := zero_mem_coord_target P i
      filter_upwards [(tendsto_symm_nhdsNE (P.coord i) h0).eventually he,
        mem_nhdsWithin_of_mem_nhds ((P.coord i).open_target.mem_nhds h0)] with s hs hst
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [hs (V ((P.coord i).symm s)), (P.coord i).right_inv hst, mul_comm]
  exact ⟨h1, h2, _, h1, h2⟩

end Field

section Data

variable {S : BordismB.ClosedOrientedManifold 2} [ChartedSpace ℂ S.carrier]
  [RiemannSurface S.carrier]
  {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.carrier ℤ 1)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (P : CFT.InsertionData S.carrier ι)

omit [Fintype ι] [DecidableEq ι] in
/-- Forms holomorphic on an open set without periods there add up to one. -/
theorem hasZeroPeriods_sum (hC : HasRegularCharts S.carrier)
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {U : Set S.carrier}
    (hU : IsOpen U) {α : Type*} {s : Finset α} {θ : α → CovectorField S.carrier}
    (h : ∀ a ∈ s, IsHolomorphicFormOn (θ a) U ∧ HasZeroPeriods S (θ a) U L) :
    IsHolomorphicFormOn (∑ a ∈ s, θ a) U ∧ HasZeroPeriods S (∑ a ∈ s, θ a) U L := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨isHolomorphicFormOn_zero U, fun a _ γ _ _ => intervalIntegral.integral_zero⟩
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    obtain ⟨h1, h2⟩ := h a (Finset.mem_cons_self a s)
    obtain ⟨h3, h4⟩ := ih fun b hb => h b (Finset.mem_cons_of_mem hb)
    refine ⟨h1.add h3, fun b hb γ hγ hr => ?_⟩
    rw [pathIntegral_add (h1.continuous_velocity hC hs hU hγ.1 hr)
      (h3.continuous_velocity hC hs hU hγ.1 hr), h2 b hb γ hγ hr, h4 b hb γ hγ hr, add_zero]

omit [Fintype ι] [DecidableEq ι] [RiemannSurface S.carrier] [ChartedSpace ℂ S.carrier] in
/-- A multiple of a form without periods has none. -/
theorem HasZeroPeriods.const_smul {θ : CovectorField S.carrier} {U : Set S.carrier}
    (h : HasZeroPeriods S θ U L) (a : ℂ) : HasZeroPeriods S (a • θ) U L := fun b hb γ hγ hr =>
  (intervalIntegral.integral_const_mul a _).trans
    ((congrArg (a * ·) (h b hb γ hγ hr)).trans (mul_zero a))

/-- The differential of a function holomorphic on an open set has no periods there. -/
theorem hasZeroPeriods_coordinateDifferential (hC : HasRegularCharts S.carrier)
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {U : Set S.carrier}
    (hU : IsOpen U) {G : S.carrier → ℂ} (hG : ∀ x ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x) :
    HasZeroPeriods S (fun y => coordinateDifferential G y) U L := fun a _ γ hγ hr => by
  refine pathIntegral_differential_loop hγ.1 hγ.2.1 (fun t => ?_)
    ((isHolomorphicFormOn_coordinateDifferential hC hU hG).continuous_velocity hC hs hU hγ.1 hr)
  have hd : DifferentiableAt ℂ (G ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t)) :=
    (StableMappingClass.Moduli.analyticAt_comp_symm ⟨_, chart_mem_atlas ℂ (γ t)⟩
      (mem_chart_target ℂ (γ t)) (by
        rw [(chartAt ℂ (γ t)).left_inv (mem_chart_source ℂ (γ t))]
        filter_upwards [hU.mem_nhds (hr (mem_range_self t))] with y hy
        exact hG y hy)).differentiableAt
  refine ((hd.restrictScalars ℝ).mdifferentiableAt.comp (γ t)
    (hC.mdifferentiableAt (IsManifold.chart_mem_maximalAtlas (γ t))
      (mem_chart_source ℂ (γ t)))).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ (γ t)).open_source.mem_nhds (mem_chart_source ℂ (γ t))] with y hy
  simp [(chartAt ℂ (γ t)).left_inv hy]

/-- **A form with poles at the points and without periods** is the combination of the forms with
one pole with the same polar parts, its residues being zero. -/
theorem expansion_eq_sum_of_form (hC : HasRegularCharts S.carrier)
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hzero : ∀ θ ∈ holomorphicForms S.carrier,
      HasZeroPeriods S θ (range P.point)ᶜ L → θ = 0)
    {η : ι → ℕ → CovectorField S.carrier} {t : ι → ℕ → ι → LaurentSeries ℂ}
    (hη : ∀ i r, IsHolomorphicFormOn (η i r) (range P.point)ᶜ ∧
      HasZeroPeriods S (η i r) (range P.point)ᶜ L)
    (ht : ∀ i r j, IsFormExpansion (η i r) (P.coord j) (t i r j))
    (hpol : ∀ i r j, ∀ n : ℤ, n < 0 →
      (t i r j).coeff n = if j = i ∧ n = -((r : ℤ) + 2) then 1 else 0)
    {ψ : CovectorField S.carrier} (hψ : IsHolomorphicFormOn ψ (range P.point)ᶜ)
    (hψ0 : HasZeroPeriods S ψ (range P.point)ᶜ L) {E : ι → LaurentSeries ℂ}
    (hE : ∀ i, IsFormExpansion ψ (P.coord i) (E i)) (hres : ∀ i, (E i).coeff (-1) = 0)
    (M : ι → ℕ) (hM : ∀ j, ∀ n : ℤ, n < -((M j : ℤ) + 1) → (E j).coeff n = 0) :
    E = ∑ j, ∑ r ∈ Finset.range (M j), (E j).coeff (-((r : ℤ) + 2)) • t j r := by
  set U := (range P.point)ᶜ
  have hU : IsOpen U := (finite_range P.point).isClosed.isOpen_compl
  set a : (Σ _ : ι, ℕ) → ℂ := fun p => -(E p.1).coeff (-((p.2 : ℤ) + 2))
  set s := (Finset.univ : Finset ι).sigma fun j => Finset.range (M j)
  obtain ⟨hθ1, hθ2⟩ := hasZeroPeriods_sum (s := s) (θ := fun p => a p • η p.1 p.2) hC hs hU
    fun p _ => ⟨(hη p.1 p.2).1.const_smul _, (hη p.1 p.2).2.const_smul _⟩
  set θ : CovectorField S.carrier := ∑ p ∈ s, a p • η p.1 p.2
  set D : ι → LaurentSeries ℂ := E + ∑ p ∈ s, a p • t p.1 p.2 with hDdef
  have hD : ∀ i, IsFormExpansion (ψ + θ) (P.coord i) (D i) := fun i => by
    simp only [D, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    exact (hE i).add (IsFormExpansion.sum fun p _ => (ht p.1 p.2 i).smul _)
  have hD0 : ∀ i, ∀ n < 0, (D i).coeff n = 0 := by
    intro i n hn
    simp only [D, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, coeff_add, HahnSeries.coeff_sum,
      HahnSeries.coeff_smul, smul_eq_mul, hpol _ _ _ n hn]
    by_cases hcase : n < -1 ∧ (-(n + 2)).toNat < M i
    · set r₀ := (-(n + 2)).toNat
      have hr₀ : (r₀ : ℤ) = -(n + 2) := Int.toNat_of_nonneg (by omega)
      rw [Finset.sum_eq_single (⟨i, r₀⟩ : Σ _ : ι, ℕ) (fun p _ hp => by
          rw [if_neg fun h => hp (Sigma.ext h.1.symm
            (heq_of_eq (show p.2 = r₀ by omega))), mul_zero])
        (fun h => absurd (by simp [s, hcase.2]) h), if_pos ⟨rfl, show n = -((r₀ : ℤ) + 2) by omega⟩,
        mul_one]
      simp only [a]
      rw [show -((r₀ : ℤ) + 2) = n by omega]
      ring
    · rw [Finset.sum_eq_zero fun p hp => by
        rw [if_neg fun h => hcase ⟨by omega, by
          have h2 := Finset.mem_range.1 (Finset.mem_sigma.1 hp).2
          rw [← h.1] at h2
          omega⟩, mul_zero], add_zero]
      by_cases h1 : n = -1
      · rw [h1, hres]
      · refine hM i n ?_
        by_contra hc
        exact hcase ⟨by omega, by omega⟩
  obtain ⟨η', hη', heq⟩ := exists_mem_holomorphicForms_eq P hC (hψ.add hθ1) hD hD0
  have hη'0 : η' = 0 := hzero η' hη' fun b hb γ hγ hr => by
    have h1 : pathIntegral η' γ = pathIntegral (ψ + θ) γ := intervalIntegral.integral_congr
      fun τ _ => by rw [heq _ (hr (mem_range_self τ))]
    rw [h1, pathIntegral_add (hψ.continuous_velocity hC hs hU hγ.1 hr)
      (hθ1.continuous_velocity hC hs hU hγ.1 hr), hψ0 b hb γ hγ hr, hθ2 b hb γ hγ hr, add_zero]
  have hDzero : D = 0 := funext fun i => by
    refine IsFormExpansion.unique hC (P.2 i).1 (zero_mem_coord_target P i) (hD i) ?_
    obtain ⟨f, hf, he⟩ := IsFormExpansion.zero (X := S.carrier) (P.coord i)
    refine ⟨f, hf, ?_⟩
    rw [coord_symm_zero_eq_point P i] at he ⊢
    filter_upwards [he, eventually_notMem_of_finite (finite_range P.point) (P.point i)]
      with y hy hyo
    rw [← heq y hyo, hη'0]
    exact hy
  rw [Finset.sum_sigma', ← sub_eq_zero, ← hDzero, hDdef, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [a, s]
  exact congrArg (E + ·) (Finset.sum_congr rfl fun x _ =>
    funext fun i => HahnSeries.ext (funext fun k => by simp))

/-- **The derivative of a function of the field** is the combination of the forms with one pole
with the same polar parts. -/
theorem differential_eq_of_form (hC : HasRegularCharts S.carrier)
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hzero : ∀ θ ∈ holomorphicForms S.carrier,
      HasZeroPeriods S θ (range P.point)ᶜ L → θ = 0)
    {η : ι → ℕ → CovectorField S.carrier} {t : ι → ℕ → ι → LaurentSeries ℂ}
    (hη : ∀ i r, IsHolomorphicFormOn (η i r) (range P.point)ᶜ ∧
      HasZeroPeriods S (η i r) (range P.point)ᶜ L)
    (ht : ∀ i r j, IsFormExpansion (η i r) (P.coord j) (t i r j))
    (hpol : ∀ i r j, ∀ n : ℤ, n < 0 →
      (t i r j).coeff n = if j = i ∧ n = -((r : ℤ) + 2) then 1 else 0)
    {G : S.carrier → ℂ} (hG : ∀ x ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x)
    {c : ι → LaurentSeries ℂ} (hc : ∀ i, (c i).IsExpansionAtZero (G ∘ (P.coord i).symm)) {M : ℕ}
    (hM : ∀ j, ∀ n : ℤ, n < -(M : ℤ) → (c j).coeff n = 0) :
    Connection.differential c =
      -∑ j, ∑ r ∈ Finset.range M, ((r + 1 : ℂ) * (c j).coeff (-(r + 1 : ℤ))) • t j r := by
  have hU : IsOpen (range P.point)ᶜ := (finite_range P.point).isClosed.isOpen_compl
  have hdiff : ∀ i n, (Connection.differential c i).coeff n = (n + 1 : ℂ) * (c i).coeff (n + 1) :=
    fun i n => by
      have h := coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := n + 1)
        (x := LaurentSeries.eulerDerivation ℂ (c i))
      rw [add_neg_cancel_right, one_mul, LaurentSeries.coeff_eulerDerivation] at h
      exact h.trans (by push_cast; rfl)
  rw [expansion_eq_sum_of_form P hC hs hzero hη ht hpol
    (isHolomorphicFormOn_coordinateDifferential hC hU hG)
    (hasZeroPeriods_coordinateDifferential (L := L) hC hs hU hG) (E := Connection.differential c)
    (fun i => isFormExpansion_coordinateDifferential hC (P.2 i).1 (zero_mem_coord_target P i) (by
      rw [coord_symm_zero_eq_point P i]
      filter_upwards [eventually_notMem_of_finite (finite_range P.point) (P.point i)] with y hy
      exact hG y hy) (hc i))
    (fun i => by rw [hdiff]; simp) (fun _ => M)
    (fun j n hn => by rw [hdiff, hM j (n + 1) (by omega), mul_zero]),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine funext fun i => HahnSeries.ext (funext fun k => ?_)
  simp only [Pi.smul_apply, Pi.neg_apply, coeff_neg, HahnSeries.coeff_smul, smul_eq_mul, hdiff]
  rw [show -((r : ℤ) + 2) + 1 = -(r + 1 : ℤ) by ring]
  push_cast
  ring

open scoped Classical in
/-- **The data of a meromorphic vector field**: a field with holomorphic speeds off the points
and expansions `ℓ`, and normalised differentials of the second kind at the points. -/
theorem exists_isFieldData (hC : HasRegularCharts S.carrier)
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hzero : ∀ θ ∈ holomorphicForms S.carrier,
      HasZeroPeriods S θ (range P.point)ᶜ L → θ = 0)
    {V : ∀ y : S.carrier, TangentSpace (𝓡 2) y}
    (hV : ∀ x ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y => coordinateDifferential (chartAt ℂ x) y (V y)) x)
    {ℓ : ι → LaurentSeries ℂ} (hℓ : ∀ i, (ℓ i).IsExpansionAtZero fun s =>
      coordinateDifferential (P.coord i) ((P.coord i).symm s) (V ((P.coord i).symm s)))
    {η : ι → ℕ → CovectorField S.carrier} {c : ι → ℕ → LaurentSeries ℂ}
    (hη : ∀ i r, IsNormalisedSecondKind S L (P.point i) (P.coord i) r (η i r) (c i r)) :
    ∃ (base : ι → ι) (t : ι → ℕ → ι → LaurentSeries ℂ),
      Connection.IsFieldData P.expansions base ℓ t ∧ ∀ i r, t i r i = c i r := by
  have hsub : ∀ i, (range P.point)ᶜ ⊆ ({P.point i}ᶜ : Set S.carrier) := fun i x hx h =>
    hx ⟨i, h.symm⟩
  have hhol : ∀ i r, IsHolomorphicFormOn (η i r) (range P.point)ᶜ := fun i r e he => by
    obtain ⟨f, hf, h⟩ := (hη i r).1 e he
    exact ⟨f, hf.mono (image_mono (inter_subset_inter_right _ (hsub i))), fun x hx => h x
      ⟨hx.1, hsub i hx.2⟩⟩
  have hper : ∀ i r, HasZeroPeriods S (η i r) (range P.point)ᶜ L := fun i r a ha γ hγ hr =>
    (hη i r).2.1 a ha γ hγ (hr.trans (hsub i))
  have hexp : ∀ i r j, ∃ d : LaurentSeries ℂ, IsFormExpansion (η i r) (P.coord j) d ∧
      (j = i → d = c i r) ∧
      ∀ n : ℤ, n < 0 → d.coeff n = if j = i ∧ n = -((r : ℤ) + 2) then 1 else 0 := by
    intro i r j
    obtain ⟨hol, -, hpol, f, hf, hfη⟩ := hη i r
    by_cases hj : j = i
    · subst hj
      refine ⟨c j r, ⟨f, hf, ?_⟩, fun _ => rfl, fun n hn => by simp [hpol n hn]⟩
      rw [coord_symm_zero_eq_point P j]
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((P.coord j).open_source.mem_nhds (P.2 j).2.1),
        self_mem_nhdsWithin] with y hy hne v
      exact hfη y ⟨hy, hne⟩ v
    · obtain ⟨d, hd0, hd⟩ := exists_isFormExpansion_of_isHolomorphicFormOn P (i := j) hol
        isOpen_compl_singleton fun h => hj (P.point_injective h)
      exact ⟨d, hd, fun h => absurd h hj, fun n hn => by simp [hd0 n hn, hj]⟩
  choose t ht hti hpol using hexp
  let comp : ι → ConnectedComponents S.carrier := fun i => P.point i
  let base : ι → ι := fun i =>
    haveI : Nonempty ι := ⟨i⟩
    Function.invFun comp (comp i)
  have hcomp : ∀ i, comp (base i) = comp i := fun i =>
    haveI : Nonempty ι := ⟨i⟩
    Function.invFun_eq ⟨i, rfl⟩
  have hbase : ∀ i j, base j = base i ↔ comp j = comp i := fun i j =>
    ⟨fun h => by rw [← hcomp j, h, hcomp i], fun h => by simp only [base, h]⟩
  refine ⟨base, t, ⟨fun i => (hbase i (base i)).2 (hcomp i),
    P.finite_quotient_expansions_sup_powerTuples, fun f hf g hg => P.mul_mem_expansions hf hg,
    ?_, ?_, ?_, ?_, fun i r j => hpol i r j, ?_, ?_, ?_, ?_⟩, fun i r => hti i r i rfl⟩
  · intro h hh hP i n hn
    obtain ⟨F, -, hF⟩ := exists_eq_single_of_mem_powerTuples P hh hP
    rw [hF i, coeff_single_of_ne hn.ne']
  · intro h hh hP i
    obtain ⟨F, hFc, hF⟩ := exists_eq_single_of_mem_powerTuples P hh hP
    rw [hF i, hF (base i), hFc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1 (hcomp i)) mem_connectedComponent]
  · intro i
    convert indicator_mem_expansions P (P.point i) using 3 with j
    exact if_congr ((hbase i j).trans ConnectedComponents.coe_eq_coe') rfl rfl
  · intro i
    exact exists_pole_of_mem_connectedComponent P (ConnectedComponents.coe_eq_coe'.1 (hcomp i))
  · rintro i r g ⟨f, hf, hfe⟩
    rw [Connection.residueSum_apply]
    exact sum_coeff_neg_one_eq_zero P hC
      ((hhol i r).mul_function hC (finite_range P.point).isClosed.isOpen_compl fun x hx => hf x hx)
      fun j => (ht i r j).mul_function (hfe j) (zero_mem_coord_target P j)
  · exact fun i r => (mul_mem_expansions_of_form P (hhol i r) (ht i r) hV hℓ).2.2
  · intro w hw horth
    obtain ⟨θ, hθ, hexpθ⟩ := exists_isFormExpansion_of_orthogonal P hC hw
      fun g hg => horth g hg
    exact (mul_mem_expansions_of_form P (fun e he => by
      obtain ⟨f, hf, h⟩ := hθ e he
      exact ⟨f, hf.mono (image_mono (inter_subset_inter_right _ (subset_univ _))),
        fun x hx => h x ⟨hx.1, trivial⟩⟩) hexpθ hV hℓ).2.2
  · intro w hw horth M hM
    obtain ⟨θ, hθ, hexpθ⟩ := exists_isFormExpansion_of_orthogonal P hC hw
      fun g hg => horth g hg
    obtain ⟨hG, hGe, -⟩ := mul_mem_expansions_of_form P (η := θ) (fun e he => by
      obtain ⟨f, hf, h⟩ := hθ e he
      exact ⟨f, hf.mono (image_mono (inter_subset_inter_right _ (subset_univ _))),
        fun x hx => h x ⟨hx.1, trivial⟩⟩) hexpθ hV hℓ
    exact differential_eq_of_form P hC hs hzero (fun i r => ⟨hhol i r, hper i r⟩) ht hpol hG hGe hM

end Data

end FarTopology.ConformalBlocks

end
