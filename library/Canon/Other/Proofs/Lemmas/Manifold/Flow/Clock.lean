import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Sections of flows with a clock

A clock for a flow on an open invariant set is a smooth function which grows at unit speed along
the orbits. Its zero set is a smooth hypersurface meeting every orbit of that set exactly once,
and flowing it gives a diffeomorphism of its product with the line onto the set.

## Main definitions

* `FlowClock φ X`: an open invariant set and a clock on it;
* `FlowClock.Section`: the zero set of the clock, with its smooth structure;
* `FlowClock.flowOut`: the map `(y, s) ↦ φ s y`.

## Main results

* `FlowClock.isLocalDiffeomorph_flowOut`, `FlowClock.range_flowOut`;
* `FlowClock.compactSpace_section`: compactness from a compact set meeting every orbit.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- An open set invariant under a flow with a smooth function on it growing at unit speed along
the orbits. -/
structure FlowClock {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    (φ : ℝ → M → M) (X : M → EuclideanSpace ℝ (Fin (n + 1))) where
  /-- The invariant set. -/
  domain : Set M
  /-- The clock. -/
  time : M → ℝ
  isFlow : IsFlowOf φ X
  isOpen_domain : IsOpen domain
  mapsTo : ∀ x ∈ domain, ∀ t, φ t x ∈ domain
  contMDiffOn_time : ContMDiffOn (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ time domain
  time_flow : ∀ x ∈ domain, ∀ t, time (φ t x) = time x + t

namespace FlowClock

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  {φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {c : FlowClock φ X}

/-- The points of the domain at time zero. -/
def Section (c : FlowClock φ X) : Type _ := {x : M // x ∈ c.domain ∧ c.time x = 0}

instance : TopologicalSpace c.Section :=
  inferInstanceAs (TopologicalSpace {x : M // x ∈ c.domain ∧ c.time x = 0})

instance [T2Space M] : T2Space c.Section :=
  inferInstanceAs (T2Space {x : M // x ∈ c.domain ∧ c.time x = 0})

instance [SecondCountableTopology M] : SecondCountableTopology c.Section :=
  inferInstanceAs (SecondCountableTopology ({x | x ∈ c.domain ∧ c.time x = 0} : Set M))

/-- The inclusion of the section. -/
def incl (y : c.Section) : M := y.1

/-- The inclusion is an embedding. -/
theorem isEmbedding_incl : Topology.IsEmbedding (incl (c := c)) :=
  Topology.IsEmbedding.subtypeVal

/-- At each point of the section, coordinates of the manifold the last of which is the clock. -/
theorem exists_clockChart (y : c.Section) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n) × ℝ),
      incl y ∈ Φ.source ∧ Φ.source ⊆ c.domain ∧ (∀ z ∈ Φ.source, (Φ z).2 = c.time z) ∧
      ContMDiffOn (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) (𝓡 (n + 1)) ∞ Φ.symm Φ.target := by
  obtain ⟨x, hx, hx0⟩ := y
  set e := chartAt (EuclideanSpace ℝ (Fin (n + 1))) x
  have hex : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin (n + 1))) x
  have hat : e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hed : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) e x :=
    (contMDiffAt_of_mem_maximalAtlas hat hex).mdifferentiableAt (by simp)
  have hT : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) c.time x :=
    (c.contMDiffOn_time.contMDiffAt (c.isOpen_domain.mem_nhds hx)).mdifferentiableAt (by simp)
  set D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    differential (𝓡 (n + 1)) (𝓡 (n + 1)) e x
  have hD : Injective D := (OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
    (mdifferentiable_chart (I := 𝓡 (n + 1)) x) hex).1
  set dT : (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ := differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) c.time x
  have hne : dT.toLinearMap ≠ 0 := by
    intro h0
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c.time ∘ fun t => φ t x) 0
        (dT.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ 0 x)))) :=
      HasMFDerivAt.comp 0 (by rw [c.isFlow.map_zero]; exact hT.hasMFDerivAt)
        (c.isFlow.isIntegralCurve x 0)
    have h2 : HasDerivAt (c.time ∘ fun t => φ t x) (dT (X (φ 0 x))) 0 := by
      have h3 : HasFDerivAt (c.time ∘ fun t => φ t x)
          (dT.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ 0 x)))) 0 := hasMFDerivAt_iff_hasFDerivAt.1 h1
      simpa using h3.hasDerivAt
    have h4 : HasDerivAt (c.time ∘ fun t => φ t x) 1 0 := by
      simpa [comp_def, c.time_flow x hx] using (hasDerivAt_id (0 : ℝ)).const_add (c.time x)
    have := h2.unique h4
    rw [show dT (X (φ 0 x)) = 0 from LinearMap.congr_fun h0 _] at this
    exact zero_ne_one this
  set K := LinearMap.ker dT.toLinearMap
  have hK : finrank ℝ K = n := by
    have h := dT.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, finrank_self,
      finrank_euclideanSpace_fin] at h
    show finrank ℝ (LinearMap.ker dT.toLinearMap) = n
    omega
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective (D.toLinearMap ∘ₗ K.subtype)
    (LinearMap.ker_eq_bot.2 (hD.comp Subtype.val_injective))
  let ε : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hK, finrank_euclideanSpace_fin])
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ε.toLinearMap ∘ₗ R).toContinuousLinearMap
  let G : M → EuclideanSpace ℝ (Fin n) × ℝ := fun z => (L (e z), c.time z)
  set U := e.source ∩ c.domain
  have hG : ContMDiffOn (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ G U :=
    (L.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_chart (I := 𝓡 (n + 1)) (x := x)).mono
      inter_subset_left)).prodMk_space (c.contMDiffOn_time.mono inter_subset_right)
  have hbij : Bijective (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) G x) := by
    set D' : (EuclideanSpace ℝ (Fin (n + 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
      ((L.comp D).prod dT).toLinearMap
    have hGm := ((hG.contMDiffAt ((e.open_source.inter c.isOpen_domain).mem_nhds
      ⟨hex, hx⟩)).mdifferentiableAt (by simp)).hasMFDerivAt
    set A : (EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
      mfderiv (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) G x
    have h1 : (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp A = L.comp D :=
      hasMFDerivAt_unique
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasMFDerivAt.comp x hGm)
        (L.hasMFDerivAt.comp x hed.hasMFDerivAt)
    have h2 : (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp A = dT :=
      hasMFDerivAt_unique
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasMFDerivAt.comp x hGm)
        hT.hasMFDerivAt
    have hA : A = (L.comp D).prod dT := by rw [← h1, ← h2]; rfl
    have hinj : Injective D' := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h1 : dT v = 0 := congrArg Prod.snd hv
      have h2 : ε (R (D v)) = 0 := congrArg Prod.fst hv
      have h3 : R (D v) = ⟨v, h1⟩ := LinearMap.congr_fun hR ⟨v, h1⟩
      rw [h3, ε.map_eq_zero_iff] at h2
      exact congrArg Subtype.val h2
    show Bijective A
    rw [hA]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
      (V := EuclideanSpace ℝ (Fin (n + 1)))
      (V₂ := EuclideanSpace ℝ (Fin n) × ℝ) (f := D')
      (by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin])).1 hinj⟩
  obtain ⟨Ψ, hΨx, hΨ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv
    (e.open_source.inter c.isOpen_domain) hG ⟨hex, hx⟩ hbij
  refine ⟨Ψ.toOpenPartialHomeomorph.restrOpen c.domain c.isOpen_domain, ⟨hΨx, hx⟩,
    inter_subset_right, fun z hz => ?_, Ψ.contMDiffOn_toFun.mono inter_subset_left,
    Ψ.contMDiffOn_invFun.mono inter_subset_left⟩
  exact congrArg Prod.snd (hΨ hz.1).symm

/-- The coordinates of the manifold at a point of the section. -/
def clockChart (y : c.Section) : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n) × ℝ) :=
  Classical.choose (exists_clockChart y)

/-- The properties of the coordinates at a point of the section. -/
theorem clockChart_spec (y : c.Section) :
    incl y ∈ (clockChart y).source ∧ (clockChart y).source ⊆ c.domain ∧
      (∀ z ∈ (clockChart y).source, (clockChart y z).2 = c.time z) ∧
      ContMDiffOn (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ (clockChart y)
        (clockChart y).source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) (𝓡 (n + 1)) ∞ (clockChart y).symm
        (clockChart y).target :=
  Classical.choose_spec (exists_clockChart y)

open scoped Classical in
/-- A point as a point of the section, if it is one; otherwise the given default. -/
def ofPoint (y : c.Section) (x : M) : c.Section :=
  if h : x ∈ c.domain ∧ c.time x = 0 then ⟨x, h⟩ else y

/-- Reading a point of the section back. -/
theorem incl_ofPoint (y : c.Section) {x : M} (h : x ∈ c.domain ∧ c.time x = 0) :
    incl (ofPoint y x) = x := by
  exact congrArg Subtype.val (dif_pos h)

/-- The inverse coordinates at height zero give points of the section. -/
theorem clockChart_symm_mem (y : c.Section) {w : EuclideanSpace ℝ (Fin n)}
    (hw : (w, (0 : ℝ)) ∈ (clockChart y).target) :
    (clockChart y).symm (w, 0) ∈ c.domain ∧ c.time ((clockChart y).symm (w, 0)) = 0 := by
  have hz := (clockChart y).map_target hw
  refine ⟨(clockChart_spec y).2.1 hz, ?_⟩
  rw [← (clockChart_spec y).2.2.1 _ hz, (clockChart y).right_inv hw]

/-- At points of the section the last coordinate vanishes. -/
theorem clockChart_incl (y z : c.Section) (hz : incl z ∈ (clockChart y).source) :
    clockChart y (incl z) = ((clockChart y (incl z)).1, 0) :=
  Prod.ext rfl (((clockChart_spec y).2.2.1 _ hz).trans z.2.2)

/-- The chart of the section at one of its points. -/
def chart (y : c.Section) : OpenPartialHomeomorph c.Section (EuclideanSpace ℝ (Fin n)) where
  toFun z := (clockChart y (incl z)).1
  invFun w := ofPoint y ((clockChart y).symm (w, 0))
  source := incl ⁻¹' (clockChart y).source
  target := (fun w => (w, (0 : ℝ))) ⁻¹' (clockChart y).target
  map_source' z hz := by
    show ((clockChart y (incl z)).1, (0 : ℝ)) ∈ (clockChart y).target
    rw [← clockChart_incl y z hz]
    exact (clockChart y).map_source hz
  map_target' w hw := by
    show incl (ofPoint y _) ∈ (clockChart y).source
    rw [incl_ofPoint y (clockChart_symm_mem y hw)]
    exact (clockChart y).map_target hw
  left_inv' z hz := by
    refine isEmbedding_incl.injective ?_
    have e : (clockChart y).symm ((clockChart y (incl z)).1, (0 : ℝ)) = incl z := by
      rw [← clockChart_incl y z hz]; exact (clockChart y).left_inv hz
    rw [e]
    exact incl_ofPoint y z.2
  right_inv' w hw := by
    show (clockChart y (incl (ofPoint y _))).1 = w
    rw [incl_ofPoint y (clockChart_symm_mem y hw), (clockChart y).right_inv hw]
  open_source := (clockChart y).open_source.preimage isEmbedding_incl.continuous
  open_target := (clockChart y).open_target.preimage (Continuous.prodMk_left 0)
  continuousOn_toFun := continuous_fst.comp_continuousOn
    ((clockChart y).continuousOn.comp isEmbedding_incl.continuous.continuousOn fun _ hz => hz)
  continuousOn_invFun := by
    rw [isEmbedding_incl.isInducing.continuousOn_iff]
    refine ((clockChart y).continuousOn_symm.comp (Continuous.prodMk_left 0).continuousOn
      fun _ hw => hw).congr fun w hw => ?_
    exact incl_ofPoint y (clockChart_symm_mem y hw)

instance : ChartedSpace (EuclideanSpace ℝ (Fin n)) c.Section where
  atlas := range chart
  chartAt := chart
  mem_chart_source y := (clockChart_spec y).1
  chart_mem_atlas y := mem_range_self y

/-- Through the inverse of a chart of the section the inclusion is smooth. -/
theorem contMDiffOn_incl_chart_symm (y : c.Section) :
    ContMDiffOn (𝓡 n) (𝓡 (n + 1)) ∞ (fun w => incl ((chart y).symm w)) (chart y).target :=
  ((clockChart_spec y).2.2.2.2.comp (contDiff_prodMk_left (0 : ℝ)).contMDiff.contMDiffOn
    fun _ hw => hw).congr fun _ hw => incl_ofPoint y (clockChart_symm_mem y hw)

instance : IsManifold (𝓡 n) ∞ c.Section := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, id_eq, Function.id_comp, Function.comp_id]
  exact ((((clockChart_spec y).2.2.2.1.comp ((contMDiffOn_incl_chart_symm x).mono
    inter_subset_left) fun w hw => hw.2)).contDiffOn).fst

/-- A map into the section is smooth at a point if it is continuous there and smooth in the
manifold. -/
theorem contMDiffAt_of_incl {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {g : N → c.Section} {a : N}
    (hg : ContMDiffAt J (𝓡 (n + 1)) ∞ (incl ∘ g) a) : ContMDiffAt J (𝓡 n) ∞ g a := by
  have hgc : ContinuousAt g a := isEmbedding_incl.isInducing.continuousAt_iff.2 hg.continuousAt
  refine (contMDiffAt_iff_target (x := a)).2 ⟨hgc, ?_⟩
  have h := ((clockChart_spec (g a)).2.2.2.1.contMDiffAt
    ((clockChart (g a)).open_source.mem_nhds (clockChart_spec (g a)).1)).comp a hg
  exact (contDiff_fst.contMDiff.contMDiffAt.comp a h :)

/-- The inclusion is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (incl (c := c)) := fun y => by
  have hy : y ∈ (chart y).source := mem_chart_source _ y
  refine (((contMDiffOn_incl_chart_symm y).contMDiffAt ((chart y).open_target.mem_nhds
    ((chart y).map_source hy))).comp y (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (H := EuclideanSpace ℝ (Fin n)) y)
      hy)).congr_of_eventuallyEq ?_
  filter_upwards [(chart y).open_source.mem_nhds hy] with z hz
  exact congrArg incl ((chart y).left_inv hz).symm

/-- The point of the section on the orbit of a point of the domain. -/
theorem flow_neg_time_mem {x : M} (hx : x ∈ c.domain) :
    φ (-c.time x) x ∈ c.domain ∧ c.time (φ (-c.time x) x) = 0 :=
  ⟨c.mapsTo x hx _, by rw [c.time_flow x hx, add_neg_cancel]⟩

/-- The section flowed for all times. -/
def flowOut (c : FlowClock φ X) (q : c.Section × ℝ) : M := φ q.2 (incl q.1)

/-- Flowing out commutes with the flow. -/
theorem flow_flowOut (y : c.Section) (s t : ℝ) :
    φ t (c.flowOut (y, s)) = c.flowOut (y, t + s) :=
  (c.isFlow.map_add _ _ _).symm

/-- The clock of a point flowed out is the time it has flowed. -/
theorem time_flowOut (q : c.Section × ℝ) : c.time (c.flowOut q) = q.2 := by
  rw [flowOut, incl, c.time_flow _ q.1.2.1, q.1.2.2, zero_add]

/-- Flowing out is injective. -/
theorem injective_flowOut : Injective c.flowOut := fun q q' h => by
  have h2 : q.2 = q'.2 := by rw [← time_flowOut q, h, time_flowOut]
  refine Prod.ext (isEmbedding_incl.injective ?_) h2
  have := congrArg (φ (-q.2)) h
  rwa [flowOut, flowOut, ← h2, c.isFlow.neg_apply, c.isFlow.neg_apply] at this

/-- Flowing out covers exactly the domain. -/
theorem range_flowOut : range c.flowOut = c.domain :=
  (range_subset_iff.2 fun q => c.mapsTo _ q.1.2.1 _).antisymm fun x hx =>
    ⟨(⟨_, flow_neg_time_mem hx⟩, c.time x), c.isFlow.apply_neg _ x⟩

/-- Flowing out is a local diffeomorphism. -/
theorem isLocalDiffeomorph_flowOut :
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) ∞ c.flowOut := by
  intro q
  let inv : M → c.Section × ℝ := fun x => (ofPoint q.1 (φ (-c.time x) x), c.time x)
  have hinv : ∀ x ∈ c.domain, c.flowOut (inv x) = x := fun x hx => by
    show φ _ (incl (ofPoint _ _)) = x
    rw [incl_ofPoint _ (flow_neg_time_mem hx), c.isFlow.apply_neg]
  refine ⟨{ toFun := c.flowOut
            invFun := inv
            source := univ
            target := c.domain
            map_source' := fun z _ => range_flowOut (c := c) ▸ mem_range_self z
            map_target' := fun _ _ => mem_univ _
            left_inv' := fun z _ =>
              injective_flowOut (hinv _ (range_flowOut (c := c) ▸ mem_range_self z))
            right_inv' := hinv
            open_source := isOpen_univ
            open_target := c.isOpen_domain
            contMDiffOn_toFun := (c.isFlow.contMDiff.comp
              (contMDiff_snd.prodMk (contMDiff_incl.comp contMDiff_fst))).contMDiffOn
            contMDiffOn_invFun := ?_ }, mem_univ _, fun _ _ => rfl⟩
  intro x hx
  have hd := c.contMDiffOn_time.contMDiffAt (c.isOpen_domain.mem_nhds hx)
  refine ((contMDiffAt_of_incl ?_).prodMk hd).contMDiffWithinAt
  have h : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (fun z => φ (-c.time z) z) x :=
    c.isFlow.contMDiff.contMDiffAt.comp x
      (((contDiff_neg.contMDiff.contMDiffAt).comp x hd).prodMk contMDiffAt_id)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [c.isOpen_domain.mem_nhds hx] with z hz
  exact incl_ofPoint _ (flow_neg_time_mem hz)

/-- If a compact subset of the domain meets every orbit in it, the section is compact. -/
theorem compactSpace_section {K : Set M} (hK : IsCompact K) (hKd : K ⊆ c.domain)
    (hmeet : ∀ x ∈ c.domain, ∃ t, φ t x ∈ K) : CompactSpace c.Section := by
  have hco : ContinuousOn (fun z => φ (-c.time z) z) K :=
    c.isFlow.continuous.comp_continuousOn
      (((c.contMDiffOn_time.continuousOn.mono hKd).neg).prodMk continuousOn_id)
  have he : range (incl (c := c)) = (fun z => φ (-c.time z) z) '' K := by
    refine (range_subset_iff.2 fun y => ?_).antisymm ?_
    · obtain ⟨t, ht⟩ := hmeet _ y.2.1
      refine ⟨_, ht, ?_⟩
      show φ (-c.time (φ t y.1)) (φ t y.1) = y.1
      rw [c.time_flow _ y.2.1, y.2.2, zero_add, c.isFlow.neg_apply]
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨_, flow_neg_time_mem (hKd hz)⟩, rfl⟩
  exact isCompact_univ_iff.1 (isEmbedding_incl.isCompact_iff.2
    (by rw [image_univ, he]; exact hK.image_of_continuousOn hco))

end FlowClock

end Canon
