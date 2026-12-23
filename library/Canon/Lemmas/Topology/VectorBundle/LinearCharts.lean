/-
Vector bundles of rank `n` as fibre bundles with the structure group `GLₙ`.
-/
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Topology.VectorBundle.IsomorphismClass
import Mathlib.Order.Minimal

/-!
# Vector bundles by charts

Davis and Kirk define a vector bundle of dimension `n` over `B` as a fibre bundle with fibre `ℝⁿ`
and structure group `GLₙ(ℝ)`: a map `q : T → B` with a maximal collection of charts
`φ : U × ℝⁿ → q⁻¹(U)` over open sets `U` of `B`, which cover `B`, can be restricted to smaller open
sets, and differ by linear automorphisms: `φ'(u, v) = φ(u, θ(u) v)` for a continuous function `θ`
with values in `GLₙ(ℝ)`.  Afterwards they find the linear structure of the fibres.  The structure
`Bundle.VectorBundleOfRank` starts from the linear structures, and the two notions are the same.

## Main result

* `Bundle.VectorBundleOfRank.maximal_iff_exists`: the two notions are the same.
-/

open Set

namespace Bundle.VectorBundleOfRank

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [TopologicalSpace B] {n : ℕ} {T : Type*}
  [TopologicalSpace T] {q : T → B}

variable (𝕜) in
/-- A collection of charts of the map `q`, each given by its inverse `q⁻¹(U) → U × 𝕜ⁿ`, with the
properties of a fibre bundle with fibre `𝕜ⁿ` and structure group `GLₙ(𝕜)`. -/
@[mk_iff]
structure IsChartCollection (𝒜 : Set (Trivialization (EuclideanSpace 𝕜 (Fin n)) q)) : Prop where
  /-- Every point of the base has a neighbourhood over which there is a chart. -/
  exists_mem : ∀ b, ∃ e ∈ 𝒜, b ∈ e.baseSet
  /-- The restriction of a chart over `U` to an open subset of `U` is a chart. -/
  restrOpen_mem : ∀ e ∈ 𝒜, ∀ (V : Set B) (hV : IsOpen V), V ⊆ e.baseSet → e.restrOpen V hV ∈ 𝒜
  /-- Two charts over the same set `U` differ by the values of a continuous function from `U` to the
  linear automorphisms. -/
  exists_transition : ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, e.baseSet = e'.baseSet →
    ∃ θ : B → EuclideanSpace 𝕜 (Fin n) ≃L[𝕜] EuclideanSpace 𝕜 (Fin n),
      ContinuousOn (fun u => (θ u : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)))
        e.baseSet ∧ ∀ u ∈ e.baseSet, ∀ v, e'.toOpenPartialHomeomorph.symm (u, v) =
          e.toOpenPartialHomeomorph.symm (u, θ u v)

variable {𝒜 : Set (Trivialization (EuclideanSpace 𝕜 (Fin n)) q)}

/-- Two charts of a collection differ by a linear automorphism over every point of the base over
which both are defined. -/
theorem IsChartCollection.exists_snd_eq (h : IsChartCollection 𝕜 𝒜)
    {e e' : Trivialization (EuclideanSpace 𝕜 (Fin n)) q} (he : e ∈ 𝒜) (he' : e' ∈ 𝒜) {b : B}
    (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) :
    ∃ θ : EuclideanSpace 𝕜 (Fin n) ≃L[𝕜] EuclideanSpace 𝕜 (Fin n),
      ∀ p, q p = b → (e p).2 = θ (e' p).2 := by
  have hV : IsOpen (e.baseSet ∩ e'.baseSet) := e.open_baseSet.inter e'.open_baseSet
  obtain ⟨θ, -, hθ⟩ := h.exists_transition _ (h.restrOpen_mem e he _ hV inter_subset_left) _
    (h.restrOpen_mem e' he' _ hV inter_subset_right)
    ((inter_eq_right.2 inter_subset_left).trans (inter_eq_right.2 inter_subset_right).symm)
  refine ⟨θ b, fun p hp => ?_⟩
  subst hp
  have h1 : e'.toOpenPartialHomeomorph.symm (q p, (e' p).2) =
      e.toOpenPartialHomeomorph.symm (q p, θ (q p) (e' p).2) :=
    hθ _ ⟨hb, hb, hb'⟩ _
  rw [e'.symm_apply_mk_proj (e'.mem_source.2 hb')] at h1
  conv_lhs => rw [h1, e.apply_symm_apply' hb]

/-- The charts of a map from the total space of a vector bundle that are linear on the fibres. -/
def linearCharts (ξ : VectorBundleOfRank 𝕜 B n)
    (i : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E → T) :
    Set (Trivialization (EuclideanSpace 𝕜 (Fin n)) q) :=
  {e | ∀ b ∈ e.baseSet, IsLinearMap 𝕜 fun v : ξ.E b => (e (i ⟨b, v⟩)).2}

section Linear

variable {ξ : VectorBundleOfRank 𝕜 B n} {i : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E ≃ₜ T}

/-- A linear chart identifies every fibre over its set with `𝕜ⁿ`. -/
theorem exists_fibreEquiv (hi : ∀ z, q (i z) = z.proj)
    {e : Trivialization (EuclideanSpace 𝕜 (Fin n)) q} (he : e ∈ linearCharts ξ i) {b : B}
    (hb : b ∈ e.baseSet) :
    ∃ L : ξ.E b ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n), ∀ v, (e (i ⟨b, v⟩)).2 = L v := by
  have hs : ∀ v : ξ.E b, i ⟨b, v⟩ ∈ e.source := fun v => e.mem_source.2 ((hi _).symm ▸ hb)
  refine ⟨.ofBijective (IsLinearMap.mk' _ (he b hb)) ⟨fun v w hvw => ?_, fun w => ?_⟩,
    fun v => rfl⟩
  · have h1 : e (i ⟨b, v⟩) = e (i ⟨b, w⟩) :=
      Prod.ext (by rw [e.coe_fst (hs v), e.coe_fst (hs w), hi, hi]) hvw
    have h2 := i.injective (e.injOn (hs v) (hs w) h1)
    exact eq_of_heq (TotalSpace.mk.inj h2).2
  · have h1 : (i.symm (e.toOpenPartialHomeomorph.symm (b, w))).proj = b := by
      rw [← hi, i.apply_symm_apply, e.proj_symm_apply' hb]
    obtain ⟨v, hv⟩ : ∃ v : ξ.E b, (⟨b, v⟩ : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E) =
        i.symm (e.toOpenPartialHomeomorph.symm (b, w)) := by
      generalize i.symm (e.toOpenPartialHomeomorph.symm (b, w)) = z at h1
      subst h1
      exact ⟨z.2, rfl⟩
    refine ⟨v, ?_⟩
    rw [IsLinearMap.mk'_apply, hv, i.apply_symm_apply, e.apply_symm_apply' hb]

/-- The linear charts are a collection of charts with structure group `GLₙ(𝕜)`. -/
theorem isChartCollection_linearCharts (hi : ∀ z, q (i z) = z.proj) :
    IsChartCollection 𝕜 (linearCharts (q := q) ξ i) := by
  refine ⟨fun b => ?_, fun e he V hV _ b hb => he b hb.1, fun e he e' he' hee => ?_⟩
  · obtain rfl : q = TotalSpace.proj ∘ i.symm := funext fun x => by
      rw [Function.comp_apply, ← hi, i.apply_symm_apply]
    refine ⟨(trivializationAt (EuclideanSpace 𝕜 (Fin n)) ξ.E b).compHomeomorph i.symm,
      fun c hc => ?_, FiberBundle.mem_baseSet_trivializationAt' b⟩
    have h1 : ∀ v : ξ.E c, (((trivializationAt (EuclideanSpace 𝕜 (Fin n)) ξ.E b).compHomeomorph
        i.symm) (i ⟨c, v⟩)).2 = (trivializationAt (EuclideanSpace 𝕜 (Fin n)) ξ.E b ⟨c, v⟩).2 :=
      fun v => congrArg (fun z => (trivializationAt (EuclideanSpace 𝕜 (Fin n)) ξ.E b z).2)
        (i.symm_apply_apply _)
    simp only [h1]
    exact (trivializationAt (EuclideanSpace 𝕜 (Fin n)) ξ.E b).linear 𝕜 hc
  · choose L hL using fun (u : B) (hu : u ∈ e.baseSet) => exists_fibreEquiv hi he hu
    choose L' hL' using fun (u : B) (hu : u ∈ e.baseSet) => exists_fibreEquiv hi he' (hee ▸ hu)
    classical
    let θ : B → EuclideanSpace 𝕜 (Fin n) ≃L[𝕜] EuclideanSpace 𝕜 (Fin n) := fun u =>
      if hu : u ∈ e.baseSet then ((L' u hu).symm.trans (L u hu)).toContinuousLinearEquiv
      else .refl _ _
    have hθ : ∀ (u) (hu : u ∈ e.baseSet) (v), θ u v = L u hu ((L' u hu).symm v) := fun u hu v => by
      simp only [θ, dif_pos hu]
      rfl
    have hi' : ∀ (u) (hu : u ∈ e.baseSet) (v), e'.toOpenPartialHomeomorph.symm (u, v) =
        i ⟨u, (L' u hu).symm v⟩ := fun u hu v => by
      have h1 := e'.symm_apply_mk_proj (x := i ⟨u, (L' u hu).symm v⟩)
        (e'.mem_source.2 ((hi _).symm ▸ hee ▸ hu))
      rwa [hL' u hu, LinearEquiv.apply_symm_apply, hi] at h1
    refine ⟨θ, continuousOn_clm_apply.2 fun v => ?_, fun u hu v => ?_⟩
    · have hc : ContinuousOn (fun u => (e (e'.toOpenPartialHomeomorph.symm (u, v))).2) e.baseSet :=
        continuous_snd.comp_continuousOn (e.continuousOn_toFun.comp
          (e'.continuousOn_symm_prodMk_left.mono hee.le) fun u hu =>
            e.mem_source.2 ((e'.proj_symm_apply' (hee ▸ hu)).symm ▸ hu))
      refine hc.congr fun u hu => ?_
      change θ u v = (e (e'.toOpenPartialHomeomorph.symm (u, v))).2
      rw [hi' u hu, hL u hu, hθ u hu]
    · have h1 := e.symm_apply_mk_proj (x := i ⟨u, (L' u hu).symm v⟩)
        (e.mem_source.2 ((hi _).symm ▸ hu))
      rw [hi' u hu, hθ u hu, ← hL u hu]
      rw [hi] at h1
      exact h1.symm

/-- A collection of charts that contains the linear ones consists of linear ones. -/
theorem IsChartCollection.subset_linearCharts (hi : ∀ z, q (i z) = z.proj)
    (h : IsChartCollection 𝕜 𝒜) (hle : linearCharts ξ i ⊆ 𝒜) : 𝒜 ⊆ linearCharts ξ i := by
  intro e he b hb
  obtain ⟨e', he', hb'⟩ := (isChartCollection_linearCharts (q := q) hi).exists_mem b
  obtain ⟨θ, hθ⟩ := h.exists_snd_eq he (hle he') hb hb'
  have h1 := he' b hb'
  have h2 : (fun v : ξ.E b => (e (i ⟨b, v⟩)).2) = fun v => θ (e' (i ⟨b, v⟩)).2 :=
    funext fun v => hθ _ (hi _)
  rw [h2]
  exact (θ.toLinearEquiv.toLinearMap ∘ₗ IsLinearMap.mk' _ h1).isLinear

end Linear

/-- A map with a collection of charts is the projection of a vector bundle for which the charts are
linear. -/
theorem IsChartCollection.exists_subset_linearCharts (h : IsChartCollection 𝕜 𝒜) :
    ∃ (ξ : VectorBundleOfRank 𝕜 B n) (i : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E ≃ₜ T),
      (∀ z, q (i z) = z.proj) ∧ 𝒜 ⊆ linearCharts ξ i := by
  choose e he hx using h.exists_mem
  let fib (b : B) : {x : T // q x = b} ≃ EuclideanSpace 𝕜 (Fin n) :=
    { toFun := fun x => (e b x.1).2
      invFun := fun v => ⟨(e b).toOpenPartialHomeomorph.symm (b, v), (e b).proj_symm_apply' (hx b)⟩
      left_inv := fun ⟨x, hxb⟩ => Subtype.ext (by
        subst hxb
        exact (e (q x)).symm_apply_mk_proj ((e (q x)).mem_source.2 (hx _)))
      right_inv := fun v => congrArg Prod.snd ((e b).apply_symm_apply' (hx b)) }
  let (b : B) : AddCommGroup {x : T // q x = b} := (fib b).addCommGroup
  let (b : B) : Module 𝕜 {x : T // q x = b} := (fib b).module 𝕜
  have hp : Continuous q := continuous_iff_continuousAt.2 fun x =>
    (e (q x)).continuousAt_proj ((e (q x)).mem_source.2 (hx _))
  obtain ⟨Z, H, hH⟩ := FurtherTheory.VectorBundleCharts.exists_core_of_linearCharts (𝕜 := 𝕜)
    (F := EuclideanSpace 𝕜 (Fin n)) hp fun b => by
      refine ⟨(e b).baseSet, (e b).open_baseSet, hx b, ((e b).preimageHomeomorph subset_rfl).symm,
        fun u => ?_⟩
      obtain ⟨θ, hθ⟩ := h.exists_snd_eq (he u) (he b) (hx u) u.2
      refine ⟨θ.toLinearEquiv.trans ((fib u).linearEquiv 𝕜).symm, fun v => ?_⟩
      have h1 := (e b).proj_symm_apply' (x := v) u.2
      have h2 : (e b ((e b).toOpenPartialHomeomorph.symm (u, v))).2 = v :=
        congrArg Prod.snd ((e b).apply_symm_apply' u.2)
      have h3 := (e u).symm_apply_mk_proj (x := (e b).toOpenPartialHomeomorph.symm (u, v))
        ((e u).mem_source.2 (h1.symm ▸ hx u))
      rw [h1, hθ _ h1, h2] at h3
      exact h3.symm
  refine ⟨{ E := Z.Fiber }, H, fun z => ?_, fun e' he' b hb => ?_⟩
  · obtain ⟨f, hf⟩ := hH z.proj
    exact (congrArg q (hf z.2)).trans (f z.2).2
  · obtain ⟨f, hf⟩ := hH b
    obtain ⟨θ, hθ⟩ := h.exists_snd_eq he' (he b) hb (hx b)
    have h1 : (fun v : Z.Fiber b => (e' (H ⟨b, v⟩)).2) =
        fun v => θ ((fib b).linearEquiv 𝕜 (f v)) := funext fun v => by
      rw [hf, hθ _ (f v).2]
      rfl
    exact h1 ▸ (θ.toLinearEquiv.toLinearMap ∘ₗ ((fib b).linearEquiv 𝕜).toLinearMap ∘ₗ
      f.toLinearMap).isLinear

/-- **Vector bundles are the fibre bundles with fibre `𝕜ⁿ` and structure group `GLₙ(𝕜)`.**  Let `𝒜`
be a set of charts of a map `q` from a space `T` to `B`, that is, of homeomorphisms from `q⁻¹(U)` to
`U × 𝕜ⁿ` over open sets `U` of `B`.  Then `𝒜` is maximal among the sets of charts over a cover of
`B` that contain the restrictions of their charts to smaller open sets, and in which two charts over
the same `U` differ by a continuous function `θ : U → GLₙ(𝕜)`, if and only if `T` is the total space
of a vector bundle of rank `n` with the projection `q` for which `𝒜` consists of the charts that are
linear on the fibres. -/
theorem maximal_iff_exists :
    Maximal (fun 𝒞 : Set (Trivialization (EuclideanSpace 𝕜 (Fin n)) q) =>
        (∀ b, ∃ e ∈ 𝒞, b ∈ e.baseSet) ∧
        (∀ e ∈ 𝒞, ∀ (V : Set B) (hV : IsOpen V), V ⊆ e.baseSet → e.restrOpen V hV ∈ 𝒞) ∧
        ∀ e ∈ 𝒞, ∀ e' ∈ 𝒞, e.baseSet = e'.baseSet →
          ∃ θ : B → EuclideanSpace 𝕜 (Fin n) ≃L[𝕜] EuclideanSpace 𝕜 (Fin n),
            ContinuousOn (fun u => (θ u : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)))
              e.baseSet ∧ ∀ u ∈ e.baseSet, ∀ v, e'.toOpenPartialHomeomorph.symm (u, v) =
                e.toOpenPartialHomeomorph.symm (u, θ u v)) 𝒜 ↔
      ∃ (ξ : VectorBundleOfRank 𝕜 B n) (i : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E ≃ₜ T),
        (∀ z, q (i z) = z.proj) ∧
        𝒜 = {e | ∀ b ∈ e.baseSet, IsLinearMap 𝕜 fun v : ξ.E b => (e (i ⟨b, v⟩)).2} := by
  rw [← show IsChartCollection 𝕜 = _ from funext fun 𝒞 => propext (isChartCollection_iff 𝕜 𝒞)]
  constructor
  · intro h
    obtain ⟨ξ, i, hi, hle⟩ := h.1.exists_subset_linearCharts
    exact ⟨ξ, i, hi, hle.antisymm (h.2 (isChartCollection_linearCharts hi) hle)⟩
  · rintro ⟨ξ, i, hi, rfl⟩
    exact ⟨isChartCollection_linearCharts hi, fun 𝒞 h𝒞 hle => h𝒞.subset_linearCharts hi hle⟩

end Bundle.VectorBundleOfRank
