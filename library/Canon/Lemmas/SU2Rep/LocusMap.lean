/-
Smooth maps into the irreducible locus and their differentials on crossed homomorphisms.
-/
import Canon.Lemmas.SU2Rep.LocusTangent

/-!
# Smooth maps into the irreducible locus

A continuous map into the irreducible locus is smooth when the trace functions composed with it
are smooth, and its differential is known as soon as one knows the derivatives of these
functions.  This gives the differential of the map made from a smooth family of representations
and of the restriction map along a homomorphism of groups.

## Main results

* `SU2Rep.contMDiffAt_locus_of_trace`, `SU2Rep.contMDiff_locus_of_trace`.
* `SU2Rep.HasTangentCharts.mfderiv_eq_tangentOfCocycle`: the differential from the derivatives
  of the trace functions.
* `SU2Rep.contMDiffAt_of_family`, `SU2Rep.HasTangentCharts.mfderiv_of_family`: classes of a
  smooth family of representations.
* `SU2Rep.contMDiff_of_isRestriction`, `SU2Rep.HasTangentCharts.mfderiv_of_isRestriction`:
  restriction along a homomorphism.
-/

open Matrix Topology Module
open scoped Manifold ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {n : ℕ}

section Smooth

variable [HasTraceCharts Γ n]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map into the irreducible locus that is continuous at a point is smooth there when all
trace coordinates composed with it are. -/
theorem contMDiffAt_locus_of_trace {F : M → irreducibleLocus Γ} {m : M} (hc : ContinuousAt F m)
    (h : ∀ γ : Fin n → Γ, ContMDiffAt I (𝓡 n) ∞ (traceCoord γ ∘ F) m) :
    ContMDiffAt I (𝓡 n) ∞ F m := by
  rw [contMDiffAt_iff_target]
  refine ⟨hc, (h (chartWords (n := n) (F m))).congr_of_eventuallyEq ?_⟩
  filter_upwards [hc.preimage_mem_nhds
    ((chartAt (EuclideanSpace ℝ (Fin n)) (F m)).open_source.mem_nhds (mem_chart_source _ (F m)))]
    with z hz
  simp only [Function.comp_apply, extChartAt, mfld_simps]
  exact chartAt_eq_traceCoord (n := n) (F m) hz

/-- A continuous map into the irreducible locus is smooth when all trace coordinates composed
with it are. -/
theorem contMDiff_locus_of_trace {F : M → irreducibleLocus Γ} (hc : Continuous F)
    (h : ∀ γ : Fin n → Γ, ContMDiff I (𝓡 n) ∞ (traceCoord γ ∘ F)) :
    ContMDiff I (𝓡 n) ∞ F :=
  fun _ => contMDiffAt_locus_of_trace hc.continuousAt fun γ => (h γ).contMDiffAt

end Smooth

namespace HasTangentCharts

variable [HasTraceCharts Γ n] {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential at a class of the coordinates of its preferred chart is the identity of the
model space. -/
theorem mfderiv_traceCoord_chartWords (hΓ : HasTangentCharts Γ n)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    (v : TangentSpace (𝓡 n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ)) :
    mfderiv (𝓡 n) (𝓡 n) (traceCoord (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩))
      ⟨RepSpace.mk ρ, hρ⟩ v = v := by
  obtain ⟨f, hf, rfl⟩ := hΓ.exists_tangentOfCocycle_eq hρ v
  exact hΓ.mfderiv_traceCoord hρ _ hf

/-- The differential of a map into the irreducible locus sends a vector to the tangent vector of
a crossed homomorphism as soon as all trace coordinates vary accordingly. -/
theorem mfderiv_eq_tangentOfCocycle (hΓ : HasTangentCharts Γ n) {F : M → irreducibleLocus Γ}
    {m : M} (hd : MDifferentiableAt I (𝓡 n) F m) (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    (hFm : F m = ⟨RepSpace.mk ρ, hρ⟩) (u : TangentSpace I m)
    {f : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ γ : Fin n → Γ,
      mfderiv I (𝓡 n) (traceCoord γ ∘ F) m u = traceTangent ρ γ f) :
    mfderiv I (𝓡 n) F m u = tangentOfCocycle hρ f := by
  set ξ : irreducibleLocus Γ := ⟨RepSpace.mk ρ, hρ⟩
  have h1 := h (chartWords (n := n) ξ)
  rw [mfderiv_comp m ((contMDiff_traceCoord_locus (n := n) _).mdifferentiableAt (by simp)) hd]
    at h1
  let D : irreducibleLocus Γ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun z => mfderiv (𝓡 n) (𝓡 n) (traceCoord (chartWords (n := n) ξ)) z
  have h2 : D (F m) = D ξ := congrArg D hFm
  refine (hΓ.mfderiv_traceCoord_chartWords hρ (mfderiv I (𝓡 n) F m u)).symm.trans ?_
  refine Eq.trans ?_ h1
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
    L (mfderiv I (𝓡 n) F m u)) h2).symm

end HasTangentCharts

/-! ### Classes of families of representations -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {σ : E → Γ →* specialUnitaryGroup (Fin 2) ℂ} {F : E → irreducibleLocus Γ}

/-- The velocity in the direction `v` at the parameter `y` of a family of representations, read
as a function on the group. -/
noncomputable def familyVelocity (σ : E → Γ →* specialUnitaryGroup (Fin 2) ℂ) (y v : E) :
    Γ → Matrix (Fin 2) (Fin 2) ℂ :=
  fun δ => (Matrix.of fun p q => fderiv ℝ (fun z => (σ z δ).1 p q) y v) * (σ y δ)⁻¹.1

/-- The velocity of a differentiable family of representations is a crossed homomorphism. -/
theorem familyVelocity_mem_cocycles {y : E}
    (hσ : ∀ (δ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun z => (σ z δ).1 p q) y) (v : E) :
    familyVelocity σ y v ∈ cocycles (σ y) :=
  (mem_cocycles_iff _).mpr ⟨fun δ => of_fderiv_mul_inv_mem_su2 (U := fun z => σ z δ) (hσ δ) v,
    fun δ δ' => of_fderiv_map_mul_inv σ hσ v δ δ'⟩

/-- The derivative of a trace function along a family of representations. -/
theorem fderiv_re_trace_family {y : E}
    (hσ : ∀ (δ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun z => (σ z δ).1 p q) y) (v : E)
    (δ : Γ) :
    fderiv ℝ (fun z => ((σ z δ).1.trace).re) y v =
      ((familyVelocity σ y v δ * (σ y δ).1).trace).re := by
  have e : (fun z => ((σ z δ).1.trace).re) =
      fun z => Complex.reCLM ((σ z δ).1 0 0 + (σ z δ).1 1 1) := by
    funext z
    rw [Matrix.trace_fin_two]
    rfl
  have hd : HasFDerivAt (fun z => (σ z δ).1 0 0 + (σ z δ).1 1 1)
      (fderiv ℝ (fun z => (σ z δ).1 0 0) y + fderiv ℝ (fun z => (σ z δ).1 1 1) y) y :=
    (hσ δ 0 0).hasFDerivAt.add (hσ δ 1 1).hasFDerivAt
  have h : HasFDerivAt (fun z => ((σ z δ).1.trace).re)
      (Complex.reCLM.comp (fderiv ℝ (fun z => (σ z δ).1 0 0) y +
        fderiv ℝ (fun z => (σ z δ).1 1 1) y)) y := by
    rw [e]
    exact Complex.reCLM.hasFDerivAt.comp y hd
  rw [h.fderiv]
  unfold familyVelocity
  rw [mul_assoc, coe_inv_mul_self, mul_one, Matrix.trace_fin_two]
  simp

variable [HasTraceCharts Γ n]

/-- The classes of a family of irreducible representations with smooth matrix entries form a
smooth map into the irreducible locus. -/
theorem contMDiffAt_of_family (hS : IsOpen S)
    (hσ : ∀ (δ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun z => (σ z δ).1 p q) S)
    (hF : ∀ z ∈ S, (F z).1 = RepSpace.mk (σ z)) {y : E} (hy : y ∈ S) :
    ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ F y := by
  refine contMDiffAt_locus_of_trace ?_ fun γ => ?_
  · refine ContinuousOn.continuousAt ?_ (hS.mem_nhds hy)
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (continuousOn_mk_of_contDiffOn hσ).congr hF
  · refine ContDiffAt.contMDiffAt ?_
    refine contDiffAt_euclidean.2 fun i => ?_
    refine ((contDiffOn_re_trace hσ (γ i)).contDiffAt (hS.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [hS.mem_nhds hy] with z hz
    change RepSpace.trace (γ i) (F z).1 = _
    rw [hF z hz, repSpaceTrace_mk]

/-- The differential of the map of classes of a family of representations sends a vector to the
tangent vector of the velocity of the family. -/
theorem HasTangentCharts.mfderiv_of_family (hΓ : HasTangentCharts Γ n) (hS : IsOpen S)
    (hσ : ∀ (δ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun z => (σ z δ).1 p q) S)
    (hF : ∀ z ∈ S, (F z).1 = RepSpace.mk (σ z)) {y : E} (hy : y ∈ S)
    (hirr : RepSpace.mk (σ y) ∈ irreducibleLocus Γ) (v : E) :
    mfderiv 𝓘(ℝ, E) (𝓡 n) F y v = tangentOfCocycle hirr (familyVelocity σ y v) := by
  have hmd := (contMDiffAt_of_family (n := n) hS hσ hF hy).mdifferentiableAt (by simp)
  refine hΓ.mfderiv_eq_tangentOfCocycle hmd hirr (Subtype.ext (hF y hy)) v fun γ => ?_
  have hd : ∀ (δ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun z => (σ z δ).1 p q) y :=
    fun δ p q => ((hσ δ p q).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  have heq : traceCoord γ ∘ F =ᶠ[𝓝 y]
      fun z => WithLp.toLp 2 fun i => ((σ z (γ i)).1.trace).re := by
    filter_upwards [hS.mem_nhds hy] with z hz
    refine PiLp.ext fun i => ?_
    change RepSpace.trace (γ i) (F z).1 = _
    rw [hF z hz, repSpaceTrace_mk]
  rw [mfderiv_eq_fderiv, heq.fderiv_eq]
  set G : E → EuclideanSpace ℝ (Fin n) := fun z => WithLp.toLp 2 fun i => ((σ z (γ i)).1.trace).re
  have hG : DifferentiableAt ℝ G y := differentiableAt_euclidean.2 fun i =>
    ((contDiffOn_re_trace hσ (γ i)).contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)
  refine PiLp.ext fun i => ?_
  rw [traceTangent_apply, ← fderiv_re_trace_family hd v (γ i)]
  exact (congrArg (fun L : E →L[ℝ] ℝ => L v)
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp y
      hG.hasFDerivAt).fderiv).symm

end Family

/-! ### Restriction along a homomorphism -/

section Restriction

variable {Γ' : Type*} [Group Γ'] {φ : Γ' →* Γ}

attribute [local instance] homTopology

/-- The restriction of the class of `ρ` is the class of `ρ ∘ φ`. -/
theorem eq_mk_of_isRestriction {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {y : RepSpace Γ'}
    (h : RepSpace.IsRestriction φ (RepSpace.mk ρ) y) : y = RepSpace.mk (ρ.comp φ) := by
  obtain ⟨σ, hσ, rfl⟩ := h
  obtain ⟨A, rfl⟩ := Quotient.exact hσ
  exact Quotient.sound (s := conjSetoid Γ') ⟨A, rfl⟩

/-- Composition with a homomorphism induces a continuous map of representation spaces. -/
theorem exists_continuous_restriction (φ : Γ' →* Γ) :
    ∃ R : RepSpace Γ → RepSpace Γ', Continuous R ∧
      ∀ ρ, R (RepSpace.mk ρ) = RepSpace.mk (ρ.comp φ) := by
  let R : RepSpace Γ → RepSpace Γ' := Quotient.lift
    (fun ρ => RepSpace.mk (ρ.comp φ)) (by
      rintro ρ σ ⟨A, rfl⟩
      exact Quotient.sound (s := conjSetoid Γ') ⟨A, rfl⟩)
  refine ⟨R, continuous_coinduced_dom.2 ?_, fun ρ => rfl⟩
  refine continuous_repSpaceMk.comp ?_
  refine continuous_iInf_rng.2 fun γ => continuous_induced_rng.2 ?_
  exact continuous_hom_apply (φ γ)

variable {r : irreducibleLocus Γ → irreducibleLocus Γ'}

/-- A restriction map between irreducible loci is continuous. -/
theorem continuous_of_isRestriction
    (hr : ∀ x, RepSpace.IsRestriction φ x.1 (r x).1) : Continuous r := by
  obtain ⟨R, hR, hRmk⟩ := exists_continuous_restriction φ
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  have h : (Subtype.val ∘ r) = R ∘ Subtype.val := by
    funext ⟨x, hx⟩
    obtain ⟨ρ, rfl, -⟩ := hx
    change (r _).1 = R (RepSpace.mk ρ)
    rw [hRmk]
    exact eq_mk_of_isRestriction (hr ⟨RepSpace.mk ρ, _⟩)
  rw [h]
  exact hR.comp continuous_subtype_val

/-- Trace functions pull back to trace functions under restriction. -/
theorem traceCoord_of_isRestriction (hr : ∀ x, RepSpace.IsRestriction φ x.1 (r x).1) {k : ℕ}
    (γ : Fin k → Γ') : traceCoord γ ∘ r = traceCoord (φ ∘ γ) := by
  funext ⟨x, hx⟩
  obtain ⟨ρ, rfl, -⟩ := hx
  refine PiLp.ext fun i => ?_
  change RepSpace.trace (γ i) (r _).1 = RepSpace.trace (φ (γ i)) (RepSpace.mk ρ)
  refine (congrArg (RepSpace.trace (γ i))
    (eq_mk_of_isRestriction (ρ := ρ) (hr ⟨RepSpace.mk ρ, _⟩))).trans ?_
  rfl

/-- A crossed homomorphism composed with a homomorphism is one for the restricted
representation. -/
theorem comp_mem_cocycles_restrict {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles ρ) (φ : Γ' →* Γ) :
    f ∘ φ ∈ cocycles (ρ.comp φ) :=
  ⟨fun γ => hf.1 (φ γ), fun γ δ => by
    simp only [Function.comp_apply, map_mul]
    exact hf.2 (φ γ) (φ δ)⟩

/-- Restriction along a surjective homomorphism keeps irreducibility. -/
theorem isIrreducible_comp_of_surjective {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (h : IsIrreducible ρ) (hφ : Function.Surjective φ) : IsIrreducible (ρ.comp φ) := by
  intro W hW
  refine h W fun γ => ?_
  obtain ⟨γ', rfl⟩ := hφ γ
  exact hW γ'

/-- Along a surjective homomorphism there is a restriction map of irreducible loci. -/
theorem exists_isRestriction_of_surjective (hφ : Function.Surjective φ) :
    ∃ r : irreducibleLocus Γ → irreducibleLocus Γ',
      ∀ x, RepSpace.IsRestriction φ x.1 (r x).1 := by
  have h : ∀ x : irreducibleLocus Γ, ∃ y : irreducibleLocus Γ',
      RepSpace.IsRestriction φ x.1 y.1 := by
    rintro ⟨x, ρ, rfl, hirr⟩
    exact ⟨⟨RepSpace.mk (ρ.comp φ), _, rfl, isIrreducible_comp_of_surjective hirr hφ⟩, ρ, rfl, rfl⟩
  exact ⟨fun x => (h x).choose, fun x => (h x).choose_spec⟩

variable {m : ℕ} [HasTraceCharts Γ n] [HasTraceCharts Γ' m]

/-- A restriction map between irreducible loci is smooth. -/
theorem contMDiff_of_isRestriction (hr : ∀ x, RepSpace.IsRestriction φ x.1 (r x).1) :
    ContMDiff (𝓡 n) (𝓡 m) ∞ r :=
  contMDiff_locus_of_trace (continuous_of_isRestriction hr) fun γ => by
    rw [traceCoord_of_isRestriction hr γ]
    exact contMDiff_traceCoord_locus _

/-- The differential of a restriction map sends the tangent vector of a crossed homomorphism to
that of its composition with the homomorphism. -/
theorem HasTangentCharts.mfderiv_of_isRestriction (hΓ : HasTangentCharts Γ n)
    (hΓ' : HasTangentCharts Γ' m) (hr : ∀ x, RepSpace.IsRestriction φ x.1 (r x).1)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    (hρ' : RepSpace.mk (ρ.comp φ) ∈ irreducibleLocus Γ') {f : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : f ∈ cocycles ρ) :
    mfderiv (𝓡 n) (𝓡 m) r ⟨RepSpace.mk ρ, hρ⟩ (tangentOfCocycle hρ f) =
      tangentOfCocycle hρ' (f ∘ φ) := by
  refine hΓ'.mfderiv_eq_tangentOfCocycle
    ((contMDiff_of_isRestriction hr).mdifferentiableAt (by simp)) hρ'
    (Subtype.ext (eq_mk_of_isRestriction (hr ⟨RepSpace.mk ρ, hρ⟩))) _ fun γ => ?_
  rw [traceCoord_of_isRestriction hr γ]
  exact (hΓ.mfderiv_traceCoord hρ (φ ∘ γ) hf).trans (PiLp.ext fun i => rfl)

end Restriction

end SU2Rep
