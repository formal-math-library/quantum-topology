/-
The derivative of an immersion has, locally, a continuous family of complements.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Normal projections of an immersion

Let `i : V → M` be a map of class `C¹` of manifolds of finite dimension. Near a point `x₀` at
which the derivative of `i` is injective, the frames of the tangent bundles at `x₀` and `i x₀`
turn the derivatives into a continuous family of injective linear maps `B x` of the model
spaces. A complement `C` of the range of `B x₀` is a complement of the range of `B x` for `x`
near `x₀`, and the projections onto `C` along these ranges depend continuously on `x`. In the
frame of `M` they are linear maps `φ x : T_{i x}M → C` with kernel `Di_x(T_xV)`, continuous on
the restriction `i*(TM)` of the tangent bundle, with continuous sections.

## Main results

* `ContinuousLinearMap.exists_continuousOn_projection_ker_eq_range`: the continuous family of
  projections.
* `Manifold.continuousOn_mfderiv_trivializationAt`: the derivative in the frames is continuous.
* `Manifold.exists_normalProjection`: the projections `φ x` and their sections near `x₀`.
-/

open Set Module Bundle Topology
open scoped Manifold

/-- A continuous family `B x : E → F` of linear maps of finite-dimensional spaces that is
injective at `x₀` has, near `x₀`, a continuous family of linear projections `ψ x` of `F` onto a
fixed subspace `C` of dimension `dim F - dim E`, whose kernels are the ranges of the `B x`. -/
theorem ContinuousLinearMap.exists_continuousOn_projection_ker_eq_range
    {X : Type*} [TopologicalSpace X] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {B : X → E →L[ℝ] F} {U₀ : Set X} (hU₀ : IsOpen U₀) (hB : ContinuousOn B U₀) {x₀ : X}
    (hx₀ : x₀ ∈ U₀) (h₀ : Function.Injective (B x₀)) :
    ∃ (C : Submodule ℝ F) (U : Set X) (ψ : X → F →L[ℝ] C), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ U₀ ∧
      ContinuousOn ψ U ∧ finrank ℝ C + finrank ℝ E = finrank ℝ F ∧
      ∀ x ∈ U, (∀ v, ψ x (B x v) = 0) ∧ (∀ c : C, ψ x c = c) ∧
        ∀ f, ∃ v, f = B x v + ψ x f := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range (B x₀ : E →ₗ[ℝ] F))
  have : CompleteSpace (E × C) := FiniteDimensional.complete ℝ (E × C)
  let T : X → (E × C) →L[ℝ] F := fun x =>
    (B x).comp (ContinuousLinearMap.fst ℝ E C) + C.subtypeL.comp (ContinuousLinearMap.snd ℝ E C)
  have hT : ∀ x v c, T x (v, c) = B x v + c := fun x v c => rfl
  have hTc : ContinuousOn T U₀ := (hB.clm_comp continuousOn_const).add continuousOn_const
  have hinj : Function.Injective (T x₀) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, c⟩ h
    rw [hT] at h
    have h1 : B x₀ v ∈ LinearMap.range (B x₀ : E →ₗ[ℝ] F) := ⟨v, rfl⟩
    have h2 : B x₀ v ∈ C := by
      rw [eq_neg_of_add_eq_zero_left h]
      exact C.neg_mem c.2
    have h3 : B x₀ v = 0 := by
      have := hC.disjoint.le_bot (Submodule.mem_inf.2 ⟨h1, h2⟩)
      simpa using this
    have h4 : v = 0 := h₀ (h3.trans (map_zero _).symm)
    have h5 : (c : F) = 0 := by rw [h3, zero_add] at h; exact h
    exact Prod.ext h4 (Subtype.ext h5)
  have hdim : finrank ℝ C + finrank ℝ E = finrank ℝ F := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 : finrank ℝ (LinearMap.range (B x₀ : E →ₗ[ℝ] F)) = finrank ℝ E :=
      LinearMap.finrank_range_of_inj h₀
    omega
  have hsurj : Function.Surjective (T x₀) := by
    intro f
    have hf : f ∈ LinearMap.range (B x₀ : E →ₗ[ℝ] F) ⊔ C := by
      rw [hC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨_, ⟨v, rfl⟩, c, hc, rfl⟩ := Submodule.mem_sup.1 hf
    exact ⟨(v, ⟨c, hc⟩), rfl⟩
  let S₀ : (E × C) ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (T x₀ : (E × C) →ₗ[ℝ] F) ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hS₀ : (S₀ : (E × C) →L[ℝ] F) = T x₀ := by ext p <;> rfl
  let R : Set ((E × C) →L[ℝ] F) := range ((↑) : ((E × C) ≃L[ℝ] F) → (E × C) →L[ℝ] F)
  have hR : IsOpen R := ContinuousLinearEquiv.isOpen
  refine ⟨C, U₀ ∩ T ⁻¹' R, fun x => (ContinuousLinearMap.snd ℝ E C).comp (T x).inverse,
    hTc.isOpen_inter_preimage hU₀ hR, ⟨hx₀, S₀, hS₀⟩, inter_subset_left, ?_, hdim, ?_⟩
  · refine continuousOn_const.clm_comp ?_
    intro x hx
    obtain ⟨S, hS⟩ := hx.2
    have h1 : ContinuousAt ContinuousLinearMap.inverse (T x) := by
      rw [← hS]
      exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) S).continuousAt
    exact h1.comp_continuousWithinAt ((hTc x hx.1).mono inter_subset_left)
  · intro x hx
    obtain ⟨S, hS⟩ := hx.2
    have hinv : (T x).inverse = S.symm := by
      rw [← hS]; exact ContinuousLinearMap.inverse_equiv S
    have happ : ∀ p, S p = T x p := fun p => by rw [← hS]; rfl
    refine ⟨fun v => ?_, fun c => ?_, fun f => ⟨(S.symm f).1, ?_⟩⟩
    · change ((T x).inverse (B x v)).2 = 0
      rw [hinv]
      have : S.symm (B x v) = (v, 0) := by
        rw [ContinuousLinearEquiv.symm_apply_eq, happ, hT]; simp
      simp [this]
    · change ((T x).inverse (c : F)).2 = c
      rw [hinv]
      have : S.symm (c : F) = (0, c) := by
        rw [ContinuousLinearEquiv.symm_apply_eq, happ, hT]; simp
      simp [this]
    · change f = B x (S.symm f).1 + (((T x).inverse f).2 : F)
      rw [hinv]
      have := happ (S.symm f)
      rw [ContinuousLinearEquiv.apply_symm_apply] at this
      exact this

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {V : Type*} [TopologicalSpace V] [ChartedSpace H V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold J 1 M] [IsManifold I 1 V] [FiniteDimensional ℝ E]

/-- The derivative of a map `i` of class `C¹` in the frames of the tangent bundles at `x₀` and
at `i x₀`: a family of linear maps of the model spaces that is continuous near `x₀`. -/
theorem continuousOn_mfderiv_trivializationAt {i : V → M} (hi : ContMDiff I J 1 i) (x₀ : V) :
    ContinuousOn (fun x : V =>
      ((trivializationAt F (TangentSpace J) (i x₀)).continuousLinearMapAt ℝ (i x)).comp
        ((mfderiv I J i x).comp ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x)))
      ((trivializationAt E (TangentSpace I) x₀).baseSet ∩
        i ⁻¹' (trivializationAt F (TangentSpace J) (i x₀)).baseSet) := by
  set e := trivializationAt F (TangentSpace J) (i x₀)
  set e' := trivializationAt E (TangentSpace I) x₀
  rw [continuousOn_clm_apply]
  intro v
  have h1 : ContinuousOn (fun x : V => (⟨x, e'.symm x v⟩ : TangentBundle I V)) e'.baseSet :=
    e'.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx => ⟨hx, mem_univ _⟩
  have h2 : ContinuousOn (fun x : V => tangentMap I J i ⟨x, e'.symm x v⟩)
      (e'.baseSet ∩ i ⁻¹' e.baseSet) :=
    ((hi.continuous_tangentMap le_rfl).comp_continuousOn h1).mono inter_subset_left
  have h3 : ContinuousOn (fun x : V => (e (tangentMap I J i ⟨x, e'.symm x v⟩)).2)
      (e'.baseSet ∩ i ⁻¹' e.baseSet) :=
    continuous_snd.comp_continuousOn
      (e.continuousOn.comp h2 fun x hx => e.mem_source.2 hx.2)
  refine h3.congr fun x hx => ?_
  change e.continuousLinearMapAt ℝ (i x) (mfderiv I J i x (e'.symmL ℝ x v)) = _
  rw [e'.symmL_apply hx.1, Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx.2]
  rfl


variable [FiniteDimensional ℝ F]

/-- Near a point `x₀` at which the derivative of a map `i : V → M` of class `C¹` is injective,
the images `Di_x(T_xV)` have a continuous family of complements: there are a subspace `C` of the
model space of `M`, of dimension `dim M - dim V`, and linear maps `φ x : T_{i x}M → C` with
kernel `Di_x(T_xV)` and sections `σ x`, for `x` in an open neighbourhood `U` of `x₀`, such that
`(x, w) ↦ φ x w` is continuous on the part over `U` of the restriction `i*(TM)` of the tangent
bundle of `M`, and `(x, c) ↦ (x, σ x c)` is continuous on `U × C`. -/
theorem exists_normalProjection {i : V → M} (hi : ContMDiff I J 1 i) (x₀ : V)
    (h₀ : Function.Injective (mfderiv I J i x₀)) :
    ∃ (C : Submodule ℝ F) (U : Set V) (φ : ∀ x : V, TangentSpace J (i x) →L[ℝ] C)
      (σ : ∀ x : V, C →L[ℝ] TangentSpace J (i x)),
      IsOpen U ∧ x₀ ∈ U ∧ finrank ℝ C + finrank ℝ E = finrank ℝ F ∧
      ContinuousOn (fun p : TotalSpace F (i *ᵖ (TangentSpace J : M → Type _)) => φ p.1 p.2)
        {p | p.1 ∈ U} ∧
      Continuous (fun q : ↥U × ↥C =>
        (⟨q.1.1, σ q.1.1 q.2⟩ : TotalSpace F (i *ᵖ (TangentSpace J : M → Type _)))) ∧
      ∀ x ∈ U, (∀ u, φ x (mfderiv I J i x u) = 0) ∧ (∀ c, φ x (σ x c) = c) ∧
        ∀ w, ∃ u, w = mfderiv I J i x u + σ x (φ x w) := by
  set e := trivializationAt F (TangentSpace J) (i x₀)
  set e' := trivializationAt E (TangentSpace I) x₀
  let B : V → E →L[ℝ] F := fun x =>
    (e.continuousLinearMapAt ℝ (i x)).comp ((mfderiv I J i x).comp (e'.symmL ℝ x))
  have hU₀ : IsOpen (e'.baseSet ∩ i ⁻¹' e.baseSet) :=
    e'.open_baseSet.inter (e.open_baseSet.preimage hi.continuous)
  have hx₀ : x₀ ∈ e'.baseSet ∩ i ⁻¹' e.baseSet :=
    ⟨mem_baseSet_trivializationAt E (TangentSpace I) x₀,
      mem_preimage.2 (mem_baseSet_trivializationAt F (TangentSpace J) (i x₀))⟩
  have hB : ContinuousOn B (e'.baseSet ∩ i ⁻¹' e.baseSet) :=
    continuousOn_mfderiv_trivializationAt I J hi x₀
  have hB₀ : Function.Injective (B x₀) := by
    intro a b hab
    have h1 : e.symmL ℝ (i x₀)
        (e.continuousLinearMapAt ℝ (i x₀) (mfderiv I J i x₀ (e'.symmL ℝ x₀ a))) =
        e.symmL ℝ (i x₀)
          (e.continuousLinearMapAt ℝ (i x₀) (mfderiv I J i x₀ (e'.symmL ℝ x₀ b))) :=
      congrArg (e.symmL ℝ (i x₀)) hab
    rw [e.symmL_continuousLinearMapAt hx₀.2, e.symmL_continuousLinearMapAt hx₀.2] at h1
    have h3 := congrArg (e'.continuousLinearMapAt ℝ x₀) (h₀ h1)
    rwa [e'.continuousLinearMapAt_symmL hx₀.1, e'.continuousLinearMapAt_symmL hx₀.1] at h3
  obtain ⟨C, U, ψ, hU, hxU, hUU₀, hψ, hdim, hprop⟩ :=
    ContinuousLinearMap.exists_continuousOn_projection_ker_eq_range hU₀ hB hx₀ hB₀
  refine ⟨C, U, fun x => (ψ x).comp (e.continuousLinearMapAt ℝ (i x)),
    fun x => (e.symmL ℝ (i x)).comp C.subtypeL, hU, hxU, hdim, ?_, ?_, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · have h1 : ContinuousOn
        (fun p : TotalSpace F (i *ᵖ (TangentSpace J : M → Type _)) =>
          ψ p.1 (e (Pullback.lift i p)).2) {p | p.1 ∈ U} := by
      refine ContinuousOn.clm_apply ?_ ?_
      · exact hψ.comp (Pullback.continuous_proj (F := F) (E := (TangentSpace J : M → Type _))
          i).continuousOn fun p hp => hp
      · exact continuous_snd.comp_continuousOn (e.continuousOn.comp
          (Pullback.continuous_lift (F := F) (E := (TangentSpace J : M → Type _))
            i).continuousOn fun p hp => e.mem_source.2 (hUU₀ hp).2)
    refine h1.congr fun p hp => ?_
    obtain ⟨x, w⟩ := p
    have hx : x ∈ U := hp
    exact congrArg (ψ x) (Trivialization.continuousLinearMapAt_apply_of_mem ℝ e (hUU₀ hx).2 w)
  · rw [(inducing_pullbackTotalSpaceEmbedding F (TangentSpace J) i).continuous_iff]
    refine (continuous_subtype_val.comp continuous_fst).prodMk ?_
    have h2 : Continuous (fun q : ↥U × ↥C => ((i q.1.1, (q.2 : F)) : M × F)) :=
      (hi.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd)
    refine (e.continuousOn_symm.comp_continuous h2
      fun q => ⟨(hUU₀ q.1.2).2, mem_univ _⟩).congr fun q => ?_
    change (⟨i q.1.1, e.symm (i q.1.1) q.2⟩ : TotalSpace F (TangentSpace J)) =
      ⟨i q.1.1, e.symmL ℝ (i q.1.1) q.2⟩
    rw [e.symmL_apply (hUU₀ q.1.2).2]
  · intro u
    have h1 : e.continuousLinearMapAt ℝ (i x) (mfderiv I J i x u) =
        B x (e'.continuousLinearMapAt ℝ x u) := by
      change _ = e.continuousLinearMapAt ℝ (i x)
        (mfderiv I J i x (e'.symmL ℝ x (e'.continuousLinearMapAt ℝ x u)))
      rw [e'.symmL_continuousLinearMapAt (hUU₀ hx).1]
    change ψ x (e.continuousLinearMapAt ℝ (i x) (mfderiv I J i x u)) = 0
    rw [h1]
    exact (hprop x hx).1 _
  · intro c
    change ψ x (e.continuousLinearMapAt ℝ (i x) (e.symmL ℝ (i x) c)) = c
    rw [e.continuousLinearMapAt_symmL (hUU₀ hx).2]
    exact (hprop x hx).2.1 c
  · intro w
    obtain ⟨v, hv⟩ := (hprop x hx).2.2 (e.continuousLinearMapAt ℝ (i x) w)
    have h1 := congrArg (e.symmL ℝ (i x)) hv
    rw [e.symmL_continuousLinearMapAt (hUU₀ hx).2, map_add] at h1
    have h2 : e.symmL ℝ (i x) (B x v) = mfderiv I J i x (e'.symmL ℝ x v) :=
      e.symmL_continuousLinearMapAt (hUU₀ hx).2 _
    rw [h2] at h1
    exact ⟨e'.symmL ℝ x v, h1⟩

end Manifold
