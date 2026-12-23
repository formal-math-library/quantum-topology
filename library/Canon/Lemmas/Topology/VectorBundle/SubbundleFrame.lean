import Canon.Topology.VectorBundle.Classical.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Subspaces with local frames form a vector subbundle

If near every point of the base continuous sections of a finite-dimensional real vector bundle
form bases of a family of subspaces of the fibres, these subspaces form a vector subbundle: the
coordinates of a vector in such a frame depend continuously on it.

* `Bundle.isVectorSubbundle_of_frames`
-/

open Set Filter
open scoped Topology

namespace Bundle

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type*} [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- Near a point at which a frame is given there is a chart of the family it spans, by the
coordinates in the frame. -/
private theorem exists_linear_trivialization (S : ∀ b, Submodule ℝ (E b)) {r : ℕ} (b₀ : B)
    {U : Set B} (hU : U ∈ 𝓝 b₀) {s : Fin r → ∀ b, E b}
    (hc : ∀ i, ContinuousOn (fun b => (⟨b, s i b⟩ : TotalSpace F E)) U)
    (hs : ∀ b ∈ U, LinearIndependent ℝ (fun i => s i b) ∧
      Submodule.span ℝ (range fun i => s i b) = S b) :
    ∃ t : Trivialization (Fin r → ℝ) (π (Fin r → ℝ) (VectorSubbundle.Fiber F S)),
      t.IsLinear ℝ ∧ b₀ ∈ t.baseSet := by
  classical
  set e := trivializationAt F E b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E b₀
  let L : B → (Fin r → ℝ) →L[ℝ] F := fun b => ∑ i : Fin r,
    (ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ).smulRight (e ⟨b, s i b⟩).2
  have hsum : ∀ b ∈ e.baseSet, ∀ c, L b c = (e ⟨b, ∑ i, c i • s i b⟩).2 := by
    intro b hb c
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hb, map_sum]
    simp only [map_smul]
    simp [L, e.continuousLinearMapAt_apply_of_mem ℝ hb]
  have hinj : Function.Injective (L b₀) := fun c d h => by
    rw [hsum b₀ hb₀, hsum b₀ hb₀] at h
    have h' : ∑ i, c i • s i b₀ = ∑ i, d i • s i b₀ :=
      (e.linearEquivAt ℝ b₀ hb₀).injective h
    exact (linearIndependent_iff_injective_fintypeLinearCombination.1
      (hs b₀ (mem_of_mem_nhds hU)).1) (by simpa [Fintype.linearCombination_apply] using h')
  obtain ⟨π₀, hπ⟩ := LinearMap.exists_leftInverse_of_injective (L b₀).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  let p : F →L[ℝ] (Fin r → ℝ) := π₀.toContinuousLinearMap
  let M : B → (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := fun b => p.comp (L b)
  have hLc : ContinuousOn L (interior U ∩ e.baseSet) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ (Fin r → ℝ) F
      (ContinuousLinearMap.proj i)).continuous).comp_continuousOn
      (continuous_snd.comp_continuousOn (e.continuousOn.comp
        ((hc i).mono (inter_subset_left.trans interior_subset))
        fun b hb => e.mem_source.2 hb.2))
  have hMc : ContinuousOn M (interior U ∩ e.baseSet) := continuousOn_const.clm_comp hLc
  let W := interior U ∩ e.baseSet ∩ M ⁻¹' {T | IsUnit T}
  have hWo : IsOpen W := hMc.isOpen_inter_preimage (isOpen_interior.inter e.open_baseSet)
    Units.isOpen
  have hi : ContinuousOn (fun b => Ring.inverse (M b)) W := fun b hb => by
    obtain ⟨u, hu⟩ : IsUnit (M b) := hb.2
    refine ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) ?_
      ((hMc b hb.1).mono inter_subset_left)
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  have hcoord : ∀ b ∈ W, ∀ c,
      Ring.inverse (M b) (p (e ⟨b, ∑ i, c i • s i b⟩).2) = c := by
    intro b hb c
    rw [← hsum b hb.1.2]
    exact congrArg (fun T : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) => T c)
      (Ring.inverse_mul_cancel _ hb.2)
  have hmem : ∀ b ∈ W, ∀ c : Fin r → ℝ, ∑ i, c i • s i b ∈ S b := fun b hb c => by
    rw [← (hs b (interior_subset hb.1.1)).2]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let inv : B × (Fin r → ℝ) → TotalSpace (Fin r → ℝ) (VectorSubbundle.Fiber F S) := fun q =>
    ⟨q.1, if h : q.1 ∈ W then (⟨_, hmem q.1 h q.2⟩ : S q.1) else (0 : S q.1)⟩
  have hinv : ∀ q : B × (Fin r → ℝ), q.1 ∈ W → VectorSubbundle.inclusion (F := F) (inv q) =
      ⟨q.1, ∑ i, q.2 i • s i q.1⟩ := fun q h =>
    congrArg (TotalSpace.mk' F q.1) (congrArg Subtype.val (dif_pos h))
  have hincl : Continuous (VectorSubbundle.inclusion :
      TotalSpace (Fin r → ℝ) (VectorSubbundle.Fiber F S) → TotalSpace F E) :=
    continuous_induced_dom
  let t : Trivialization (Fin r → ℝ) (π (Fin r → ℝ) (VectorSubbundle.Fiber F S)) :=
    { toFun := fun x => (x.proj, Ring.inverse (M x.proj) (p (e (VectorSubbundle.inclusion x)).2))
      invFun := inv
      source := π _ _ ⁻¹' W
      target := W ×ˢ univ
      map_source' := fun x hx => ⟨hx, mem_univ _⟩
      map_target' := fun q hq => hq.1
      left_inv' := fun x hx => by
        obtain ⟨b, v⟩ := x
        have hv : (v : S b).1 ∈ Submodule.span ℝ (range fun i => s i b) := by
          rw [(hs b (interior_subset hx.1.1)).2]
          exact (v : S b).2
        obtain ⟨c, hcv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
        have : (e (VectorSubbundle.inclusion (F := F) (⟨b, v⟩ : TotalSpace (Fin r → ℝ)
            (VectorSubbundle.Fiber F S)))).2 = (e ⟨b, ∑ i, c i • s i b⟩).2 := by
          rw [hcv]; rfl
        simp only [inv]
        rw [this, hcoord b hx c]
        exact congrArg _ ((dif_pos hx).trans (Subtype.ext hcv))
      right_inv' := fun q hq => by
        simp only [hinv q hq.1]
        exact Prod.ext rfl (hcoord q.1 hq.1 q.2)
      open_source := hWo.preimage
        ((FiberBundle.continuous_proj F E).comp hincl)
      open_target := hWo.prod isOpen_univ
      continuousOn_toFun := by
        refine ((FiberBundle.continuous_proj F E).comp hincl).continuousOn.prodMk ?_
        refine ContinuousOn.clm_apply (hi.comp
          ((FiberBundle.continuous_proj F E).comp hincl).continuousOn fun x hx => hx) ?_
        exact p.continuous.comp_continuousOn (continuous_snd.comp_continuousOn
          (e.continuousOn.comp hincl.continuousOn fun x hx => e.mem_source.2 hx.1.2))
      continuousOn_invFun := by
        rw [(Topology.IsInducing.induced _).continuousOn_iff]
        refine ContinuousOn.congr ?_ fun q hq => hinv q hq.1
        have h1 : ContinuousOn (fun q : B × (Fin r → ℝ) => (q.1, L q.1 q.2)) (W ×ˢ univ) :=
          continuousOn_fst.prodMk ((hLc.comp continuousOn_fst fun q hq => hq.1.1).clm_apply
            continuousOn_snd)
        refine (e.continuousOn_symm.comp h1 fun q hq => ⟨hq.1.1.2, mem_univ _⟩).congr
          fun q hq => ?_
        change _ = TotalSpace.mk' F q.1 (e.symm q.1 (L q.1 q.2))
        rw [hsum q.1 hq.1.1.2, e.symm_apply_apply_mk hq.1.1.2]
      baseSet := W
      open_baseSet := hWo
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  refine ⟨t, ⟨fun b hb => ⟨fun v w => ?_, fun c v => ?_⟩⟩, ?_⟩
  · change Ring.inverse (M b) (p (e ⟨b, (v : S b).1 + (w : S b).1⟩).2) = _
    rw [(e.linear ℝ hb.1.2).map_add, map_add, map_add]
    rfl
  · change Ring.inverse (M b) (p (e ⟨b, c • (v : S b).1⟩).2) = _
    rw [(e.linear ℝ hb.1.2).map_smul, map_smul, map_smul]
    rfl
  · refine ⟨⟨mem_interior_iff_mem_nhds.2 hU, hb₀⟩, ?_⟩
    have : M b₀ = 1 := ContinuousLinearMap.ext fun c => LinearMap.congr_fun hπ c
    change IsUnit (M b₀)
    rw [this]
    exact isUnit_one

/-- A family of subspaces with continuous local frames of `r` sections is a vector subbundle
with model fibre `ℝʳ`. -/
theorem isVectorSubbundle_of_frames (S : ∀ b, Submodule ℝ (E b)) (r : ℕ)
    (h : ∀ b₀, ∃ U ∈ 𝓝 b₀, ∃ s : Fin r → ∀ b, E b,
      (∀ i, ContinuousOn (fun b => (⟨b, s i b⟩ : TotalSpace F E)) U) ∧
      ∀ b ∈ U, LinearIndependent ℝ (fun i => s i b) ∧
        Submodule.span ℝ (range fun i => s i b) = S b) :
    IsVectorSubbundle ℝ F (Fin r → ℝ) S := by
  have hex : ∀ b, ∃ t : Trivialization (Fin r → ℝ)
      (π (Fin r → ℝ) (VectorSubbundle.Fiber F S)), t.IsLinear ℝ ∧ b ∈ t.baseSet := fun b => by
    obtain ⟨U, hU, s, hc, hs⟩ := h b
    exact exists_linear_trivialization S b hU hc hs
  choose t ht htb using hex
  let fb : FiberBundle (Fin r → ℝ) (VectorSubbundle.Fiber F S) :=
    { totalSpaceMk_isInducing' := fun b => by
        refine ((Topology.IsInducing.induced VectorSubbundle.inclusion).of_comp_iff).1 ?_
        exact (FiberBundle.totalSpaceMk_isInducing F E b).comp Topology.IsInducing.subtypeVal
      trivializationAtlas' := range t
      trivializationAt' := t
      mem_baseSet_trivializationAt' := htb
      trivialization_mem_atlas' := fun b => mem_range_self b }
  refine ⟨fb, { trivialization_linear' := ?_, continuousOn_coordChange' := ?_ }⟩
  · intro e he
    obtain ⟨b, rfl⟩ := he.out
    exact ht b
  · intro e e' he he'
    obtain ⟨b, rfl⟩ := he.out
    obtain ⟨b', rfl⟩ := he'.out
    have := ht b
    have := ht b'
    refine continuousOn_clm_apply.2 fun c => ?_
    refine ContinuousOn.congr (f := fun a =>
        (t b' (TotalSpace.mk' (Fin r → ℝ) a ((t b).symm a c))).2) ?_
      fun a ha => ?_
    · refine continuous_snd.comp_continuousOn ((t b').continuousOn.comp
        ((t b).continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
          fun a ha => ⟨ha.1, mem_univ _⟩) fun a ha => ?_)
      exact (t b').mem_source.2 ha.2
    · exact ((t b).coordChangeL_apply' (R := ℝ) (t b') ha c).trans
        (congrArg (fun x => (t b' x).2) ((t b).mk_symm ha.1 c).symm)

end Bundle
