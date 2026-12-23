/-
Generic parameters make the zeros of a family of semilinear equations regular where the family
detects the kernel.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineDetection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SmoothTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularParameters
import Canon.Lemmas.SpectralFlow.RegularScale.Transversality
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Analysis.ParametrisedTransversality.Index
import Canon.Lemmas.SpectralFlow.RegularScale.Transversality.Basic
import Canon.Lemmas.SpectralFlow.RegularScale.Separable

/-!
# Detected zeros

Let `T` be a solvable operator and `Z ε` maps with derivatives of order zero which are symmetric,
affine in a parameter `ε` of a Banach space.  A zero `w` of `T + Z ε` is regular if the derivative
`T + K ε w` is injective, and the family detects the kernel there if no element of the kernel but
zero is orthogonal to all values of the family at `w`.  By the theorem of Sard and Smale, for
generic parameters all zeros where the kernel is detected are regular.

## Main results

* `MonopoleFloer.exists_contDiff_of_isSmoothTerm`: the extension of a map with such derivatives.
* `MonopoleFloer.exists_isGδ_of_detected`: generic parameters.
-/

open Set Module Filter Topology UniformSpace Function
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot (HasSmoothCore)
open FurtherProofs.MonopoleKnot (IsSmoothTerm contDiff_prod_of_dense)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace MonopoleFloer

section Operators

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- **The potential of a smooth term.**  A map of smooth vectors with derivatives which extend to a
smooth family of bounded operators extends to a smooth map. -/
theorem exists_contDiff_of_isSmoothTerm {Z : S → S} {K : S → End ℝ S} (hK : IsSmoothTerm hT K)
    {n : ℕ} (hn : 2 ≤ n) (hZ : ∀ w v : S, HasDerivAt (fun t : ℝ => hT.embed n (Z (w + t • v)))
      (hT.embed n (K w v)) 0) :
    ∃ G : Completion S → Completion S, ContDiff ℝ ∞ G ∧ ∀ w, G (hT.embed n w) = hT.embed n (Z w) ∧
      ∀ v, fderiv ℝ G (hT.embed n w) (hT.embed n v) = hT.embed n (K w v) := by
  obtain ⟨Λ, hΛ, h⟩ := hK.exists_lift n hn
  have hG : ContDiff ℝ ∞ fun x => hT.embed n (Z 0) + ∫ t in (0 : ℝ)..1, Λ (t • x) x :=
    contDiff_const.add (contDiff_intervalIntegral_of_contDiff (ψ := fun x t => Λ (t • x) x)
      ((hΛ.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst))
  have h1 : ∀ w, hT.embed n (Z 0) + ∫ t in (0 : ℝ)..1, Λ (t • hT.embed n w) (hT.embed n w) =
      hT.embed n (Z w) := fun w => by
    have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => hT.embed n (Z (t • w)))
        (Λ (t • hT.embed n w) (hT.embed n w)) t := fun t => by
      have h3 := hZ (t • w) w
      rw [← h, map_smul, ← sub_self t] at h3
      simpa [← add_smul] using h3.comp_sub_const t t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h2 t)
      (((hΛ.continuous.comp (by fun_prop)).clm_apply continuous_const).intervalIntegrable _ _)]
    simp
  refine ⟨_, hG, fun w => ⟨h1 w, fun v => ?_⟩⟩
  refine (((hG.differentiable (by simp) _).hasFDerivAt.hasLineDerivAt (hT.embed n v)).unique
    ((hZ w v).congr_of_eventuallyEq (.of_forall fun t => .trans ?_ (h1 _))))
  rw [map_add, map_smul]

variable (hT) in
/-- The operator between neighbouring orders with a term of order zero has index zero. -/
theorem isFredholm_baseMap_add (L : Completion S →L[ℝ] Completion S) :
    (hT.baseMap + hT.inclusion ∘L L).IsFredholm ∧
      (hT.baseMap + hT.inclusion ∘L L).toLinearMap.index = 0 := by
  obtain ⟨h1, h2, -⟩ := ParametrisedTransversality.finrank_ker_of_add_compact
    (u := ContinuousLinearMap.id ℝ (Completion S)) (T := hT.baseMap + hT.inclusion ∘L L)
    (FloerAnalysis.isFredholm_equiv (.refl ℝ _)) (by
      rw [hT.baseMap_eq, add_assoc, add_sub_cancel_left]
      exact (hT.isCompactOperator_inclusion.smul _).add
        (hT.isCompactOperator_inclusion.comp_clm L))
  exact ⟨h1, h2.trans LinearMap.index_id⟩

variable {K : End ℝ S} (hK : K.IsSymmetric) {L : Completion S →L[ℝ] Completion S}
  (hL : ∀ v, L (hT.embed 2 v) = hT.embed 2 (K v))

include hL

/-- The values on smooth vectors. -/
theorem baseMap_add_embed (v : S) :
    (hT.baseMap + hT.inclusion ∘L L) (hT.embed 2 v) = hT.embed 1 (T v + K v) := by
  rw [add_apply, ContinuousLinearMap.comp_apply, hL, hT.baseMap_embed 1, hT.inclusion_embed 1,
    map_add]

/-- **What is orthogonal to the image** is given by an element of the kernel. -/
theorem exists_inner_embed_eq (hTK : SolvableOperator (T + K)) {f : Completion S}
    (hf : ∀ x, ⟪f, (hT.baseMap + hT.inclusion ∘L L) x⟫ = 0) :
    ∃ k, T k + K k = 0 ∧ ∀ z, ⟪f, hT.embed 1 z⟫ = ⟪z, k⟫ := by
  set N := LinearMap.ker (T + K)
  have : FiniteDimensional ℝ N := by
    have h := hTK.toRegularOperator.finiteDimensional_ker_sub 0
    rwa [zero_smul, sub_zero] at h
  let φ : N →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((innerSL ℝ f).toLinearMap ∘ₗ hT.embed 1 ∘ₗ N.subtype)
  set k := (InnerProductSpace.toDual ℝ N).symm φ
  refine ⟨k, k.2, fun z => ?_⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := N.exists_add_mem_mem_orthogonal z
  obtain ⟨v, hv, -⟩ := hTK.exists_apply_sub_eq 0 (f := q) fun z hz =>
    Submodule.inner_left_of_mem_orthogonal (show z ∈ N from hz.trans (zero_smul ℝ z)) hq
  have h1 : ⟪f, hT.embed 1 q⟫ = 0 := by
    rw [← hf (hT.embed 2 v), baseMap_add_embed hL, ← hv, zero_smul, sub_zero]
    rfl
  have h2 : ⟪(k : N), ⟨p, hp⟩⟫ = φ ⟨p, hp⟩ := InnerProductSpace.toDual_symm_apply
  rw [map_add, inner_add_right, h1, add_zero, inner_add_left,
    Submodule.inner_left_of_mem_orthogonal k.2 hq, add_zero, real_inner_comm (k : S)]
  exact h2.symm

include hK

/-- An element of the kernel is an obstruction. -/
theorem not_surjective_baseMap_add {k : S} (hk : T k + K k = 0) (hk0 : k ≠ 0) :
    ¬ Surjective (hT.baseMap + hT.inclusion ∘L L) := fun h => by
  have h1 : ∀ x, ⟪hT.inclusion ((hT.baseMap + hT.inclusion ∘L L) x), (k : Completion S)⟫ = 0 :=
    fun x => by
      induction x using (hT.denseRange_embed 2).induction_on with
      | hp => exact isClosed_eq (by fun_prop) continuous_const
      | ih v =>
        rw [baseMap_add_embed hL, hT.inclusion_embed 0, hT.embed_zero, Completion.inner_coe,
          inner_add_left, hT.isSymmetric, hK, ← inner_add_right, hk, inner_zero_right]
  obtain ⟨x, hx⟩ := h (hT.embed 1 k)
  have h2 := h1 x
  rw [hx, hT.inclusion_embed 0, hT.embed_zero, Completion.inner_coe] at h2
  exact hk0 (inner_self_eq_zero.1 h2)

end Operators

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] {Z : E → S → S} {K : E → S → End ℝ S} {A : S → E →ₗ[ℝ] S}

/-- **Generic parameters**: the zeros where the family detects the kernel are regular. -/
theorem exists_isGδ_of_detected (hc : HasSmoothCore hT) (hK : ∀ ε, IsSmoothTerm hT (K ε))
    (hZ : ∀ ε w v, HasDerivAt (fun t : ℝ => hT.embed 2 (Z ε (w + t • v))) (hT.embed 2 (K ε w v)) 0)
    (hA : ∀ ε δ w, Z (ε + δ) w = Z ε w + A w δ)
    (hA' : ∀ w, ∃ C : ℝ, ∀ δ, ‖hT.embed 2 (A w δ)‖ ≤ C * ‖δ‖) {C : Set (E × S)}
    (h0 : ∀ s ∈ C, T s.2 + Z s.1 s.2 = 0) (hC : ∀ s ∈ C, ∃ k, k ≠ 0 ∧ T k + K s.1 s.2 k = 0)
    (hd : ∀ s ∈ C, ∀ k, T k + K s.1 s.2 k = 0 → (∀ δ, ⟪A s.2 δ, k⟫ = 0) → k = 0) :
    ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ s ∈ C, s.1 ∉ G := by
  have := hT.separableSpace_completion
  have := UniformSpace.secondCountable_of_separable (Completion S)
  choose G hG hGZ using fun ε => exists_contDiff_of_isSmoothTerm (hK ε) le_rfl (hZ ε)
  choose B hB using hA'
  -- the terms with their parameter
  let A' : S → E →L[ℝ] Completion S := fun w => (hT.embed 2 ∘ₗ A w).mkContinuous (B w) (hB w)
  have hN : ContDiff ℝ ∞ fun p : E × Completion S => G p.1 p.2 := by
    have h1 := (contDiff_prod_of_dense (N := fun ε x => G ε x - G 0 x)
      (fun ε => (hG ε).sub (hG 0)) (hT.denseRange_embed 2) (by
        rintro _ ⟨w, rfl⟩
        refine ⟨A' w, fun ε => ?_⟩
        rw [(hGZ ε w).1, (hGZ 0 w).1, ← map_sub, ← zero_add ε, hA, add_sub_cancel_left, zero_add]
        rfl)).add ((hG 0).comp contDiff_snd)
    simpa using h1
  let F : Completion S × E → Completion S := fun p => hT.baseMap p.1 + hT.inclusion (G p.2 p.1)
  have hF : ContDiff ℝ ∞ F := (hT.baseMap.contDiff.comp contDiff_fst).add
    (hT.inclusion.contDiff.comp (hN.comp (contDiff_snd.prodMk contDiff_fst)))
  have hFd : ∀ p, HasFDerivAt F (fderiv ℝ F p) p := fun p =>
    (hF.differentiable (by simp) p).hasFDerivAt
  have hF0 : ∀ ε w, F (hT.embed 2 w, ε) = hT.embed 1 (T w + Z ε w) := fun ε w => by
    simp only [F, (hGZ ε w).1, hT.baseMap_embed 1, hT.inclusion_embed 1, map_add]
  have hFl : ∀ x ε, fderiv ℝ F (x, ε) ∘L .inl ℝ (Completion S) E =
      hT.baseMap + hT.inclusion ∘L fderiv ℝ (G ε) x := fun x ε =>
    (HasFDerivAt.comp (g := F) x (hFd _) (hasFDerivAt_prodMk_left x ε)).unique
      (hT.baseMap.hasFDerivAt.add (hT.inclusion.hasFDerivAt.comp x
        ((hG ε).differentiable (by simp) x).hasFDerivAt))
  have hFr : ∀ w ε δ, fderiv ℝ F (hT.embed 2 w, ε) (0, δ) = hT.embed 1 (A w δ) := fun w ε δ => by
    have h1 := (hFd (hT.embed 2 w, ε)).hasLineDerivAt (0, δ)
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const (hT.embed 1 (A w δ))).const_add
      (hT.embed 1 (T w + Z ε w))
    rw [one_smul] at h2
    refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => ?_))
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hF0, hA, map_smul, map_add, id]
    abel
  obtain ⟨D, hD, hDd, hDC⟩ := FurtherProofs.PropertyP.exists_isGδ_regular_parameters
    (X := Completion S) (P := E) (Z := Completion S) le_rfl
    (continuous_fst (X := E) (Y := Completion S)) (C := (fun s => (s.1, hT.embed 2 s.2)) '' C) (by
      rintro _ ⟨s, hs, rfl⟩
      have hL := fun v => (hGZ s.1 s.2).2 v
      have hl := hFl (hT.embed 2 s.2) s.1
      refine ⟨univ, fun p => F ((hT.embed 2 s.2, 0) + p), isOpen_univ,
        ((hF.comp (contDiff_const.add contDiff_id)).of_le (by simp)).contDiffOn, mem_univ _, ?_⟩
      simp only [fderiv_comp_add_left, Prod.mk_add_mk, add_zero, zero_add]
      refine ⟨by rw [hF0, h0 s hs, map_zero], ?_, ?_, ?_, fun N hN => ?_⟩
      · by_contra hne
        obtain ⟨f, hf0, hf, hfA⟩ :=
          FurtherProofs.InstantonKnot.IsRegularRestriction.exists_orthogonal
            (i := .id ℝ (Completion S)) (j := .id ℝ (Completion S))
            (L := fderiv ℝ F (hT.embed 2 s.2, s.1) ∘L .inl ℝ (Completion S) E)
            (L' := fderiv ℝ F (hT.embed 2 s.2, s.1) ∘L .inl ℝ (Completion S) E)
            ⟨injective_id, injective_id, denseRange_id, fun _ => rfl, fun _ => ⟨_, rfl⟩⟩
            (hl ▸ (isFredholm_baseMap_add hT _).1)
            (fderiv ℝ F (hT.embed 2 s.2, s.1) ∘L .inr ℝ (Completion S) E) fun h => hne fun y => by
              obtain ⟨w, hw⟩ := h y
              exact ⟨(w.2, w.1), by simpa [← map_add] using hw⟩
        rw [hl] at hf
        obtain ⟨k, hk, hfk⟩ := exists_inner_embed_eq hL
          (((hK s.1).isBoundedTerm s.2).solvableOperator_add hc ((hK s.1).isSymmetric s.2)) hf
        have hk0 : k = 0 := hd s hs k hk fun δ => by
          rw [← hfk, ← hFr s.2 s.1]
          exact hfA δ
        exact hf0 ((hT.denseRange_embed 1).eq_zero_of_inner_left ℝ fun z => by
          rw [hfk, hk0, inner_zero_right])
      · rw [hl]
        exact (isFredholm_baseMap_add hT _).1
      · rw [hl, (isFredholm_baseMap_add hT _).2]
        norm_num
      · have h1 : Tendsto (fun t : E × Completion S => t.2 - hT.embed 2 s.2)
            (𝓝 (s.1, hT.embed 2 s.2)) (𝓝 0) := by
          have h := (continuous_snd.sub continuous_const).tendsto (s.1, hT.embed 2 s.2)
            (f := fun t : E × Completion S => t.2 - hT.embed 2 s.2)
          rwa [sub_self] at h
        filter_upwards [h1.eventually_mem hN]
        rintro _ ht ⟨t, htC, rfl⟩
        refine ⟨_, ht, ?_⟩
        rw [add_sub_cancel, hF0, h0 t htC, map_zero, hFl]
        obtain ⟨k, hk0, hk⟩ := hC t htC
        exact ⟨rfl, not_surjective_baseMap_add ((hK t.1).isSymmetric t.2)
          (fun v => (hGZ t.1 t.2).2 v) hk hk0⟩)
  exact ⟨D, hD, hDd, fun s hs h => hDC _ h ⟨s, hs, rfl⟩⟩

end MonopoleFloer
