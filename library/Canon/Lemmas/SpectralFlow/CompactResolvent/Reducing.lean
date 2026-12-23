/-
Flows of families which are constant off a reducing subspace.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Range
import Canon.Lemmas.SpectralFlow.CompactResolvent.Stabilization
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Reducing subspaces

An orthogonal projection `P`, lifted to the domain, reduces a family of operators with compact
resolvent when it commutes with every member.  If the family is constant on the kernel of `P`, its
flow only depends on its restriction to the range, so two such families which agree there have
one flow, whatever they are on the kernel.

## Main results

* `SpectralFlow.CompactResolvent.segmentFlow_eq_of_reducing`: the equality of the flows.
* `SpectralFlow.CompactResolvent.compactResolvent_glue`, `eigenCount_glue`: operators glued from
  two reduced ones.
-/

open Set AffineMap ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.CompactResolvent

variable {X 𝓗 Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {j : X →L[ℝ] 𝓗}

/-- **Families which agree on a reducing subspace and are constant off it have one flow.** -/
theorem segmentFlow_eq_of_reducing (P : 𝓗 →L[ℝ] 𝓗) (PX : X →L[ℝ] X)
    (hP : ∀ v, P (P v) = P v) (hPs : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫)
    (hjP : ∀ a, j (PX a) = P (j a)) {S S' : Y → X →L[ℝ] 𝓗} {C : Set Y} (hC : Convex ℝ C)
    (hS : ContinuousOn S C) (hcr : ∀ p ∈ C, CompactResolvent j (S p))
    (hcr' : ∀ p ∈ C, CompactResolvent j (S' p))
    (hcomm : ∀ p ∈ C, ∀ a, S p (PX a) = P (S p a))
    (hcomm' : ∀ p ∈ C, ∀ a, S' p (PX a) = P (S' p a))
    (heq : ∀ p ∈ C, ∀ a, S p (PX a) = S' p (PX a)) {x y : Y} (hx : x ∈ C) (hy : y ∈ C)
    (hconst : ∀ p ∈ C, ∀ a, S p (a - PX a) = S x (a - PX a))
    (hconst' : ∀ p ∈ C, ∀ a, S' p (a - PX a) = S' x (a - PX a)) :
    segmentFlow j S x y = segmentFlow j S' x y := by
  have hinj := (hcr x hx).injective
  set H₁ : Submodule ℝ 𝓗 := LinearMap.ker ((ContinuousLinearMap.id ℝ 𝓗 - P : 𝓗 →L[ℝ] 𝓗) :
    𝓗 →ₗ[ℝ] 𝓗)
  set X₁ : Submodule ℝ X := LinearMap.ker ((ContinuousLinearMap.id ℝ X - PX : X →L[ℝ] X) :
    X →ₗ[ℝ] X)
  have : CompleteSpace H₁ := (ContinuousLinearMap.id ℝ 𝓗 - P).isClosed_ker.completeSpace_coe
  have : CompleteSpace X₁ := (ContinuousLinearMap.id ℝ X - PX).isClosed_ker.completeSpace_coe
  have hH₁ : ∀ w : H₁, P w.1 = w.1 := fun w => (sub_eq_zero.1 w.2).symm
  have hX₁ : ∀ a : X₁, PX a.1 = a.1 := fun a => (sub_eq_zero.1 a.2).symm
  have hPX : ∀ a, PX (PX a) = PX a := fun a => hinj (by rw [hjP, hjP, hP])
  have hmemH : ∀ v, P v = v → v ∈ H₁ := fun v h => sub_eq_zero.2 h.symm
  let π : X →L[ℝ] X₁ := PX.codRestrict X₁ fun a => sub_eq_zero.2 (hPX a).symm
  let j₁ : X₁ →L[ℝ] H₁ := (j ∘L X₁.subtypeL).codRestrict H₁ fun a =>
    hmemH _ (by rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ← hjP, hX₁])
  let F : Y → X₁ →L[ℝ] H₁ := fun p =>
    P.codRestrict H₁ (fun v => hmemH _ (hP v)) ∘L S p ∘L X₁.subtypeL
  have hFval : ∀ p ∈ C, ∀ a : X₁, (F p a).1 = S p a.1 := fun p hp a => by
    show P (S p a.1) = S p a.1
    rw [← hcomm p hp, hX₁]
  have hFcont : ContinuousOn F C :=
    continuousOn_const.clm_comp (hS.clm_comp continuousOn_const)
  have hFcr : ∀ p ∈ C, CompactResolvent j₁ (F p) := fun p hp => by
    refine ⟨((hcr p hp).isCompactOperator.comp_clm X₁.subtypeL).codRestrict _
        (isClosed_ker (ContinuousLinearMap.id ℝ 𝓗 - P)),
      fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab)), fun a b => ?_, ?_⟩
    · rw [Submodule.coe_inner, Submodule.coe_inner, hFval p hp, hFval p hp]
      exact (hcr p hp).symm a.1 b.1
    obtain ⟨c, hc⟩ := (hcr p hp).exists_bijective
    have hval : ∀ a : X₁, ((F p - c • j₁) a).1 = (S p - c • j) a.1 := fun a => by
      simp only [sub_apply, smul_apply, Submodule.coe_sub, Submodule.coe_smul, hFval p hp]
      rfl
    refine ⟨c, fun a b hab => Subtype.ext (hc.1 (by rw [← hval, ← hval, hab])), fun w => ?_⟩
    obtain ⟨a, ha⟩ := hc.2 w.1
    refine ⟨π a, Subtype.ext ?_⟩
    rw [hval]
    show (S p - c • j) (PX a) = w.1
    rw [← hH₁ w, ← ha, sub_apply, sub_apply, smul_apply, smul_apply, hcomm p hp, hjP, map_sub,
      map_smul]
  have hπ : ∀ a, adjoint H₁.subtypeₗᵢ.toContinuousLinearMap (j a) = j₁ (π a) := fun a => by
    refine ext_inner_right ℝ fun w => ?_
    rw [adjoint_inner_left, Submodule.coe_inner]
    show ⟪j a, w.1⟫ = ⟪j (PX a), w.1⟫
    rw [hjP, hPs, hH₁]
  have key : ∀ T : Y → X →L[ℝ] 𝓗, (∀ p ∈ C, CompactResolvent j (T p)) →
      (∀ p ∈ C, ∀ a, T p (PX a) = P (T p a)) → (∀ p ∈ C, ∀ a, T p (PX a) = S p (PX a)) →
      (∀ p ∈ C, ∀ a, T p (a - PX a) = T x (a - PX a)) →
      segmentFlow j T x y = segmentFlow j₁ F x y := fun T hT hTc hTS hTk => by
    refine segmentFlow_eq_of_blockDiagonal H₁.subtypeₗᵢ X₁.subtypeL π (fun σ => rfl) hπ hC hT
      hFcont hFcr (T x) (fun p hp a => ?_) (fun b hb => ?_) hx hy
    · show T p a = (F p (π a)).1 + T x (a - PX a)
      rw [hFval p hp, show (π a).1 = PX a from rfl, ← hTS p hp, ← hTk p hp, ← map_add,
        add_sub_cancel]
    · refine ext_inner_right ℝ fun w => ?_
      have hb' : PX b = 0 := congrArg Subtype.val hb
      rw [adjoint_inner_left, inner_zero_left]
      show ⟪T x b, w.1⟫ = 0
      rw [← hH₁ w, ← hPs, ← hTc x hx, hb', map_zero, inner_zero_left]
  rw [key S hcr hcomm (fun _ _ _ => rfl) hconst,
    key S' hcr' hcomm' (fun p hp a => (heq p hp a).symm) hconst']

section Glue

variable (P : 𝓗 →L[ℝ] 𝓗) (PX : X →L[ℝ] X) {T T' : X →L[ℝ] 𝓗}

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The operator glued from two reduced ones, off the range and on it. -/
private theorem glue_apply (hjP : ∀ a, j (PX a) = P (j a)) (hP : ∀ v, P (P v) = P v)
    (hj : Function.Injective j) (hc : ∀ a, T (PX a) = P (T a))
    (hc' : ∀ a, T' (PX a) = P (T' a)) (a : X) :
    (T ∘L (ContinuousLinearMap.id ℝ X - PX) + T' ∘L PX) (PX a) = T' (PX a) ∧
      (T ∘L (ContinuousLinearMap.id ℝ X - PX) + T' ∘L PX) (a - PX a) = T (a - PX a) ∧
      P ((T ∘L (ContinuousLinearMap.id ℝ X - PX) + T' ∘L PX) a) = T' (PX a) := by
  have hPX : PX (PX a) = PX a := hj (by rw [hjP, hjP, hP])
  refine ⟨by simp [hPX], by simp [hPX], ?_⟩
  simp [map_sub, hc, hc', hP]

/-- **Two reduced operators glue**: one off the range of the projection, one on it. -/
theorem compactResolvent_glue (hP : ∀ v, P (P v) = P v) (hPs : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫)
    (hjP : ∀ a, j (PX a) = P (j a)) (hT : CompactResolvent j T) (hT' : CompactResolvent j T')
    (hc : ∀ a, T (PX a) = P (T a)) (hc' : ∀ a, T' (PX a) = P (T' a)) :
    CompactResolvent j (T ∘L (ContinuousLinearMap.id ℝ X - PX) + T' ∘L PX) := by
  refine ⟨hT.isCompactOperator, hT.injective, fun a b => ?_, ?_⟩
  · simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sub, hc, hc', inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right]
    rw [hPs (T a), hPs (T' a), ← hjP, hT.symm, hT.symm, hT'.symm, hc, hc']
  obtain ⟨c, hcI, hne⟩ : ∃ c ∈ Icc (0 : ℝ) 1,
      Function.Injective (T - c • j) ∧ Function.Injective (T' - c • j) := by
    obtain ⟨c, hcI, hne⟩ := (Set.Icc_infinite (zero_lt_one (α := ℝ))).exists_notMem_finite
      ((hT.finite_eigenvalues 0 1).union (hT'.finite_eigenvalues 0 1))
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not] at hne
    exact ⟨c, hcI, hne.1 hcI, hne.2 hcI⟩
  refine ⟨c, (injective_iff_map_eq_zero _).2 fun a ha => ?_, fun w => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := glue_apply P PX hjP hP hT.injective hc hc' a
    simp only [sub_apply, smul_apply, sub_eq_zero] at ha
    have h0 : PX a = 0 := hne.2 (by
      have := congrArg P ha
      rw [h3, map_smul, ← hjP] at this
      simp [this])
    exact hne.1 (by simpa [h0] using sub_eq_zero.2 ha)
  · obtain ⟨a, ha⟩ := (hT.bijective_of_injective hne.1).2 w
    obtain ⟨a', ha'⟩ := (hT'.bijective_of_injective hne.2).2 w
    obtain ⟨-, h2, -⟩ := glue_apply P PX hjP hP hT.injective hc hc' a
    obtain ⟨h1, -, -⟩ := glue_apply P PX hjP hP hT.injective hc hc' a'
    refine ⟨(a - PX a) + PX a', ?_⟩
    rw [map_add, sub_apply, sub_apply, h1, h2]
    have hw : (T a - c • j a) - P (T a - c • j a) + P (T' a' - c • j a') = w := by
      rw [show T a - c • j a = w from ha, show T' a' - c • j a' = w from ha', sub_add_cancel]
    refine Eq.trans ?_ hw
    simp only [smul_apply, map_sub, map_smul, hc, hc', hjP]
    module

/-- The kernel of a glued operator is the sum of those off the range and on it. -/
theorem eigenCount_glue (hP : ∀ v, P (P v) = P v)
    (hjP : ∀ a, j (PX a) = P (j a)) (hT : CompactResolvent j T) (hT' : CompactResolvent j T')
    (hc : ∀ a, T (PX a) = P (T a)) (hc' : ∀ a, T' (PX a) = P (T' a)) :
    eigenCount (toPMap j (T ∘L (ContinuousLinearMap.id ℝ X - PX) + T' ∘L PX)) {0} =
      Module.finrank ℝ ↥((LinearMap.ker (T : X →ₗ[ℝ] 𝓗)).map (j : X →ₗ[ℝ] 𝓗) ⊓
          LinearMap.ker (P : 𝓗 →ₗ[ℝ] 𝓗)) +
        Module.finrank ℝ ↥((LinearMap.ker (T' : X →ₗ[ℝ] 𝓗)).map (j : X →ₗ[ℝ] 𝓗) ⊓
          LinearMap.ker (LinearMap.id - (P : 𝓗 →ₗ[ℝ] 𝓗))) := by
  obtain ⟨A, hA⟩ : ∃ A, A = (LinearMap.ker (T : X →ₗ[ℝ] 𝓗)).map (j : X →ₗ[ℝ] 𝓗) ⊓
      LinearMap.ker (P : 𝓗 →ₗ[ℝ] 𝓗) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (LinearMap.ker (T' : X →ₗ[ℝ] 𝓗)).map (j : X →ₗ[ℝ] 𝓗) ⊓
      LinearMap.ker (LinearMap.id - (P : 𝓗 →ₗ[ℝ] 𝓗)) := ⟨_, rfl⟩
  have := hT.finiteDimensional_map_ker
  have := hT'.finiteDimensional_map_ker
  have : FiniteDimensional ℝ A := hA ▸ Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional ℝ B := hB ▸ Submodule.finiteDimensional_of_le inf_le_left
  have hAB : A ⊓ B = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    simp only [hA, hB, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero] at hv
    rw [hv.2.2, hv.1.2]
  rw [← hA, ← hB, ← Submodule.finrank_sup_add_finrank_inf_eq, hAB, finrank_bot, add_zero]
  unfold eigenCount
  rw [← Icc_self (0 : ℝ), spectralSubspace_Icc_self, eigenspace_toPMap hT.injective]
  refine congrArg (fun K : Submodule ℝ 𝓗 => Module.finrank ℝ K) (le_antisymm ?_ (sup_le ?_ ?_))
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨-, -, h3⟩ := glue_apply P PX hjP hP hT.injective hc hc' a
    simp only [zero_smul, sub_zero, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe] at ha
    rw [ha, map_zero] at h3
    rw [show (j : X →ₗ[ℝ] 𝓗) a = j (a - PX a) + j (PX a) by simp, hA, hB]
    refine add_mem (Submodule.mem_sup_left ⟨⟨a - PX a, ?_, rfl⟩, by simp [hjP, hP]⟩)
      (Submodule.mem_sup_right ⟨⟨PX a, h3.symm, rfl⟩, by simp [hjP, hP]⟩)
    simpa [← h3] using ha
  all_goals rw [hA, hB] at *; rintro _ ⟨⟨a, ha, rfl⟩, hPa⟩
  · have h0 : PX a = 0 := hT.injective (by simpa [hjP] using hPa)
    exact ⟨a, by simpa [h0] using ha, rfl⟩
  · have h0 : PX a = a := hT.injective (by
      rw [hjP]
      exact (sub_eq_zero.1 hPa).symm)
    exact ⟨a, by simpa [h0] using ha, rfl⟩

end Glue

end SpectralFlow.CompactResolvent

end
