import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The inverse function theorem on the half-space

A map of the half-space which is smooth up to the hyperplane, keeps the half-space and its
hyperplane, and has invertible differential at a point is a local diffeomorphism of the half-space
there. It is first continued to the other side as a `C¹` map, to which the inverse function theorem
applies; the inverse is then smooth up to the hyperplane, its derivative being the inverse of that
of the map.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

noncomputable section

/-- The closed half-space where the first coordinate is non-negative. -/
def upperHalf : Set (EuclideanSpace ℝ (Fin 3)) := {p | 0 ≤ p 0}

/-- The closed half-space where the first coordinate is non-positive. -/
def lowerHalf : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 ≤ 0}

/-- The projection of space that forgets one coordinate. -/
def coordProj (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ _ -
    (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (EuclideanSpace.single k (1 : ℝ))

/-- The forgotten coordinate is zero and the others are kept. -/
theorem coordProj_apply (k l : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    coordProj k q l = if l = k then 0 else q l := by
  by_cases h : l = k
  · subst h; simp [coordProj]
  · simp [coordProj, h]

/-- The forgotten coordinate is zero. -/
theorem coordProj_self (k : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) : coordProj k q k = 0 := by
  simp [coordProj_apply]

/-- The fixed points are the points with that coordinate zero. -/
theorem coordProj_eq_self_iff {k : Fin 3} {q : EuclideanSpace ℝ (Fin 3)} :
    coordProj k q = q ↔ q k = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, coordProj_self]
  · ext l
    by_cases hl : l = k
    · subst hl; simp [coordProj_apply, h]
    · simp [coordProj_apply, hl]

/-- The reflection in the hyperplane. -/
def hyperplaneRefl : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • coordProj 0 - ContinuousLinearMap.id ℝ _

/-- The reflection changes the sign of the first coordinate. -/
theorem hyperplaneRefl_zero (p : EuclideanSpace ℝ (Fin 3)) : hyperplaneRefl p 0 = -p 0 := by
  simp [hyperplaneRefl, coordProj_apply]

/-- The reflection fixes the hyperplane. -/
theorem hyperplaneRefl_eq_self {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 = 0) :
    hyperplaneRefl p = p := by
  simp [hyperplaneRefl, coordProj_eq_self_iff.2 hp, two_smul]

/-- The half-space is closed. -/
theorem isClosed_upperHalf : IsClosed upperHalf :=
  isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)

/-- The open part of the half-space has unique derivatives. -/
theorem uniqueDiffOn_inter_upperHalf {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) :
    UniqueDiffOn ℝ (V ∩ upperHalf) := by
  rw [inter_comm]
  refine UniqueDiffOn.inter ?_ hV
  have : upperHalf = range (𝓡∂ 3) := (range_modelWithCornersEuclideanHalfSpace 3).symm
  exact this ▸ (𝓡∂ 3).uniqueDiffOn

/-- A smooth map on an open part of the half-space has a `C¹` continuation near each of its points
that reflects the values of the first coordinate. -/
theorem exists_contDiffAt_extension {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ∞ F (W ∩ upperHalf)) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ W ∩ upperHalf) (hmap : ∀ q ∈ W ∩ upperHalf, 0 ≤ F q 0 ∧ (F q 0 = 0 ↔ q 0 = 0)) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (V : Set (EuclideanSpace ℝ (Fin 3))),
      IsOpen V ∧ p ∈ V ∧ V ∩ upperHalf ⊆ W ∧ ContinuousOn D V ∧
      (∀ q ∈ V, HasFDerivAt G (D q) q) ∧
      (∀ q ∈ V ∩ upperHalf, G q = F q ∧ D q = fderivWithin ℝ F (W ∩ upperHalf) q) ∧
      ∀ q ∈ V, 0 ≤ G q 0 ↔ q ∈ upperHalf := by
  set s := W ∩ upperHalf
  set F' := fderivWithin ℝ F s
  have hF' : ContinuousOn F' s :=
    hF.continuousOn_fderivWithin (uniqueDiffOn_inter_upperHalf hW) (by simp)
  have hFd : ∀ q ∈ s, HasFDerivWithinAt F (F' q) s q := fun q hq =>
    (hF.differentiableOn (by simp) q hq).hasFDerivWithinAt
  by_cases hp0 : p 0 = 0
  swap
  · have hV : IsOpen (W ∩ {q : EuclideanSpace ℝ (Fin 3) | 0 < q 0}) :=
      hW.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
    have hsub : W ∩ {q : EuclideanSpace ℝ (Fin 3) | 0 < q 0} ⊆ s :=
      inter_subset_inter_right _ fun q hq =>
      show 0 ≤ q 0 from le_of_lt (show 0 < q 0 from hq)
    refine ⟨F, F', _, hV, ⟨hp.1, lt_of_le_of_ne hp.2 (Ne.symm hp0)⟩, fun q hq => hq.1.1,
      hF'.mono hsub, fun q hq => (hFd q (hsub hq)).hasFDerivAt
        (Filter.mem_of_superset (hV.mem_nhds hq) hsub), fun q hq => ⟨rfl, rfl⟩,
      fun q hq => iff_of_true (hmap q (hsub hq)).1 (hsub hq).2⟩
  classical
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    if 0 ≤ q 0 then F q else (2 : ℝ) • F (coordProj 0 q) - F (hyperplaneRefl q)
  set D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun q =>
    if 0 ≤ q 0 then F' q else
    (2 : ℝ) • (F' (coordProj 0 q)).comp (coordProj 0) -
      (F' (hyperplaneRefl q)).comp hyperplaneRefl
  set V := W ∩ coordProj 0 ⁻¹' W ∩ hyperplaneRefl ⁻¹' W with hV_def
  have hV : IsOpen V := (hW.inter (hW.preimage (coordProj 0).continuous)).inter
    (hW.preimage hyperplaneRefl.continuous)
  have hpV : p ∈ V :=
    ⟨⟨hp.1, by rw [mem_preimage, coordProj_eq_self_iff.2 hp0]; exact hp.1⟩,
      by rw [mem_preimage, hyperplaneRefl_eq_self hp0]; exact hp.1⟩
  have hproj : ∀ q ∈ V, coordProj 0 q ∈ s := fun q hq =>
    ⟨hq.1.2, (coordProj_self 0 q).ge⟩
  have hrefl : ∀ q ∈ V ∩ lowerHalf, hyperplaneRefl q ∈ s := fun q hq =>
    ⟨hq.1.2, show 0 ≤ hyperplaneRefl q 0 by rw [hyperplaneRefl_zero]; linarith [hq.2.out]⟩
  -- on each closed half the formula of that half holds
  have hlow : ∀ q ∈ V ∩ lowerHalf,
      G q = (2 : ℝ) • F (coordProj 0 q) - F (hyperplaneRefl q) ∧
      D q = (2 : ℝ) • (F' (coordProj 0 q)).comp (coordProj 0) -
        (F' (hyperplaneRefl q)).comp hyperplaneRefl := fun q hq => by
    by_cases h : 0 ≤ q 0
    · have h0 : q 0 = 0 := le_antisymm hq.2 h
      refine ⟨?_, ?_⟩
      · simp [G, h, coordProj_eq_self_iff.2 h0, hyperplaneRefl_eq_self h0, two_smul]
      · simp only [D, if_pos h, coordProj_eq_self_iff.2 h0, hyperplaneRefl_eq_self h0]
        ext v : 1
        simp [hyperplaneRefl]
    · simp [G, D, h]
  have hDhigh : ContinuousOn D (V ∩ upperHalf) :=
    (hF'.mono fun q hq => ⟨hq.1.1.1, hq.2⟩).congr fun q hq => if_pos hq.2
  have hDlow : ContinuousOn D (V ∩ lowerHalf) := by
    refine ContinuousOn.congr ?_ fun q hq => (hlow q hq).2
    exact (((hF'.comp (coordProj 0).continuous.continuousOn fun q hq => hproj q hq.1).clm_comp
      continuousOn_const).const_smul (2 : ℝ)).sub
        ((hF'.comp hyperplaneRefl.continuous.continuousOn hrefl).clm_comp continuousOn_const)
  have hclosedlow : IsClosed lowerHalf := isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const
  have hcover : ∀ q : EuclideanSpace ℝ (Fin 3), upperHalf ∪ lowerHalf ∈ 𝓝 q := fun q =>
    Filter.mem_of_superset univ_mem fun z _ => le_total 0 (z 0)
  refine ⟨G, D, V, hV, hpV, fun q hq => hq.1.1.1, fun q hq => ?_, fun q hq => ?_,
    fun q hq => ⟨if_pos hq.2, if_pos hq.2⟩, fun q hq => ?_⟩
  · refine (ContinuousWithinAt.mono_of_mem_nhdsWithin (t := V ∩ upperHalf ∪ V ∩ lowerHalf) ?_ ?_)
    · refine continuousWithinAt_union.2 ⟨?_, ?_⟩
      · by_cases h : q ∈ upperHalf
        · exact hDhigh q ⟨hq, h⟩
        · exact continuousWithinAt_of_notMem_closure fun hc =>
            h (isClosed_upperHalf.closure_subset (closure_mono inter_subset_right hc))
      · by_cases h : q ∈ lowerHalf
        · exact hDlow q ⟨hq, h⟩
        · exact continuousWithinAt_of_notMem_closure fun hc =>
            h (hclosedlow.closure_subset (closure_mono inter_subset_right hc))
    · rw [← inter_union_distrib_left]
      exact mem_nhdsWithin_of_mem_nhds (inter_mem (hV.mem_nhds hq) (hcover q))
  · refine HasFDerivWithinAt.hasFDerivAt (s := V ∩ upperHalf ∪ V ∩ lowerHalf) ?_ ?_
    · refine HasFDerivWithinAt.union ?_ ?_
      · by_cases h : q ∈ upperHalf
        · rw [show D q = F' q from if_pos h]
          exact ((hFd q ⟨hq.1.1, h⟩).mono fun z hz => ⟨hz.1.1.1, hz.2⟩).congr
            (fun z hz => if_pos hz.2) (if_pos h)
        · exact .of_notMem_closure fun hc =>
            h (isClosed_upperHalf.closure_subset (closure_mono inter_subset_right hc))
      · by_cases h : q ∈ lowerHalf
        · rw [(hlow q ⟨hq, h⟩).2]
          exact ((((hFd _ (hproj q hq)).comp q (coordProj 0).hasFDerivAt.hasFDerivWithinAt
            fun z hz => hproj z hz.1).const_smul (2 : ℝ)).sub
              ((hFd _ (hrefl q ⟨hq, h⟩)).comp q hyperplaneRefl.hasFDerivAt.hasFDerivWithinAt
                hrefl)).congr (fun z hz => (hlow z hz).1) (hlow q ⟨hq, h⟩).1
        · exact .of_notMem_closure fun hc =>
            h (hclosedlow.closure_subset (closure_mono inter_subset_right hc))
    · rw [← inter_union_distrib_left]
      exact inter_mem (hV.mem_nhds hq) (hcover q)
  · by_cases h : 0 ≤ q 0
    · exact iff_of_true (by rw [show G q = F q from if_pos h]; exact (hmap q ⟨hq.1.1, h⟩).1) h
    · refine iff_of_false ?_ h
      have h1 := hmap _ (hproj q hq)
      have h2 := hmap _ (hrefl q ⟨hq, (not_le.1 h).le⟩)
      have h3 : F (coordProj 0 q) 0 = 0 := h1.2.2 (coordProj_self 0 q)
      have h4 : F (hyperplaneRefl q) 0 ≠ 0 := fun h0 => by
        have := h2.2.1 h0
        rw [hyperplaneRefl_zero] at this
        linarith
      simp [G, h, h3]
      exact lt_of_le_of_ne h2.1 (Ne.symm h4)

/-- A map smooth up to the hyperplane that keeps the half-space and the hyperplane is, where its
differential is invertible, a local diffeomorphism of the half-space. -/
theorem exists_openPartialHomeomorph_halfSpace
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ∞ F (W ∩ upperHalf)) {p : EuclideanHalfSpace 3} (hp : p.val ∈ W)
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : HasFDerivWithinAt F (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (W ∩ upperHalf) p.val)
    (hmap : ∀ q ∈ W ∩ upperHalf, 0 ≤ F q 0 ∧ (F q 0 = 0 ↔ q 0 = 0)) :
    ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanHalfSpace 3),
      p ∈ e.source ∧ e ∈ contDiffGroupoid ∞ (𝓡∂ 3) ∧
      ∀ q ∈ e.source, q.val ∈ W ∧ (e q).val = F q.val := by
  obtain ⟨G, D, V, hV, hpV, hVW, hDc, hGd, hGF, hGH⟩ :=
    exists_contDiffAt_extension hW hF ⟨hp, p.2⟩ hmap
  have hu := uniqueDiffOn_inter_upperHalf hW
  have hG1 : ∀ q ∈ V, ContDiffAt ℝ 1 G q := fun q hq =>
    contDiffAt_one_iff.2 ⟨D, V, hV.mem_nhds hq, hDc, hGd⟩
  have hDp : D p.val = (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [(hGF _ ⟨hpV, p.2⟩).2, hA.fderivWithin (hu _ ⟨hp, p.2⟩)]
  have hGp : HasFDerivAt G (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) p.val :=
    hDp ▸ hGd _ hpV
  let e₀ := (hG1 _ hpV).toOpenPartialHomeomorph G hGp one_ne_zero
  set O := V ∩ D ⁻¹' range
    ((↑) : (EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
  have hO : IsOpen O := hDc.isOpen_inter_preimage hV ContinuousLinearEquiv.isOpen
  let e₁ := e₀.restrOpen O hO
  have he₁ : ∀ q ∈ e₁.source, q ∈ O := fun q hq => hq.2
  have hG : ∀ q, e₁ q = G q := fun q => rfl
  let g := e₁.symm
  have hgO : ∀ y ∈ e₁.target, g y ∈ O := fun y hy => he₁ _ (e₁.map_target hy)
  have hval : ∀ z : EuclideanSpace ℝ (Fin 3), 0 ≤ z 0 → ((𝓡∂ 3).symm z).val = z := fun z hz =>
    (𝓡∂ 3).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hz)
  have hgH : ∀ y ∈ e₁.target, 0 ≤ y 0 → g y ∈ upperHalf := fun y hy hy0 => by
    refine (hGH _ (hgO y hy).1).1 ?_
    rw [← hG, e₁.right_inv hy]
    exact hy0
  let e : OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanHalfSpace 3) :=
    { toFun := fun q => (𝓡∂ 3).symm (G q.val)
      invFun := fun y => (𝓡∂ 3).symm (g y.val)
      source := Subtype.val ⁻¹' e₁.source
      target := Subtype.val ⁻¹' e₁.target
      map_source' := fun q hq => by
        show ((𝓡∂ 3).symm (G q.val)).val ∈ e₁.target
        rw [hval _ ((hGH _ (he₁ _ hq).1).2 q.2), ← hG]
        exact e₁.map_source hq
      map_target' := fun y hy => by
        show ((𝓡∂ 3).symm (g y.val)).val ∈ e₁.source
        rw [hval _ (hgH _ hy y.2)]
        exact e₁.map_target hy
      left_inv' := fun q hq => by
        refine Subtype.ext ?_
        rw [hval _ ((hGH _ (he₁ _ hq).1).2 q.2), ← hG]
        show ((𝓡∂ 3).symm (g (e₁ q.val))).val = q.val
        rw [show g (e₁ q.val) = q.val from e₁.left_inv hq, hval _ q.2]
      right_inv' := fun y hy => by
        refine Subtype.ext ?_
        rw [hval _ (hgH _ hy y.2), ← hG]
        show ((𝓡∂ 3).symm (e₁ (g y.val))).val = y.val
        rw [show e₁ (g y.val) = y.val from e₁.right_inv hy, hval _ y.2]
      open_source := e₁.open_source.preimage continuous_subtype_val
      open_target := e₁.open_target.preimage continuous_subtype_val
      continuousOn_toFun := (𝓡∂ 3).continuous_symm.comp_continuousOn
        ((e₁.continuousOn_toFun.comp continuous_subtype_val.continuousOn) fun q hq => hq)
      continuousOn_invFun := (𝓡∂ 3).continuous_symm.comp_continuousOn
        ((e₁.symm.continuousOn_toFun.comp continuous_subtype_val.continuousOn) fun q hq => hq) }
  have hsrc : p ∈ e.source :=
    ⟨(hG1 _ hpV).mem_toOpenPartialHomeomorph_source hGp one_ne_zero, hpV, A, hDp.symm⟩
  -- the inverse is smooth up to the hyperplane
  set T := e₁.target ∩ upperHalf
  have hgT : ∀ y ∈ T, g y ∈ W ∩ upperHalf := fun y hy =>
    ⟨hVW ⟨(hgO y hy.1).1, hgH y hy.1 hy.2⟩, hgH y hy.1 hy.2⟩
  set Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun y =>
    ContinuousLinearMap.inverse (fderivWithin ℝ F (W ∩ upperHalf) (g y))
  have hgd : ∀ y ∈ T, HasFDerivWithinAt g (Φ y) T y := fun y hy => by
    obtain ⟨B, hB⟩ := (hgO y hy.1).2
    have hd : HasFDerivAt g (B.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) y :=
      e₁.hasFDerivAt_symm hy.1 (hB ▸ hGd _ (hgO y hy.1).1)
    have : Φ y = (B.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      show ContinuousLinearMap.inverse _ = _
      rw [← (hGF _ ⟨(hgO y hy.1).1, (hgT y hy).2⟩).2, ← hB,
        ContinuousLinearMap.inverse_equiv]
    exact this ▸ hd.hasFDerivWithinAt
  have hsm : ∀ k : ℕ, ContDiffOn ℝ k g T := by
    intro k
    induction k with
    | zero => exact contDiffOn_zero.2 (e₁.symm.continuousOn.mono inter_subset_left)
    | succ k ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
        (uniqueDiffOn_inter_upperHalf e₁.open_target)]
      refine ⟨by simp, Φ, fun y hy => ?_, hgd⟩
      obtain ⟨B, hB⟩ := (hgO y hy.1).2
      have h1 : ContDiffWithinAt ℝ k (fun z => fderivWithin ℝ F (W ∩ upperHalf) (g z)) T y :=
        ((hF.fderivWithin hu (m := k) (by exact_mod_cast le_top)).comp ih hgT) y hy
      have h2 : fderivWithin ℝ F (W ∩ upperHalf) (g y) = 
          (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
        rw [← (hGF _ ⟨(hgO y hy.1).1, (hgT y hy).2⟩).2, ← hB]
      have h3 := contDiffAt_map_inverse (𝕜 := ℝ) (n := k) B
      rw [← h2] at h3
      exact h3.comp_contDiffWithinAt y h1
  refine ⟨e, hsrc, ?_, fun q hq => ?_⟩
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    have hFsm : ContDiffOn ℝ ∞ G (e₁.source ∩ upperHalf) :=
      (hF.mono fun q hq => ⟨hVW ⟨(he₁ q hq.1).1, hq.2⟩, hq.2⟩).congr
        fun q hq => (hGF q ⟨(he₁ q hq.1).1, hq.2⟩).1
    have hrange : ∀ z ∈ range (𝓡∂ 3), 0 ≤ z 0 := fun z hz => by
      rwa [range_modelWithCornersEuclideanHalfSpace] at hz
    refine ⟨(hFsm.mono fun z hz => ⟨?_, hrange z hz.2⟩).congr fun z hz => ?_,
      ((contDiffOn_infty.2 hsm).mono fun z hz => ⟨?_, hrange z hz.2⟩).congr fun z hz => ?_⟩
    · exact hval z (hrange z hz.2) ▸ hz.1
    · have hzs : z ∈ e₁.source := hval z (hrange z hz.2) ▸ hz.1
      show ((𝓡∂ 3).symm (G ((𝓡∂ 3).symm z).val)).val = G z
      rw [hval z (hrange z hz.2), hval _ ((hGH z (he₁ z hzs).1).2 (hrange z hz.2))]
    · exact hval z (hrange z hz.2) ▸ hz.1
    · have hzt : z ∈ e₁.target := hval z (hrange z hz.2) ▸ hz.1
      show ((𝓡∂ 3).symm (g ((𝓡∂ 3).symm z).val)).val = g z
      rw [hval z (hrange z hz.2), hval _ (hgH z hzt (hrange z hz.2))]
  · refine ⟨hVW ⟨(he₁ _ hq).1, q.2⟩, ?_⟩
    show ((𝓡∂ 3).symm (G q.val)).val = F q.val
    rw [hval _ ((hGH _ (he₁ _ hq).1).2 q.2), (hGF _ ⟨(he₁ _ hq).1, q.2⟩).1]

end

end Canon
