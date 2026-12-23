/-
Forms with logarithmic corners and differential are integrals over points without a field.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.LogClosure
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.NodeScale

/-!
# Kernels with logarithms as integrals

A form on configurations of distinct points of a closed manifold that has logarithmic corners
together with its differential is a sum of integrals over further points of forms smooth on the
compactified configurations.  Near a limit of configurations it is a sum of powers of logarithms of
relative scales times smooth forms that contain, for each logarithm that occurs, the relative scale
or its differential, and these products are such integrals.

## Main results

* `QuantisationTheory.BVBFV.isFreeForm_chartTerm`: one term in a tree chart.
* `QuantisationTheory.BVBFV.isFreeForm_of_isLogForm`
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m r D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}
  {ε : N → EuclideanSpace ℝ (Fin D)}

/-- A smooth function that is one on a closed set in an open one outside which it vanishes. -/
theorem exists_cutoff_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s U : Set E} (hs : IsClosed s) (hU : IsOpen U) (hsU : s ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ U ∧ ∀ x ∈ s, χ x = 1 := by
  obtain ⟨v, hv, hsv, hvU⟩ := normal_exists_closure_subset hs hU hsU
  obtain ⟨χ, hχ, -, hχ1, hχ0⟩ := exists_contDiff_one_nhds_of_subset_interior (t := v) hs
    (hv.interior_eq.symm ▸ hsv)
  exact ⟨χ, hχ, (closure_mono fun x (hx : χ x ≠ 0) => by_contra fun h => hx (hχ0 x h)).trans hvU,
    fun x hx => hχ1.self_of_nhdsSet x hx⟩

/-- Powers of the logarithm of a product with an exponential. -/
theorem log_mul_exp_pow {t : ℝ} (ht : 0 < t) (f : ℝ) (k : ℕ) :
    Real.log (t * Real.exp f) ^ k =
      ∑ j ∈ Finset.range (k + 1), Real.log t ^ j * (f ^ (k - j) * (k.choose j : ℝ)) := by
  rw [Real.log_mul ht.ne' (Real.exp_ne_zero _), Real.log_exp, add_pow]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- **One term in a tree chart**: a smooth form with a factor for each logarithm that occurs. -/
theorem isFreeForm_chartTerm (hn : n ≠ 0)
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    (C : TreeChart (n := n) ε m) (p : C.tree.Node → ℕ) {s : List C.tree.Node}
    {w : PowerVector n m → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ}
    (hw : IsCornerForm C.tree.scaleFunctional s w) {χ : BlowupSpace D m → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ C.domain) :
    IsFreeForm oN fun y => (χ (blowupMap (ε ∘ y)) * (s.map fun S =>
        Real.log (C.tree.relScale (C.toCoords (blowupMap (ε ∘ y))) S) ^ p S).prod) •
      (w (C.toCoords (blowupMap (ε ∘ y)))).compContinuousLinearMap
        ((fderiv ℝ C.toCoords (blowupMap (ε ∘ y))).comp (blowupTangent ε y)) := by
  induction hw with
  | @smooth r w hw =>
    obtain ⟨Θ, hΘ, he⟩ := C.exists_blowupPull_coords hw.contDiffOn hχ hχs
    refine .congr (fun y _ => ?_) (isFreeForm_blowupPull h₁ h₂.injective h₃ hΘ)
    rw [he, List.map_nil, List.prod_nil, mul_one]
  | @scale S s r w hw ih =>
    obtain ⟨f, hf, hrel⟩ := C.exists_relScale_eq h₂.injective S
    obtain ⟨χ₁, hχ₁, hχ₁s, hχ₁1⟩ := exists_cutoff_of_isClosed (isClosed_tsupport χ) C.isOpen_domain hχs
    have hg : ∀ k, ContDiff ℝ ∞ fun z =>
        χ₁ z * (Real.exp (f z) * (f z ^ (p S - k) * ((p S).choose k : ℝ))) := fun k =>
      contDiff_of_tsupport_subset C.isOpen_domain (hχ₁.contDiffOn.mul
        (hf.exp.mul ((hf.pow _).mul contDiffOn_const))) ((tsupport_mul_subset_left).trans hχ₁s)
    refine IsFreeForm.congr (fun y hy => ?_) (isFreeForm_sum (Finset.range (p S + 1)) fun k _ =>
      (ih.ratio_log hn h₁ h₂ h₃ (C.tree.one_lt_card S.1 S.2)
        (fun T hT => (C.tree.ssubset_next hT).subset) k).smul_pullback h₁ h₂ h₃ (hg k))
    rw [Finset.sum_apply]
    by_cases hz : blowupMap (ε ∘ y) ∈ tsupport χ
    · have h := hrel y hy (hχs hz)
      have hτ : 0 < ratioAt ε ((C.tree.next S).map Subtype.val) S.1 y :=
        pos_of_mul_pos_left (h ▸ (C.toCoords_spec hy (hχs hz)).2.1 S) (Real.exp_pos _).le
      refine (smul_smul _ (C.tree.relScale (C.toCoords (blowupMap (ε ∘ y))) S)
        ((w _).compContinuousLinearMap _)).trans ?_
      simp only [List.map_cons, List.prod_cons, hχ₁1 _ hz, h, log_mul_exp_pow hτ, smul_smul,
        ← Finset.sum_smul, Finset.sum_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    · have h0 : χ (blowupMap (ε ∘ y)) = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [h0]
  | @wedge S s r w hw ih =>
    obtain ⟨f, hf, hrel⟩ := C.exists_relScale_eq h₂.injective S
    obtain ⟨χ₁, hχ₁, hχ₁s, hχ₁1⟩ := exists_cutoff_of_isClosed (isClosed_tsupport χ) C.isOpen_domain hχs
    have hg : ∀ k, ContDiffOn ℝ ∞ (fun z =>
        χ₁ z * (Real.exp (f z) * (f z ^ (p S - k) * ((p S).choose k : ℝ)))) C.domain := fun k =>
      hχ₁.contDiffOn.mul (hf.exp.mul ((hf.pow _).mul contDiffOn_const))
    have hθ : ∀ k, ContDiff ℝ ∞ fun z => (χ₁ z * (Real.exp (f z) *
        (f z ^ (p S - k) * ((p S).choose k : ℝ)))) • fderiv ℝ f z := fun k =>
      contDiff_of_tsupport_subset C.isOpen_domain
        ((hg k).smul (hf.fderiv_of_isOpen C.isOpen_domain (by simp)))
        ((tsupport_smul_subset_left _ _).trans ((tsupport_mul_subset_left).trans hχ₁s))
    refine IsFreeForm.congr (fun y hy => ?_) ((isFreeForm_sum (Finset.range (p S + 1)) fun k _ =>
      (ih.log_ratio_wedge hn h₁ h₂ h₃ (C.tree.one_lt_card S.1 S.2)
        (fun T hT => (C.tree.ssubset_next hT).subset) k).smul_pullback h₁ h₂ h₃
          (contDiff_of_tsupport_subset C.isOpen_domain (hg k)
            ((tsupport_mul_subset_left).trans hχ₁s))).add
      (isFreeForm_sum (Finset.range (p S + 1)) fun k _ =>
        (ih.ratio_log hn h₁ h₂ h₃ (C.tree.one_lt_card S.1 S.2)
          (fun T hT => (C.tree.ssubset_next hT).subset) k).oneWedge_pullback h₁ h₂ h₃ (hθ k)))
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    by_cases hz : blowupMap (ε ∘ y) ∈ tsupport χ
    · have h := hrel y hy (hχs hz)
      have hτ : 0 < ratioAt ε ((C.tree.next S).map Subtype.val) S.1 y :=
        pos_of_mul_pos_left (h ▸ (C.toCoords_spec hy (hχs hz)).2.1 S) (Real.exp_pos _).le
      have hd : (C.tree.scaleFunctional S).comp ((fderiv ℝ C.toCoords (blowupMap (ε ∘ y))).comp
          (blowupTangent (n := n) ε y)) = Real.exp (f (blowupMap (ε ∘ y))) •
            ratioDeriv ε ((C.tree.next S).map Subtype.val) S.1 y +
          (ratioAt ε ((C.tree.next S).map Subtype.val) S.1 y * Real.exp (f (blowupMap (ε ∘ y)))) •
            (fderiv ℝ f (blowupMap (ε ∘ y))).comp (blowupTangent ε y) := by
        have hz' := C.isOpen_domain.mem_nhds (hχs hz)
        have hF := (C.tree.scaleFunctional S).hasFDerivAt.comp (blowupMap (ε ∘ y))
          ((C.contDiffOn_toCoords.contDiffAt hz').differentiableAt (by simp)).hasFDerivAt
        have hF' := ((contDiff_scaleRatio ((C.tree.next S).map Subtype.val) S.1).differentiable
          (by simp) (blowupMap (ε ∘ y))).hasFDerivAt.mul
            ((hf.contDiffAt hz').differentiableAt (by simp)).hasFDerivAt.exp
        refine (comp_blowupTangent_eq h₁ h₂.injective h₁ h₂.injective hy hF hF' hz' hrel).trans ?_
        rw [add_comm, ContinuousLinearMap.add_comp, smul_smul]
        rfl
      simp only [oneWedge_compContinuousLinearMap, hd, oneWedge_add_left, oneWedge_smul_left,
        oneWedge_smul_right, ContinuousLinearMap.smul_comp, smul_smul, smul_add,
        List.map_cons, List.prod_cons, hχ₁1 _ hz, h, log_mul_exp_pow hτ,
        ← Finset.sum_smul, Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
    · have h0 : χ (blowupMap (ε ∘ y)) = 0 := image_eq_zero_of_notMem_tsupport hz
      have h1 : ∀ (a : PowerVector n m →L[ℝ] ℝ),
          oneWedge a (0 : PowerVector n m [⋀^Fin r]→L[ℝ] ℝ) = 0 := fun a => by
        simpa using oneWedge_smul_right 0 a (0 : PowerVector n m [⋀^Fin r]→L[ℝ] ℝ)
      simp [h0, h1]
  | @add s r w w' hw hw' ih ih' =>
    refine IsFreeForm.congr (fun y hy => ?_) (ih.add ih')
    exact smul_add _ ((w _).compContinuousLinearMap _) ((w' _).compContinuousLinearMap _)

/-- **Forms with logarithmic corners and differential are free.** -/
theorem isFreeForm_of_isLogForm (hn : n ≠ 0) {K : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ}
    (hK : IsLogForm K) (hdK : IsLogForm (kernelDifferential K)) : IsFreeForm oN K := by
  obtain ⟨D, ε, h₁, h₂', h₃⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := N)
  have h₂ : Topology.IsEmbedding ε := h₂'.isEmbedding
  refine IsFreeForm.of_local h₁.continuous fun z₀ hz₀ => ?_
  choose c hc using exists_eq_of_mem_closure h₁.continuous hz₀
  obtain ⟨T, hnodes, haxes, -⟩ := exists_tree h₁ h₂ h₃ hz₀ hc
  obtain ⟨C, hz, rfl, -⟩ := exists_treeChart h₁ h₂ h₃ hz₀ hc T hnodes haxes
  obtain ⟨V, J, p, s, w, hV, hzV, hw, he⟩ := C.exists_readingExpansion h₁ h₂ h₃ hK hdK
    (C.mapsTo_toCoords hz) fun S => C.relScale_toCoords_eq_zero h₂.injective hz₀ hz
      ((hnodes S.1).1 S.2)
  refine ⟨C.domain ∩ C.toCoords ⁻¹' V, C.contDiffOn_toCoords.continuousOn.isOpen_inter_preimage
    C.isOpen_domain hV, ⟨hz, hzV⟩, fun χ hχ hχs => ?_⟩
  refine IsFreeForm.congr (fun y hy => ?_) (isFreeForm_sum Finset.univ fun j _ =>
    isFreeForm_chartTerm hn h₁ h₂ h₃ C (p j) (hw j) hχ (hχs.trans inter_subset_left))
  rw [Finset.sum_apply]
  by_cases hzχ : blowupMap (ε ∘ y) ∈ tsupport χ
  · obtain ⟨hzC, hzV'⟩ := hχs hzχ
    rw [← TreeChart.reading_toCoords h₁ h₂.injective h₃ K hy hzC,
      he _ hzV' (C.toCoords_spec hy hzC).2.1]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [Finset.mul_sum, mul_assoc]
  · have h0 : χ (blowupMap (ε ∘ y)) = 0 := image_eq_zero_of_notMem_tsupport hzχ
    simp [h0]

end QuantisationTheory.BVBFV

end
