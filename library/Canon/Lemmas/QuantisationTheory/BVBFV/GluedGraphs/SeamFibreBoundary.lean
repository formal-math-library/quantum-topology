/-
Forms integrated over a seam point, smooth up to a boundary of the parameters.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.OpenSubsetExtension
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreSmooth

/-!
# Smoothness of the integral over a seam point up to a boundary

If the product of the forms at a seam point is smooth, in each chart of the seam, in the
coordinates of the seam point and in parameters of a half-space, the bounding hyperplane included,
the integrated form is smooth in the parameters up to that hyperplane: the weighted contraction
extends across it with compact support.

Of forms pulled back from the two factors of a product only those of the degree of the vectors in
the first factor count.

## Main results

* `QuantisationTheory.BVBFV.exists_contDiffOn_extension_halfSpace_of_isOpen`: extension on an open
  set.
* `QuantisationTheory.BVBFV.contDiffOn_seamFibre_halfSpace`: smoothness.
* `QuantisationTheory.BVBFV.wedgeValue_cons_fst_eq_zero`: the other degrees give zero.
-/

open MeasureTheory Module Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV (HomForm wedgeForm wedgeForm_apply wedgeValue wedgeValue_map_comp wedgeValue_smul)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- **Extension across a hyperplane on an open set.**  A map smooth on the part `0 ≤ ℓ` of an open
set agrees there with a map smooth on all of the set. -/
theorem exists_contDiffOn_extension_halfSpace_of_isOpen {E V : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (ℓ : E →L[ℝ] ℝ) {e : E} (he : ℓ e = 1) {U : Set E} (hU : IsOpen U)
    {f : E → V} (hf : ContDiffOn ℝ ∞ f (U ∩ {y | 0 ≤ ℓ y})) :
    ∃ g, ContDiffOn ℝ ∞ g U ∧ EqOn g f (U ∩ {y | 0 ≤ ℓ y}) := by
  have : SecondCountableTopology E :=
    (ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm :
      E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ)).toHomeomorph.secondCountableTopology
  obtain ⟨g, hg, hgf⟩ := Manifold.exists_contMDiffOn_eqOn_of_local (I := 𝓘(ℝ, E)) (f := f) hU
    (inter_subset_left : U ∩ {y | 0 ≤ ℓ y} ⊆ U)
    (fun x hxU hx => ⟨hxU, ((isClosed_le continuous_const ℓ.continuous).closure_subset
      (closure_mono inter_subset_right hx))⟩)
    fun x hx => by
      obtain ⟨g, O, hO, hxO, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
        ℓ he hf (hU.mem_nhds hx.1)
      exact ⟨O, hO.mem_nhds hxO, g, contMDiffOn_iff_contDiffOn.2 hg, fun y hy => hgf y hy.1 hy.2.2⟩
  exact ⟨g, contMDiffOn_iff_contDiffOn.1 hg, hgf⟩

section Fibre

variable {n q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {oS : Manifold.Orientation (𝓡 n) S}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {F : Q → S → List (HomForm (E × EuclideanSpace ℝ (Fin n)))}

/-- **The integrated form is smooth up to a boundary hyperplane of the parameters.** -/
theorem contDiffOn_seamFibre_halfSpace (ℓ : Q →L[ℝ] ℝ) {e : Q} (he : ℓ e = 1) {O : Set Q}
    (hO : IsOpen O)
    (hF : ∀ c, ContDiffOn ℝ ∞ (fun p : Q × EuclideanSpace ℝ (Fin n) => seamReading q (F p.1) c p.2)
      ((O ∩ {y | 0 ≤ ℓ y}) ×ˢ (extChartAt (𝓡 n) c).target)) :
    ContDiffOn ℝ ∞ (fun ζ => seamFibre oS q (F ζ)) (O ∩ {y | 0 ≤ ℓ y}) := by
  simp only [seamFibre_eq_sum]
  refine ContDiffOn.sum fun c _ => ?_
  obtain ⟨hK, hKt⟩ := isCompact_weightSupport (n := n) c
  set D := fun p : Q × EuclideanSpace ℝ (Fin n) => seamDensity oS q (F p.1) c p.2
  have hD : ContDiffOn ℝ ∞ D ((O ×ˢ univ) ∩
      {p | 0 ≤ ℓ.comp (ContinuousLinearMap.fst ℝ Q (EuclideanSpace ℝ (Fin n))) p}) := by
    intro p hp
    by_cases ht : p.2 ∈ (extChartAt (𝓡 n) c).target
    · have hmem : p ∈ (O ∩ {y | 0 ≤ ℓ y}) ×ˢ (extChartAt (𝓡 n) c).target := ⟨⟨hp.1.1, hp.2⟩, ht⟩
      refine ((((contDiffAt_seamPointWeight (oS := oS) ht).comp p contDiffAt_snd).contDiffWithinAt
        ).smul ((standardSlot n E q).contDiff.contDiffAt.comp_contDiffWithinAt p (hF c p hmem))
        ).congr (fun r hr => ?_) ?_ |>.mono_of_mem_nhdsWithin ?_
      · simp only [D, seamDensity, indicator_of_mem hr.2, Pi.smul_apply', Function.comp_apply,
          standardSlot_apply]
      · simp only [D, seamDensity, indicator_of_mem ht, Pi.smul_apply', Function.comp_apply,
          standardSlot_apply]
      · exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((isOpen_extChartAt_target c).preimage continuous_snd |>.mem_nhds ht)))
          fun r hr => ⟨⟨hr.1.1.1, hr.1.2⟩, hr.2⟩
    · refine (contDiffWithinAt_const (c := (0 : E [⋀^Fin q]→L[ℝ] ℝ))).congr_of_eventuallyEq ?_
        (seamDensity_eq_zero _ fun h => ht (hKt h))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds fun h => ht (hKt h)))] with r hr
      exact seamDensity_eq_zero _ hr
  obtain ⟨g, hg, hgD⟩ := exists_contDiffOn_extension_halfSpace_of_isOpen
    (ℓ.comp (ContinuousLinearMap.fst ℝ Q (EuclideanSpace ℝ (Fin n)))) (e := (e, 0))
    (by simpa using he) (hO.prod isOpen_univ) hD
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨R, R + 1, hR0, lt_add_one R⟩
  have hgb : ContDiffOn ℝ ∞ (↿fun ζ z => b z • g (ζ, z)) (O ×ˢ univ) :=
    (b.contDiff.comp contDiff_snd).contDiffOn.smul hg
  refine ((AngularForm.contDiffOn_integral (f := fun ζ z => b z • g (ζ, z))
    (R := fun _ => R + 1) hO hgb continuousOn_const fun ζ _ z hz => ?_).mono
      inter_subset_left).congr fun ζ hζ => integral_congr_ae (Eventually.of_forall fun z => ?_)
  · by_contra h
    refine hz ?_
    have h0 : b z = 0 := b.zero_of_le_dist (by
      show R + 1 ≤ dist z 0
      rw [dist_zero_right]
      exact (not_le.1 h).le)
    simp [h0]
  · show D (ζ, z) = b z • g (ζ, z)
    by_cases hz : z ∈ extChartAt (𝓡 n) c '' tsupport ((Manifold.chartPartition (𝓡 n) S).1 c)
    · rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hR z hz)), one_smul]
      exact (hgD ⟨⟨hζ.1, mem_univ z⟩, hζ.2⟩).symm
    · rw [hgD ⟨⟨hζ.1, mem_univ z⟩, hζ.2⟩]
      simp only [D, seamDensity_eq_zero _ hz, smul_zero]

end Fibre

/-- A product of a form pulled back from the first factor with forms pulled back from the second
is zero on vectors of the two factors unless the degree of the first form is the number of vectors
of the first factor. -/
theorem wedgeValue_cons_fst_eq_zero {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k N r : ℕ} (a : V [⋀^Fin k]→L[ℝ] ℝ)
    (l : List (HomForm W)) (v : Fin N → V) (w : Fin r → W) (hk : k ≠ N) :
    wedgeValue (HomForm.comp ⟨k, a⟩ (ContinuousLinearMap.fst ℝ V W) ::
      l.map (·.comp (ContinuousLinearMap.snd ℝ V W))) (pairFrame v w) = 0 := by
  set A : V × W →L[ℝ] V × W :=
    ((2 : ℝ) • ContinuousLinearMap.id ℝ V).prodMap (ContinuousLinearMap.id ℝ W)
  set L := HomForm.comp ⟨k, a⟩ (ContinuousLinearMap.fst ℝ V W) ::
    l.map (·.comp (ContinuousLinearMap.snd ℝ V W))
  -- doubling the first factor multiplies the forms by `2 ^ k` and the vectors by `2 ^ N`
  have hforms : ∀ {M : ℕ} (u : Fin M → V × W),
      wedgeValue (L.map (·.comp A)) u = (2 : ℝ) ^ k * wedgeValue L u := by
    intro M u
    have hhead : (HomForm.comp (⟨k, a⟩ : HomForm V) (ContinuousLinearMap.fst ℝ V W)).comp A =
        ⟨k, (2 : ℝ) ^ k • a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ V W)⟩ :=
      congrArg (Sigma.mk k) (ContinuousAlternatingMap.ext fun (x : Fin k → V × W) =>
        (a.toContinuousMultilinearMap.toMultilinearMap.map_smul_univ
          (fun _ => (2 : ℝ)) fun i => (x i).1).trans (by simp; rfl))
    have htail : (l.map (·.comp (ContinuousLinearMap.snd ℝ V W))).map (·.comp A) =
        l.map (·.comp (ContinuousLinearMap.snd ℝ V W)) := by
      rw [List.map_map]
      exact List.map_congr_left fun x _ => congrArg (Sigma.mk x.1)
        (ContinuousAlternatingMap.ext fun y => rfl)
    simp only [L, List.map_cons, hhead, htail]
    exact wedgeValue_smul [] _ _ _ u
  have hframe : A ∘ pairFrame v w =
      fun i => (Fin.addCases (motive := fun _ => ℝ) (fun _ => 2) (fun _ => 1) i : ℝ) •
        pairFrame v w i := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [A, pairFrame]
  have h := (hforms (pairFrame v w)).symm.trans (wedgeValue_map_comp L A (pairFrame v w))
  rw [hframe, ← wedgeForm_apply, ← wedgeForm_apply] at h
  have h' := h.trans ((wedgeForm (N + r) L).toContinuousMultilinearMap.toMultilinearMap.map_smul_univ
    _ (pairFrame v w))
  rw [← wedgeForm_apply]
  simp only [Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_pow, mul_one, smul_eq_mul] at h'
  rcases mul_eq_mul_right_iff.1 h' with h2 | h0
  · exact absurd (Nat.pow_right_injective le_rfl (show (2 : ℕ) ^ k = 2 ^ N by exact_mod_cast h2)) hk
  · exact h0

end QuantisationTheory.BVBFV
