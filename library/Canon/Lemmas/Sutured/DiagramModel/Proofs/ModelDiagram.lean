/-
The balanced diagram of the model.
-/
import Canon.Lemmas.Checks.Sutured.Handles.Decomposition
import Canon.Lemmas.Sutured.DiagramModel.Crossing
import Canon.Lemmas.Sutured.DiagramModel.Edge
import Canon.Lemmas.Sutured.DiagramModel.Proofs.ModelTrace
import Canon.Lemmas.Sutured.DiagramOfField.Admissible

/-!
# The balanced diagram of the model

## Main results

* `Sutured.DiagramModel.IsRegion.exists_diagram`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel.IsRegion

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {a : ι → Circle × ℝ → S} {ε : ι → ℝ} {ρ : S → ℝ} {j : S × ℝ → N}
  {k : ι → ℂ × ℝ → N} {s R H : N → ℝ} {V : N → EuclideanSpace ℝ (Fin 3)}

/-- **The sutured manifold of the model has a balanced diagram** with the middle level as its
surface and the given circles. -/
theorem exists_diagram [T2Space S] (D : IsRegion a ε ρ j k s R H V)
    [T2Space N] [SigmaCompactSpace N] (oN : Manifold.Orientation (𝓡 3) N) {d : ℕ}
    {l u : Fin d → ι} (hl : ∀ i, ε (l i) = -1) (hu : ∀ i, ε (u i) = 1) (hli : Injective l)
    (hui : Injective u) (hι : range l ∪ range u = univ)
    (ht : ∀ i i', Manifold.Transverse (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) (fun z => a (l i) (z, 0))
      fun z => a (u i') (z, 0))
    (hreach : ∀ σ : ℝ, σ * σ = 1 → ∀ y, ρ y ≤ 1 → (∀ i z, ε i = σ → a i (z, 0) ≠ y) →
      ∃ C : Set S, IsPreconnected C ∧ y ∈ C ∧
        (∀ x ∈ C, ρ x ≤ 1 ∧ ∀ i z, ε i = σ → a i (z, 0) ≠ x) ∧ ∃ x ∈ C, ρ x = 1) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (e : M → N)
      (B : BalancedDiagram γ), γ.IsSideCopy oN H (fun m => 2 * s m) e ∧
      closure (range B.inclusion) = {q | s (e q) = 0} ∧
      (∀ q, s (e q) = 0 →
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (s ∘ e) q (B.field q))) ∧
      ((range fun i => B.inclusion '' range (B.lower i)) =
        range fun i => {q | ∃ z, e q = j (a (l i) (z, 0), 0)}) ∧
      (range fun i => B.inclusion '' range (B.upper i)) =
        range fun i => {q | ∃ z, e q = j (a (u i) (z, 0), 0)} := by
  obtain ⟨M, _, _, _, _, _, o, γ, e, w, f, α, β, hc, hgl, hα, hβ, hf0, hwV, hpos⟩ :=
    D.exists_copy oN hl hu hli hui hι
  have hi := hc.injective_mfderiv
  have hei := hc.isEmbedding.injective
  have hbd := fun q => (FarFloer.Sutured.TautFlow.isSideCopy_signs hc q).1
  obtain ⟨δ, hδ, -, hδP, hδM⟩ := hc.exists_width
  have hzero : ∀ q, w q = 0 ↔ ∃ i, e q = k i 0 := fun q => by
    rw [hgl.2.2.2.1]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [⟨_, (hα i).1⟩, ⟨_, (hβ i).1⟩]
    · rintro ⟨i, hi⟩
      rcases hι.superset (mem_univ i) with ⟨i', rfl⟩ | ⟨i', rfl⟩
      exacts [Or.inl ⟨i', hei ((hα i').1.trans hi.symm)⟩,
        Or.inr ⟨i', hei ((hβ i').1.trans hi.symm)⟩]
  have hne : ∀ q, s (e q) = 0 → w q ≠ 0 := fun q hq h0 => by
    obtain ⟨i, hi'⟩ := (hzero q).1 h0
    have h1 := D.tubes.mul_self i
    rw [← (D.middle i).1, ← hi', hq, zero_mul] at h1
    exact zero_ne_one h1
  -- every component of the boundary meets the annuli
  have hγ : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty := fun x hx => by
    obtain ⟨C, hC, hxC, hCH, m, hmC, hm0⟩ := D.shell.exists_edge_preconnected D.tubes D.space
      D.level_old D.level_handle D.radius_old D.radius_handle hreach
      ((D.height_eq _).symm.trans ((hbd x).1 hx))
    have hCr : ∀ y ∈ C, ∃ q ∈ (𝓡∂ 3).boundary M, e q = y := fun y hy =>
      hc.image_boundary.superset ((D.height_eq y).trans (hCH y hy))
    have hC' : IsPreconnected (e ⁻¹' C) := by
      rw [← hc.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_of_subset fun y hy =>
        (hCr y hy).imp fun q hq => hq.2]
      exact hC
    obtain ⟨q, hq, rfl⟩ := hCr m hmC
    refine ⟨q, hC'.subset_connectedComponentIn hxC (fun r hr =>
      (hbd r).2 ((D.height_eq _).trans (hCH _ hr))) hmC, ?_⟩
    have h1 := γ.boundary_eq.subset hq
    rw [hc.tori_eq, union_empty] at h1
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (h1.resolve_left (by
      rintro (h2 | h2)
      · linarith [hδP q h2, hδ.1]
      · linarith [hδM q h2, hδ.1]))
    exact mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩
  -- the traces are the circles
  have key : ∀ (i : ι) (p : M), e p = k i 0 → (∀ q ∈ (𝓡∂ 3).interior M, w q ≠ 0 →
      (∃ (c : ℝ → M) (p : M), IsMIntegralCurveOn c (fun x => ε i • w x) (Ici 0) ∧ c 0 = q ∧
        w p = 0 ∧ Tendsto c atTop (𝓝 p)) ∨
      ∃ (c : ℝ → M) (t : ℝ), 0 < t ∧ IsMIntegralCurveOn c (fun x => ε i • w x) (Icc 0 t) ∧
        c 0 = q ∧ c t ∈ (𝓡∂ 3).boundary M ∧ 0 ≤ ε i * s (e (c t))) →
      ∀ q, (q ∈ (𝓡∂ 3).interior M ∧ f q = 0 ∧ ∃ c : ℝ → M,
        IsMIntegralCurveOn c (fun x => ε i • w x) (Ici 0) ∧ c 0 = q ∧ Tendsto c atTop (𝓝 p)) ↔
          ∃ z, e q = j (a i (z, 0), 0) := fun i p hp hdich q => by
    have hε : ε i ≠ 0 := fun h0 => by
      have h1 := D.tubes.mul_self i
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have hq := fun hqi hqs => D.exists_tendsto_iff hc.contMDiff hei i (u := fun x => ε i • w x)
      (hgl.1.const_smul_section (a := ε i)) (fun r hr => by
        refine (map_smul (mfderiv (𝓡∂ 3) (𝓡 3) e r) (ε i) (w r)).trans ?_
        exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => ε i • v) (hwV r hr)) (fun r => ?_)
      (fun r => by rw [smul_eq_zero_iff_right hε, hzero]) hp (q := q) hqs
      ((hdich q hqi (hne q hqs)).imp (fun ⟨c, p, h1, h2, h3, h4⟩ =>
        ⟨c, p, h1, h2, by rw [h3, smul_zero], h4⟩) fun ⟨c, t, h1, h2, h3, h4, h5⟩ =>
          ⟨c, t, h1, h2, h3, (hbd _).1 h4, h5⟩)
    · constructor
      · rintro ⟨h1, h2, h3⟩
        exact (hq h1 ((hf0 q).1 h2)).1 h3
      · rintro ⟨z, hz⟩
        have h1 : s (e q) = 0 := (D.level_eq_zero_iff _).2 ⟨_, hz.symm⟩
        have h2 : q ∈ (𝓡∂ 3).interior M := by
          refine (FarFloer.Sutured.TautFlow.isSideCopy_signs hc q).2.2 ?_
          rw [D.height_eq, h1, hz, D.radius_old _ (middle_notMem_slits _), D.shell.apply_tube]
          norm_num
        exact ⟨h2, (hf0 q).2 h1, (hq h2 h1).2 ⟨z, hz⟩⟩
    · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (s ∘ e) r
      have h1 : 0 ≤ L (w r) := by
        by_cases h0 : w r = 0
        · exact (map_zero L).ge.trans_eq (congrArg L h0).symm
        · exact (hpos r h0).le
      have h2 : ∀ v, ε i * L (ε i • v) = L v := fun v => by
        rw [map_smul, smul_eq_mul, ← mul_assoc, D.tubes.mul_self, one_mul]
      exact h1.trans_eq (h2 (w r)).symm
  have hRb : γ.rPlus ∪ γ.rMinus ⊆ (𝓡∂ 3).boundary M := fun q hq =>
    γ.boundary_eq.superset (Or.inl (Or.inl hq))
  have hrev : ∀ {c : ℝ → M} {S : Set ℝ}, IsMIntegralCurveOn c w S →
      IsMIntegralCurveOn (c ∘ fun r => r * (-1)) (fun x => -w x) {r | r * (-1) ∈ S} := fun h => by
    simpa [Pi.smul_def, Pi.neg_def] using h.comp_mul (-1)
  have hA : ∀ i, ascendingTrace w f (α i) = {q | ∃ z, e q = j (a (l i) (z, 0), 0)} := fun i => by
    ext q
    have h1 := mem_ascendingTrace_neg (w := fun x => -w x) (f := fun x => -f x) (p := α i) (q := q)
    simp only [neg_neg, neg_eq_zero] at h1
    have h2 := key (l i) (α i) (hα i).1
    simp only [hl, neg_one_smul] at h2
    refine h1.trans (h2 (fun q hq h0 => ?_) q)
    refine (hgl.exists_backward hc.tori_eq hq h0).imp ?_ ?_
    · rintro ⟨c, p, h3, h4, h5, -, h6⟩
      exact ⟨_, p, (hrev h3).mono fun r hr => by simpa using hr, by simpa using h4, h5,
        h6.comp (by simpa using tendsto_neg_atTop_atBot (G := ℝ))⟩
    · rintro ⟨c, t, h3, h4, h5, h6, -⟩
      refine ⟨_, -t, neg_pos.2 h3, (hrev h4).mono fun r hr => ?_, by simpa using h5, ?_, ?_⟩
      · exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
      · simpa using hRb (Or.inr h6)
      · have h7 := hδM _ h6
        simp only [comp_apply, mul_neg, mul_one, neg_neg]
        linarith [hδ.1]
  have hB : ∀ i, ascendingTrace (fun q => -w q) (fun q => -f q) (β i) =
      {q | ∃ z, e q = j (a (u i) (z, 0), 0)} := fun i => by
    ext q
    have h2 := key (u i) (β i) (hβ i).1
    simp only [hu, one_smul, one_mul] at h2
    refine mem_ascendingTrace_neg.trans (h2 (fun q hq h0 => ?_) q)
    refine (hgl.exists_forward hc.tori_eq hq h0).imp ?_ ?_
    · rintro ⟨c, p, h3, h4, h5, -, h6⟩
      exact ⟨c, p, h3, h4, h5, h6⟩
    · rintro ⟨c, t, h3, h4, h5, h6, -⟩
      exact ⟨c, t, h3, h4, h5, hRb (Or.inl h6), by linarith [hδP _ h6, hδ.1]⟩
  have htr : HasTransverseTraces w f α β := by
    refine hasTransverseTraces_of_functions fun i i' q hq hq' => ?_
    rw [hA] at hq ⊢
    rw [hB] at hq' ⊢
    obtain ⟨z, hz⟩ := hq
    obtain ⟨z', hz'⟩ := hq'
    obtain ⟨g, g', hg, hg', hgt, hgt', hv⟩ := D.tubes.exists_crossing D.space D.level_old (ht i i')
      ⟨z, rfl⟩ ⟨z', (congrArg Prod.fst (D.space.injOn (middle_notMem_slits _)
        (middle_notMem_slits _) (hz.symm.trans hz'))).symm⟩
    rw [← hz] at hg hg' hgt hgt' hv
    have hed := ((hc.contMDiff q).mdifferentiableAt (by simp))
    have hec := hc.contMDiff.continuous.continuousAt (x := q)
    have hsd := (D.contMDiff_level (e q)).mdifferentiableAt (by simp)
    refine ⟨g ∘ e, g' ∘ e, s ∘ e, hg.comp q hed, hg'.comp q hed, hsd.comp q hed,
      (hec.eventually hgt).mono fun r hr ⟨z, hz⟩ => hr z hz.symm,
      (hec.eventually hgt').mono fun r hr ⟨z, hz⟩ => ⟨hr z hz.symm, ?_⟩, fun v h1 h2 h3 => ?_⟩
    · exact (D.level_eq_zero_iff _).2 ⟨_, hz.symm⟩
    · refine hi q ((hv _ ?_ ?_ ?_).trans (map_zero (mfderiv (𝓡∂ 3) (𝓡 3) e q)).symm)
      · exact (mfderiv_comp_apply q hsd hed v).symm.trans h3
      · exact (mfderiv_comp_apply q hg hed v).symm.trans h1
      · exact (mfderiv_comp_apply q hg' hed v).symm.trans h2
  obtain ⟨B, hBd, hBw, hBf⟩ := hgl.exists_balancedDiagram hc.tori_eq hγ (α := -(1 / 3)) (β := 1 / 3)
    (by norm_num) (by norm_num) (fun i => (hα i).2) (fun i => (hβ i).2) htr
  obtain ⟨hBl, hBu⟩ := B.range_zeros hgl hBw hBf
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o, γ, e, B,
    hc, ?_, fun q hq => ?_, ?_, ?_⟩
  · ext q
    rw [Checks.Handles.mem_closure_range_inclusion, hBf]
    exact hf0 q
  · rw [hBw]
    exact hpos q (hne q hq)
  · have h1 : ∀ i, B.inclusion '' range (B.lower i) = ascendingTrace w f (B.lowerZero i) :=
      fun i => by
      rw [B.range_lower, B.range_inclusion, hBw, hBf]
      exact Set.ext fun q => and_assoc
    rw [funext h1, ← funext hA, range_comp' (ascendingTrace w f), hBl, ← range_comp']
  · have h1 : ∀ i, B.inclusion '' range (B.upper i) =
        ascendingTrace (fun q => -w q) (fun q => -f q) (B.upperZero i) := fun i => by
      rw [B.range_upper, B.range_inclusion, hBw, hBf]
      exact Set.ext fun q => and_assoc.trans mem_ascendingTrace_neg.symm
    rw [funext h1, ← funext hB, range_comp' (ascendingTrace _ _), hBu, ← range_comp']

end Sutured.DiagramModel.IsRegion

end
