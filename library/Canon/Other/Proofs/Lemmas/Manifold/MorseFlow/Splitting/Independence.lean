import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.NoConnection

/-!
# Splittings of a Morse function are unique up to flows

Any two splitting sets of one Morse function are moved into each other by flows: the two fields
are made linear near the critical points, joined by the segment between them, and pushed so that
no field of the segment connects a high critical point to a low one. In the same way every Morse
function has a splitting set.

## Main results

* `IsMorseFunction.isFlowMovable_of_isSplittingSet`: uniqueness up to flows;
* `IsMorseFunction.exists_isSplittingSet`: existence.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The fields of a segment form a family continuous in parameter and point. -/
theorem continuous_segment_field {X Y : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) :
    Continuous fun q : ℝ × M =>
      (⟨q.2, (1 - q.1) • X q.2 + q.1 • Y q.2⟩ : TangentBundle (𝓡 n) M) := by
  let VX : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 n)) q := fun q => ((0 : ℝ), X q.2)
  let VY : (q : ℝ × M) → TangentSpace (𝓘(ℝ).prod (𝓡 n)) q := fun q => ((0 : ℝ), Y q.2)
  have hV : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)).tangent ∞ fun q : ℝ × M =>
      (⟨q, (1 - q.1) • VX q + q.1 • VY q⟩ : TangentBundle (𝓘(ℝ).prod (𝓡 n)) (ℝ × M)) :=
    (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).smul_section
      (contMDiff_sliceField hX)).add_section
        ((contDiff_id.contMDiff.comp contMDiff_fst).smul_section (contMDiff_sliceField hY))
  exact (contMDiff_snd.comp ((contMDiff_equivTangentBundleProd (I := 𝓘(ℝ)) (I' := 𝓡 n)).comp
    hV)).continuous

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}

/-- Two pseudo-gradients can be changed off a closed set without critical points so that no field
of the segment between them has a connection into the low critical points. -/
theorem IsPseudoGradient.exists_segment_hasNoConnection {X Y : M → EuclideanSpace ℝ (Fin 3)}
    (hX : IsPseudoGradient f X) (hY : IsPseudoGradient f Y) (hf : IsMorseFunction (𝓡 3) f)
    {L : Set M} (hLc : IsClosed L) (hL : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∉ L) :
    ∃ X' Y', IsPseudoGradient f X' ∧ IsPseudoGradient f Y' ∧ EqOn X' X L ∧ EqOn Y' Y L ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ → M → M, IsFlowOf φ (fun x => (1 - u) • X' x + u • Y' x) →
        HasNoConnection (fun x => (1 - u) • X' x + u • Y' x) φ {p | IsLowCritical f p} := by
  obtain ⟨i, e, he, hdis, heL⟩ := hf.exists_normalCharts hLc hL
  choose K hKc hqK hK using fun q => exists_compact_subset (e q).open_source (he q).2.1.mem_source
  obtain ⟨X₁, hX₁, hXL, hcX⟩ := hX.exists_isLinearChart hf (fun q => (he q).2.1) hdis
    (fun q => (hKc q).isClosed) hK hqK heL
  obtain ⟨Y₁, hY₁, hYL, hcY⟩ := hY.exists_isLinearChart hf (fun q => (he q).2.1) hdis
    (fun q => (hKc q).isClosed) hK hqK heL
  have hsrc : ∀ q, ((e q).restr (interior (K q))).source ⊆ (e q).source := fun q => by
    rw [(e q).restr_source' _ isOpen_interior]
    exact inter_subset_left
  obtain ⟨X', Y', hX', hY', hX'L, hY'L, hno⟩ := exists_forall_not_connected hf hX₁ hY₁ hcX hcY
    (fun q q' h => (hdis q q' h).mono (hsrc q) (hsrc q')) fun q => (heL q).mono_left (hsrc q)
  refine ⟨X', Y', hX', hY', hX'L.trans hXL, hY'L.trans hYL, fun u hu φ hφ x a b ha hb haL hbL hta =>
    ?_⟩
  have hZ := hX'.convexComb hY' hu.1 hu.2
  have hlow : ∀ q : {p // IsCriticalPoint (𝓡 3) f p}, IsLowCritical f q.1 ↔ i q ≤ 1 := fun q => by
    obtain ⟨hi, -, A, hA⟩ := he q
    exact isLowCritical_iff_le_one q.2 hi hA
  have ha' := hZ.eq_zero_iff.1 ha
  refine hno u hu φ hφ x ⟨a, ha'⟩ ⟨b, hbL.1⟩ ?_ ((hlow ⟨b, hbL.1⟩).1 hbL) hta
  have := mt (hlow ⟨a, ha'⟩).2 haL
  omega

/-- Any two splitting sets of a Morse function are moved into each other by flows. -/
theorem IsMorseFunction.isFlowMovable_of_isSplittingSet (hf : IsMorseFunction (𝓡 3) f)
    {U V : Set M} (hU : IsSplittingSet f U) (hV : IsSplittingSet f V) :
    IsFlowMovable 3 U V := by
  obtain ⟨X, h₀, hs₀, rfl⟩ := hU
  obtain ⟨Y, h₁, hs₁, rfl⟩ := hV
  set L : Set M := {x | h₀ x = 0} ∪ {x | h₁ x = 0}
  have hLc : IsClosed L := (isClosed_eq hs₀.cut.contMDiff.continuous continuous_const).union
    (isClosed_eq hs₁.cut.contMDiff.continuous continuous_const)
  have hL : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∉ L := by
    rintro p hp (h | h)
    · exact hs₀.cut.ne_zero_of_field_eq_zero (hs₀.pseudoGradient.eq_zero p hp) h
    · exact hs₁.cut.ne_zero_of_field_eq_zero (hs₁.pseudoGradient.eq_zero p hp) h
  obtain ⟨X', Y', hX', hY', hXL, hYL, hno⟩ :=
    hs₀.pseudoGradient.exists_segment_hasNoConnection hs₁.pseudoGradient hf hLc hL
  refine IsSplitting.isFlowMovable_of_family hf
    (V := fun u x => (1 - u) • X' x + u • Y' x) (fun u hu => hX'.convexComb hY' hu.1 hu.2)
    (continuous_segment_field hX'.contMDiff_field hY'.contMDiff_field) hno ?_ ?_
  · simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact ⟨hX', ⟨hs₀.cut.contMDiff, fun x hx => by
      rw [hXL (Or.inl hx)]
      exact hs₀.cut.pos x hx⟩, hs₀.neg_iff⟩
  · simp only [sub_self, zero_smul, one_smul, zero_add]
    exact ⟨hY', ⟨hs₁.cut.contMDiff, fun x hx => by
      rw [hYL (Or.inr hx)]
      exact hs₁.cut.pos x hx⟩, hs₁.neg_iff⟩

/-- Every Morse function on a closed three-manifold has a splitting set. -/
theorem IsMorseFunction.exists_isSplittingSet (hf : IsMorseFunction (𝓡 3) f) :
    ∃ U, IsSplittingSet f U := by
  obtain ⟨X, hX⟩ := hf.exists_isPseudoGradient
  obtain ⟨X', Y', hX', hY', -, -, hno⟩ :=
    hX.exists_segment_hasNoConnection hX hf isClosed_empty fun _ _ => notMem_empty _
  have hno₀ := hno 0 (left_mem_Icc.2 zero_le_one)
  simp only [sub_zero, one_smul, zero_smul, add_zero] at hno₀
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX'.contMDiff_field
  obtain ⟨h, hh⟩ := hX'.exists_isSplitting hf hφ (hno₀ φ hφ)
  exact ⟨_, X', h, hh, rfl⟩

end Canon
