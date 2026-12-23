/-
Fields along a closed submanifold that depend on time extend.
-/
import Canon.Lemmas.Manifold.FieldExtension
import Canon.Lemmas.Manifold.TimeField

/-!
# Extension of fields that depend on time

A smooth family of vector fields along a closed submanifold, not necessarily tangent to it, extends
to a smooth family of vector fields on the manifold.  The fields may be given near each point only,
with values in convex sets.

## Main result

* `Manifold.exists_timeField_mem_convex`
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SigmaCompactSpace X] {M : Type*} [TopologicalSpace M] [ChartedSpace G M] {i : M → X}

/-- **Extension of fields that depend on time.**  Smooth families of fields near the points of a
closed submanifold, with values in given convex sets, are joined to a smooth family of vector fields
with such values if the submanifold has smooth retractions near its points. -/
theorem exists_timeField_mem_convex (hi : Continuous i) (hc : IsClosed (range i))
    (hr : ∀ m₀, ∃ (U : Set X) (r : X → M), IsOpen U ∧ i m₀ ∈ U ∧ ContMDiffOn I J ∞ r U ∧
      ∀ m, i m ∈ U → r (i m) = m) {t : ℝ × M → Set E} (ht : ∀ q, Convex ℝ (t q))
    (h : ∀ q₀, ∃ s : ℝ × M → E, ∀ᶠ q in 𝓝 q₀, ContMDiffAt (𝓘(ℝ, ℝ).prod J) I.tangent ∞
      (fun q => (⟨i q.2, s q⟩ : TangentBundle I X)) q ∧ s q ∈ t q) :
    ∃ S : ℝ × X → E, ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q => (⟨q.2, S q⟩ : TangentBundle I X)) ∧ ∀ a m, S (a, i m) ∈ t (a, m) := by
  obtain ⟨V, hV, hVi⟩ := exists_contMDiff_extension_mem_convex (I := 𝓘(ℝ, ℝ).prod I)
    (J := 𝓘(ℝ, ℝ).prod J) (i := Prod.map (id : ℝ → ℝ) i) (continuous_id.prodMap hi) (by
      rw [range_prodMap, range_id]
      exact isClosed_univ.prod hc) (fun m₀ => by
      obtain ⟨U, r, hU, hmU, hr, hri⟩ := hr m₀.2
      exact ⟨univ ×ˢ U, Prod.map id r, isOpen_univ.prod hU, ⟨mem_univ _, hmU⟩,
        contMDiffOn_id.prodMap hr, fun m hm => Prod.ext rfl (hri m.2 hm.2)⟩)
    (t := fun q => Prod.snd ⁻¹' t q)
    (fun q => (ht q).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩) fun q₀ => by
      obtain ⟨s, hs⟩ := h q₀
      have h1 : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ).tangent ∞
          (fun q : ℝ × M => (⟨q.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
        (contMDiff_modelSpace_constField 𝓘(ℝ, ℝ) 0).comp contMDiff_fst
      exact ⟨fun q => (0, s q), hs.mono fun q hq => ⟨(contMDiff_equivTangentBundleProd_symm
        (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I) (M' := X)).contMDiffAt.comp q
          ((h1 q).prodMk hq.1), hq.2⟩⟩
  refine ⟨fun q => (V q : ℝ × E).2, ?_, fun a m => hVi (a, m)⟩
  refine (contMDiffOn_univ.1 (contMDiffOn_mfderiv_along isOpen_univ (f := Prod.snd)
    contMDiff_snd.contMDiffOn hV.contMDiffOn)).congr fun q => ?_
  exact congrArg (fun L : ℝ × E →L[ℝ] E => (⟨q.2, L (V q)⟩ : TangentBundle I X))
    (hasMFDerivAt_snd q).mfderiv.symm

end Manifold
