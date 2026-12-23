/-
Systems of local equations on open parts of manifolds.
-/
import Canon.Lemmas.Manifold.EquationSystem.Extend
import Canon.Lemmas.Manifold.EquationSystem.Pull
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph

/-!
# Local equations on open parts

A submanifold of an open part of a manifold has local equations on the part, which are local
equations in the manifold.  So a system of local equations can be extended to the part of the
submanifold in an open set.

## Main results

* `Manifold.IsEquationSystem.image_val`
* `Manifold.IsEquationSystem.exists_of_isCompact_of_subset`
-/

open Set Filter Function TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {O : Opens M} {ι : Type*}

/-- **Local equations on an open part** of a manifold are local equations in the manifold. -/
theorem IsEquationSystem.image_val {U : ι → Set O} {f : ι → M → ℂ}
    (h : IsEquationSystem I (Subtype.val ⁻¹' S : Set O) U fun i => f i ∘ Subtype.val) :
    IsEquationSystem I S (fun i => Subtype.val '' U i) f where
  isOpen i := O.isOpenEmbedding'.isOpenMap _ (h.isOpen i)
  contMDiffOn i := by
    rintro _ ⟨x, hx, rfl⟩
    exact (contMDiffAt_subtype_iff.1
      ((h.contMDiffOn i).contMDiffAt ((h.isOpen i).mem_nhds hx))).contMDiffWithinAt
  eq_zero_iff := by
    rintro i _ ⟨x, hx, rfl⟩
    exact h.eq_zero_iff hx
  surjective := by
    rintro i _ ⟨x, hx, rfl⟩ hxS w
    have h1 := h.surjective hx hxS
    have h2 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (f i) x := contMDiffAt_subtype_iff.1
      ((h.contMDiffOn i).contMDiffAt ((h.isOpen i).mem_nhds hx))
    rw [mfderiv_comp x (h2.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt one_ne_zero)] at h1
    exact (h1 w).elim fun _ hv => ⟨_, hv⟩
  isConformalAt := by
    rintro i j _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain rfl := Subtype.val_injective hyx
    obtain ⟨a, ha, ha0, h1⟩ := h.isConformalAt hx hy
    have h2 (z : O) : extend Subtype.val a 0 z = a z := Subtype.val_injective.extend_apply a 0 z
    have h3 : extend Subtype.val a 0 ∘ (Subtype.val : O → M) = a := funext h2
    refine ⟨extend Subtype.val a 0, ?_, by rwa [h2], ?_⟩
    · rw [← O.isOpenEmbedding'.map_nhds_eq, eventually_map]
      exact ha.mono fun z hz => contMDiffAt_subtype_iff.1 (by rwa [← h3] at hz)
    · simp only [← O.isOpenEmbedding'.map_nhds_eq, eventually_map, h2]
      exact h1

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M]

/-- **A given system can be extended** to the part of the submanifold in the open set `O`, if the
points at which there is no equation form a compact part of `O`. -/
theorem IsEquationSystem.exists_of_isCompact_of_subset {U : ι → Set M} {e : ι → M → ℂ}
    (h : IsEquationSystem I S U e) (hS : IsClosed S) {C : Set M} (hC : IsClosed C)
    (hCU : S ∩ C ∩ O ⊆ ⋃ i, U i) (hSC : IsCompact (S \ interior C)) (hO : S \ interior C ⊆ O)
    (hg : ∀ x ∈ S \ interior C, ∃ g : M → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y ∧
      (y ∈ S ↔ g y = 0)) ∧ Surjective (mfderiv I 𝓘(ℝ, ℂ) g x)) :
    ∃ (b : Set O) (W : ι ⊕ b → Set M) (f : ι ⊕ b → M → ℂ), IsEquationSystem I S W f ∧
      (∀ n, W n ⊆ O) ∧ S ∩ O ⊆ ⋃ n, W n ∧
        ∀ i, f (.inl i) = e i ∧ W (.inl i) ⊆ U i ∧ S ∩ C ∩ U i ∩ O ⊆ W (.inl i) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace O := O.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hv : Continuous (Subtype.val : O → M) := continuous_subtype_val
  have hi : interior (Subtype.val ⁻¹' C : Set O) = Subtype.val ⁻¹' interior C :=
    O.isOpenEmbedding'.isOpenMap.preimage_interior_eq_interior_preimage hv C |>.symm
  obtain ⟨b, W, f, hf, hW, hf'⟩ := IsEquationSystem.exists_of_isCompact
    (h.comp_isLocalDiffeomorph O.isLocalDiffeomorph_val') (hS.preimage hv) (hC.preimage hv)
    (fun x hx => by simpa using hCU ⟨hx, x.2⟩) (by
      rw [hi]
      exact O.isOpenEmbedding'.isInducing.isCompact_preimage' hSC
        (hO.trans_eq Subtype.range_val.symm))
    fun x hx => by
      rw [hi] at hx
      obtain ⟨g, hg, hgs⟩ := hg x hx
      refine ⟨g ∘ Subtype.val, ?_, ?_⟩
      · filter_upwards [hv.continuousAt.eventually hg] with y hy
        exact ⟨contMDiffAt_subtype_iff.2 hy.1, hy.2⟩
      · rw [mfderiv_comp x (hg.self_of_nhds.1.mdifferentiableAt (by simp))
          (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt one_ne_zero)]
        exact hgs.comp ((O.isLocalDiffeomorph_val' x).mfderivToContinuousLinearEquiv
          one_ne_zero).surjective
  refine ⟨b, fun n => Subtype.val '' W n, Sum.elim e fun n => extend Subtype.val (f (.inr n)) 0,
    IsEquationSystem.image_val ?_, fun n => ?_, ?_, fun i => ⟨rfl, ?_, ?_⟩⟩
  · convert hf using 2 with n
    obtain i | n := n
    · exact (hf' i).1.symm
    · exact funext fun x => Subtype.val_injective.extend_apply _ _ x
  · exact image_subset_iff.2 fun x _ => x.2
  · rintro x ⟨hx, hxO⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hW (a := ⟨x, hxO⟩) hx)
    exact mem_iUnion.2 ⟨n, ⟨x, hxO⟩, hn, rfl⟩
  · exact image_subset_iff.2 (hf' i).2.1
  · rintro x ⟨hx, hxO⟩
    exact ⟨⟨x, hxO⟩, (hf' i).2.2 hx, rfl⟩

end Manifold
