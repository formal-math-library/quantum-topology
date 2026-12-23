import Canon.AlgebraicTopology.KTheory.Basic
import Canon.Lemmas.FurtherTheory.VectorBundleCharts

/-!
# Complex vector bundles of constant rank

## Main results

* `Bundle.ComplexVectorBundle.exists_ofVectorBundle_isomorphic_iff`: the fibres of a complex vector
  bundle all have dimension `n` exactly when it is isomorphic to a vector bundle of Mathlib with
  fibre `ℂⁿ`.
-/

namespace Bundle.ComplexVectorBundle

open Module

/-- **Complex vector bundles of constant rank.**  The fibres all have dimension `n` if and only if
the bundle is isomorphic to a vector bundle of Mathlib with fibre `ℂⁿ`. -/
theorem exists_ofVectorBundle_isomorphic_iff {B : Type*} [TopologicalSpace B] {n : ℕ}
    {ζ : ComplexVectorBundle B} :
    (∃ Z : VectorBundleCore ℂ B (EuclideanSpace ℂ (Fin n)) B,
      (ofVectorBundle (EuclideanSpace ℂ (Fin n)) Z.Fiber).Isomorphic ζ) ↔
      ∀ b, finrank ℂ (ζ.E b) = n := by
  refine ⟨fun ⟨_, h, _⟩ b => (h b).finrank_eq.symm.trans finrank_euclideanSpace_fin, fun hn => ?_⟩
  obtain ⟨Z, H, hH⟩ := FurtherTheory.VectorBundleCharts.exists_core_of_family
    (𝕜 := ℂ) (F := EuclideanSpace ℂ (Fin n)) ζ.continuous_proj
    (fun b => { toFun := fun v => ⟨⟨b, v⟩, rfl⟩
                invFun := fun x => x.2 ▸ x.1.2
                left_inv := fun v => rfl
                right_inv := by rintro ⟨⟨b', v⟩, rfl⟩; rfl }) fun b => by
      obtain ⟨G, i₁, i₂, i₃, U, φ, ψ, hU, hb, hψφ, hφψ, hφc, hψc⟩ := ζ.locallyTrivial b
      let e : ∀ u : ↥U, ζ.E u ≃ₗ[ℂ] G := fun u =>
        LinearEquiv.ofLinearMap (φ u) (ψ u) (LinearMap.ext (hφψ u u.2)) (LinearMap.ext (hψφ u u.2))
      have hG : finrank ℂ G = finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
        rw [finrank_euclideanSpace_fin, ← hn b, (e ⟨b, hb⟩).finrank_eq]
      let a : EuclideanSpace ℂ (Fin n) ≃L[ℂ] G := ContinuousLinearEquiv.ofFinrankEq hG.symm
      refine ⟨U, hU, hb,
        { toFun := fun q => ⟨⟨q.1, ψ q.1 (a q.2)⟩, q.1.2⟩
          invFun := fun z => (⟨z.1.proj, z.2⟩, a.symm (φ z.1.proj z.1.2))
          left_inv := fun q => Prod.ext rfl
            ((congrArg a.symm (hφψ q.1 q.1.2 _)).trans (a.symm_apply_apply q.2))
          right_inv := fun z => Subtype.ext (congrArg (TotalSpace.mk z.1.proj)
            ((congrArg (ψ z.1.proj) (a.apply_symm_apply _)).trans (hψφ _ z.2 _)))
          continuous_toFun := (hψc.comp_continuous
            (f := fun q : ↥U × EuclideanSpace ℂ (Fin n) => ((q.1 : B), a q.2)) (by fun_prop)
            fun q => ⟨q.1.2, Set.mem_univ _⟩).subtype_mk _
          continuous_invFun := ((ζ.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk
            (a.symm.continuous.comp (continuous_snd.comp
              (hφc.comp_continuous continuous_subtype_val fun z => z.2))) },
        fun u => ⟨a.toLinearEquiv.trans (e u).symm, fun v => rfl⟩⟩
  choose f hf using hH
  refine ⟨Z, f, (H.continuous.comp continuous_induced_dom).congr fun z => hf z.proj z.2, ?_⟩
  refine continuous_induced_rng.2 (H.symm.continuous.congr fun z => H.injective ?_)
  refine (H.apply_symm_apply z).trans ?_
  exact ((hf z.proj ((f z.proj).symm z.2)).trans (congrArg (TotalSpace.mk z.proj)
    ((f z.proj).apply_symm_apply z.2))).symm

end Bundle.ComplexVectorBundle
