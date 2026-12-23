/-
Spheres of a covering space with embedded image.
-/
import Canon.Manifold3.Irreducible
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.MappingTorusFibre
import Mathlib.Topology.Homotopy.Lifting

/-!
# Spheres of a covering space with embedded image

A bicollared sphere upstairs whose image is embedded has a bicollared image, which bounds a ball
when the space below is irreducible.  The ball lifts, and its boundary is then the sphere we
started from.  So a sphere which bounds no ball upstairs meets one of its translates.

## Main results

* `Manifold3.boundsBall_of_injOn`
-/

open Set Metric Topology

noncomputable section

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M] [T2Space Y]

/-- A bicollared sphere of a covering space which maps injectively into an irreducible space
bounds a ball. -/
theorem boundsBall_of_injOn [T2Space M] {p : Y → M} (hp : IsCoveringMap p) (hM : IsIrreducible M)
    {c : sphere (0 : E3) 1 × ℝ → Y} (hc : IsOpenEmbedding c)
    (hinj : InjOn p (range fun s => c (s, 0))) :
    BoundsBall (range fun s => c (s, 0)) := by
  have : CompactSpace (sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have := Metric.simplyConnectedSpace_closedBall (0 : E3) zero_le_one
  have : LocallyPathConnectedSpace (closedBall (0 : E3) 1) :=
    (convex_closedBall (0 : E3) 1).locallyPathConnectedSpace
  set S := range fun s => c (s, 0) with hS
  have hSc : IsCompact S := isCompact_range (hc.continuous.comp (by fun_prop))
  -- a thin collar on which the projection is injective
  obtain ⟨W, hW, hSW, hWinj⟩ := hinj.exists_isOpen_superset hSc
    (fun x _ => hp.continuous.continuousAt) (fun x _ => by
      obtain ⟨e, hxe, rfl⟩ := hp.isLocalHomeomorph x
      exact ⟨e.source, e.open_source.mem_nhds hxe, e.injOn⟩)
  obtain ⟨U, V, -, hV, hSU, h0V, hUV⟩ := generalized_tube_lemma
    (isCompact_univ (X := sphere (0 : E3) 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hW.preimage hc.continuous) (by
      rintro ⟨s, t⟩ ⟨-, rfl : t = 0⟩
      exact hSW ⟨s, rfl⟩)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ ≃ₜ ball (0 : ℝ) 1, (ψ 0 : ℝ) = 0 :=
    ⟨Homeomorph.unitBall, by simp⟩
  let r : ℝ → ℝ := fun t => ε * (ψ t : ℝ)
  have hv : IsOpenEmbedding (fun t => (ψ t : ℝ)) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp ψ.isOpenEmbedding
  have hr : IsOpenEmbedding r := (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp hv
  have hr0 : r 0 = 0 := by simp [r, hψ]
  let k : sphere (0 : E3) 1 × ℝ → Y := fun a => c (a.1, r a.2)
  have hk : IsOpenEmbedding k := hc.comp (IsOpenEmbedding.id.prodMap hr)
  have hk0 : ∀ s, k (s, 0) = c (s, 0) := fun s => by simp [k, hr0]
  have hkW : ∀ a, k a ∈ W := fun a => by
    refine hUV (mk_mem_prod (hSU (mem_univ a.1)) (hεV (mem_ball_zero_iff.2 ?_)))
    rw [norm_mul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 (ψ a.2).2)
  have hpk : IsOpenEmbedding (p ∘ k) := .of_continuous_injective_isOpenMap
    (hp.continuous.comp hk.continuous)
    (fun a b hab => hk.injective (hWinj (hkW a) (hkW b) hab))
    (hp.isLocalHomeomorph.isOpenMap.comp hk.isOpenMap)
  -- the ball downstairs and its lift
  obtain ⟨f, hf, hfo, hfS⟩ := hM _ hpk
  have hfS' : f '' {x | ‖(x : E3)‖ = 1} = p '' S := by
    rw [hfS, hS, ← range_comp]
    exact congrArg range (funext fun s => congrArg p (hk0 s))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : closedBall (0 : E3) 1, ‖(x₀ : E3)‖ = 1 :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩
  obtain ⟨y₀, hy₀, hxy⟩ : f x₀ ∈ p '' S := hfS' ▸ mem_image_of_mem f hx₀
  obtain ⟨g, ⟨hg₀, hg⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩ x₀ y₀ hxy
  have hge : IsEmbedding g := IsEmbedding.of_comp g.continuous hp.continuous
    (by rw [show p ∘ g = f from hg]; exact hf)
  refine ⟨g, hge, ?_, ?_⟩
  · have ho : IsOpen {x : closedBall (0 : E3) 1 | ‖(x : E3)‖ < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have hj : IsOpenEmbedding (p ∘ g ∘ Subtype.val :
        {x : closedBall (0 : E3) 1 | ‖(x : E3)‖ < 1} → M) := by
      rw [show p ∘ g ∘ Subtype.val = f ∘ Subtype.val from
        funext fun x => congrFun hg x.1]
      refine ⟨hf.comp IsEmbedding.subtypeVal, ?_⟩
      rwa [range_comp, Subtype.range_coe_subtype, ofPred_mem_eq]
    have := (hp.isLocalHomeomorph.isOpenEmbedding_of_comp hj
      (g.continuous.comp continuous_subtype_val)).isOpen_range
    rwa [range_comp, Subtype.range_coe_subtype, ofPred_mem_eq] at this
  · -- the lifted boundary sphere is connected and can only be `S`
    set B := g '' {x | ‖(x : E3)‖ = 1} with hB
    have hpB : p '' B = p '' S := by
      rw [hB, ← image_comp, show p ∘ g = f from hg, hfS']
    have hBc : IsPreconnected B := by
      refine IsPreconnected.image ?_ _ g.continuous.continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      have he : Subtype.val '' {x : closedBall (0 : E3) 1 | ‖(x : E3)‖ = 1} = sphere 0 1 := by
        ext y
        simp only [mem_image, mem_ofPred_eq, mem_sphere_zero_iff_norm]
        exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx,
          fun hy => ⟨⟨y, mem_closedBall_zero_iff.2 hy.le⟩, hy, rfl⟩⟩
      rw [he]
      exact isPreconnected_sphere one_lt_rank_euclidean (0 : E3) 1
    have hsub : B ⊆ S := by
      by_contra hne
      obtain ⟨y₁, hy₁, hy₁S⟩ := not_subset.1 hne
      obtain ⟨y, hy, ⟨a, rfl⟩, hyS⟩ := hBc (range k) Sᶜ hk.isOpen_range hSc.isClosed.isOpen_compl
        (fun y _ => by
          by_cases h : y ∈ S
          · obtain ⟨s, rfl⟩ := h
            exact Or.inl ⟨(s, 0), hk0 s⟩
          · exact Or.inr h)
        (by
          obtain ⟨s, rfl⟩ := hy₀
          exact ⟨_, ⟨x₀, hx₀, hg₀⟩, (s, 0), hk0 s⟩)
        ⟨y₁, hy₁, hy₁S⟩
      obtain ⟨z, hz, hzy⟩ : p (k a) ∈ p '' S := hpB ▸ mem_image_of_mem p hy
      exact hyS (hWinj (hSW hz) (hkW a) hzy ▸ hz)
    exact hinj.image_eq_image_iff hsub subset_rfl |>.1 hpB

end Manifold3

end
