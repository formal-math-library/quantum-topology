import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SliceMaps

/-!
# A level as a slice in the interior

A regular level of a filling lies in the interior, where it is a slice of every gradient-like
field of the function, oriented as the level.

## Main definitions

* `Canon.Bordism.IsRegularLevel.lift`: the level as a map into the interior.

## Main results

* `Canon.Bordism.IsRegularLevel.isFlowSlice_lift`;
* `Canon.Bordism.IsRegularLevel.exists_lift_eq`.
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Bordism

variable {M N : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {f : W.carrier → ℝ} {c : ℝ} {ι : N.carrier → W.carrier}

namespace IsRegularLevel

/-- The level as a map into the interior. -/
def lift (hl : W.IsRegularLevel f c ι) (z : N.carrier) : W.Interior :=
  ⟨ι z, hl.isInteriorPoint _ (hl.range_eq.le (mem_range_self z))⟩

variable (hl : W.IsRegularLevel f c ι)

include hl in
/-- The height of the level. -/
theorem apply_eq (z : N.carrier) : f (ι z) = c := hl.range_eq.le (mem_range_self z)

/-- The lift is injective. -/
theorem injective_lift : Injective hl.lift := fun _ _ h =>
  hl.isEmbedding.injective (congrArg W.interiorIncl h)

/-- Every point of the interior at the height of the level is in it. -/
theorem exists_lift_eq {y : W.Interior} (hy : f (W.interiorIncl y) = c) : ∃ z, hl.lift z = y := by
  obtain ⟨z, hz⟩ := hl.range_eq.ge (show W.interiorIncl y ∈ f ⁻¹' {c} from hy)
  exact ⟨z, W.isOpenEmbedding_interiorIncl.injective hz⟩

/-- The lift is an embedding. -/
theorem isEmbedding_lift : Topology.IsEmbedding hl.lift :=
  W.isOpenEmbedding_interiorIncl.isEmbedding.of_comp_iff.1 hl.isEmbedding

/-- The lift is smooth. -/
theorem contMDiff_lift : ContMDiff (𝓡 3) (𝓡 4) ∞ hl.lift := fun z =>
  (W.isLocalDiffeomorph_interiorIncl _).contMDiffAt_of_comp_o
    hl.isEmbedding_lift.continuous.continuousAt (hl.contMDiff z)

/-- The points of the lift are not critical. -/
theorem not_isCriticalPoint_lift (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) (z : N.carrier) :
    ¬ IsCriticalPoint (𝓡 4) (f ∘ W.interiorIncl) (hl.lift z) := fun h =>
  hl.regular _ (hl.apply_eq z) ((W.isCriticalPoint_interiorIncl_iff hf _).1 h)

/-- The lift is a slice of every gradient-like field. -/
theorem isFlowSlice_lift (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    {V : W.Interior → EuclideanSpace ℝ (Fin 4)}
    (hV : IsGradientLike (n := 4) (f ∘ W.interiorIncl) V) :
    IsFlowSlice W.interiorOrientation V N.orientation hl.lift where
  contMDiff := hl.contMDiff_lift
  oriented e he := by
    obtain ⟨x, h3, hx, hp⟩ := id he
    set y := hl.lift x with hy
    set w : TangentBundle (collarModel 3) W.carrier :=
      tangentMap (𝓡 4) (collarModel 3) W.interiorIncl ⟨y, -V y⟩ with hw
    have hi : MDifferentiableAt (𝓡 4) (collarModel 3) W.interiorIncl y :=
      W.contMDiff_interiorIncl.mdifferentiable (by simp) y
    have hneg : differential (collarModel 3) 𝓘(ℝ, ℝ) f w.proj w.2 < 0 := by
      have hd : differential (collarModel 3) 𝓘(ℝ, ℝ) f w.proj w.2 =
          differential (𝓡 4) 𝓘(ℝ, ℝ) (f ∘ W.interiorIncl) y (-V y) :=
        (DFunLike.congr_fun (mfderiv_comp y (hf.mdifferentiableAt (by simp)) hi)
          (-V y : TangentSpace (𝓡 4) y)).symm
      rw [hd, map_neg, neg_lt_zero]
      exact hV.2.1 y (hl.not_isCriticalPoint_lift hf x)
    have hpos := hl.oriented x e w hx he rfl hneg
    have htuple : (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) ι (e i)) w :
        Fin 4 → TangentBundle (collarModel 3) W.carrier) =
        fun k => tangentMap (𝓡 4) (collarModel 3) W.interiorIncl (sliceTuple V hl.lift e k) := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Fin.snoc_last, sliceTuple_last, hx 0]
      · rw [Fin.snoc_castSucc, sliceTuple_castSucc]
        exact tangentMap_comp_at (e j)
          (W.contMDiff_interiorIncl.mdifferentiable (by simp) _)
          (hl.contMDiff_lift.mdifferentiable (by simp) _)
    rw [htuple] at hpos
    obtain ⟨q, h4, hq, hpq⟩ := hpos
    obtain rfl : ι x = q := by
      have := hq (Fin.last 3)
      simp only [sliceTuple_last, hx 0] at this
      exact (congrArg ι (hx 0)).symm.trans this
    have h4' : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    have hproj : ∀ k, (sliceTuple V hl.lift e k).proj = y := fun k => by
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [sliceTuple_last, hx 0]
      · rw [sliceTuple_castSucc]; exact congrArg hl.lift (hx j)
    refine ⟨y, h4', hproj, ?_⟩
    obtain ⟨hd, hiff⟩ := W.isOrientationPreserving_interiorIncl y
    refine (hiff _).2 ?_
    refine (iff_of_eq (congrArg _ (funext fun i => ?_))).1 hpq
    show mfderiv (𝓡 4) (collarModel 3) W.interiorIncl (sliceTuple V hl.lift e _).proj _ = _
    rw [hproj]
    rfl

end IsRegularLevel

end Canon.Bordism

end
