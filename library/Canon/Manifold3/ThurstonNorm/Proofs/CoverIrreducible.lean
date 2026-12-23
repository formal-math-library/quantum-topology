/-
Manifolds covered by the product of a simply connected open surface and the line are irreducible.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold3.FreeBallMap
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.MappingTorusFibre
import Canon.Manifold3.Irreducible
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.InteriorCharts
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane

/-!
# Irreducibility from a product cover

Let a simply connected covering space of a Hausdorff space be the product of a non-compact simply
connected surface, boundary allowed, and the line.  A bicollared sphere lifts to the interior of
the product, which is a copy of three-space, and bounds a ball there.  By Brouwer's theorem no
deck transformation carries the ball into itself, so the ball projects injectively.

## Main results

* `Manifold3.isIrreducible_of_homeomorph_prod`
-/

open Set Metric Topology

noncomputable section

namespace Manifold3

variable {N X K : Type*} [TopologicalSpace N] [T2Space N] [TopologicalSpace X]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [TopologicalSpace K]
  [SimplyConnectedSpace K] [NoncompactSpace K]

/-- **A space covered by the product of an open or bordered simply connected surface and the line
is irreducible.** -/
theorem isIrreducible_of_homeomorph_prod {p : X → N} (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hK : Canon.IsTopologicalManifoldWithBoundary 2 K)
    (e : X ≃ₜ K × ℝ) : IsIrreducible N := by
  intro c hc
  have := hK.t2Space
  have := hK.secondCountable
  have : T2Space X := e.symm.t2Space
  have : NoncompactSpace X := not_compactSpace_iff.1 fun h => by
    have : CompactSpace (K × ℝ) := e.compactSpace
    exact not_compactSpace_iff.2 ‹NoncompactSpace K›
      (isCompact_univ_iff.1 (by simpa using (isCompact_univ (X := K × ℝ)).image continuous_fst))
  -- the interior of the cover is three-space
  have := hK.simplyConnectedSpace_manifoldInterior
  have hV : Canon.HasPlaneCharts (Canon.manifoldInterior 2 K) :=
    Canon.hasPlaneCharts_of_manifoldInterior_eq_univ
      (Canon.manifoldInterior_coe_eq_univ Canon.isOpen_manifoldInterior subset_rfl)
  have := hK.locallyCompactSpace
  have : LocallyCompactSpace (Canon.manifoldInterior 2 K) :=
    Canon.isOpen_manifoldInterior.locallyCompactSpace
  obtain ⟨η⟩ := hV.nonempty_homeomorph_complex fun h => by
    have hI := (isCompact_iff_compactSpace.2 h).isClosed.closure_eq.symm.trans
      hK.dense_manifoldInterior.closure_eq
    exact not_compactSpace_iff.2 ‹NoncompactSpace K›
      (isCompact_univ_iff.1 (hI ▸ isCompact_iff_compactSpace.2 h))
  let E : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  let j : EuclideanSpace ℝ (Fin 3) → X := fun v => e.symm ((η (E v).1 : K), (E v).2)
  have hj : IsOpenEmbedding j := e.symm.isOpenEmbedding.comp
    (((Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.comp η.isOpenEmbedding).prodMap
      IsOpenEmbedding.id).comp E.toHomeomorph.isOpenEmbedding)
  -- lift the collar
  have := simplyConnectedSpace_sphere_prod_real
  have := locallyPathConnectedSpace_sphere_prod_real
  let a₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
    (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
  obtain ⟨e₀, he₀⟩ := hps (c a₀)
  obtain ⟨c', ⟨-, hc'⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨c, hc.continuous⟩ a₀ e₀ he₀
  have hc'p : ∀ a, p (c' a) = c a := fun a => congrFun hc' a
  have hc'e : IsOpenEmbedding c' :=
    hp.isLocalHomeomorph.isOpenEmbedding_of_comp (by rw [show p ∘ c' = c from hc']; exact hc)
      c'.continuous
  have hint : ∀ a, (e (c' a)).1 ∈ Canon.manifoldInterior 2 K := fun a => by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := ⟨a⟩
    let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    have hd := e.isOpenEmbedding.comp hc'e
    have h3 : e (c' a) ∈ Canon.manifoldInterior (2 + 1) (K × ℝ) :=
      ⟨(hd.toOpenPartialHomeomorph _).symm.trans
        (((chartAt (EuclideanSpace ℝ (Fin 2)) a.1).prod (OpenPartialHomeomorph.refl ℝ)).trans
          L.toHomeomorph.toOpenPartialHomeomorph), by
        have := hd.toOpenPartialHomeomorph_left_inv (x := a)
        simp only [Function.comp_apply] at this
        simp [this]⟩
    exact not_not.1 fun h => (hK.mem_manifoldBoundary_prod_real_iff.2 h) h3
  let c'' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun a => E.symm (η.symm ⟨_, hint a⟩, (e (c' a)).2)
  have hjc : j ∘ c'' = c' := funext fun a => by simp [j, c'']
  obtain ⟨f₀, hf₀, hf₀o, hf₀S⟩ :=
    exists_ball_of_bicollar_euclidean (IsOpenEmbedding.of_comp c'' hj (hjc ▸ hc'e))
  -- the ball projects injectively
  let f := j ∘ f₀
  have hf : IsEmbedding f := hj.isEmbedding.comp hf₀
  have hfo : IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) := by
    rw [image_comp]
    exact hj.isOpenMap _ hf₀o
  have hfS : f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c' (s, 0) := by
    rw [image_comp, hf₀S, ← range_comp]
    exact congrArg range (funext fun s => congrFun hjc (s, 0))
  have hinj : Function.Injective (p ∘ f) := by
    intro x y hxy
    obtain ⟨d, hd, hdxy⟩ := hp.exists_homeomorph_of_simplyConnected hp (f x) (f y) hxy
    have hdp : ∀ z, p (d z) = p z := fun z => congrFun hd z
    by_cases hfix : ∃ z, d z = z
    · obtain ⟨z, hz⟩ := hfix
      have hid := hp.eq_of_comp_eq d.continuous continuous_id hd z hz
      exact hf.injective ((congrFun hid (f x)).symm.trans hdxy)
    push Not at hfix
    refine absurd ⟨f x, mem_range_self x, hdxy⟩ (disjoint_left.1
      (disjoint_range_image_of_homeomorph hf hfo d ?_ ?_ ?_ ?_) (mem_range_self y))
    · rw [disjoint_left, hfS]
      rintro _ ⟨b, rfl⟩ ⟨_, ⟨a, rfl⟩, hab⟩
      have h2 : c (b, 0) = c (a, 0) := (hc'p _).symm.trans
        (((congrArg p hab).symm.trans (hdp _)).trans (hc'p _))
      obtain rfl : b = a := (Prod.ext_iff.1 (hc.injective h2)).1
      exact hfix _ hab
    · intro huniv
      refine noncompact_univ X ?_
      have hr := isCompact_range hf.continuous
      rw [← (subset_univ (range f ∪ d '' range f)).antisymm (huniv ▸
        union_subset_union (image_subset_range _ _) (image_mono (image_subset_range _ _)))]
      exact hr.union (hr.image d.continuous)
    · exact not_image_subset_of_forall_ne hf d.continuous hfix
    · intro hsub
      refine not_image_subset_of_forall_ne hf d.symm.continuous
        (fun z hz => hfix z ?_) ((image_mono hsub).trans_eq (d.symm_image_image _))
      exact (congrArg d hz).symm.trans (d.apply_symm_apply z)
  refine ⟨p ∘ f, ((hp.continuous.comp hf.continuous).isClosedEmbedding hinj).isEmbedding, ?_, ?_⟩
  · rw [image_comp]
    exact hp.isLocalHomeomorph.isOpenMap _ hfo
  · rw [image_comp, hfS, ← range_comp]
    exact congrArg range (funext fun s => hc'p (s, 0))

end Manifold3

end
