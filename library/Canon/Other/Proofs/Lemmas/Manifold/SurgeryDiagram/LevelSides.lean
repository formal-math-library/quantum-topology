import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelCollar
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideHeight
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SidesFlow
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SphereSide
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurgeredSide

/-!
# The sides of a regular level in the sphere

If a regular function on space is negative only on a bounded set, this set is a side of its zero
set in the sphere, and the rest, with infinity, is the other side. Curves of a maximal cut system
which bound singular discs where the function is not negative are the middle rims of slabs that
cut the other side into a ball.

## Main results

* `Canon.RegularFunction.LevelCollar.isSideCollar_sphere`: the sides;
* `Canon.RegularFunction.LevelCollar.exists_slabs_low`,
  `Canon.RegularFunction.LevelCollar.exists_slabs_high`: slabs in the two closed sides.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.RegularFunction.LevelCollar

open SurgeryDiagram (sphereCollar middle)

variable {f : RegularFunction} (C : f.LevelCollar)

/-- Where the function is negative, if bounded, is a side in the sphere. -/
theorem isSideCollar_sphere (hb : Bornology.IsBounded f.lowSide) :
    IsSideCollar (sphereCollar C.layerCollar) (toSphereThree '' f.lowSide) where
  isLocalDiffeomorph z :=
    (C.isLocalDiffeomorph z).comp _ _ (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  injective := toSphereThree_injective.comp C.injective
  mem_iff p t := toSphereThree_injective.mem_set_image.trans (C.neg_iff p t)
  isOpen := isOpenEmbedding_toSphereThree.isOpenMap _ f.isOpen_lowSide
  frontier_eq := by
    have hK : IsCompact (closure f.lowSide) := hb.isCompact_closure
    have hcl : closure (toSphereThree '' f.lowSide) = toSphereThree '' closure f.lowSide :=
      Subset.antisymm (closure_minimal (image_mono subset_closure)
        (hK.image continuous_toSphereThree).isClosed)
        (image_closure_subset_closure_image continuous_toSphereThree)
    rw [(isOpenEmbedding_toSphereThree.isOpenMap _ f.isOpen_lowSide).frontier_eq, hcl,
      ← image_sdiff toSphereThree_injective, ← f.isOpen_lowSide.frontier_eq,
      C.isSideCollar.frontier_eq, ← image_comp]
    rfl

/-- The other side contains the collar at non-negative times. -/
theorem sphereCollar_mem_high_iff (p : f.ZeroSet) (t : ℝ) :
    toSphereThree (C.layerCollar.toFun (p, t)) ∈ (toSphereThree '' f.lowSide)ᶜ ↔ 0 ≤ t := by
  rw [mem_compl_iff, toSphereThree_injective.mem_set_image, ← not_lt]
  exact not_congr (C.neg_iff p t)

/-- The other side less the surface is open. -/
theorem isOpen_high_sdiff_middle (hb : Bornology.IsBounded f.lowSide) :
    IsOpen ((toSphereThree '' f.lowSide)ᶜ \ middle C.layerCollar) := by
  have h := C.isSideCollar_sphere hb
  convert (isClosed_closure (s := toSphereThree '' f.lowSide)).isOpen_compl using 1
  rw [sdiff_eq, ← compl_union, closure_eq_self_union_frontier, h.frontier_eq]
  congr 2
  ext x
  simp [middle, sphereCollar, eq_comm]

/-- A maximal cut system whose curves bound singular discs where the function is not negative
gives slabs cutting the other side into a ball. -/
theorem exists_slabs_high [CompactSpace f.ZeroSet] [ConnectedSpace f.ZeroSet]
    (hb : Bornology.IsBounded f.lowSide) (o : ManifoldOrientation (𝓡 2) f.ZeroSet) {g : ℕ}
    (x : CutVertex g f.ZeroSet)
    (hd : ∀ i, ∃ D : ℂ → EuclideanSpace ℝ (Fin 3), Continuous D ∧ (∀ z, 0 ≤ f.toFun (D z)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = incl (x.curve i t)) :
    ∃ e : Fin g → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → SphereThree,
      SlabsInBody e (toSphereThree '' f.lowSide)ᶜ (middle C.layerCollar) ∧
      (∀ i, e i '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (w.2 : ℝ) = 0} =
        (fun p => sphereCollar C.layerCollar (p, 0)) '' (x.curve i).range) ∧
      IsPreconnected (slabComplement e (toSphereThree '' f.lowSide)ᶜ) ∧
      ∀ z ∈ slabComplement e (toSphereThree '' f.lowSide)ᶜ,
        Nonempty (connectedComponentIn (slabComplement e (toSphereThree '' f.lowSide)ᶜ) z ≃ₜ
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have h := C.isSideCollar_sphere hb
  let S : ClosedOrientedManifold 2 := { carrier := f.ZeroSet, orientation := o }
  have : ConnectedSpace S.carrier := ‹ConnectedSpace f.ZeroSet›
  have hcl : closure (closure (toSphereThree '' f.lowSide))ᶜ = (toSphereThree '' f.lowSide)ᶜ :=
    IsSideCollar.closure_compl_closure (N := orientedSphereThree) h
  obtain ⟨e, he, hrim, hpre, hball⟩ := IsSideCollar.exists_slabs_sphere
    (S := S) h.turn x fun i => by
    obtain ⟨D, hD, hpos, hrimD⟩ := hd i
    refine ⟨toSphereThree ∘ D, (continuous_toSphereThree.comp hD).continuousOn, fun z _ => ?_,
      fun t => ?_⟩
    · rw [hcl, comp_apply, mem_compl_iff, toSphereThree_injective.mem_set_image]
      exact (hpos z).not_gt
    · simp [sphereCollar, layerCollar, C.apply_zero, hrimD]
  rw [hcl] at he hpre hball
  simp only [neg_zero] at he hrim
  exact ⟨e, he, hrim, hpre, hball⟩

/-- The closed side is the side with the surface. -/
theorem closure_image_lowSide (hb : Bornology.IsBounded f.lowSide) :
    closure (toSphereThree '' f.lowSide) =
      (toSphereThree '' f.lowSide)ᶜᶜ ∪ middle C.layerCollar := by
  rw [compl_compl, closure_eq_self_union_frontier, (C.isSideCollar_sphere hb).frontier_eq]
  congr 1
  ext x
  simp [middle, sphereCollar, eq_comm]

/-- A maximal cut system whose curves bound singular discs where the function is not positive
gives slabs cutting the closed side into a ball. -/
theorem exists_slabs_low [CompactSpace f.ZeroSet] [ConnectedSpace f.ZeroSet]
    (hb : Bornology.IsBounded f.lowSide) (o : ManifoldOrientation (𝓡 2) f.ZeroSet) {g : ℕ}
    (x : CutVertex g f.ZeroSet)
    (hd : ∀ i, ∃ D : ℂ → EuclideanSpace ℝ (Fin 3), ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, D z ∈ closure f.lowSide) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = incl (x.curve i t)) :
    ∃ e : Fin g → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → SphereThree,
      SlabsInBody e ((toSphereThree '' f.lowSide)ᶜᶜ ∪ middle C.layerCollar)
          (middle C.layerCollar) ∧
      (∀ i, e i '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (w.2 : ℝ) = 0} =
        (fun p => sphereCollar C.layerCollar (p, 0)) '' (x.curve i).range) ∧
      ∀ z ∈ slabComplement e ((toSphereThree '' f.lowSide)ᶜᶜ ∪ middle C.layerCollar),
        Nonempty (connectedComponentIn
            (slabComplement e ((toSphereThree '' f.lowSide)ᶜᶜ ∪ middle C.layerCollar)) z ≃ₜ
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let S : ClosedOrientedManifold 2 := { carrier := f.ZeroSet, orientation := o }
  have : ConnectedSpace S.carrier := ‹ConnectedSpace f.ZeroSet›
  obtain ⟨e, he, hrim, -, hball⟩ := IsSideCollar.exists_slabs_sphere (S := S)
    (C.isSideCollar_sphere hb) x fun i => by
      obtain ⟨D, hD, hmem, hrimD⟩ := hd i
      exact ⟨toSphereThree ∘ D, continuous_toSphereThree.comp_continuousOn hD,
        fun z hz => image_closure_subset_closure_image continuous_toSphereThree
          (mem_image_of_mem toSphereThree (hmem z hz)),
        fun t => by simp [sphereCollar, layerCollar, C.apply_zero, hrimD]⟩
  rw [C.closure_image_lowSide hb] at he hball
  exact ⟨e, he, hrim, hball⟩

end Canon.RegularFunction.LevelCollar
