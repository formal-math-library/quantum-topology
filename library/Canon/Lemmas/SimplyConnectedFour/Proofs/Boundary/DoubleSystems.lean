/-
The spheres of a surgery of a manifold with boundary, seen in the double of the manifold.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.SimplyConnectedFour.Proofs.Boundary.Double
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueHomology
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueSystem
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Classes
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.SimplyConnected
import Canon.Lemmas.SimplyConnectedFour.Proofs.Surgery.Glue

/-!
# Surgery systems in a double

The spheres of a surgery on circles in a simply connected manifold with connected boundary are,
in the double of the surgered manifold, tubes inside its open copy `O`, and the complement of
their cores in `O` is simply connected.  A homeomorphism of the double with support in `O` which
makes two such families cross once gives a homeomorphism of the two manifolds fixing the boundary.

## Main results

* `SimplyConnectedFour.IsSurgerySystem.isSimplyConnected_interior_diff_double`: the complement in
  the open copy.
* `SimplyConnectedFour.exists_homeomorph_of_double`: back to the piece.
-/

open Set Function Topology
open BordismB (glue glueInl)
open HandleCalculus.Wall (CircleModel SphereModel IsSphereTube sphereCore push₂ push₂_comp H₂)
open TopManifold.SphereSurgery (CrossesOnce exists_homeomorph_of_dual_systems)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {B : BordismB.ClosedOrientedManifold 3}
  {W W' M : BordismB (BordismB.ClosedOrientedManifold.empty 3) B} {n : ℕ}

/-- The open copy of the first piece in the double. -/
def doubleInterior (M : BordismB (BordismB.ClosedOrientedManifold.empty 3) B) :
    Set (glue M M.reverse).carrier :=
  glueInl M M.reverse '' (𝓡∂ 4).interior M.carrier

/-- The open copy is open. -/
theorem isOpen_doubleInterior : IsOpen (doubleInterior M) :=
  isOpen_image_interior (BordismB.isGluing_glue M M.reverse)

/-- The core of a tube of the piece lies in the open copy. -/
theorem IsSphereTubeIn.sphereCore_subset_doubleInterior {F : SphereModel → M.carrier}
    (hF : IsSphereTubeIn M F) :
    sphereCore (W := glue M M.reverse) (glueInl M M.reverse ∘ F) ⊆ doubleInterior M := by
  rintro _ ⟨q, -, rfl⟩
  refine ⟨F q, ?_, rfl⟩
  exact ((hF.isLocalDiffeomorph q).isInteriorPoint_iff (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).1
    BoundarylessManifold.isInteriorPoint

/-- The class in the double of a core is the image of its class in the piece. -/
theorem push₂_coreMap_glueInl {F : SphereModel → M.carrier} (hF : IsSphereTubeIn M F)
    (γ : H₂ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    push₂ (hF.isSphereTube_glueInl M.reverse).coreMap γ =
      push₂ (inlMap M M.reverse) (coreClass γ hF) := by
  rw [coreClass, push₂_comp]
  rfl

/-- **The spheres of a surgery in the open copy**: what is left of it is simply connected. -/
theorem IsSurgerySystem.isSimplyConnected_interior_diff_double [SimplyConnectedSpace W.carrier]
    {U : Fin n → CircleModel → W.carrier} {G : Fin n → SphereModel → M.carrier}
    {K : W.carrier → M.carrier} (h : IsSurgerySystem W M U G K) :
    IsSimplyConnected (doubleInterior M \
      ⋃ i, sphereCore (W := glue M M.reverse) (glueInl M M.reverse ∘ G i)) := by
  have hc : IsClosed (sphereCores G) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((h.sphereTube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hi : IsEmbedding (glueInl M M.reverse) :=
    ((BordismB.continuous_glueInl M M.reverse).isClosedEmbedding
      (BordismB.injective_glueInl M M.reverse)).isEmbedding
  have hsC : IsSimplyConnected (sphereCores G)ᶜ := h.isSimplyConnected_compl_sphereCores
  obtain ⟨x, hx⟩ := hsC.isPathConnected.nonempty
  let U : TopologicalSpace.Opens M.carrier := ⟨(sphereCores G)ᶜ, hc.isOpen_compl⟩
  have : SimplyConnectedSpace U := hsC
  have hint : ∀ y : U, (𝓡∂ 4).IsInteriorPoint y ↔ (𝓡∂ 4).IsInteriorPoint (y : M.carrier) :=
    fun y => ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 4) U) y).isInteriorPoint_iff
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hne : ((𝓡∂ 4).interior U).Nonempty :=
    ((𝓡∂ 4).dense_interior (M := ↥U)).nonempty_iff.2 ⟨⟨x, hx⟩⟩
  have hS := simplyConnectedSpace_interior (𝓡∂ 4) U hne
  have heq : (Subtype.val : U → M.carrier) '' (𝓡∂ 4).interior U =
      (𝓡∂ 4).interior M.carrier \ sphereCores G := by
    ext y
    exact ⟨fun ⟨z, hz, he⟩ => he ▸ ⟨(hint z).1 hz, z.2⟩,
      fun hy => ⟨⟨y, hy.2⟩, (hint ⟨y, hy.2⟩).2 hy.1, rfl⟩⟩
  have himg : (⋃ i, sphereCore (W := glue M M.reverse) (glueInl M M.reverse ∘ G i)) =
      glueInl M M.reverse '' sphereCores G := by
    simp only [sphereCore_glueInl, sphereCores, image_iUnion]
    rfl
  rw [himg, doubleInterior]
  show IsSimplyConnected (X := M.GlueCarrier M.reverse)
    (glueInl M M.reverse '' (𝓡∂ 4).interior M.carrier \ glueInl M M.reverse '' sphereCores G)
  rw [← image_sdiff hi.injective, hi.isSimplyConnected_image, ← heq,
    IsEmbedding.subtypeVal.isSimplyConnected_image]
  exact hS

/-- Crossing once can be read in the piece. -/
private theorem crossesOnce_of_comp {α β : Type*} {j : α → β} (hj : Injective j)
    {F G : SphereModel → α} (h : CrossesOnce (j ∘ F) (j ∘ G)) : CrossesOnce F G := by
  obtain ⟨γ, U, r, hr, hγ, hU, h0, hmeet, hiff⟩ := h
  refine ⟨γ, U, r, hr, hγ, hU, h0, ?_, fun q hq => ?_⟩
  · refine (image_eq_image hj).1 ?_
    rw [image_inter hj, image_singleton, ← image_comp, ← image_comp]
    exact hmeet
  · rw [← hiff q hq, image_comp, comp_apply, hj.mem_set_image]

/-- **Back to the piece**: two families of spheres of surgeries which a homeomorphism of the
double with support in the open copy makes cross once give a homeomorphism of the surgered
manifolds fixing the boundary. -/
theorem exists_homeomorph_of_double [Nonempty B.carrier] {U : Fin n → CircleModel → W.carrier}
    {G : Fin n → SphereModel → M.carrier} {K : W.carrier → M.carrier}
    (h : IsSurgerySystem W M U G K) {U' : Fin n → CircleModel → W'.carrier}
    {G' : Fin n → SphereModel → M.carrier} {K' : W'.carrier → M.carrier}
    (h' : IsSurgerySystem W' M U' G' K')
    (φ : (glue M M.reverse).carrier ≃ₜ (glue M M.reverse).carrier)
    {C : Set (glue M M.reverse).carrier} (hC : IsCompact C) (hCO : C ⊆ doubleInterior M)
    (hφ : EqOn φ id Cᶜ)
    (hcross : ∀ i, CrossesOnce (glueInl M M.reverse ∘ G i) (φ ∘ glueInl M M.reverse ∘ G' i))
    (hcross' : ∀ i, CrossesOnce (φ ∘ glueInl M M.reverse ∘ G' i) (glueInl M M.reverse ∘ G i))
    (hoff : Pairwise fun i j => Disjoint ((glueInl M M.reverse ∘ G i) '' {q | q.2 = 0})
      ((φ ∘ glueInl M M.reverse ∘ G' j) '' {q | q.2 = 0})) :
    ∃ f : W.carrier ≃ₜ W'.carrier, ∀ b, f (W.outEnd b) = W'.outEnd b := by
  have hj := BordismB.injective_glueInl M M.reverse
  obtain ⟨ψ, hψ, -⟩ := exists_homeomorph_of_support M φ fun z hz => hφ fun hc => hz (hCO hc)
  have hcomp : ∀ E : SphereModel → M.carrier,
      φ ∘ glueInl M M.reverse ∘ E = glueInl M M.reverse ∘ ψ ∘ E :=
    fun E => funext fun q => (hψ (E q)).symm
  have hint : ∀ b, M.outEnd b ∉ glueInl M M.reverse ⁻¹' C := fun b hc => by
    obtain ⟨w, hw, he⟩ := hCO hc
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 hw
      (hj he ▸ BordismB.outEnd_mem_boundary M b)
  obtain ⟨f, -, hout, -⟩ := exists_homeomorph_of_dual_systems h h' ψ
    (C := glueInl M M.reverse ⁻¹' C)
    (hC.isClosed.preimage (BordismB.continuous_glueInl M M.reverse))
    (fun x hx => hj ((hψ x).trans (hφ hx))) (fun a => a.elim) hint
    (fun hu => hint (Classical.arbitrary B.carrier) (hu ▸ mem_univ _))
    (fun i => crossesOnce_of_comp hj (hcomp (G' i) ▸ hcross i))
    (fun i => crossesOnce_of_comp hj (hcomp (G' i) ▸ hcross' i))
    (fun i j hij => by
      have h : Disjoint ((glueInl M M.reverse ∘ G i) '' {q | q.2 = 0})
          ((φ ∘ glueInl M M.reverse ∘ G' j) '' {q | q.2 = 0}) := hoff hij
      exact (disjoint_image_iff hj).1 (h.mono (image_comp _ _ _).superset
        ((image_comp _ _ _).superset.trans
          (congrArg (· '' {q | q.2 = 0}) (hcomp (G' j))).superset)))
  exact ⟨f, hout⟩

end SimplyConnectedFour

end
