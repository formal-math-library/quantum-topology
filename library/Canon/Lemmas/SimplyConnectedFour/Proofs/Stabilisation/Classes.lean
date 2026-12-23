/-
The classes of the spheres of surgery systems and their transport.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.CharacteristicSphere
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.System

/-!
# The classes of the spheres of a surgery system

A positive diffeomorphism which is the identity on the ends carries a simultaneous surgery to one,
and the classes of the spheres to those of their images.  Two surgeries in one bordism have dual
spheres when the classes of the two families pair to the identity matrix.

## Main definitions

* `SimplyConnectedFour.coreClass`: the class of the core of a sphere tube.
* `SimplyConnectedFour.HaveDualClasses`: the classes of two families pair to the identity matrix.

## Main results

* `SimplyConnectedFour.IsSurgerySystem.map`: transport by a diffeomorphism.
* `SimplyConnectedFour.push₂_coreClass`: the classes follow.
-/

open Set Function
open HandleCalculus.Wall (CircleModel SphereModel H₂ push₂ push₂_comp)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {A B : BordismB.ClosedOrientedManifold 3} {n : ℕ} {Z W W' : BordismB A B}

/-- The core of a tube, as a map of the sphere. -/
def coreMap {G : SphereModel → W.carrier} (hG : IsSphereTubeIn W G) : C(S2, W.carrier) :=
  ⟨fun s => G (s, 0), hG.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The class of the core of a tube, for a class `γ` of the sphere. -/
def coreClass (γ : H₂ S2) {G : SphereModel → W.carrier} (hG : IsSphereTubeIn W G) :
    H₂ W.carrier :=
  push₂ (coreMap hG) γ

/-- A map carries the class of a core to that of the image. -/
theorem push₂_coreClass (γ : H₂ S2) {G : SphereModel → W.carrier} (hG : IsSphereTubeIn W G)
    {G' : SphereModel → W'.carrier} (hG' : IsSphereTubeIn W' G') (φ : C(W.carrier, W'.carrier))
    (h : ∀ s, φ (G (s, 0)) = G' (s, 0)) :
    push₂ φ (coreClass γ hG) = coreClass γ hG' := by
  rw [coreClass, push₂_comp, coreClass, show φ.comp (coreMap hG) = coreMap hG' from
    ContinuousMap.ext h]

/-- The classes of two families of sphere tubes pair to the identity matrix under `Q`. -/
def HaveDualClasses (Q : LinearMap.BilinForm ℤ (H₂ W.carrier)) (γ : H₂ S2)
    {G G' : Fin n → SphereModel → W.carrier} (hG : ∀ i, IsSphereTubeIn W (G i))
    (hG' : ∀ i, IsSphereTubeIn W (G' i)) : Prop :=
  ∀ i j, Q (coreClass γ (hG i)) (coreClass γ (hG' j)) = if i = j then 1 else 0

/-- **A surgery system is carried along** by a positive diffeomorphism which fixes the ends. -/
theorem IsSurgerySystem.map {U : Fin n → CircleModel → Z.carrier}
    {G : Fin n → SphereModel → W.carrier} {K : Z.carrier → W.carrier}
    (h : IsSurgerySystem Z W U G K) (φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier)
    (hφ : W.orientation.Preserves W'.orientation φ) (hin : ∀ a, φ (W.inEnd a) = W'.inEnd a)
    (hout : ∀ b, φ (W.outEnd b) = W'.outEnd b) :
    IsSurgerySystem Z W' U (fun i => φ ∘ G i) (φ ∘ K) where
  circleTube := h.circleTube
  sphereTube i := (h.sphereTube i).comp (fun q => φ.isLocalDiffeomorph _) (fun q => hφ _)
    φ.injective.injOn
  disjoint_circles := h.disjoint_circles
  disjoint_spheres i j hij := by
    show Disjoint (range (φ ∘ G i)) (range (φ ∘ G j))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff φ.injective).2 (h.disjoint_spheres hij)
  isLocalDiffeomorphAt x hx :=
    IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorphAt x hx) (φ.isLocalDiffeomorph _)
  preservesAt x hx := Manifold.Orientation.PreservesAt.comp (hφ _) (h.preservesAt x hx)
    (φ.contMDiff.mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorphAt x hx).contMDiffAt.mdifferentiableAt (by simp))
  injOn := φ.injective.comp_injOn h.injOn
  image_eq := by
    rw [image_comp, h.image_eq, image_compl_eq (f := ⇑φ) φ.bijective]
    simp only [sphereCores, image_iUnion, ← range_comp]
    rfl
  map_tube i a ha θ := congrArg φ (h.map_tube i a ha θ)
  map_inEnd a := by
    show φ (K (Z.inEnd a)) = _
    rw [h.map_inEnd, hin]
  map_outEnd b := by
    show φ (K (Z.outEnd b)) = _
    rw [h.map_outEnd, hout]

end SimplyConnectedFour

end
