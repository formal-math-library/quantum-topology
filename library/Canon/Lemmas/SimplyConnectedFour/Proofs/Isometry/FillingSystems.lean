/-
Surgery systems of fillings of the three-sphere, read in their capped stabilisations.
-/
import Canon.Bridge.Proofs.Manifold.HomologySphereDegrees
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.SimplyConnectedFour.Proofs.Boundary.Double
import Canon.Lemmas.SimplyConnectedFour.Proofs.Forms.Unimodular
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.PlacedSystems
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.CircleSurgery
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueHomology
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueSystem
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.InteriorMove
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.SystemUnique
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.SimplyConnected

/-!
# Surgery systems of capped fillings

A filling of the three-sphere with a cap becomes a closed four-manifold.  Circle tubes placed in a
ball of the filling give a surgery of the filling whose capped result is the placed stabilisation,
with the classes of the new spheres and of the complement of the circles followed into it.

## Main results

* `SimplyConnectedFour.bijective_push₂_inlMap`: a filling and its capped manifold.
* `SimplyConnectedFour.exists_fillingSystem`: the placed systems of fillings.
-/

open Set Function Topology Metric Manifold
open HandleCalculus HandleCalculus.Wall
open AlgebraicTopology
open BordismB (IsStabilisation glue glueInl glueInr)
open scoped Manifold ContDiff

noncomputable section

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The empty three-manifold. -/
private abbrev E3 : BordismB.ClosedOrientedManifold 3 := BordismB.ClosedOrientedManifold.empty 3

/-- The three-sphere as a closed oriented manifold. -/
private abbrev B3 : BordismB.ClosedOrientedManifold 3 := BordismB.ClosedOrientedManifold.sphere 3

namespace SimplyConnectedFour

/-- The three-sphere is an integral homology sphere, as an end of bordisms. -/
theorem isIntegralHomologySphere_end : Manifold3.IsIntegralHomologySphere (𝓡 3) B3.carrier :=
  HomologySphere.isIntegralHomologySphere_unitSphere

/-- The three-sphere is connected, as an end of bordisms. -/
theorem connectedSpace_end : ConnectedSpace B3.carrier :=
  isIntegralHomologySphere_end.2.2.2.2.1

/-- **A cap without second homology** leaves the second homology of a filling unchanged. -/
theorem bijective_push₂_inlMap (X : BordismB E3 B3) (D : BordismB B3 E3)
    [Subsingleton (H₂ D.carrier)] : Bijective (push₂ (inlMap X D)) := by
  have := connectedSpace_end
  have h2 := Forms.subsingleton_H₂_of_homologySphere isIntegralHomologySphere_end B3.orientation
  have hb := bijective_glue X D isIntegralHomologySphere_end.2.2.2.2.2 h2
  refine ⟨fun x y e => congrArg Prod.fst (hb.1 (a₁ := (x, 0)) (a₂ := (y, 0)) (by simpa using e)),
    fun z => ?_⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := hb.2 z
  exact ⟨x, by simp [Subsingleton.elim y 0]⟩

/-- A map carries the class of a core to that of the image, between bordisms of any ends. -/
theorem push₂_coreClass_image {A B A' B' : BordismB.ClosedOrientedManifold 3}
    {W : BordismB A B} {W' : BordismB A' B'} (γ : H₂ S2) {G : SphereModel → W.carrier}
    (hG : IsSphereTubeIn W G) {G' : SphereModel → W'.carrier} (hG' : IsSphereTubeIn W' G')
    (f : C(W.carrier, W'.carrier)) (h : ∀ s, f (G (s, 0)) = G' (s, 0)) :
    push₂ f (coreClass γ hG) = coreClass γ hG' := by
  rw [coreClass, push₂_comp, coreClass, show f.comp (coreMap hG) = coreMap hG' from
    ContinuousMap.ext h]

/-- A ball of the first piece is a ball of a gluing. -/
theorem isBall_glueInl_comp {A L C : BordismB.ClosedOrientedManifold 3} {X : BordismB A L}
    (Y : BordismB L C) {i : EuclideanSpace ℝ (Fin 4) → X.carrier} (hi : X.IsBall i) :
    (glue X Y).IsBall (glueInl X Y ∘ i) := by
  have hn := fun v => notMem_outSeam_of_isInteriorPoint (hi.isInteriorPoint v)
  exact ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hi.1 v)
      (BordismB.isLocalDiffeomorphAt_glueInl X Y _ (hn v)),
    (BordismB.injective_glueInl X Y).comp hi.2.1,
    fun v => Manifold.Orientation.PreservesAt.comp (BordismB.preservesAt_glueInl X Y _ (hn v))
      (hi.2.2 v)
      ((BordismB.isLocalDiffeomorphAt_glueInl X Y _ (hn v)).contMDiffAt.mdifferentiableAt (by simp))
      ((hi.1 v).contMDiffAt.mdifferentiableAt (by simp))⟩

/-- **Placed systems of a filling.**  The filling is surgered on circle tubes in a given ball; its
capped result is the stabilisation, whose second homology is that of the capped filling, read on
the complement of the circles, and the planes of the spheres, whose halves a diffeomorphism
exchanges. -/
theorem exists_fillingSystem {γ : H₂ S2} (hγ : ∀ y, ∃ k : ℤ, y = k • γ) {X : BordismB E3 B3}
    [SimplyConnectedSpace X.carrier] (D : BordismB B3 E3) [SimplyConnectedSpace D.carrier]
    {Q₀ : LinearMap.BilinForm ℤ (H₂ (glue X D).carrier)}
    (hQ₀ : IsHomologyIntersectionForm (glue X D).orientation Q₀)
    {i : EuclideanSpace ℝ (Fin 4) → X.carrier} (hi : X.IsBall i) (n : ℕ) :
    ∃ (M : BordismB E3 B3) (_ : SimplyConnectedSpace M.carrier)
      (U : Fin n → CircleModel → X.carrier) (G : Fin n → SphereModel → M.carrier)
      (K : X.carrier → M.carrier) (h : IsSurgerySystem X M U G K) (W : ClosedFour)
      (ψ : (glue M D).carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier) (C : Set X.carrier)
      (Q : LinearMap.BilinForm ℤ (H₂ W.carrier))
      (E : H₂ W.carrier ≃+ H₂ (glue X D).carrier × (Fin n → ℤ) × (Fin n → ℤ))
      (σ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier),
      (glue M D).orientation.Preserves W.orientation ψ ∧ IsStabilisation n (glue X D) W ∧
      C ⊆ i '' ball 0 1 ∧ (∀ j, range (U j) ⊆ C) ∧
      IsHomologyIntersectionForm W.orientation Q ∧
      (∀ z z', Q z z' = Q₀ (E z).1 (E z').1 +
        ∑ j, ((E z).2.1 j * (E z').2.2 j + (E z).2.2 j * (E z').2.1 j)) ∧
      (∀ j, E (push₂ ((⟨ψ, ψ.continuous⟩ : C((glue M D).carrier, W.carrier)).comp (inlMap M D))
        (coreClass γ (h.sphereTube j))) = (0, 0, Pi.single j 1)) ∧
      (∀ k : C(↥Cᶜ, M.carrier), (∀ x, k x = K x) → ∀ z,
        E (push₂ ((⟨ψ, ψ.continuous⟩ : C((glue M D).carrier, W.carrier)).comp (inlMap M D))
          (push₂ k z)) =
        (push₂ (inlMap X D)
          (push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Cᶜ, X.carrier)) z), 0, 0)) ∧
      W.orientation.Preserves W.orientation σ ∧
      ∀ z, E (push₂ (⟨σ, σ.continuous⟩ : C(W.carrier, W.carrier)) z) =
        ((E z).1, (E z).2.2, (E z).2.1) := by
  have := connectedSpace_end
  have : SimplyConnectedSpace (glue X D).carrier := simplyConnectedSpace_glue X D
  obtain ⟨W, U, G, K, hK, C, Q, E, σ, hW, hC, hCb, hUC, hQ, hform, hEa, hEk, hσ, hEσ⟩ :=
    exists_placedSystem hγ hQ₀ (isBall_glueInl_comp D hi) n
  -- the tubes come from the filling
  have hmem : ∀ j p, ∃ x ∈ i '' ball 0 1, glueInl X D x = U j p := fun j p => by
    obtain ⟨v, hv, he⟩ := hCb (hUC j (mem_range_self p))
    exact ⟨i v, mem_image_of_mem i hv, he⟩
  choose U₀ hU₀b hU₀ using hmem
  have hn : ∀ j p, U₀ j p ∉ X.outCollar '' {q | q.1.1 0 = 0} := fun j p => by
    obtain ⟨v, -, hv⟩ := hU₀b j p
    exact hv ▸ notMem_outSeam_of_isInteriorPoint (hi.isInteriorPoint v)
  have hUU : ∀ j, glueInl X D ∘ U₀ j = U j := fun j => funext (hU₀ j)
  have hT : ∀ j, IsCircleTubeIn X (U₀ j) := fun j => by
    have hd : IsLocalDiffeomorph _ (𝓡∂ 4) ∞ (U₀ j) := fun p =>
      Manifold.isLocalDiffeomorphAt_of_comp_left (BordismB.injective_glueInl X D)
        (BordismB.isLocalDiffeomorphAt_glueInl X D _ (hn j p))
        (by rw [hUU j]; exact (hK.circleTube j).isLocalDiffeomorph p)
    refine ⟨hd, fun p q e => (hK.circleTube j).injective
      ((hU₀ j p).symm.trans ((congrArg (glueInl X D) e).trans (hU₀ j q))), fun p => ?_⟩
    refine Manifold.Orientation.PreservesAt.of_comp_left
      (BordismB.preservesAt_glueInl X D _ (hn j p))
      (by rw [hUU j]; exact (hK.circleTube j).preserves p)
      ((BordismB.isLocalDiffeomorphAt_glueInl X D _ (hn j p)).contMDiffAt.mdifferentiableAt
        (by simp))
      ((hd p).contMDiffAt.mdifferentiableAt (by simp))
  have hdis : Pairwise fun a b => Disjoint (range (U₀ a)) (range (U₀ b)) := fun a b hab =>
    disjoint_left.2 (by
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact disjoint_left.1 (hK.disjoint_circles hab) (mem_range_self p)
        ⟨q, (hU₀ b q).symm.trans ((congrArg (glueInl X D) hq).trans (hU₀ a p))⟩)
  -- the surgery of the filling and the capped result
  obtain ⟨M, G₀, K₀, h⟩ := exists_isSurgerySystem hT hdis
  have hM := h.simplyConnectedSpace
  obtain ⟨Φ, K₁, hΦ, h₁, hK₁, -⟩ :=
    h.exists_glue_left (BordismB.isGluing_glue X D) (BordismB.isGluing_glue M D)
  have h₂ : IsSurgerySystem (glue X D) (glue M D) U _ K₁ := (funext hUU : _ = U) ▸ h₁
  obtain ⟨ψ, hψ, -, -, hψG, hψK⟩ := h₂.exists_diffeomorph_target hK
  let J : C(M.carrier, W.carrier) :=
    (⟨ψ, ψ.continuous⟩ : C((glue M D).carrier, W.carrier)).comp (inlMap M D)
  let Φc : C(M.carrier, M.carrier) := ⟨Φ, Φ.continuous⟩
  have hJ : push₂ J = push₂ (J.comp Φc) := push₂_congr (by
    have h' := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl J) hΦ
    rw [ContinuousMap.comp_id] at h'
    exact h'.symm)
  refine ⟨M, hM, U₀, G₀, K₀, h, W, ψ, glueInl X D ⁻¹' C, Q, E, σ, hψ, hW, fun x hx => ?_,
    fun j => ?_, hQ, hform, fun j => ?_, fun k hk z => ?_, hσ, hEσ⟩
  · obtain ⟨v, hv, he⟩ := hCb hx
    exact ⟨v, hv, BordismB.injective_glueInl X D he⟩
  · rintro _ ⟨p, rfl⟩
    show glueInl X D (U₀ j p) ∈ C
    rw [hU₀]
    exact hUC j (mem_range_self p)
  · show E (push₂ J (coreClass γ (h.sphereTube j))) = _
    rw [hJ, push₂_coreClass_image γ (h.sphereTube j) (hK.sphereTube j) (J.comp Φc)
      fun s => hψG j (s, 0)]
    exact hEa j
  · have hcores : ∀ x ∈ circleCores U, x ∈ C := fun x hx => by
      obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hx
      exact hUC j (mem_range_self _)
    let Kc : C(↥Cᶜ, W.carrier) := ⟨fun x => K x,
      continuousOn_iff_continuous_domRestrict.1 fun x hx =>
        (hK.isLocalDiffeomorphAt x fun hc => hx (hcores x hc)).contMDiffAt.continuousAt
          |>.continuousWithinAt⟩
    let ι : C(↥(glueInl X D ⁻¹' C)ᶜ, ↥Cᶜ) :=
      ⟨fun x => ⟨glueInl X D x, x.2⟩,
        ((BordismB.continuous_glueInl X D).comp continuous_subtype_val).subtype_mk _⟩
    show E (push₂ J (push₂ k z)) = _
    rw [hJ, push₂_comp, show (J.comp Φc).comp k = Kc.comp ι from ContinuousMap.ext fun x => by
      show ψ (glueInl M D (Φ (k x))) = K (glueInl X D x)
      rw [hk, ← hK₁]
      exact hψK _ fun hc => x.2 (hcores _ hc), ← push₂_comp, hEk Kc fun _ => rfl, push₂_comp,
      push₂_comp]
    rfl

end SimplyConnectedFour

end
