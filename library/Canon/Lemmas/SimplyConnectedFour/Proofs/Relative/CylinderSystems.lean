/-
Surgery of a collar read in a filling.
-/
import Canon.Lemmas.Bordism.CylinderUnit
import Canon.Lemmas.SimplyConnectedFour.Proofs.Boundary.Double
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.DualSystem
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.PieceSimplyConnected

/-!
# Surgery of a collar read in a filling

A surgery of the cylinder over an end which passes through a three-sphere is, in a simply
connected filling of the end, a surgery to `(W ∪ P₁) ∪ P₂`.  The classes of its spheres come from
`P₁` and `P₂` alone, and on good tubes they have duals which are those of a second surgery.

## Main results

* `SimplyConnectedFour.connectedSpace_glue`: gluings of connected pieces.
* `SimplyConnectedFour.exists_systems_through_sphere`: the two surgeries.
-/

open Set Function Canon
open BordismB (IsGluing glue glueInl glueInr isGluing_glue)
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)
/-- The empty three-manifold. -/
private abbrev E3 : BordismB.ClosedOrientedManifold 3 :=
  BordismB.ClosedOrientedManifold.empty 3
/-- The three-sphere as an end. -/
private abbrev B3 : BordismB.ClosedOrientedManifold 3 :=
  BordismB.ClosedOrientedManifold.sphere 3

/-- A gluing of two connected pieces along a nonempty end is connected. -/
theorem connectedSpace_glue {m : ℕ} {A L C : BordismB.ClosedOrientedManifold m}
    (X : BordismB A L) (Y : BordismB L C) [ConnectedSpace X.carrier] [ConnectedSpace Y.carrier]
    [Nonempty L.carrier] : ConnectedSpace (glue X Y).carrier := by
  obtain ⟨y⟩ := ‹Nonempty L.carrier›
  have h := isGluing_glue X Y
  rw [connectedSpace_iff_univ, ← h.range_union]
  exact (isConnected_range h.continuous_left).union ⟨_, ⟨_, rfl⟩, ⟨_, (h.seam y).symm⟩⟩
    (isConnected_range h.continuous_right)

/-- The three-sphere is simply connected. -/
theorem simplyConnectedSpace_sphereThree : SimplyConnectedSpace (B3).carrier :=
  EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)

/-- An interior point is off the incoming seam. -/
theorem notMem_inSeam_of_isInteriorPoint {m : ℕ} {A B : BordismB.ClosedOrientedManifold m}
    {W : BordismB A B} {w : W.carrier} (hw : (𝓡∂ (m + 1)).IsInteriorPoint w) :
    w ∉ W.inCollar '' {p | p.1.1 0 = 0} := fun h =>
  ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hw
    (show w ∈ (𝓡∂ (m + 1)).boundary W.carrier from W.boundary_eq ▸ Or.inl h)

variable {N : BordismB.ClosedOrientedManifold 3}

/-- The surgery of the cylinder read in a filling, with its dual surgery. -/
theorem exists_systems_glue_right [ConnectedSpace N.carrier] {W : BordismB E3 N}
    [SimplyConnectedSpace W.carrier] {k : ℕ}
    {Pc : BordismB N N} {U : Fin k → CircleModel → (BordismB.cylinder N).carrier}
    {G : Fin k → SphereModel → Pc.carrier} {K : (BordismB.cylinder N).carrier → Pc.carrier}
    (hS : IsSurgerySystem (BordismB.cylinder N) Pc U G K)
    (hgood : ∀ {Z : ClosedFour} {O : Set Z.carrier}
      (g : (BordismB.cylinder N).carrier → Z.carrier), IsOpen O →
      (∀ x, (𝓡∂ 4).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g x ∧
        (BordismB.cylinder N).orientation.PreservesAt Z.orientation g x ∧ g x ∈ O) →
      InjOn g {x | (𝓡∂ 4).IsInteriorPoint x} →
      ∀ (u : singularHomology 1 ↥(framesOn Z.orientation O) →+ ZMod 2),
        HandleCalculus.Wall.IsTurnOdd u →
      ∀ (j : Fin k) (hT : IsCircleTube Z (g ∘ U j)) (hTO : ∀ θ, g (U j (0, θ)) ∈ O),
        u (closedCurveClass (hT.frameLoop (B := O) hTO)) = 1) :
    SimplyConnectedSpace (glue W Pc).carrier ∧
    ∃ (U₁ : Fin k → CircleModel → W.carrier) (G₁ : Fin k → SphereModel → (glue W Pc).carrier)
      (K₁ : W.carrier → (glue W Pc).carrier) (U₂ : Fin k → CircleModel → W.carrier)
      (G₂ : Fin k → SphereModel → (glue W Pc).carrier) (K₂ : W.carrier → (glue W Pc).carrier)
      (h₁ : IsSurgerySystem W (glue W Pc) U₁ G₁ K₁) (h₂ : IsSurgerySystem W (glue W Pc) U₂ G₂ K₂),
      (∀ γ i, coreClass γ (h₁.sphereTube i) =
        push₂ (inrMap W Pc) (coreClass γ (hS.sphereTube i))) ∧
      ∀ (C : BordismB N E3) [SimplyConnectedSpace (glue (glue W Pc) C).carrier]
        (Q : LinearMap.BilinForm ℤ (H₂ (glue (glue W Pc) C).carrier)),
        Manifold.IsHomologyIntersectionForm (glue (glue W Pc) C).orientation Q →
        ∀ γ : H₂ S2, (∀ y, ∃ m : ℤ, y = m • γ) →
        ∀ i l, Q (push₂ (inlMap _ C) (coreClass γ (h₁.sphereTube i)))
          (push₂ (inlMap _ C) (coreClass γ (h₂.sphereTube l))) = if i = l then 1 else 0 := by
  -- the surgery in the filling
  obtain ⟨j₁, j₂, hg⟩ := BordismB.exists_isGluing_cylinder_right W (BordismB.cylinder N)
    (BordismB.cylinderDiffeomorph N) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨Φ, K₁, hΦ, h₁, -, -⟩ := hS.exists_glue_right hg (isGluing_glue W Pc)
  have hgW := isGluing_glue W W.reverse
  let g : (BordismB.cylinder N).carrier → (glue W W.reverse).carrier :=
    fun x => glueInl W W.reverse (j₂ x)
  obtain ⟨hW', U₂, G₂, K₂, h₂, hdual⟩ := exists_dualSystem_of_good h₁ fun u hu j hT hTO =>
    hgood g (isOpen_image_interior hgW) (fun x hx => by
      have hx₀ := notMem_inSeam_of_isInteriorPoint hx
      have hl := hg.isLocalDiffeomorphAt_right x hx₀
      have hi : (𝓡∂ 4).IsInteriorPoint (j₂ x) := (hl.isInteriorPoint_iff (by simp)).1 hx
      have hx₁ := notMem_outSeam_of_isInteriorPoint hi
      exact ⟨IsLocalDiffeomorphAt.comp _ _ hl (hgW.isLocalDiffeomorphAt_left _ hx₁),
        Manifold.Orientation.PreservesAt.comp (hgW.preservesAt_left _ hx₁)
          (hg.preservesAt_right x hx₀)
          ((hgW.isLocalDiffeomorphAt_left _ hx₁).mdifferentiableAt (by simp))
          (hl.mdifferentiableAt (by simp)), j₂ x, hi, rfl⟩)
      (hgW.injective_left.comp hg.injective_right).injOn u hu j hT hTO
  refine ⟨hW', _, _, _, _, _, _, h₁, h₂, fun γ i => ?_, hdual⟩
  rw [coreClass, coreClass, push₂_comp,
    show coreMap (h₁.sphereTube i) =
      ((inrMap W Pc).comp ⟨Φ, Φ.continuous⟩).comp (coreMap (hS.sphereTube i)) from rfl]
  exact LinearMap.congr_fun (push₂_congr (ContinuousMap.Homotopic.comp
    ((ContinuousMap.Homotopic.refl (inrMap W Pc)).comp hΦ)
    (ContinuousMap.Homotopic.refl _))) γ

/-- **Surgery of a collar in a filling.**  In a simply connected filling a good surgery of the
cylinder through a three-sphere gives two surgeries to `(W ∪ P₁) ∪ P₂` with dual spheres, those
of the first having the classes which they have in `P₁` and `P₂`. -/
theorem exists_systems_through_sphere [ConnectedSpace N.carrier] {W : BordismB E3 N}
    [SimplyConnectedSpace W.carrier] {k : ℕ}
    {Pc : BordismB N N} {P₁ : BordismB N B3} {P₂ : BordismB B3 N}
    [ConnectedSpace P₁.carrier] [ConnectedSpace P₂.carrier]
    {U : Fin k → CircleModel → (BordismB.cylinder N).carrier}
    {G : Fin k → SphereModel → Pc.carrier} {K : (BordismB.cylinder N).carrier → Pc.carrier}
    (hS : IsSurgerySystem (BordismB.cylinder N) Pc U G K)
    (χ : Pc.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ (glue P₁ P₂).carrier)
    (hχ : Pc.orientation.Preserves (glue P₁ P₂).orientation χ)
    (hχin : ∀ a, χ (Pc.inEnd a) = (glue P₁ P₂).inEnd a)
    (hχout : ∀ b, χ (Pc.outEnd b) = (glue P₁ P₂).outEnd b)
    (hgood : ∀ {Z : ClosedFour} {O : Set Z.carrier}
      (g : (BordismB.cylinder N).carrier → Z.carrier), IsOpen O →
      (∀ x, (𝓡∂ 4).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g x ∧
        (BordismB.cylinder N).orientation.PreservesAt Z.orientation g x ∧ g x ∈ O) →
      InjOn g {x | (𝓡∂ 4).IsInteriorPoint x} →
      ∀ (u : singularHomology 1 ↥(framesOn Z.orientation O) →+ ZMod 2),
        HandleCalculus.Wall.IsTurnOdd u →
      ∀ (j : Fin k) (hT : IsCircleTube Z (g ∘ U j)) (hTO : ∀ θ, g (U j (0, θ)) ∈ O),
        u (closedCurveClass (hT.frameLoop (B := O) hTO)) = 1) :
    SimplyConnectedSpace (glue W P₁).carrier ∧
    SimplyConnectedSpace (glue (glue W P₁) P₂).carrier ∧
    ∃ (Ua : Fin k → CircleModel → W.carrier)
      (Ga : Fin k → SphereModel → (glue (glue W P₁) P₂).carrier)
      (Ka : W.carrier → (glue (glue W P₁) P₂).carrier)
      (Ub : Fin k → CircleModel → W.carrier)
      (Gb : Fin k → SphereModel → (glue (glue W P₁) P₂).carrier)
      (Kb : W.carrier → (glue (glue W P₁) P₂).carrier)
      (ha : IsSurgerySystem W (glue (glue W P₁) P₂) Ua Ga Ka)
      (hb : IsSurgerySystem W (glue (glue W P₁) P₂) Ub Gb Kb),
      (∀ γ i q p, push₂ (⟨χ, χ.continuous⟩ : C(_, _)) (coreClass γ (hS.sphereTube i)) =
          push₂ (inlMap P₁ P₂) q + push₂ (inrMap P₁ P₂) p →
        coreClass γ (ha.sphereTube i) =
          push₂ (inlMap (glue W P₁) P₂) (push₂ (inrMap W P₁) q) +
            push₂ (inrMap (glue W P₁) P₂) p) ∧
      ∀ (C : BordismB N E3) [SimplyConnectedSpace C.carrier]
        (Q : LinearMap.BilinForm ℤ (H₂ (glue (glue (glue W P₁) P₂) C).carrier)),
        Manifold.IsHomologyIntersectionForm (glue (glue (glue W P₁) P₂) C).orientation Q →
        ∀ γ : H₂ S2, (∀ y, ∃ m : ℤ, y = m • γ) →
        ∀ i l, Q (push₂ (inlMap _ C) (coreClass γ (ha.sphereTube i)))
          (push₂ (inlMap _ C) (coreClass γ (hb.sphereTube l))) = if i = l then 1 else 0 := by
  obtain ⟨hW', _, _, _, _, _, _, h₁, h₂, hclass, hdual⟩ :=
    exists_systems_glue_right (W := W) hS @hgood
  -- the passage through the sphere
  have hAs := (isGluing_glue W P₁).assoc (isGluing_glue P₁ P₂) (isGluing_glue (glue W P₁) P₂)
  obtain ⟨Θ, hΘ, hΘU, -, hΘoff⟩ :=
    exists_diffeomorph_of_isGluing_right (isGluing_glue W Pc) hAs χ hχ hχin
  have hΘin : ∀ a, Θ ((glue W Pc).inEnd a) = (glue (glue W P₁) P₂).inEnd a := fun a => a.elim
  have hΘout : ∀ b, Θ ((glue W Pc).outEnd b) = (glue (glue W P₁) P₂).outEnd b := by
    intro b
    show Θ ((glue W Pc).outCollar (Manifold.halfLineMk 0, b)) =
      (glue (glue W P₁) P₂).outCollar (Manifold.halfLineMk 0, b)
    rw [← (isGluing_glue W Pc).outCollar_zero b, ← hAs.outCollar_zero b]
    refine (hΘoff (Pc.outEnd b) ?_).trans (congrArg _ (hχout b))
    rintro ⟨p, hp⟩
    rw [hχout] at hp
    exact (glue P₁ P₂).inCollar_ne_outCollar p _ hp
  have hXP : SimplyConnectedSpace (glue (glue W P₁) P₂).carrier :=
    Θ.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have := connectedSpace_glue W P₁
  have := simplyConnectedSpace_sphereThree
  refine ⟨simplyConnectedSpace_left_of_glue (glue W P₁) P₂, hXP, _, _, _, _, _, _,
    h₁.map Θ hΘ hΘin hΘout, h₂.map Θ hΘ hΘin hΘout, fun γ i q p hqp => ?_,
    fun C _ Q hQ γ hγ i l => ?_⟩
  · let cΘ : C((glue W Pc).carrier, (glue (glue W P₁) P₂).carrier) := ⟨Θ, Θ.continuous⟩
    let cA : C((glue P₁ P₂).carrier, (glue (glue W P₁) P₂).carrier) := ⟨_, hAs.continuous_right⟩
    have e2 : coreClass γ ((h₁.map Θ hΘ hΘin hΘout).sphereTube i) =
        push₂ cA (push₂ (⟨χ, χ.continuous⟩ : C(_, _)) (coreClass γ (hS.sphereTube i))) := by
      rw [← push₂_coreClass γ (h₁.sphereTube i) _ cΘ fun _ => rfl, hclass, push₂_comp, push₂_comp]
      exact LinearMap.congr_fun (push₂_congr hΘU) _
    rw [e2, hqp, map_add, push₂_comp, push₂_comp, push₂_comp]
    refine congrArg₂ (· + ·) (congrArg (fun f => push₂ f q) (ContinuousMap.ext fun y => ?_))
      (congrArg (fun f => push₂ f p) (ContinuousMap.ext fun y => ?_))
    · exact (isGluing_glue P₁ P₂).desc_left _ _ y
    · exact IsGluing.assocMap_right (isGluing_glue W P₁) (isGluing_glue P₁ P₂)
        (isGluing_glue (glue W P₁) P₂) y
  · have := hW'
    obtain ⟨F, hF, hFW, -⟩ := exists_diffeomorph_of_isGluing (isGluing_glue (glue W Pc) C)
      (isGluing_glue (glue (glue W P₁) P₂) C) Θ hΘ hΘout
    have : SimplyConnectedSpace (glue (glue W Pc) C).carrier :=
      simplyConnectedSpace_glue (glue W Pc) C
    obtain ⟨Q₀, hQ₀, -⟩ := existsUnique_form (glue (glue W Pc) C).orientation
    let cΘ : C((glue W Pc).carrier, (glue (glue W P₁) P₂).carrier) := ⟨Θ, Θ.continuous⟩
    have e : ∀ {T : SphereModel → (glue W Pc).carrier} (hT : IsSphereTubeIn (glue W Pc) T)
        (hT' : IsSphereTubeIn (glue (glue W P₁) P₂) (Θ ∘ T)),
        push₂ (⟨F, F.continuous⟩ : C(_, _)) (push₂ (inlMap (glue W Pc) C) (coreClass γ hT)) =
          push₂ (inlMap (glue (glue W P₁) P₂) C) (coreClass γ hT') := by
      intro T hT hT'
      rw [← push₂_coreClass γ hT hT' cΘ fun _ => rfl, push₂_comp, push₂_comp]
      exact LinearMap.congr_fun (push₂_congr hFW) _
    rw [← e (h₁.sphereTube i), ← e (h₂.sphereTube l)]
    exact (hQ₀.apply_map_diffeomorph hQ F hF _ _).trans (hdual C Q₀ hQ₀ γ hγ i l)

end SimplyConnectedFour

end
