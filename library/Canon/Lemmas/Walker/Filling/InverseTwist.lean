/-
The twist model of the inverse twist.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Surgery
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeTopology

/-!
# The inverse of a twist model

The turn of a twist model is a bijection of the first piece off the knot.  Its inverse is the turn
of a model for the inverse map of the splitting surface, on the same knot with the same tube and
with the opposite coefficient.  Hence the regluings by a map followed by a twist and by the inverse
twist are surgeries on one tube, with opposite coefficients.

## Main definitions

* `FiniteTypeFoundations.Regluing.TwistModel.symm`: the model of the inverse map.
-/

open Set Topology Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing.TwistModel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {τ τ' : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}

/-- The turn of a twist model backwards. -/
def turnInv (D : TwistModel oM H₁ H₂ τ) : M → M :=
  have : Nonempty M := ⟨D.knot 0 0⟩
  invFunOn D.turn (H₁ \ D.knot.carrier)

/-- Off the knot the turn backwards is the inverse of the turn. -/
theorem invOn_turnInv (D : TwistModel oM H₁ H₂ τ) :
    InvOn D.turnInv D.turn (H₁ \ D.knot.carrier) (H₁ \ D.knot.carrier) :=
  have : Nonempty M := ⟨D.knot 0 0⟩
  D.bijOn.invOn_invFunOn

/-- The turn backwards is a bijection of the first piece off the knot. -/
theorem bijOn_turnInv (D : TwistModel oM H₁ H₂ τ) :
    BijOn D.turnInv (H₁ \ D.knot.carrier) (H₁ \ D.knot.carrier) :=
  have : Nonempty M := ⟨D.knot 0 0⟩
  D.invOn_turnInv.symm.bijOn (SurjOn.mapsTo_invFunOn D.bijOn.surjOn) D.bijOn.mapsTo

/-- The turn backwards is read off the turn. -/
theorem turnInv_eq (D : TwistModel oM H₁ H₂ τ) {x y : M} (hy : y ∈ H₁ \ D.knot.carrier)
    (h : D.turn y = x) : D.turnInv x = y :=
  h ▸ D.invOn_turnInv.1 hy

/-- The tube without its core is off the knot. -/
theorem tube_mem_sdiff (D : TwistModel oM H₁ H₂ τ) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    D.tube 0 (t, w) ∈ H₁ \ D.knot.carrier :=
  ⟨interior_subset (D.tube_mem 0 _), D.tube_notMem_carrier t hw⟩

/-- The turn backwards in the tube. -/
theorem turnInv_tube (D : TwistModel oM H₁ H₂ τ) (t u θ : ℝ) :
    D.turnInv (D.tube 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      D.tube 0 (t + ((-D.q : ℤ) : ℝ) * θ, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  refine D.turnInv_eq (D.tube_mem_sdiff _ (Complex.exp_ne_zero _)) ?_
  rw [D.turn_tube]
  congr 2
  push_cast
  ring

/-- The surface is off the knot. -/
theorem surface_mem_sdiff (D : TwistModel oM H₁ H₂ τ)
    (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) (x : ↥(H₁ ∩ H₂)) :
    (x : M) ∈ H₁ \ D.knot.carrier :=
  ⟨x.2.1, fun h => notMem_snd_of_mem_interior_fst hs (D.carrier_subset h) x.2.2⟩

/-- On the surface the turn backwards is the inverse map. -/
theorem turnInv_surface (D : TwistModel oM H₁ H₂ τ) (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hτ : RightInverse τ' τ) (x : ↥(H₁ ∩ H₂)) : D.turnInv x = τ' x :=
  D.turnInv_eq (D.surface_mem_sdiff hs _) (by rw [D.turn_surface, hτ x])

/-- The turn backwards keeps the inside of the first piece, off the knot. -/
theorem turnInv_mem_interior (D : TwistModel oM H₁ H₂ τ)
    (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) {x : M} (hx : x ∈ interior H₁ \ D.knot.carrier) :
    D.turnInv x ∈ interior H₁ \ D.knot.carrier := by
  have hx' : x ∈ H₁ \ D.knot.carrier := ⟨interior_subset hx.1, hx.2⟩
  have hm := D.bijOn_turnInv.mapsTo hx'
  refine ⟨?_, hm.2⟩
  rw [interior_fst_eq hs]
  refine ⟨hm.1, fun h2 => notMem_snd_of_mem_interior_fst hs hx.1 ?_⟩
  rw [← D.invOn_turnInv.2 hx', D.turn_surface ⟨D.turnInv x, hm.1, h2⟩]
  exact (τ _).2.2

variable [T2Space M]

/-- The turn is a local diffeomorphism inside the first piece, off the knot. -/
theorem isLocalDiffeomorphAt_turn (D : TwistModel oM H₁ H₂ τ) {x : M}
    (hx : x ∈ interior H₁ \ D.knot.carrier) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D.turn x :=
  (D.preservesAt x hx).isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' x)
    (eventually_of_mem ((isOpen_interior.sdiff D.knot.isClosed_carrier).mem_nhds hx) D.smooth)

/-- The turn backwards is a local diffeomorphism inside the first piece, off the knot. -/
theorem isLocalDiffeomorphAt_turnInv (D : TwistModel oM H₁ H₂ τ)
    (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) {x : M} (hx : x ∈ interior H₁ \ D.knot.carrier) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D.turnInv x := by
  have hy := D.turnInv_mem_interior hs hx
  have h := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (D.isLocalDiffeomorphAt_turn hy)
    ((Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph _) (ψ := D.turnInv) (eventually_of_mem
      ((isOpen_interior.sdiff D.knot.isClosed_carrier).mem_nhds hy) fun y hy =>
        D.turnInv_eq ⟨interior_subset hy.1, hy.2⟩ rfl)
  rwa [D.invOn_turnInv.2 ⟨interior_subset hx.1, hx.2⟩] at h

/-- The turn backwards is continuous off the knot. -/
theorem continuousOn_turnInv [CompactSpace M] (D : TwistModel oM H₁ H₂ τ)
    (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) :
    ContinuousOn D.turnInv (H₁ \ D.knot.carrier) := by
  intro x hx
  by_cases hxi : x ∈ interior H₁
  · exact (D.isLocalDiffeomorphAt_turnInv hs
      ⟨hxi, hx.2⟩).contMDiffAt.continuousAt.continuousWithinAt
  -- off a solid torus the turn is a continuous bijection of a compact set
  set B : Set M := D.tube 0 '' (univ ×ˢ Metric.ball (0 : ℂ) 1) with hBdef
  have hBmem : ∀ t w, D.tube 0 (t, w) ∈ B ↔ ‖w‖ < 1 := fun t w => by
    constructor
    · rintro ⟨⟨s, w'⟩, ⟨-, hw'⟩, h⟩
      rw [← D.tube.disc_eq_of_apply_eq h]
      simpa using hw'
    · exact fun h => ⟨_, ⟨mem_univ _, by simpa using h⟩, rfl⟩
  have hBK : D.knot.carrier ⊆ B := by
    intro y hy
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    rw [Subsingleton.elim i 0, ← D.tube.core 0 t, hBmem]
    simp
  have hturn : ∀ y ∈ H₁ \ D.knot.carrier, y ∈ B → D.turn y ∈ B := by
    rintro _ hy ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have hw0 : w ≠ 0 := fun h => hy.2 (by rw [h, D.tube.core]; exact mem_iUnion.2 ⟨0, t, rfl⟩)
    obtain ⟨u, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw0
    rw [D.turn_tube, hBmem]
    simpa using hw
  have hturn' : ∀ y ∈ H₁ \ D.knot.carrier, y ∈ B → D.turnInv y ∈ B := by
    rintro _ hy ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have hw0 : w ≠ 0 := fun h => hy.2 (by rw [h, D.tube.core]; exact mem_iUnion.2 ⟨0, t, rfl⟩)
    obtain ⟨u, θ, rfl⟩ := Manifold3.SurgeryData.exists_exp_eq hw0
    rw [D.turnInv_tube, hBmem]
    simpa using hw
  set P : Set M := H₁ \ B
  have hPsub : P ⊆ H₁ \ D.knot.carrier := sdiff_subset_sdiff_right hBK
  have hinv : MapsTo D.turnInv P P := fun y hy => by
    have hm := D.bijOn_turnInv.mapsTo (hPsub hy)
    exact ⟨hm.1, fun h => hy.2 (D.invOn_turnInv.2 (hPsub hy) ▸ hturn _ hm h)⟩
  have : CompactSpace P := isCompact_iff_compactSpace.1
    (hs.1.isCompact.diff (D.tube.isOpenMap 0 _ (isOpen_univ.prod Metric.isOpen_ball)))
  have hemb : IsClosedEmbedding (P.domRestrict D.turn) :=
    (continuousOn_iff_continuous_domRestrict.1 (D.continuousOn.mono hPsub)).isClosedEmbedding
      (injOn_iff_injective.1 (D.bijOn.injOn.mono hPsub))
  have hcont : ContinuousOn D.turnInv P := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_subtype_val.comp (hemb.isInducing.continuous_iff (f := fun y : P =>
      (⟨D.turnInv y, hinv y.2⟩ : P)) |>.2 (continuous_subtype_val.congr fun y => ?_))
    exact (D.invOn_turnInv.2 (hPsub y.2)).symm
  have hC : (D.tube 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1))ᶜ ∈ 𝓝 x :=
    (D.tube.isCompact_image_closedBall 0 1).isClosed.isOpen_compl.mem_nhds fun ⟨p, _, h⟩ =>
      hxi (h ▸ D.tube_mem 0 p)
  refine (hcont x ⟨hx.1, fun ⟨p, _, h⟩ => hxi (h ▸ D.tube_mem 0 p)⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hC, self_mem_nhdsWithin] with y hy hy'
  exact ⟨hy'.1, fun h => hy (image_mono (prod_mono_right Metric.ball_subset_closedBall) h)⟩

/-- The twist model of the inverse map: the same knot and tube, the opposite coefficient. -/
def symm [CompactSpace M] (D : TwistModel oM H₁ H₂ τ)
    (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) (hτ : RightInverse τ' τ) :
    TwistModel oM H₁ H₂ τ' where
  knot := D.knot
  tube := D.tube
  q := -D.q
  turn := D.turnInv
  q_eq := D.q_eq.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h]
  preservesOrientation := D.preservesOrientation
  range_subset := D.range_subset
  turn_surface := D.turnInv_surface hs hτ
  continuousOn := D.continuousOn_turnInv hs
  bijOn := D.bijOn_turnInv
  smooth _ hx := (D.isLocalDiffeomorphAt_turnInv hs hx).contMDiffAt
  preservesAt x hx := by
    have hy := D.turnInv_mem_interior hs hx
    have hx' : D.turn (D.turnInv x) = x := D.invOn_turnInv.2 ⟨interior_subset hx.1, hx.2⟩
    have h := Manifold.Orientation.PreservesAt.of_comp_right (ψ := D.turnInv) (o'' := oM)
      (D.preservesAt _ hy) (Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        (f := id) (Manifold.Orientation.preservesAt_id _ _) (eventually_of_mem
          ((isOpen_interior.sdiff D.knot.isClosed_carrier).mem_nhds hy) fun y hy =>
            (D.turnInv_eq ⟨interior_subset hy.1, hy.2⟩ rfl).symm))
      (by rw [hx']; exact (D.isLocalDiffeomorphAt_turnInv hs hx).mdifferentiableAt (by simp))
      ((D.isLocalDiffeomorphAt_turn hy).mdifferentiableAt (by simp))
    rwa [hx'] at h
  turn_tube := D.turnInv_tube

end FiniteTypeFoundations.Regluing.TwistModel

end
