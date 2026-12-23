/-
The exterior of the trefoil and its drilling: the official versions are those of the proofs.
-/
import Canon.Lemmas.Kirby.BraidExterior.Diffeomorph
import Canon.Lemmas.Kirby.FullTwist
import Canon.Lemmas.Kirby.TwistDirection
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Trefoil.Piece
import Canon.Published5.TrefoilExterior

/-!
# The exterior of the trefoil

`Published5.IsTrefoilExterior` says what the exterior of the trefoil is, and
`Published5.IsTrefoilDrilling` how a pair of pants times a circle is this exterior without the two
exceptional fibres.  The proofs about the Seiberg–Witten invariants use the manifolds
`SeibergWitten.TorsionSide.Trefoil.piece` and `SeibergWitten.TorsionSide.Trefoil.drilled`, and the
inclusion `SeibergWitten.TorsionSide.Trefoil.drilling` of the second in the first.

The versions agree up to three conventions of the proofs.  Their trefoil is the torus knot
`T(3, 2)`, which the exchange of the two complex coordinates of the sphere carries to `T(2, 3)`.
Their exterior has an open end, a torus times the line, where the official one has a boundary torus:
the official exterior is what remains when the half `t > 0` of the end is removed.  The ends have
coordinates, which are not part of the official versions.

## Main results

* `Links5.TrefoilExterior.exists_embedding_piece`: the exterior.
* `Links5.TrefoilExterior.exists_diffeomorph_drilled`: the drilled exterior, its inclusion and its
  circles.
-/

open scoped Manifold ContDiff
open Set Metric Knot Knot.SphereTube SeibergWitten.TorsionSide Published5

noncomputable section

namespace Links5.TrefoilExterior

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

section Exterior

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {L : Link (𝓡 3) M n}

/-- The complement of a link without the open ends at the link is the exterior of the tube. -/
theorem mem_compl_punctEnd_iff (T : Tube L) (x : L.complement) :
    x ∈ (⋃ i, punctEnd T i '' {p | 0 < p.2})ᶜ ↔ (x : M) ∈ T.exterior := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
    refine not_not.1 fun hx => ?_
    have h' : punctMap T i p ∈ T.exterior := hx
    rw [punctMap, T.apply_mem_exterior_iff, norm_exp_smul] at h'
    exact absurd h' (not_le.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hp)))
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hx⟩ := mem_iUnion.1 h
    rw [mem_ball_zero_iff] at hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact (Link.mem_complement L _).1 x.2 i t ((T.core i t).symm.trans hx)
    obtain ⟨p, hp, hp'⟩ : (x : M) ∈ punctMap T i '' {p | 0 < p.2} := by
      rw [image_punctMap T i fun s => 0 < s]
      exact ⟨(t, w), ⟨hw0, neg_pos.2 (Real.log_neg (norm_pos_iff.2 hw0) hw)⟩, hx⟩
    exact mem_iUnion.2 ⟨i, p, hp, Subtype.ext hp'⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Reflected discs give the same exterior. -/
theorem exterior_conjOn (T : Tube L) (c : Fin n → Bool) : (T.conjOn c).exterior = T.exterior :=
  congrArg compl (iUnion_congr fun i => T.conjOn_image c i fun w w' h hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rwa [← h])

end Exterior

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] {o : Manifold.Orientation (𝓡∂ 3) X}
  {ι : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The exterior of the trefoil.**  Every official exterior is embedded in the piece of the
proofs, with its orientation, as what remains when the open end is cut off. -/
theorem exists_embedding_piece (h : IsTrefoilExterior o ι) :
    ∃ j : X → Trefoil.piece.carrier, ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j ∧ Topology.IsEmbedding j ∧
      o.Preserves Trefoil.piece.orientation j ∧
      range j = (⋃ i, Trefoil.piece.torusEnd i '' {p | 0 < p.2})ᶜ := by
  obtain ⟨T, hT⟩ := h.isCompactComplement
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨Φ, hΦo, hΦ, -⟩ := Tube.exists_diffeomorph_of_isotopicB (T.conjOn c) Trefoil.tube hc
    Trefoil.preservesOrientation_tube (torusKnot_isotopic_swap 2 3 _ _)
  rw [exterior_conjOn, ← hT, ← range_comp] at hΦ
  have hmem : ∀ x, Φ (ι x) ∈ (torusKnot 3 2 (by decide)).complement := fun x =>
    exterior_subset_compl_carrier Trefoil.tube (hΦ ▸ mem_range_self x)
  have hs : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ fun x => (⟨Φ (ι x), hmem x⟩ : Trefoil.piece.carrier) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (Φ.contMDiff.comp h.contMDiff)
  refine ⟨fun x => ⟨Φ (ι x), hmem x⟩, hs,
    (Φ.toHomeomorph.isEmbedding.comp h.isEmbedding).codRestrict _ _, fun x => ?_, ?_⟩
  · exact Manifold.Orientation.PreservesAt.of_comp_left
      ((Manifold.sphereOrientation 3).restrictOpens_preserves _ _)
      ((hΦo (ι x)).comp (h.preserves x) (Φ.mdifferentiable (by simp) _)
        (h.contMDiff.mdifferentiable (by simp) x))
      ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) _ _).mdifferentiableAt one_ne_zero)
      (hs.mdifferentiable (by simp) x)
  · ext y
    refine Iff.trans ?_ (mem_compl_punctEnd_iff Trefoil.tube y).symm
    rw [← hΦ]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

section Drilling

open Unknot (S3 exchange)
open Manifold3.WeightedAction

/-- The exchange of the complex coordinates preserves the orientation of the sphere. -/
theorem preserves_exchange :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) exchange :=
  (Manifold.preserves_sphereEquiv_iff 3 Manifold.swapPairs).2
    (Kirby.det_swapPairs.symm ▸ one_pos)

/-- It carries one trefoil to the other. -/
theorem exchange_torusKnot (t : ℝ) :
    exchange (torusKnot 3 2 (by decide) 0 t) = torusKnot 2 3 (by decide) 0 t :=
  Subtype.ext (by
    rw [Unknot.coe_exchange, coe_torusKnot, coe_torusKnot, Kirby.swapPairs_torusPoint])

theorem exchange_mem_complement_iff (x : S3) :
    exchange x ∈ (torusKnot 2 3 (by decide)).complement ↔
      x ∈ (torusKnot 3 2 (by decide)).complement := by
  rw [Link.mem_complement, Link.mem_complement]
  refine forall_congr' fun i => forall_congr' fun t => not_congr ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [← exchange_torusKnot]
  exact exchange.injective.eq_iff

/-- The points of the drilled exterior are those off the axes. -/
theorem mem_range_drilledIncl_iff (p : Trefoil.piece.carrier) :
    p ∈ range Trefoil.drilledIncl ↔ zCoord (p.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧
      wCoord (p.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := Unknot.cylinderCoordinates.coord.surjective x.1
    have h : (Trefoil.drilledIncl x).1 = Unknot.linePoint (Trefoil.slope r.1, r.2) :=
      (congrArg Trefoil.place hr.symm).trans (Trefoil.place_coord r)
    rw [h]
    exact ⟨Unknot.zCoord_punctMap_ne_zero _, Unknot.wCoord_punctMap_ne_zero _⟩
  · rintro ⟨hz, hw⟩
    rw [Trefoil.range_drilledIncl]
    intro h
    obtain ⟨i, ⟨a, w⟩, hw0, rfl⟩ := mem_iUnion.1 h
    obtain rfl : w = 0 := hw0
    fin_cases i
    · refine hz ?_
      show zCoord (exchange (Unknot.narrowTube 0 (_, (0 : ℂ))) : S3).1 = 0
      rw [Unknot.zCoord_exchange, Unknot.narrowTube_apply, radialShrink_zero,
        Unknot.wCoord_tubeMap, mul_zero]
    · refine hw ?_
      show wCoord (Unknot.narrowTube 0 (_, (0 : ℂ))).1 = 0
      rw [Unknot.narrowTube_apply, radialShrink_zero, Unknot.wCoord_tubeMap, mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {φ : P × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Points of one orbit have the same place in the pair of pants. -/
theorem plane_snd_eq_of_isOrbit {x y : Pants.piece.carrier}
    (h : IsOrbit 3 2 (exchange (Trefoil.place x.1)) (exchange (Trefoil.place y.1))) :
    (Pants.plane x).2 = (Pants.plane y).2 := by
  obtain ⟨ζ, hw, hz⟩ := h
  obtain ⟨⟨⟨a, c⟩, s⟩, hr⟩ := Unknot.cylinderCoordinates.coord.surjective x.1
  replace hw : wCoord (Trefoil.place y.1).1 = (ζ ^ 3 : Circle) * wCoord (Trefoil.place x.1).1 := by
    rw [← Unknot.zCoord_exchange, ← Unknot.zCoord_exchange]
    exact hw
  replace hz : zCoord (Trefoil.place y.1).1 = (ζ ^ 2 : Circle) * zCoord (Trefoil.place x.1).1 := by
    rw [← Unknot.wCoord_exchange, ← Unknot.wCoord_exchange]
    exact hz
  have hx : Trefoil.place x.1 = Unknot.linePoint ((a * c ^ 2, a * c ^ 3), s) :=
    (congrArg Trefoil.place hr.symm).trans
      ((Trefoil.place_coord _).trans (by rw [Trefoil.slope_apply]))
  have hy : Unknot.cylinderCoordinates.coord ((a, ζ * c), s) = y.1 := by
    refine Trefoil.injective_place ((Trefoil.place_coord _).trans (Unknot.ext_coord ?_ ?_))
    · rw [Trefoil.slope_apply, hz, hx, Unknot.zCoord_punctMap, Unknot.zCoord_punctMap]
      push_cast
      ring
    · rw [Trefoil.slope_apply, hw, hx, Unknot.wCoord_punctMap, Unknot.wCoord_punctMap]
      push_cast
      ring
  show (Pants.cylinderPlane x.1).2 = (Pants.cylinderPlane y.1).2
  rw [← hy, Pants.cylinderPlane_coord, show Pants.cylinderPlane x.1 = _ from
    (congrArg Pants.cylinderPlane hr.symm).trans (Pants.cylinderPlane_coord _)]
  rfl

/-- **The drilled exterior of the trefoil.**  The product of every official drilling is the drilled
exterior of the proofs: the map of the official drilling is the inclusion in the exterior, up to the
exchange of coordinates, the circles are those of the proofs, over the points of the plane without
`0` and `1`, and an orientation of the product is that of the proofs if the map preserves it. -/
theorem exists_diffeomorph_drilled (h : IsTrefoilDrilling I φ) :
    ∃ e : (P × Circle) ≃ₘ^∞⟮I.prod (𝓡 1), 𝓡 3⟯ Trefoil.drilled.carrier,
      (∀ x, exchange (Trefoil.drilling.incl (e x)).1 = φ x) ∧
      (∀ b θ η, (Pants.plane (e (b, θ))).2 = (Pants.plane (e (b, η))).2) ∧
      ∀ o : Manifold.Orientation (I.prod (𝓡 1)) (P × Circle),
        o.Preserves (Manifold.sphereOrientation 3) φ →
          o.Preserves Trefoil.drilled.orientation e := by
  have hmem : ∀ x, exchange (φ x) ∈ (torusKnot 3 2 (by decide)).complement := fun x => by
    rw [← exchange_mem_complement_iff, Unknot.exchange_exchange]
    exact (h.range_eq.le (mem_range_self x)).1
  have hex : ∀ x, ∃ y, Trefoil.drilledIncl y = ⟨exchange (φ x), hmem x⟩ := fun x => by
    refine (mem_range_drilledIncl_iff _).2 ?_
    have hx := (h.range_eq.le (mem_range_self x)).2
    exact ⟨(Unknot.zCoord_exchange (φ x)).trans_ne hx.2,
      (Unknot.wCoord_exchange (φ x)).trans_ne hx.1⟩
  choose f hf using hex
  have hf' : ∀ x, exchange (Trefoil.place (f x).1) = φ x := fun x =>
    (congrArg exchange (congrArg Subtype.val (hf x))).trans (Unknot.exchange_exchange _)
  let g : Trefoil.drilled.carrier → S3 := fun y => exchange (Trefoil.drilledIncl y).1
  have hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g :=
    exchange.isLocalDiffeomorph.comp' Trefoil.isLocalDiffeomorph_place_val
  have hgi : Function.Injective g := fun y y' e =>
    Subtype.val_injective (Trefoil.injective_place (exchange.injective e))
  have hgf : g ∘ f = φ := funext hf'
  have hgo : Trefoil.drilled.orientation.Preserves (Manifold.sphereOrientation 3) g := fun y =>
    (preserves_exchange _).comp (((Manifold.sphereOrientation 3).restrictOpens_preserves _ _).comp
      (Trefoil.preserves_drilledIncl y)
      ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) _ _).mdifferentiableAt one_ne_zero)
      (Trefoil.isLocalDiffeomorph_drilledIncl.contMDiff.mdifferentiable (by simp) y))
      (exchange.mdifferentiable (by simp) _)
      (Trefoil.isLocalDiffeomorph_place_val.contMDiff.mdifferentiable (by simp) y)
  have hfc : Continuous f := (hg.isOpenEmbedding' hgi).isInducing.continuous_iff.2
    (hgf ▸ h.isLocalDiffeomorph.contMDiff.continuous)
  have hfl : IsLocalDiffeomorph (I.prod (𝓡 1)) (𝓡 3) ∞ f :=
    isLocalDiffeomorph_of_comp_left hfc hg (hgf ▸ h.isLocalDiffeomorph)
  have hfb : Function.Bijective f := by
    refine ⟨fun x x' e => h.injective ?_, fun y => ?_⟩
    · rw [← hf', ← hf', e]
    · have hy := (mem_range_drilledIncl_iff _).1 (mem_range_self y)
      obtain ⟨x, hx⟩ := h.range_eq.ge (show g y ∈ _ from
        ⟨(exchange_mem_complement_iff _).2 (Trefoil.drilledIncl y).2,
          (Unknot.zCoord_exchange _).trans_ne hy.2, (Unknot.wCoord_exchange _).trans_ne hy.1⟩)
      exact ⟨x, hgi ((hf' x).trans hx)⟩
  refine ⟨hfl.diffeomorphOfBijective hfb, hf', fun b θ η => plane_snd_eq_of_isOrbit ?_,
    fun o ho x => ?_⟩
  · have e := h.isOrbit b θ η
    rw [← hf', ← hf'] at e
    exact e
  · refine Manifold.Orientation.PreservesAt.of_comp_left (hgo (f x)) ?_
      (hg.contMDiff.mdifferentiable (by simp) _) (hfl.contMDiff.mdifferentiable (by simp) x)
    exact hgf ▸ ho x

end Drilling

end Links5.TrefoilExterior
