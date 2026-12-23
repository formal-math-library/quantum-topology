import Canon.Lemmas.Links3.Proofs.Manifold3.TorusEndedManifold
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Piece
import Canon.Published3.Manifold3.ComposingSpace

/-!
# A pair of pants times a circle

The proofs about the Seiberg-Witten invariant use a manifold with three torus ends whose coordinates
identify it with the product of the circle and the plane without `0` and `1`.  It is the official
composing space with two holes, once the two circles of its outer end are exchanged.

## Main definitions

* `Published3.Links.PantsPiece.reparametrize`: a manifold with other coordinates on its ends.
* `Published3.Links.PantsPiece.composingSpace`: the composing space.
-/

open SeibergWitten.TorsionSide Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.PantsPiece

/-- A set of heights gives the same part of an end in all coordinates of the torus. -/
theorem image_end {α : Type*} (e : Torus × ℝ → α)
    (f : Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) (s : Set ℝ) :
    (fun p : Torus × ℝ => e (f p.1, p.2)) '' {p | p.2 ∈ s} = e '' {p | p.2 ∈ s} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(f p.1, p.2), hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(f.symm p.1, p.2), hp, congrArg (fun q => e (q, p.2)) (f.apply_symm_apply p.1)⟩

/-- A manifold with torus ends whose ends are parametrised by other coordinates of the tori. -/
def reparametrize {κ : Type*} (E : TorusEndedManifold κ)
    (f : κ → Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) : TorusEndedManifold κ where
  toOrientedManifold := E.toOrientedManifold
  finite_ends := E.finite_ends
  torusEnd i p := E.torusEnd i (f i p.1, p.2)
  injective_torusEnd i j p q h := by
    obtain ⟨rfl, h⟩ := E.injective_torusEnd _ _ _ _ h
    exact ⟨rfl, Prod.ext ((f i).injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2⟩
  isLocalDiffeomorph_torusEnd i := (E.isLocalDiffeomorph_torusEnd i).comp'
    ((f i).prodCongr (.refl 𝓘(ℝ, ℝ) ℝ ∞)).isLocalDiffeomorph
  isClosed_image_torusEnd i :=
    (image_end (E.torusEnd i) (f i) (Ici 0)).symm ▸ E.isClosed_image_torusEnd i
  isCompact_compl := (iUnion_congr fun i => image_end (E.torusEnd i) (f i) (Ioi 0)).symm ▸
    E.isCompact_compl

/-- The coordinate on the upper end grows to infinity. -/
theorem tendsto_height_zero {W : TorusManifold} (C : W.CylinderCoordinates) :
    Tendsto (C.height 0) atTop atTop :=
  tendsto_atTop_atTop_of_monotone (strictMono_of_deriv_pos C.deriv_height_pos).monotone fun b => by
    obtain ⟨t, ht⟩ := C.range_height_upper.ge (lt_max_of_lt_right (lt_add_one C.upper) :
      C.upper < max b (C.upper + 1))
    exact ⟨t, ht ▸ le_max_left ..⟩

/-- The coordinate on the lower end falls to minus infinity. -/
theorem tendsto_height_one {W : TorusManifold} (C : W.CylinderCoordinates) :
    Tendsto (C.height 1) atTop atBot :=
  tendsto_atTop_atBot_of_antitone (strictAnti_of_deriv_neg C.deriv_height_neg).antitone fun b => by
    obtain ⟨t, ht⟩ := C.range_height_lower.ge (min_lt_of_right_lt (sub_one_lt C.lower) :
      min b (C.lower - 1) < C.lower)
    exact ⟨t, ht ▸ min_le_left ..⟩

/-- The coordinates of a point near the hole `1`. -/
theorem tubeModel_eq (u v : Circle) (t : ℝ) : Pants.tubeModel (coreCoordinates ((u, v), t)) =
    (u, 1 + (1 / 4 * (√(1 + Real.exp (-t) ^ 2))⁻¹ * Real.exp (-t)) • (v : ℂ)) := by
  have h (w : ℂ) : OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4) w =
      (1 / 4 : ℝ) • (√(1 + ‖w‖ ^ 2))⁻¹ • w + 1 := by
    rw [OpenPartialHomeomorph.univBall, dif_pos (by norm_num)]
    rfl
  refine Prod.ext rfl ((h _).trans ?_)
  rw [norm_snd_coreCoordinates, add_comm]
  refine congrArg (1 + ·) ?_
  rw [mul_smul, mul_smul]
  rfl

/-- The outer end and the ends at the holes `0` and `1`. -/
def endEquiv : Option (Fin 2) ≃ Fin 1 ⊕ Fin 2 where
  toFun := fun | none => .inr 1 | some 0 => .inr 0 | some 1 => .inl 0
  invFun := fun | .inl _ => some 1 | .inr 0 => some 0 | .inr 1 => none
  left_inv := by decide
  right_inv := by decide

/-- The exchange of the two circles of the outer end. -/
def exchangeOuter : Fin Pants.piece.numEnds →
    Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus :=
  Function.update (fun _ => .refl _ _ _) (Pants.endIndex (.inr 1)) (.prodComm _ _ _ _ _)

/-- The outer end after the exchange. -/
theorem plane_outerEnd (u v : Circle) (t : ℝ) : Pants.plane (Pants.piece.torusEnd
    (Pants.endIndex (.inr 1)) (exchangeOuter (Pants.endIndex (.inr 1)) (u, v), t)) =
      (u, Real.exp (-Pants.farHeight t) • (v : ℂ)) := by
  rw [exchangeOuter, Function.update_self]
  exact Pants.plane_farEnd v u t

/-- The ends at the holes keep their coordinates. -/
theorem exchangeOuter_of_ne {x : Fin 1 ⊕ Fin 2} (h : x ≠ .inr 1) (p : Torus) :
    exchangeOuter (Pants.endIndex x) p = p := by
  rw [exchangeOuter, Function.update_of_ne fun e => h (Pants.endIndex.injective e)]
  rfl

/-- The end at the hole `0`. -/
theorem plane_zeroEnd (u v : Circle) (t : ℝ) : Pants.plane (Pants.piece.torusEnd
    (Pants.endIndex (.inr 0)) (exchangeOuter (Pants.endIndex (.inr 0)) (u, v), t)) =
      (u, 0 + Real.exp (-Pants.zeroHeight t) • (v : ℂ)) := by
  rw [exchangeOuter_of_ne (by decide), zero_add]
  exact Pants.plane_zeroEnd u v t

/-- The end at the hole `1`. -/
theorem plane_tubeEnd (u v : Circle) (t : ℝ) : Pants.plane (Pants.piece.torusEnd
    (Pants.endIndex (.inl 0)) (exchangeOuter (Pants.endIndex (.inl 0)) (u, v), t)) =
      (u, 1 + (1 / 4 * (√(1 + Real.exp (-t) ^ 2))⁻¹ * Real.exp (-t)) • (v : ℂ)) := by
  rw [exchangeOuter_of_ne (by decide), Pants.plane_tubeEnd, tubeModel_eq]

/-- The circles around the hole `1` shrink to it. -/
theorem tendsto_radius : Tendsto (fun t => 1 / 4 * (√(1 + Real.exp (-t) ^ 2))⁻¹ * Real.exp (-t))
    atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun t => by positivity) (fun t => ?_)
    Real.tendsto_exp_neg_atTop_nhds_zero, .of_forall fun t => mem_Ioi.2 (by positivity)⟩
  have h : 1 ≤ √(1 + Real.exp (-t) ^ 2) := Real.one_le_sqrt.2 (by nlinarith [Real.exp_pos (-t)])
  refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
  linarith [inv_le_one_of_one_le₀ h]

/-- **A pair of pants times a circle.**  The manifold of the proof, with the two circles of its
outer end exchanged, is a composing space with two holes. -/
def composingSpace :
    (reparametrize (TorusEnds.equiv Pants.piece).2 exchangeOuter).ComposingSpace 2 where
  hole := ⟨![0, 1], by simp [Function.Injective, Fin.forall_fin_two]⟩
  coord := Pants.plane
  injective_coord := Pants.injective_plane
  isLocalDiffeomorph_coord := Pants.isLocalDiffeomorph_plane
  range_coord := Pants.range_plane.trans (Set.ext fun x =>
    (Fin.forall_fin_two (p := fun j => x.2 ≠ ![0, 1] j)).symm)
  endEquiv := endEquiv.trans Pants.endIndex
  coord_outerEnd := ⟨fun t => Real.exp (-Pants.farHeight t),
    (Real.tendsto_exp_atTop.comp (tendsto_height_zero Unknot.cylinderCoordinates)).congr
      fun t => congrArg Real.exp (neg_neg _).symm, plane_outerEnd⟩
  coord_holeEnd := Fin.forall_fin_two.2
    ⟨⟨fun t => Real.exp (-Pants.zeroHeight t),
      (Real.tendsto_exp_atBot_nhdsGT.comp
        (tendsto_height_one Unknot.cylinderCoordinates)).congr
        fun t => congrArg Real.exp (neg_neg _).symm, plane_zeroEnd⟩,
      ⟨_, tendsto_radius, plane_tubeEnd⟩⟩

end Published3.Links.PantsPiece
