/-
Tangles at a wall with upward framing.
-/
import Canon.Lemmas.Skein.SLnCut.Tangle
import Canon.Lemmas.Skein.SLnCut.SubBox
import Canon.Lemmas.Skein.SLnCut.FramedPoints

/-!
# Tangles with upward framing

A tangle without vertices whose framing is upward is given by the positions of its pieces.  Its
oriented framed points are the rays of velocities along it, and affine maps of sub-boxes move
these rays by their linear parts.

## Main definitions

* `Skein.WallTangle.vertical`: the tangle with given positions and upward framing.
* `Skein.WebPicture.upPairs`: the oriented framed points with a given point and velocity.

## Main results

* `Skein.WallTangle.isTangle_vertical`: when it is a tangle.
* `Skein.WallTangle.frames_vertical`, `Skein.WebPicture.framedPoints_modelCurve_up`: the points.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace WebPicture

/-- The oriented framed points at `p` of a curve with the velocity `v` and upward framing. -/
def upPairs (p v : ModelVec) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  {x | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ x = ⟨modelPoint p, a • v, b • ((0, 1) : ModelVec) + c • v⟩}

/-- The oriented framed points at a position lie over it. -/
theorem fst_of_mem_upPairs {p v : ModelVec}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} (h : x ∈ upPairs p v) :
    x.1 = modelPoint p := by
  obtain ⟨a, b, c, -, -, rfl⟩ := h
  rfl

/-- There is an oriented framed point with a given position and velocity. -/
theorem upPairs_nonempty (p v : ModelVec) : (upPairs p v).Nonempty :=
  ⟨_, 1, 1, 0, one_pos, one_pos, rfl⟩

/-- Positive multiples of the velocity give the same points. -/
theorem upPairs_smul (p v : ModelVec) {r : ℝ} (hr : 0 < r) : upPairs p (r • v) = upPairs p v := by
  ext x
  constructor
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    exact ⟨a * r, b, c * r, mul_pos ha hr, hb, by rw [smul_smul, smul_smul]⟩
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    exact ⟨a / r, b, c / r, div_pos ha hr, hb,
      by rw [smul_smul, smul_smul, div_mul_cancel₀ a hr.ne', div_mul_cancel₀ c hr.ne']⟩

/-- Reversing the direction negates the velocity. -/
theorem reverseDirection_upPairs (p v : ModelVec) :
    reverseDirection (upPairs p v) = upPairs p (-v) := by
  ext ⟨q, u, w⟩
  constructor
  · rintro ⟨a, b, c, ha, hb, h⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (eq_of_heq h')
    refine ⟨a, b, -c, ha, hb, tangentPair_ext rfl ?_ ?_⟩
    · exact (neg_neg (show ModelVec from u)).symm.trans
        ((congrArg Neg.neg
          (show -(show ModelVec from u) = a • v from h1)).trans (smul_neg a v).symm)
    · rw [neg_smul, smul_neg, neg_neg]
      exact h2
  · rintro ⟨a, b, c, ha, hb, h⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (eq_of_heq h')
    refine ⟨a, b, -c, ha, hb, tangentPair_ext rfl ?_ ?_⟩
    · have h1' : (show ModelVec from u) = a • -v := h1
      rw [smul_neg] at h1'
      exact (congrArg Neg.neg h1').trans (neg_neg (a • v : ModelVec))
    · refine h2.trans ?_
      simp [smul_neg, neg_smul]
      rfl

/-- The oriented framed points of a curve of the thickened half-plane with upward framing. -/
theorem framedPoints_modelCurve_up {g g' : ℝ → ModelVec} {s : Set ℝ}
    (hg : ∀ t ∈ s, HasDerivWithinAt g (g' t) s t) (hx : ∀ t ∈ s, 0 ≤ (g t).1 0)
    (hs : UniqueDiffOn ℝ s) :
    framedPoints (modelCurve g fun _ => (0, 1)) s = ⋃ t ∈ s, upPairs (g t) (g' t) := by
  have hv : ∀ t ∈ s, curveVelocity (modelCurve g fun _ => (0, 1)) s t = g' t := fun t ht =>
    (curveVelocity_modelCurve (hg t ht).differentiableWithinAt hx ht).trans
      ((hg t ht).derivWithin (hs t ht))
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    refine ⟨t, ht, a, b, c, ha, hb, ?_⟩
    rw [hv t ht]
    rfl
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    refine ⟨t, ht, a, b, c, ha, hb, ?_⟩
    rw [hv t ht]
    rfl

end WebPicture

namespace WallTangle

open WebPicture

/-- The linear part of the map of a sub-box. -/
def SubBox.linear (B : SubBox) (v : ModelVec) : ModelVec :=
  (!₂[B.lam * v.1 0, B.mu * v.1 1], B.nu * v.2)

/-- The derivative of the map of a sub-box is its linear part. -/
theorem SubBox.fderiv_toModel (B : SubBox) (x v : ModelVec) :
    fderiv ℝ B.toModel x v = B.linear v := by
  let L : ModelVec →L[ℝ] ModelVec := LinearMap.toContinuousLinearMap
    { toFun := B.linear
      map_add' := fun u w => by
        refine Prod.ext ?_ (by simp [SubBox.linear, mul_add])
        ext i; fin_cases i <;> simp [SubBox.linear, mul_add]
      map_smul' := fun a u => by
        refine Prod.ext ?_ (by simp [SubBox.linear, mul_left_comm])
        ext i; fin_cases i <;> simp [SubBox.linear, mul_left_comm] }
  have h : B.toModel = fun x => L x + (!₂[0, B.y₀], B.h₀) := by
    funext u
    refine Prod.ext ?_ (add_comm _ _)
    ext i
    fin_cases i <;> simp [L, SubBox.linear, SubBox.toModel, add_comm]
  rw [h, (L.hasFDerivAt.add_const _).fderiv]
  rfl

/-- The differential of the map of a sub-box is its linear part. -/
theorem SubBox.mfderiv_map (B : SubBox) {p : ModelVec} (hp : 0 ≤ p.1 0) (u : ModelVec) :
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) B.map (modelPoint p) u : ModelVec) =
      B.linear u := by
  have hM : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) B.map
      (modelPoint p) := B.contMDiff_map.mdifferentiableAt (by simp)
  have hR : UniqueDiffWithinAt ℝ (Set.range ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) p := by
    have h := ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).uniqueDiffWithinAt_image (x := modelPoint p)
    rwa [show ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (modelPoint p) = p from coe_modelPoint hp] at h
  have hL : DifferentiableAt ℝ B.toModel p :=
    ((B.contDiff_toPlane.differentiable (by simp) p.1).comp p differentiableAt_fst).prodMk
      ((differentiableAt_snd.const_mul B.nu).const_add B.h₀)
  have h1 : ∀ y ∈ Set.range ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)),
      writtenInExtChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (modelPoint p) B.map y =
        B.toModel y := by
    rintro _ ⟨q, rfl⟩
    simp only [writtenInExtChartAt, extChartAt, Function.comp_apply]
    simp [chartAt, ChartedSpace.chartAt, SubBox.map, SubBox.toModel, SubBox.toPlane,
      SubBox.toHalf, SubBox.toHeight, modelWithCornersEuclideanHalfSpace]
    exact Or.inl q.1.2
  have h2 : fderivWithin ℝ (writtenInExtChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (modelPoint p) B.map)
      (Set.range ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) p = fderiv ℝ B.toModel p :=
    (fderivWithin_congr h1 (h1 p ⟨modelPoint p, coe_modelPoint hp⟩)).trans (hL.fderivWithin hR)
  have h3 : (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) B.map (modelPoint p) :
      ModelVec →L[ℝ] ModelVec) = fderivWithin ℝ (writtenInExtChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (modelPoint p) B.map)
      (Set.range ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (modelPoint p)) :=
    hM.mfderiv
  rw [show ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (modelPoint p) = p from coe_modelPoint hp, h2] at h3
  exact (congrArg (fun L : ModelVec →L[ℝ] ModelVec => L u) h3).trans (B.fderiv_toModel p u)

/-- The map of a sub-box moves the points with upward framing by its linear part. -/
theorem SubBox.image_upPairs (B : SubBox) {p : ModelVec} (hp : 0 ≤ p.1 0) (v : ModelVec) :
    tangentPairMap B.map '' upPairs p v = upPairs (B.toModel p) (B.linear v) := by
  have hd := B.mfderiv_map hp
  have hlin : ∀ b c : ℝ, B.linear (b • ((0, 1) : ModelVec) + c • v) =
      (b * B.nu) • ((0, 1) : ModelVec) + c • B.linear v := by
    intro b c
    refine Prod.ext ?_ (by simp [SubBox.linear]; ring)
    ext i
    fin_cases i <;> simp [SubBox.linear] <;> ring
  ext x
  constructor
  · rintro ⟨_, ⟨a, b, c, ha, hb, rfl⟩, rfl⟩
    refine ⟨a, b * B.nu, c, ha, mul_pos hb B.nu_pos,
      tangentPair_ext (B.map_modelPoint hp) ?_ ?_⟩
    · exact ((mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) B.map
        (modelPoint p)).map_smul a v).trans (congrArg (a • · : ModelVec → ModelVec) (hd v))
    · exact (hd _).trans (hlin b c)
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    refine ⟨_, ⟨a, b / B.nu, c, ha, div_pos hb B.nu_pos, rfl⟩,
      tangentPair_ext (B.map_modelPoint hp) ?_ ?_⟩
    · exact ((mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) B.map
        (modelPoint p)).map_smul a v).trans (congrArg (a • · : ModelVec → ModelVec) (hd v))
    · refine (hd _).trans ((hlin _ c).trans ?_)
      rw [div_mul_cancel₀ b B.nu_pos.ne']

/-- A sub-box is in the box, away from its far side. -/
theorem SubBox.toModel_mem_box (Λ : SubBox) {x : ModelVec} (hx : x ∈ box) :
    Λ.toModel x ∈ box ∧ (Λ.toModel x).1 0 < 3 := by
  obtain ⟨h0, hl, hh⟩ := hx
  have hp : modelPoint x ∈ standardHalfBall := by
    refine ⟨fun l => ?_, abs_le.1 hh⟩
    rw [show (modelPoint x).1.1 = x.1 from congrArg Prod.fst (coe_modelPoint h0)]
    exact hl l
  obtain ⟨v, ⟨hvl, hvh, hv0, hv3⟩, hv⟩ := Λ.image_standardHalfBall_subset ⟨_, hp, rfl⟩
  rw [Λ.map_modelPoint h0] at hv
  obtain rfl := modelPoint_injOn hv0 (mul_nonneg Λ.lam_pos.le h0) hv
  exact ⟨⟨hv0, hvl, hvh⟩, hv3⟩

variable {n k m : ℕ}

/-- The tangle with the positions `pos`, upward framing and the states `st`. -/
def vertical (pos : Fin k ⊕ Fin m → ℝ → ModelVec) (st : Fin k ⊕ Fin m → Bool → Fin n) :
    Data n k m where
  pos := pos
  framing _ _ := (0, 1)
  state := st

/-- Positions with nonzero horizontal velocity, embedded, with all ends on the wall at different
heights, give a tangle. -/
theorem isTangle_vertical {side : Fin k → Bool} {line : Fin k → ℝ}
    {pos : Fin k ⊕ Fin m → ℝ → ModelVec} {st : Fin k ⊕ Fin m → Bool → Fin n}
    (hsm : ∀ a, ContDiffOn ℝ ∞ (pos a) (Icc 0 1))
    (hv : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, (derivWithin (pos a) (Icc 0 1) t).1 ≠ 0)
    (hint : ∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (pos a t).1 0)
    (hgerm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 3 / 4 ≤ depth (side i) t →
      pos (.inl i) t = (!₂[4 * depth (side i) t, line i], 0))
    (hboxl : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, depth (side i) t ≤ 3 / 4 → pos (.inl i) t ∈ box)
    (hboxr : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, pos (.inr a) t ∈ box)
    (hinj : ∀ a a', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      pos a t = pos a' t' → a = a' ∧ t = t')
    (hwall : ∀ x, InnerEnd side x → (pos x.1 (endTime x.2)).1 0 = 0)
    (hheight : ∀ x y, InnerEnd side x → InnerEnd side y →
      (pos x.1 (endTime x.2)).2 = (pos y.1 (endTime y.2)).2 → x = y) :
    IsTangle side line (vertical pos st) where
  smooth := hsm
  continuous _ := continuousOn_const
  indep a t ht := by
    refine LinearIndependent.pair_iff.2 fun r s h => ?_
    have h1 : r • (derivWithin (pos a) (Icc 0 1) t).1 = 0 := by
      simpa [vertical] using congrArg Prod.fst h
    obtain rfl := (smul_eq_zero.1 h1).resolve_right (hv a t ht)
    simpa [vertical] using congrArg Prod.snd h
  interior := hint
  germ i t ht hd := ⟨hgerm i t ht hd, rfl⟩
  mem_box_inl := hboxl
  mem_box_inr := hboxr
  injective a a' t ht t' ht' h := .inl (hinj a a' t ht t' ht' h)
  wall_framing _ _ _ := ⟨1, one_pos, rfl⟩
  wall_height x y hx hy _ _ h := hheight x y hx hy h
  vertex x hx hpos := absurd (hwall x hx) hpos.ne'

/-- The oriented framed points of a tangle with upward framing. -/
theorem frames_vertical {pos pos' : Fin k ⊕ Fin m → ℝ → ModelVec}
    {st : Fin k ⊕ Fin m → Bool → Fin n}
    (hd : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (pos a) (pos' a t) (Icc 0 1) t)
    (hx : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (pos a t).1 0) :
    frames (vertical pos st) = ⋃ a, ⋃ t ∈ Icc (0 : ℝ) 1, upPairs (pos a t) (pos' a t) :=
  iUnion_congr fun a => framedPoints_modelCurve_up (hd a) (hx a) (uniqueDiffOn_Icc one_pos)

end WallTangle

end Skein
