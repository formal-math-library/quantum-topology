import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CompactCentre
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoverGeometry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Primitive

/-!
# The core region is contractible

Pushing the horoballs, together with the parts within a small distance of them, down along the
vertical lines of their frames deforms the core region into itself through a map that extends to
all of hyperbolic space; so the core region is contractible, and the nerve of its cells is
connected.

## Main results

* `Canon.IsCoreCover.contractibleSpace_coreRegion`
* `Canon.IsCoreCover.simplyConnectedSpace_coreRegion`
* `Canon.CoreCover.simplyConnectedSpace_endStrip`
* `Canon.IsCoreCover.reflTransGen_meets`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups unitInterval

namespace Canon

open UpperHalfSpace3 CoreCover

namespace UpperHalfSpace3

/-- A point at a height between `a * exp (-r)` and `a` is moved by at most `r` to the height
`a`. -/
theorem dist_atHeight_le_of_mem {u : UpperHalfSpace3} {a r : ℝ} (ha : 0 < a)
    (h1 : a * Real.exp (-r) ≤ u.height) (h2 : u.height ≤ a) :
    dist u (atHeight u a ha) ≤ r := by
  have hu := u.height_pos
  rw [dist_atHeight, abs_of_nonneg (Real.log_nonneg ((one_le_div hu).2 h2)),
    Real.log_le_iff_le_exp (div_pos ha hu), div_le_iff₀ hu]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos r)] at h1
  linarith

/-- A map that keeps heights and distances commutes with moving along vertical lines. -/
theorem map_atHeight (T : UpperHalfSpace3 → UpperHalfSpace3)
    (hd : ∀ a b, dist (T a) (T b) = dist a b) (hh : ∀ a, (T a).height = a.height)
    (u : UpperHalfSpace3) {t : ℝ} (ht : 0 < t) :
    T (atHeight u t ht) = atHeight (T u) t ht := by
  have hu := u.height_pos
  set v := atHeight u t ht
  have h := congrArg Real.cosh (hd u v)
  rw [cosh_dist, cosh_dist, hh, hh, sq_dist_toEuclidean, sq_dist_toEuclidean, hh, hh,
    show v.height = t from rfl, show v.base = u.base from rfl] at h
  field_simp at h
  have hre : (T u).base.re = (T v).base.re := by
    nlinarith [sq_nonneg ((T u).base.re - (T v).base.re),
      sq_nonneg ((T u).base.im - (T v).base.im)]
  have him : (T u).base.im = (T v).base.im := by
    nlinarith [sq_nonneg ((T u).base.re - (T v).base.re),
      sq_nonneg ((T u).base.im - (T v).base.im)]
  exact UpperHalfSpace3.ext (Complex.ext hre.symm him.symm) (hh v)

end UpperHalfSpace3

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ}

namespace CoreCover

/-- The height of a point in the frame of a translate of a horoball. -/
def frameHeight (g : ι → SL(2, ℂ)) (x : ι × Γ) (p : UpperHalfSpace3) : ℝ :=
  ((g x.1)⁻¹ • x.2 • p).height

/-- The height that interpolates, at the parameter `s`, between `t` and the smaller of `t` and
`a`. -/
def interpolatedHeight (a : ℝ) (s : I) (t : ℝ) : ℝ :=
  (1 - (s : ℝ)) * t + (s : ℝ) * min t a

/-- An interpolated height is positive. -/
theorem interpolatedHeight_pos {a : ℝ} (ha : 0 < a) (s : I) {t : ℝ} (ht : 0 < t) :
    0 < interpolatedHeight a s t := by
  rcases eq_or_lt_of_le s.2.1 with hs | hs
  · simp [interpolatedHeight, ← hs, ht]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) ht.le)
      (mul_pos hs (lt_min ht ha))

open Classical in
/-- Lowering, in the frame of the translate `x`, of the points above the height
`h x.1 * exp (-r)`. -/
def lowerAt (g : ι → SL(2, ℂ)) (h : ι → ℝ) (r : ℝ) (x : ι × Γ) (s : I) (p : UpperHalfSpace3) :
    UpperHalfSpace3 :=
  if ha : 0 < h x.1 * Real.exp (-r) then
    x.2⁻¹ • g x.1 • atHeight ((g x.1)⁻¹ • x.2 • p)
      (interpolatedHeight (h x.1 * Real.exp (-r)) s (frameHeight g x p))
      (interpolatedHeight_pos ha s (UpperHalfSpace3.height_pos _))
  else p

open Classical in
/-- Lowering of all enlarged horoballs at the parameter `s`. -/
def lowering (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (g : ι → SL(2, ℂ)) (h : ι → ℝ)
    (r : ℝ) (s : I) (p : UpperHalfSpace3) : UpperHalfSpace3 :=
  if hx : ∃ x : ι × Γ, 0 < h x.1 ∧ h x.1 * Real.exp (-r) < frameHeight g x p then
    lowerAt g h r hx.choose s p
  else p

/-- Lowering in a frame is continuous. -/
theorem continuous_lowerAt (x : ι × Γ) :
    Continuous fun z : I × UpperHalfSpace3 => lowerAt g h r x z.1 z.2 := by
  by_cases ha : 0 < h x.1 * Real.exp (-r)
  · simp only [lowerAt, dif_pos ha]
    refine (continuous_const_smul _).comp ((continuous_const_smul _).comp ?_)
    have hu : Continuous fun z : I × UpperHalfSpace3 => (g x.1)⁻¹ • x.2 • z.2 :=
      (continuous_const_smul _).comp ((continuous_const_smul _).comp continuous_snd)
    refine continuous_mk (continuous_base.comp hu) ?_ _
    have ht : Continuous fun z : I × UpperHalfSpace3 => frameHeight g x z.2 :=
      continuous_height.comp hu
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ht).add
      ((continuous_subtype_val.comp continuous_fst).mul (ht.min continuous_const))
  · simp only [lowerAt, dif_neg ha]
    exact continuous_snd

/-- A point below the lowered height is fixed. -/
theorem lowerAt_eq_self {x : ι × Γ} {s : I} {p : UpperHalfSpace3}
    (hle : frameHeight g x p ≤ h x.1 * Real.exp (-r)) : lowerAt g h r x s p = p := by
  unfold lowerAt
  split_ifs with ha
  · have ht : interpolatedHeight (h x.1 * Real.exp (-r)) s (frameHeight g x p) =
        frameHeight g x p := by
      rw [interpolatedHeight, min_eq_left hle]
      ring
    have : atHeight ((g x.1)⁻¹ • x.2 • p) _
        (interpolatedHeight_pos ha s (UpperHalfSpace3.height_pos _) :
          0 < interpolatedHeight (h x.1 * Real.exp (-r)) s (frameHeight g x p)) =
        (g x.1)⁻¹ • x.2 • p := UpperHalfSpace3.ext rfl ht
    rw [this, smul_inv_smul, inv_smul_smul]
  · rfl

/-- Lowering depends on a translate only through its heights. -/
theorem lowerAt_congr {i : ι} {γ δ : Γ}
    (hw : ∀ w : UpperHalfSpace3, ((g i)⁻¹ • γ • w).height = ((g i)⁻¹ • δ • w).height) (s : I)
    (p : UpperHalfSpace3) : lowerAt g h r (i, γ) s p = lowerAt g h r (i, δ) s p := by
  unfold lowerAt
  split_ifs with ha
  · set T : UpperHalfSpace3 → UpperHalfSpace3 := fun u => (g i)⁻¹ • δ • γ⁻¹ • g i • u with hT
    have hTd : ∀ a b, dist (T a) (T b) = dist a b := fun a b => by
      simp only [hT, dist_smul, dist_isometry_smul]
    have hTh : ∀ a, (T a).height = a.height := fun a => by
      simp only [hT]
      rw [← hw, smul_inv_smul, inv_smul_smul]
    have hTu : T ((g i)⁻¹ • γ • p) = (g i)⁻¹ • δ • p := by
      simp only [hT, smul_inv_smul, inv_smul_smul]
    have ht : frameHeight g (i, γ) p = frameHeight g (i, δ) p := hw p
    rw [show atHeight ((g i)⁻¹ • δ • p)
        (interpolatedHeight (h i * Real.exp (-r)) s (frameHeight g (i, δ) p))
        (interpolatedHeight_pos ha s (UpperHalfSpace3.height_pos _)) =
      T (atHeight ((g i)⁻¹ • γ • p) _ (interpolatedHeight_pos ha s (UpperHalfSpace3.height_pos _) :
        0 < interpolatedHeight (h i * Real.exp (-r)) s (frameHeight g (i, γ) p))) by
      rw [map_atHeight T hTd hTh, hTu]
      simp only [ht]]
    simp only [hT, smul_inv_smul, inv_smul_smul]
  · rfl

end CoreCover

namespace IsCoreCover

variable (hC : IsCoreCover Γ g h c r)

include hC

/-- Two enlarged horoballs with points within `r` of one another are the same. -/
theorem eq_of_lt_frameHeight {x y : ι × Γ} {p q : UpperHalfSpace3} (hx0 : 0 < h x.1)
    (hy0 : 0 < h y.1) (hp : h x.1 * Real.exp (-r) ≤ frameHeight g x p)
    (hq : h y.1 * Real.exp (-r) ≤ frameHeight g y q) (hpq : dist p q ≤ r) :
    x.1 = y.1 ∧
      ∀ w : UpperHalfSpace3, ((g x.1)⁻¹ • x.2 • w).height = ((g x.1)⁻¹ • y.2 • w).height := by
  -- the nearest point of the horoball itself
  have key : ∀ (z : ι × Γ) (p : UpperHalfSpace3), 0 < h z.1 →
      h z.1 * Real.exp (-r) ≤ frameHeight g z p →
      ∃ p', dist p p' ≤ r ∧ h z.1 ≤ ((g z.1)⁻¹ • z.2 • p').height := by
    intro z p hz0 hzp
    rcases le_or_gt (h z.1) (frameHeight g z p) with hle | hlt
    · exact ⟨p, by simpa using hC.radius_pos.le, hle⟩
    · refine ⟨z.2⁻¹ • g z.1 • atHeight ((g z.1)⁻¹ • z.2 • p) (h z.1) hz0, ?_, ?_⟩
      · rw [← dist_isometry_smul z.2, smul_inv_smul, ← dist_smul (g z.1)⁻¹, inv_smul_smul]
        exact dist_atHeight_le_of_mem hz0 hzp hlt.le
      · rw [smul_inv_smul, inv_smul_smul]
        exact le_rfl
  obtain ⟨p', hp', hph⟩ := key x p hx0 hp
  obtain ⟨q', hq', hqh⟩ := key y q hy0 hq
  refine hC.eq_of_dist_le x.1 y.1 x.2 y.2 p' q' hph hqh ?_
  linarith [dist_triangle p' p q', dist_triangle p q q', dist_comm p' p, hC.radius_pos]

/-- Near a point above the enlarged horoball `x`, lowering is lowering in the frame of `x`. -/
theorem lowering_eq_lowerAt {x : ι × Γ} {p q : UpperHalfSpace3} (hx0 : 0 < h x.1)
    (hq : h x.1 * Real.exp (-r) < frameHeight g x q) (hpq : dist p q ≤ r) (s : I) :
    lowering Γ g h r s p = lowerAt g h r x s p := by
  unfold lowering
  split_ifs with hy
  · obtain ⟨hy0, hyp⟩ := hy.choose_spec
    obtain ⟨⟨i, γ⟩, hx⟩ : ∃ y, hy.choose = y := ⟨_, rfl⟩
    rw [hx] at hy0 hyp ⊢
    obtain ⟨j, δ⟩ := x
    obtain ⟨rfl, hw⟩ := hC.eq_of_lt_frameHeight hy0 hx0 hyp.le hq.le hpq
    exact lowerAt_congr hw s p
  · simp only [not_exists, not_and, not_lt] at hy
    exact (lowerAt_eq_self (hy x hx0)).symm

/-- Lowering is continuous. -/
theorem continuous_lowering :
    Continuous fun z : I × UpperHalfSpace3 => lowering Γ g h r z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨s, p⟩ => ?_
  have hU : univ ×ˢ ball p (r / 2) ∈ 𝓝 (s, p) :=
    prod_mem_nhds Filter.univ_mem (ball_mem_nhds p (half_pos hC.radius_pos))
  by_cases hex : ∃ x : ι × Γ, ∃ q ∈ ball p (r / 2),
      0 < h x.1 ∧ h x.1 * Real.exp (-r) < frameHeight g x q
  · obtain ⟨x, q, hq, hx0, hxq⟩ := hex
    refine (continuous_lowerAt (g := g) (h := h) (r := r) x).continuousAt.congr ?_
    filter_upwards [hU] with z hz
    refine (hC.lowering_eq_lowerAt hx0 hxq ?_ z.1).symm
    linarith [dist_triangle_right z.2 q p, mem_ball.1 hz.2, mem_ball.1 hq]
  · refine continuous_snd.continuousAt.congr ?_
    filter_upwards [hU] with z hz
    rw [lowering, dif_neg fun ⟨x, hx0, hx⟩ => hex ⟨x, z.2, hz.2, hx0, hx⟩]

/-- Lowering keeps the core region, and lowering fully takes every point into it. -/
theorem lowering_mem_coreRegion (hpos : ∀ i, 0 < h i) {s : I} {p : UpperHalfSpace3}
    (hp : (s : ℝ) = 1 ∨ p ∈ coreRegion Γ g h) : lowering Γ g h r s p ∈ coreRegion Γ g h := by
  have hexp : Real.exp (-r) < 1 := Real.exp_lt_one_iff.2 (by linarith [hC.radius_pos])
  unfold lowering
  split_ifs with hx
  · obtain ⟨hx0, hxp⟩ := hx.choose_spec
    set x := hx.choose
    have ha : 0 < h x.1 * Real.exp (-r) := mul_pos hx0 (Real.exp_pos _)
    set q := lowerAt g h r x s p
    have hq : frameHeight g x q =
        interpolatedHeight (h x.1 * Real.exp (-r)) s (frameHeight g x p) := by
      simp only [q, lowerAt, dif_pos ha, frameHeight, smul_inv_smul, inv_smul_smul]
      rfl
    rw [interpolatedHeight, min_eq_right hxp.le] at hq
    have hlow : h x.1 * Real.exp (-r) ≤ frameHeight g x q := by
      rw [hq]
      nlinarith [s.2.2]
    have hup : frameHeight g x q < h x.1 := by
      rw [hq]
      rcases hp with hs | hp
      · rw [hs]
        nlinarith
      · nlinarith [show frameHeight g x p < h x.1 from hp x.1 x.2, s.2.1, s.2.2,
          mul_le_of_le_one_right hx0.le hexp.le]
    intro j δ
    refine lt_of_not_ge fun hle => ?_
    obtain ⟨rfl, hw⟩ := hC.eq_of_lt_frameHeight (x := x) (y := (j, δ)) (p := q) (q := q) hx0
      (hpos j) hlow
      ((mul_le_of_le_one_right (hpos j).le hexp.le).trans hle)
      (by simpa using hC.radius_pos.le)
    exact hup.not_ge (hle.trans_eq (hw q).symm)
  · simp only [not_exists, not_and, not_lt] at hx
    exact fun i γ => (hx (i, γ) (hpos i)).trans_lt (by nlinarith [hpos i])

/-- The core region is contractible. -/
theorem contractibleSpace_coreRegion (hpos : ∀ i, 0 < h i) :
    ContractibleSpace (coreRegion Γ g h) := by
  rw [contractible_iff_id_nullhomotopic]
  let ρ : C(UpperHalfSpace3, coreRegion Γ g h) :=
    ⟨fun p => ⟨lowering Γ g h r 1 p, hC.lowering_mem_coreRegion hpos (Or.inl rfl)⟩,
      (hC.continuous_lowering.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let incl : C(coreRegion Γ g h, UpperHalfSpace3) := ⟨Subtype.val, continuous_subtype_val⟩
  have h0 : ∀ p : UpperHalfSpace3, lowering Γ g h r 0 p = p := fun p => by
    unfold lowering
    split_ifs with hx
    · have ha : 0 < h hx.choose.1 * Real.exp (-r) :=
        mul_pos hx.choose_spec.1 (Real.exp_pos _)
      rw [lowerAt, dif_pos ha]
      conv_rhs => rw [← inv_smul_smul hx.choose.2 p, ← smul_inv_smul (g hx.choose.1)
        (hx.choose.2 • p)]
      refine congrArg _ (congrArg _ (UpperHalfSpace3.ext rfl ?_))
      simp [atHeight, interpolatedHeight, frameHeight]
    · rfl
  have H : (ContinuousMap.id (coreRegion Γ g h)).Homotopic (ρ.comp incl) :=
    ⟨{ toFun := fun z => ⟨lowering Γ g h r z.1 z.2,
          hC.lowering_mem_coreRegion hpos (Or.inr z.2.2)⟩
       continuous_toFun := (hC.continuous_lowering.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
       map_zero_left := fun z => Subtype.ext (h0 z)
       map_one_left := fun _ => rfl }⟩
  obtain ⟨q, hq⟩ := ((id_nullhomotopic UpperHalfSpace3).comp_left incl).comp_right ρ
  exact ⟨q, H.trans hq⟩

/-- The core region is simply connected. -/
theorem simplyConnectedSpace_coreRegion (hpos : ∀ i, 0 < h i) :
    SimplyConnectedSpace (coreRegion Γ g h) :=
  have := hC.contractibleSpace_coreRegion hpos
  inferInstance

/-- The core region is connected. -/
theorem isPathConnected_coreRegion (hpos : ∀ i, 0 < h i) :
    IsPathConnected (coreRegion Γ g h) :=
  have := hC.contractibleSpace_coreRegion hpos
  isPathConnected_iff_pathConnectedSpace.2 inferInstance

/-- Any two cells with points are joined by a chain of meeting cells. -/
theorem reflTransGen_meets (hopen : IsOpen (coreRegion Γ g h)) (hpos : ∀ i, 0 < h i)
    {x y : Γ × V} (hx : (cell g h c r x).Nonempty) (hy : (cell g h c r y).Nonempty) :
    Relation.ReflTransGen (fun a b => (cell g h c r a ∩ cell g h c r b).Nonempty) x y := by
  set R := Relation.ReflTransGen fun a b => (cell g h c r a ∩ cell g h c r b).Nonempty
  refine (eq_of_forall_meet (hC.isPathConnected_coreRegion hpos).isConnected.isPreconnected
    (fun a => isOpen_ball.inter hopen) hC.coreRegion_subset_iUnion_cell (fun a => R x a)
    (fun a b hab => ?_) (hx.mono fun p hp => ⟨hp, hp.2⟩) (hy.mono fun p hp => ⟨hp, hp.2⟩)).mp
      Relation.ReflTransGen.refl
  exact propext ⟨fun ha => ha.tail hab, fun hb => hb.tail (inter_comm (cell g h c r a) _ ▸ hab)⟩

end IsCoreCover

/-- The strip below a horoball is simply connected. -/
theorem CoreCover.simplyConnectedSpace_endStrip {i : ι} (hi : 0 < h i) (hr : 0 < r) :
    SimplyConnectedSpace (endStrip g h r i) := by
  have hemb : IsEmbedding fun p : UpperHalfSpace3 => ((g i)⁻¹ • p).toEuclidean :=
    isOpenEmbedding_toEuclidean.isEmbedding.comp (Homeomorph.smul (g i)⁻¹).isEmbedding
  set S : Set (EuclideanSpace ℝ (Fin 3)) := {v | h i * Real.exp (-r) < v 2} ∩ {v | v 2 < h i}
  have himage : (fun p : UpperHalfSpace3 => ((g i)⁻¹ • p).toEuclidean) '' endStrip g h r i = S := by
    refine Subset.antisymm (by rintro v ⟨p, hp, rfl⟩; exact hp) fun v hv => ?_
    have h2 : 0 < v 2 := (mul_pos hi (Real.exp_pos _)).trans hv.1
    obtain ⟨q, rfl⟩ : v ∈ range toEuclidean := by rwa [range_toEuclidean]
    exact ⟨g i • q, by rw [endStrip, mem_ofPred_eq, inv_smul_smul]; exact hv,
      congrArg toEuclidean (inv_smul_smul (g i) q)⟩
  have hS : Convex ℝ S := (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _).inter
    (convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
  have hlt : h i * Real.exp (-r) < h i :=
    mul_lt_of_lt_one_right hi (Real.exp_lt_one_iff.2 (by linarith))
  obtain ⟨t, ht⟩ := exists_between hlt
  have hne : S.Nonempty := ⟨!₂[0, 0, t], by simpa [S] using ht⟩
  have := hS.contractibleSpace hne
  have : SimplyConnectedSpace ((fun p : UpperHalfSpace3 => ((g i)⁻¹ • p).toEuclidean) ''
      endStrip g h r i) := by
    rw [himage]
    infer_instance
  exact hemb.isSimplyConnected_image.1 this

end Canon

end
