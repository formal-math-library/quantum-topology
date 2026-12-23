/-
Implanting a homeomorphism of the unit disc of a planar chart which fixes the centre.
-/
import Canon.Lemmas.MarkedSurface.PlanarImplant
import Canon.Lemmas.Topology.AlexanderTrick

/-!
# Moving a subset by a homeomorphism of a chart disc which fixes the centre

A homeomorphism `H` of the plane which is the identity off the open unit disc and fixes the
centre is isotopic to the identity by the Alexander trick, through homeomorphisms with the same
two properties.  Carried to a Hausdorff space by a planar chart whose image contains the closed
disc, it moves every subset `L` by an ambient isotopy which fixes the marked points, provided
that the only marked point over the disc is the centre: the new subset agrees with `L` off the
disc of the chart, and its picture in the chart is the image under `H` of the picture of `L`.

* `MarkedSurface.exists_isotopy_closedBall_of_apply_zero`: the Alexander trick on the round
  disc, the centre staying fixed.
* `MarkedSurface.ambientIsotopic_implant_closedBall`: the move.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- A homeomorphism of the plane which is the identity off the open unit disc maps the closed
unit disc into itself. -/
private theorem norm_apply_le_one {H : ℂ ≃ₜ ℂ} (hH : ∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : ‖H z‖ ≤ 1 := by
  by_contra h
  have h2 : H.symm (H z) = H z := by
    rw [H.symm_apply_eq, hH _ (not_le.1 h).le]
  rw [H.symm_apply_apply] at h2
  exact h (h2 ▸ hz)

/-- **The Alexander trick on the disc, the centre staying fixed.**  A homeomorphism `H` of the
plane which is the identity off the open unit disc and fixes the centre is the time-one map of a
continuous family `G t`, `0 ≤ t ≤ 1`, of bijections of the plane with continuous inverses
`G' t`, which starts at the identity, never moves a point outside the closed disc and never moves
the centre. -/
theorem exists_isotopy_closedBall_of_apply_zero (H : ℂ ≃ₜ ℂ) (hH : ∀ z : ℂ, 1 ≤ ‖z‖ → H z = z)
    (hH0 : H 0 = 0) :
    ∃ G G' : unitInterval → ℂ → ℂ, Continuous (fun x : unitInterval × ℂ => G x.1 x.2) ∧
      (∀ t, Continuous (G' t)) ∧ (∀ t z, G' t (G t z) = z) ∧ (∀ t z, G t (G' t z) = z) ∧
      (∀ t z, z ∉ closedBall (0 : ℂ) 1 → G t z = z) ∧ (∀ z, G 0 z = z) ∧
      (∀ z, G 1 z = H z) ∧ ∀ t, G t 0 = 0 := by
  have hHs : ∀ z : ℂ, 1 ≤ ‖z‖ → H.symm z = z := fun z hz => by
    rw [H.symm_apply_eq, hH z hz]
  -- the homeomorphism and its inverse as self-maps of the closed unit disc
  let k : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun x =>
    ⟨H x, mem_closedBall_zero_iff.2 (norm_apply_le_one hH (mem_closedBall_zero_iff.1 x.2))⟩
  let k' : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun x =>
    ⟨H.symm x, mem_closedBall_zero_iff.2 (norm_apply_le_one hHs (mem_closedBall_zero_iff.1 x.2))⟩
  have hkc : Continuous k := (H.continuous.comp continuous_subtype_val).subtype_mk _
  have hk'c : Continuous k' := (H.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hkfix : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k x = x := fun x hx =>
    Subtype.ext (hH _ hx.ge)
  have hk'fix : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k' x = x := fun x hx =>
    Subtype.ext (hHs _ hx.ge)
  have hkk' : k ∘ k' = id := funext fun x => Subtype.ext (H.apply_symm_apply _)
  have hk'k : k' ∘ k = id := funext fun x => Subtype.ext (H.symm_apply_apply _)
  -- the Alexander family of the identity is the identity
  have hid : ∀ (t : ℝ) (x : ℂ), AlexanderTrick.family
      (id : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) (t, x) = x := by
    intro t x
    rcases eq_or_ne t 0 with rfl | ht
    · rw [AlexanderTrick.family_zero]
    · rw [AlexanderTrick.family_of_ne_zero _ ht, AlexanderTrick.ext_id, smul_smul,
        mul_inv_cancel₀ ht, one_smul]
  refine ⟨fun t z => AlexanderTrick.family k ((t : ℝ), z),
    fun t z => AlexanderTrick.family k' ((t : ℝ), z), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (AlexanderTrick.continuous_family hkc).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro t
    exact (AlexanderTrick.continuous_family hk'c).comp (continuous_const.prodMk continuous_id)
  · intro t z
    show AlexanderTrick.family k' ((t : ℝ), AlexanderTrick.family k ((t : ℝ), z)) = z
    rw [AlexanderTrick.family_comp hk'fix hkfix, hk'k, hid]
  · intro t z
    show AlexanderTrick.family k ((t : ℝ), AlexanderTrick.family k' ((t : ℝ), z)) = z
    rw [AlexanderTrick.family_comp hkfix hk'fix, hkk', hid]
  · intro t z hz
    have hz1 : 1 < ‖z‖ := not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)
    show AlexanderTrick.family k ((t : ℝ), z) = z
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · rw [← h0, AlexanderTrick.family_zero]
    · have hy : 1 ≤ ‖(t : ℝ)⁻¹ • z‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
        have h1 : 1 ≤ (t : ℝ)⁻¹ := (one_le_inv₀ h0).2 t.2.2
        nlinarith
      rw [AlexanderTrick.family_of_ne_zero k h0.ne', AlexanderTrick.ext_of_one_le hkfix hy,
        smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  · intro z
    show AlexanderTrick.family k ((0 : ℝ), z) = z
    rw [AlexanderTrick.family_zero]
  · intro z
    show AlexanderTrick.family k ((1 : ℝ), z) = H z
    rw [AlexanderTrick.family_one]
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · rw [AlexanderTrick.ext_of_norm_le k hz]
    · rw [AlexanderTrick.ext_of_one_le hkfix hz.le, hH z hz.le]
  · intro t
    show AlexanderTrick.family k ((t : ℝ), (0 : ℂ)) = 0
    rcases eq_or_ne (t : ℝ) 0 with h0 | h0
    · rw [h0, AlexanderTrick.family_zero]
    · have h1 : ‖(t : ℝ)⁻¹ • (0 : ℂ)‖ ≤ 1 := by
        rw [smul_zero, norm_zero]
        exact zero_le_one
      rw [AlexanderTrick.family_of_ne_zero k h0, AlexanderTrick.ext_of_norm_le k h1]
      show (t : ℝ) • H ((t : ℝ)⁻¹ • (0 : ℂ)) = 0
      rw [smul_zero, hH0, smul_zero]

/-- A homeomorphism `H` of the plane which is the identity off the open unit disc and fixes the
centre, carried to the surface by a planar chart whose image contains the closed disc, no marked
point lying over the disc except over its centre, moves every subset by an ambient isotopy of
the marked surface: the new subset agrees with the old one off the disc of the chart, and its
picture in the chart is the image of the old picture under `H`. -/
theorem ambientIsotopic_implant_closedBall [T2Space S] (f : OpenPartialHomeomorph S ℂ)
    (hf : closedBall (0 : ℂ) 1 ⊆ f.target) (hM : ∀ x ∈ f.source ∩ M, ‖f x‖ ≤ 1 → f x = 0)
    (H : ℂ ≃ₜ ℂ) (hH : ∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) (hH0 : H 0 = 0) (L : Set S) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧
      L' \ f.symm '' closedBall (0 : ℂ) 1 = L \ f.symm '' closedBall (0 : ℂ) 1 ∧
      f '' (L' ∩ f.source) = H '' (f '' (L ∩ f.source)) := by
  obtain ⟨G, G', hG, hG', hl, hr, hsupp, h0, h1, hG0⟩ :=
    exists_isotopy_closedBall_of_apply_zero H hH hH0
  obtain ⟨h, hcont, hrefl, hoff, hon⟩ :=
    exists_isotopy_of_chart f (isCompact_closedBall 0 1) hf G G' hG hG' hl hr hsupp h0
  have hDs : ∀ x, x ∉ f.source → x ∉ f.symm '' closedBall (0 : ℂ) 1 := by
    rintro _ hx ⟨z, hz, rfl⟩
    exact hx (f.map_target (hf hz))
  have hHt : ∀ z ∈ f.target, H z ∈ f.target := fun z hz => by
    rcases le_or_gt ‖z‖ 1 with h | h
    · exact hf (mem_closedBall_zero_iff.2 (norm_apply_le_one hH h))
    · rw [hH z h.le]
      exact hz
  -- the time-one map in the chart
  have hone : ∀ x ∈ f.source, h 1 x ∈ f.source ∧ f (h 1 x) = H (f x) := fun x hx => by
    have ht : H (f x) ∈ f.target := hHt _ (f.map_source hx)
    rw [hon 1 x hx, h1]
    exact ⟨f.map_target ht, f.right_inv ht⟩
  refine ⟨h 1 '' L, ⟨h, hcont, hrefl, fun t x hx => ?_, rfl⟩, ?_, ?_⟩
  · -- the marked points stay fixed
    by_cases hxC : x ∈ f.symm '' closedBall (0 : ℂ) 1
    · obtain ⟨z, hz1, rfl⟩ := hxC
      have hs : f.symm z ∈ f.source := f.map_target (hf hz1)
      have hfz : f (f.symm z) = z := f.right_inv (hf hz1)
      have h2 : f (f.symm z) = 0 :=
        hM _ ⟨hs, hx⟩ (by rw [hfz]; exact mem_closedBall_zero_iff.1 hz1)
      rw [hon t _ hs, h2, hG0 t, ← h2, f.left_inv hs]
    · exact hoff t x hxC
  · -- nothing changes off the disc of the chart
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hxC⟩
      by_cases hyC : y ∈ f.symm '' closedBall (0 : ℂ) 1
      · exfalso
        obtain ⟨z, hz1, rfl⟩ := hyC
        have hs : f.symm z ∈ f.source := f.map_target (hf hz1)
        have hfz : f (f.symm z) = z := f.right_inv (hf hz1)
        refine hxC ⟨H z, mem_closedBall_zero_iff.2
          (norm_apply_le_one hH (mem_closedBall_zero_iff.1 hz1)), ?_⟩
        rw [hon 1 _ hs, h1, hfz]
      · rw [hoff 1 y hyC] at hxC ⊢
        exact ⟨hy, hxC⟩
    · rintro ⟨hxL, hxC⟩
      exact ⟨⟨x, hxL, hoff 1 x hxC⟩, hxC⟩
  · -- the picture in the chart
    ext w
    constructor
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hxs⟩, rfl⟩
      have hys : y ∈ f.source := by
        by_contra hys
        rw [hoff 1 y (hDs y hys)] at hxs
        exact hys hxs
      exact ⟨f y, ⟨y, ⟨hy, hys⟩, rfl⟩, ((hone y hys).2).symm⟩
    · rintro ⟨_, ⟨y, ⟨hy, hys⟩, rfl⟩, rfl⟩
      exact ⟨h 1 y, ⟨⟨y, hy, rfl⟩, (hone y hys).1⟩, (hone y hys).2⟩

end MarkedSurface
