/-
The field of a cut manifold from fields on the pieces.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Identification

/-!
# Glued fields

Fields on the pieces of a cut manifold with necks which have the direction of the end fields where
the exhaustions are above one glue to a field of the manifold: it has their directions, read in the
frames of the pieces, and the direction of the field of the necks on the collar of the seams.
With other thresholds the collar shrinks to an open region around the middle tori.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.exists_middleRegion`: the region.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_gluedField_of_le`: fields with any thresholds.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_gluedField`: the field.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut

/-- **The region around the middle tori** where the exhaustions of the pieces are above given
numbers. -/
theorem exists_middleRegion {M : TorusManifold} {ι : Type} [Finite ι] {P : ι → TorusManifold}
    {C : TorusCut M P} {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H}
    {d : ∀ a, (P a).Data (b a)} (T : ι → ℝ) :
    ∃ O : Set M.carrier, IsOpen O ∧ C.seamMiddle d ⊆ O ∧ O ⊆ C.seamRegion d 1 ∧
      (∀ a z, C.pushed d a z ∈ O → T a < (d a).exhaustion z) ∧
      ∀ x ∈ C.seamRegion d 1, (∀ a z, C.pushed d a z = x → T a < (d a).exhaustion z) → x ∈ O := by
  refine ⟨C.seamRegion d 1 \ ⋃ a, C.pushed d a '' {z | (d a).exhaustion z ≤ T a},
    (IsMatched.isOpen_seamRegion 1).sdiff (isCompact_iUnion fun a =>
      ((d a).isCompact_le (T a)).image (C.pushed d a).continuous).isClosed,
    fun x hx => ⟨seamMiddle_subset_seamRegion one_pos hx, fun hm => ?_⟩, sdiff_subset,
    fun a z hz => not_le.1 fun hle => hz.2 (mem_iUnion.2 ⟨a, z, hle, rfl⟩),
    fun x hx hT => ⟨hx, fun hm => ?_⟩⟩ <;>
  obtain ⟨a, z, hle, rfl⟩ := mem_iUnion.1 hm
  · have hmem : C.pushed d a z ∈ ⋃ a, range (C.pushed d a) :=
      mem_iUnion.2 ⟨a, mem_range_self z⟩
    rw [IsMatched.iUnion_range_pushed] at hmem
    exact hmem hx
  · exact not_lt.2 hle (hT a z rfl)

namespace Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d)

omit N in
/-- A point of a piece which enters the collar is beyond distance one along its end. -/
theorem one_lt_exhaustion_of_pushed_mem (h : C.IsMatched d r) (a : ι) {z : (P a).carrier}
    (hz : C.pushed d a z ∈ C.seamRegion d 1) : 1 < (d a).exhaustion z := by
  obtain ⟨i, u, hu, rfl⟩ := (h.pushed_mem_seamRegion_iff a z).1 hz
  have h1 : 1 < u 2 := strictMono_seamPush.lt_iff_lt.1 (by
    rw [seamPush_eq_sub_three (by norm_num : (-2 : ℝ) ≤ 1) (by norm_num)]
    linarith)
  rwa [(d a).exhaustion_endMap _ (one_pos.trans h1)]

omit N in
/-- The pushed pieces are apart, point by point. -/
theorem injective_pushed_sigma :
    Injective fun q : Σ a, (P a).carrier => C.pushed d q.1 q.2 := by
  rintro ⟨a, z⟩ ⟨a', z'⟩ (e : C.pushed d a z = C.pushed d a' z')
  obtain rfl : a = a' := by
    by_contra hne
    exact disjoint_left.1 (C.disjoint_range_pushed d hne) ⟨z, rfl⟩ ⟨z', e.symm⟩
  rw [(C.isOpenEmbedding_pushed d a).injective e]

/-- **Fields on the pieces glue** when they have the direction of the end fields where the
exhaustions are above given numbers: the glued field has that of the neck around the middle tori. -/
theorem exists_gluedField_of_le [Finite ι] (T : ι → ℝ) (v : ∀ a, (P a).Field)
    (hv : ∀ a, IsEndField (d a).isFrame (d a).endField (v a))
    (hvd : ∀ a z, T a < (d a).exhaustion z →
      direction (d a).isFrame (v a) z = direction (d a).isFrame (d a).endField z) :
    ∃ u : M.Field, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ (∀ x, u x ≠ 0) ∧
      (∀ a z, direction N.isFrame u (C.pushed d a z) = direction (N.isFrame_piece a) (v a) z) ∧
      ∀ x ∈ C.seamRegion d 1, (∀ a z, C.pushed d a z = x → T a < (d a).exhaustion z) →
        direction N.isFrame u x = direction N.isFrame N.field x := by
  obtain ⟨O, hO, hmid, -, hOT, hOmem⟩ := C.exists_middleRegion (d := d) T
  set Φ : (Σ a, (P a).carrier) → M.carrier := fun q => C.pushed d q.1 q.2
  have hΦ : Injective Φ := injective_pushed_sigma
  set w : M.carrier → Fin 3 → ℝ := Function.extend Φ
    (fun q => direction (N.isFrame_piece q.1) (v q.1) q.2) (direction N.isFrame N.field)
  have hwp : ∀ a z, w (C.pushed d a z) = direction (N.isFrame_piece a) (v a) z := fun a z =>
    hΦ.extend_apply _ _ ⟨a, z⟩
  have hwU : ∀ x ∈ O, w x = direction N.isFrame N.field x := fun x hx => by
    by_cases hr : ∃ q, Φ q = x
    · obtain ⟨⟨a, z⟩, rfl⟩ := hr
      show w (C.pushed d a z) = direction N.isFrame N.field (C.pushed d a z)
      rw [hwp, N.direction_pushed,
        direction_eq_mulVec (d a).isFrame (N.isFrame_piece a) (N.frameMatrix_mul_transpose a z),
        direction_eq_mulVec (d a).isFrame (N.isFrame_piece a) (N.frameMatrix_mul_transpose a z),
        hvd a z (hOT a z hx)]
    · exact Function.extend_apply' _ _ _ hr
  have hout : ∀ x ∉ O, ∃ a z, C.pushed d a z = x := fun x hx => by
    have hm : x ∈ ⋃ a, range (C.pushed d a) := by
      rw [IsMatched.iUnion_range_pushed]
      exact fun hm => hx (hmid hm)
    obtain ⟨a, z, hz⟩ := mem_iUnion.1 hm
    exact ⟨a, z, hz⟩
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w := fun x => by
    by_cases hx : x ∈ O
    · exact (N.contMDiff_direction x).congr_of_eventuallyEq
        (eventually_of_mem (hO.mem_nhds hx) hwU)
    · obtain ⟨a, z, rfl⟩ := hout x hx
      refine ((C.isLocalDiffeomorph_pushed d a z).contMDiffAt_comp_iff).1 ?_
      rw [show w ∘ C.pushed d a = direction (N.isFrame_piece a) (v a) from funext (hwp a)]
      exact SeibergWitten.contMDiff_direction _ _ (hv a).contMDiff (hv a).ne_zero z
  have hw1 : ∀ x, w x ⬝ᵥ w x = 1 := fun x => by
    by_cases hx : x ∈ O
    · rw [hwU x hx]
      simpa [dotProduct, sq] using N.sum_direction_sq x
    · obtain ⟨a, z, rfl⟩ := hout x hx
      rw [hwp]
      exact dotProduct_direction_self _ _ ((hv a).ne_zero z)
  obtain ⟨u, hu, hu0, hud⟩ := Cylinder.exists_field_direction hw hw1 N.isFrame
  exact ⟨u, hu, hu0, fun a z => by rw [hud, hwp],
    fun x hx hT => by rw [hud, hwU x (hOmem x hx hT)]⟩

/-- **Fields on the pieces glue.** -/
theorem exists_gluedField [Finite ι] (h : C.IsMatched d r) (v : ∀ a, (P a).Field)
    (hv : ∀ a, IsEndField (d a).isFrame (d a).endField (v a))
    (hvd : ∀ a z, 1 < (d a).exhaustion z →
      direction (d a).isFrame (v a) z = direction (d a).isFrame (d a).endField z) :
    ∃ u : M.Field, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ (∀ x, u x ≠ 0) ∧
      (∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x) ∧
      ∀ a z, direction N.isFrame u (C.pushed d a z) = direction (N.isFrame_piece a) (v a) z := by
  obtain ⟨u, hu, hu0, hup, huU⟩ := N.exists_gluedField_of_le (fun _ => 1) v hv hvd
  exact ⟨u, hu, hu0, fun x hx => huU x hx fun a z e =>
    one_lt_exhaustion_of_pushed_mem h a (e ▸ hx), hup⟩

end Neck

end SeibergWitten.TorsionSide.TorusCut

end
