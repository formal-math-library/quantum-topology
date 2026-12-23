import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Cut

/-!
# Shifting the height

The weight above the third coordinate is scaled to a new height and the part below it is scaled
with it; so a surface of constant height goes to another, and the sides of the triangles to sides
whose width is scaled by the lower factor.

## Main definitions

* `Canon.ChainMail.levelShift`: the shift of the height by a function;
* `Canon.ChainMail.slab`: the points whose height lies between two bounds.
-/

open Set

noncomputable section

namespace Canon.ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The height. -/
def height (x : Space T) : ℝ := cutHeight 3 x.1

/-- The height is continuous. -/
theorem continuous_height : Continuous (height : Space T → ℝ) :=
  continuous_cutHeight.comp continuous_subtype_val

/-- The points whose height lies in an interval. -/
def slab (T : OrientedSingularManifold V) (a b : ℝ) : Set (Space T) :=
  {x | a ≤ height x ∧ height x ≤ b}

/-- A slab is compact. -/
theorem isCompact_slab (a b : ℝ) : IsCompact (slab T a b) :=
  ((isClosed_le continuous_const continuous_height).inter
    (isClosed_le continuous_height continuous_const)).isCompact

/-- The point moved to the height `φ (height x)`. -/
def levelShift (φ : ℝ → ℝ) (x : Space T) : Space T :=
  rescale 3 (φ (height x) / height x) ((1 - φ (height x)) / (1 - height x)) x

variable {φ : ℝ → ℝ} {x : Space T}

/-- The coordinates of a shifted point. -/
theorem levelShift_val (h0 : 0 < height x) (h1 : height x < 1) (hφ0 : 0 ≤ φ (height x))
    (hφ1 : φ (height x) ≤ 1) :
    (levelShift φ x).1 =
      scaleParts 3 (φ (height x) / height x) ((1 - φ (height x)) / (1 - height x)) x.1 := by
  refine rescale_val (div_nonneg hφ0 h0.le) (div_nonneg (sub_nonneg.2 hφ1) (sub_nonneg.2 h1.le)) ?_
  rw [show cutHeight 3 x.1 = height x from rfl, div_mul_cancel₀ _ h0.ne',
    div_mul_cancel₀ _ (sub_pos.2 h1).ne', add_sub_cancel]

/-- A shift gives the prescribed height. -/
theorem height_levelShift (h0 : 0 < height x) (h1 : height x < 1) (hφ0 : 0 ≤ φ (height x))
    (hφ1 : φ (height x) ≤ 1) : height (levelShift φ x) = φ (height x) := by
  rw [height, levelShift_val h0 h1 hφ0 hφ1, cutHeight_scaleParts_of_ge (div_nonneg hφ0 h0.le)
    (div_nonneg (sub_nonneg.2 hφ1) (sub_nonneg.2 h1.le)) le_rfl]
  exact div_mul_cancel₀ _ h0.ne'

/-- A shift does nothing where the height is kept. -/
theorem levelShift_eq_self (h0 : 0 < height x) (h1 : height x < 1) (h : φ (height x) = height x) :
    levelShift φ x = x := by
  apply Subtype.ext
  rw [levelShift_val h0 h1 (h.symm ▸ h0.le) (h.symm ▸ h1.le), h, div_self h0.ne',
    div_self (sub_pos.2 h1).ne', scaleParts_one]

/-- Two shifts make one. -/
theorem levelShift_levelShift {ψ : ℝ → ℝ} (h0 : 0 < height x) (h1 : height x < 1)
    (hφ0 : 0 < φ (height x)) (hφ1 : φ (height x) < 1) (hψ : ψ (φ (height x)) = height x) :
    levelShift ψ (levelShift φ x) = x := by
  have hh := height_levelShift h0 h1 hφ0.le hφ1.le
  apply Subtype.ext
  rw [levelShift_val (by rwa [hh]) (by rwa [hh]) (by rw [hh, hψ]; exact h0.le)
    (by rw [hh, hψ]; exact h1.le), hh, hψ, levelShift_val h0 h1 hφ0.le hφ1.le,
    scaleParts_scaleParts (div_nonneg hφ0.le h0.le)
      (div_nonneg (sub_nonneg.2 hφ1.le) (sub_nonneg.2 h1.le)),
    div_mul_div_cancel₀ hφ0.ne', div_self h0.ne', div_mul_div_cancel₀ (sub_pos.2 hφ1).ne',
    div_self (sub_pos.2 h1).ne', scaleParts_one]

/-- A shift is continuous on a slab inside the open interval. -/
theorem continuousOn_levelShift {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hφ : ContinuousOn φ (Icc a b)) (hmaps : MapsTo φ (Icc a b) (Icc 0 1)) :
    ContinuousOn (levelShift φ : Space T → Space T) (slab T a b) := by
  have hh : ContinuousOn (height : Space T → ℝ) (slab T a b) := continuous_height.continuousOn
  have hφh : ContinuousOn (fun x : Space T => φ (height x)) (slab T a b) :=
    hφ.comp hh fun x hx => hx
  refine continuousOn_rescale
    (hφh.div hh fun x hx => (ha.trans_le hx.1).ne')
    ((continuousOn_const.sub hφh).div (continuousOn_const.sub hh) fun x hx =>
      (sub_pos.2 (hx.2.trans_lt hb)).ne') fun x hx => ?_
  have h0 : 0 < height x := ha.trans_le hx.1
  have h1 : height x < 1 := hx.2.trans_lt hb
  obtain ⟨hy0, hy1⟩ := hmaps (x := height x) hx
  refine ⟨div_nonneg hy0 h0.le, div_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 h1.le), ?_⟩
  rw [show cutHeight 3 x.1 = height x from rfl, div_mul_cancel₀ _ h0.ne',
    div_mul_cancel₀ _ (sub_pos.2 h1).ne', add_sub_cancel]

/-- A shift keeps the sides of the triangles, their width scaled by the lower factor. -/
theorem levelShift_mem_triangleSide {δ δ' : ℝ} {s : T.Simplex 2} (h0 : 0 < height x)
    (h1 : height x < 1) (hφ0 : 0 ≤ φ (height x)) (hφ1 : φ (height x) ≤ 1)
    (hδ' : δ * ((1 - φ (height x)) / (1 - height x)) ≤ δ') (hx : x ∈ triangleSide T δ s) :
    levelShift φ x ∈ triangleSide T δ' s := by
  intro u hu
  rw [levelShift_val h0 h1 hφ0 hφ1]
  set p := φ (height x) / height x
  set m := (1 - φ (height x)) / (1 - height x)
  have hp : 0 ≤ p := div_nonneg hφ0 h0.le
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.2 hφ1) (sub_nonneg.2 h1.le)
  obtain ⟨hxu, hxi⟩ := hx u hu
  refine ⟨?_, fun i => monotone_scale hp hm (kth 3 x.1) (hxi i)⟩
  have hle : x.1 u ≤ kth 3 x.1 := by
    rcases (coord_nonneg x u).eq_or_lt with h | h
    · rw [← h]; exact kth_nonneg 3 _
    · refine (le_kth_iff h).2 ⟨s.vertices, s.card_vertices, fun v hv => ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact hxi i
  have he : scaleParts 3 p m x.1 u = x.1 u * m := by
    rw [scaleParts, upper, lower, max_eq_right (sub_nonpos.2 hle), min_eq_left hle]
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_right hxu hm).trans hδ'

end Canon.ChainMail

end
