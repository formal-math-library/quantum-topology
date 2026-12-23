import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Homotopy
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.CkMonotone

/-!
# The tracks of layers

Layers of crossings that bring every strand back give tracks of the slots `1, …, m` in the
rectangle under the box. Layers one on top of the other give concatenated tracks and inverse
layers the reversed ones, up to homotopy.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.PlaneMotion

open BraidWord (Layer box)
open BraidWord.Layer

/-- The point of the plane under the slot `p`. -/
def slotPoint (p : ℕ) : ℂ := ⟨(p : ℝ) + 1, 0⟩

lemma slotPoint_injective : Function.Injective slotPoint := fun p q h => by
  simpa [slotPoint] using congrArg Complex.re h

/-- The points under the `m` slots. -/
def slots (m : ℕ) : Set ℂ := range fun p : Fin m => slotPoint p

/-- The rectangle under the box. -/
def rect (m : ℕ) : Set ℂ := {w | w.re ∈ Icc (0 : ℝ) (m + 1) ∧ w.im ∈ Icc (-1 : ℝ) 1}

variable {m : ℕ}

lemma slab_rect : slab (rect m) = box m := by
  ext y
  simp [slab, rect, box, shadow, and_assoc]

lemma point_slotPoint (p : Fin m) (z : ℝ) :
    point (slotPoint p) z = BraidWord.strand ([] : BraidWord m) p z := by
  rw [BraidWord.strand_nil]
  rfl

lemma slab_slots : slab (slots m) = BraidWord.geometricBraid ([] : BraidWord m) := by
  ext y
  constructor
  · rintro ⟨⟨p, hp⟩, hy⟩
    refine mem_iUnion.2 ⟨p, y 2, hy, ?_⟩
    rw [← point_slotPoint, show slotPoint p = shadow y from hp, point_shadow]
  · rintro hy
    obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hy
    rw [← point_slotPoint]
    exact ⟨⟨p, by simp⟩, by simpa using hz⟩

lemma slots_subset_interior : slots m ⊆ interior (rect m) := by
  rintro _ ⟨p, rfl⟩
  refine interior_maximal (s := rect m)
    (t := Complex.re ⁻¹' Ioo (0 : ℝ) (m + 1) ∩ Complex.im ⁻¹' Ioo (-1 : ℝ) 1)
    (fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩)
    ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)) ?_
  have : (p : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
  have := (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)
  exact ⟨⟨by simp [slotPoint]; linarith, by simp [slotPoint]⟩, by simp [slotPoint],
    by simp [slotPoint]⟩

lemma slots_subset : slots m ⊆ rect m := slots_subset_interior.trans interior_subset

lemma isClosed_rect : IsClosed (rect m) :=
  (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_Icc.preimage Complex.continuous_im)

/-- A knot that meets the box in straight strands meets its slab in the lines over the slots. -/
theorem meetsInLines_of_box {K : Knot}
    (h : range K.curve ∩ box m = BraidWord.geometricBraid ([] : BraidWord m)) :
    MeetsInLines K (rect m) (slots m) where
  isClosed := isClosed_rect
  finite := finite_range _
  subset := slots_subset_interior
  inter_slab := by rw [slab_rect, slab_slots, h]

open Classical in
/-- The tracks of layers. -/
def layerTracks (l : List (Layer m)) (q : ℂ) (z : ℝ) : ℂ :=
  if h : ∃ p : Fin m, slotPoint p = q then shadow (strands l h.choose z) else q

lemma layerTracks_slot (l : List (Layer m)) (p : Fin m) (z : ℝ) :
    layerTracks l (slotPoint p) z = ⟨x l p (l.length * (1 - z)), y l p (l.length * (1 - z))⟩ := by
  classical
  have h : ∃ q : Fin m, slotPoint q = slotPoint p := ⟨p, rfl⟩
  rw [layerTracks, dif_pos h, Fin.ext (slotPoint_injective h.choose_spec)]
  simp [strands, graph, shadow]

lemma point_layerTracks (l : List (Layer m)) (p : Fin m) (z : ℝ) :
    point (layerTracks l (slotPoint p) z) z = strands l p z := by
  rw [layerTracks_slot]
  rfl

/-- Layers that bring each strand back and have coefficients `±1` give tracks. -/
theorem isTracks_layerTracks {l : List (Layer m)} (hb : bottom l = 1) (hs : IsSigned l) :
    IsTracks (rect m) (slots m) (layerTracks l) where
  contDiff := by
    rintro _ ⟨p, rfl⟩
    rw [funext (layerTracks_slot l p)]
    convert contDiff_shadow.comp ((BraidWord.Layer.isStrands_strands l hb hs).contDiff p) using 1
    funext z
    simp [strands, graph, shadow]
  ends := by
    rintro _ ⟨p, rfl⟩ z hz
    have h := (BraidWord.Layer.isStrands_strands l hb hs).straight p z hz
    rw [← shadow_point (layerTracks l (slotPoint p) z) z, point_layerTracks, h, ← point_slotPoint,
      shadow_point]
  mem := by
    rintro _ ⟨p, rfl⟩ z
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := bounds l (fun a ha => (hs a ha).le) p (l.length * (1 - z))
    rw [abs_le] at h₃
    rw [layerTracks_slot]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  injective := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ z h
    rw [layerTracks_slot, layerTracks_slot, Complex.ext_iff] at h
    rw [injective_of_coeff_ne_zero l (fun a ha e => by simpa [e] using hs a ha) h.1 h.2]

/-- Layers on top of others run after them. -/
theorem layerTracks_append {l l' : List (Layer m)} (hb : bottom l = 1) (hl : l ≠ []) (hl' : l' ≠ [])
    (p : Fin m) : layerTracks (l ++ l') (slotPoint p) =
      concat (l'.length / ((l.length : ℝ) + l'.length)) (layerTracks l') (layerTracks l)
        (slotPoint p) := by
  funext z
  have h₁ : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
  have h₂ : (0 : ℝ) < l'.length := by exact_mod_cast List.length_pos_iff.2 hl'
  set L : ℝ := (l.length : ℝ) + l'.length with hL
  have hL0 : L ≠ 0 := by positivity
  have e₁ : (l'.length : ℝ) * (1 - z / (l'.length / L)) = L * (1 - z) - l.length := by
    field_simp
    rw [hL]
    ring
  have e₂ : (l.length : ℝ) * (1 - (z - l'.length / L) / (1 - l'.length / L)) = L * (1 - z) := by
    have : L - l'.length ≠ 0 := by rw [hL]; simpa using h₁.ne'
    field_simp
    rw [hL]
    ring
  simp only [concat, layerTracks_slot, e₁, e₂, x_append, y_append, hb, Equiv.Perm.one_apply,
    List.length_append, Nat.cast_add, ← hL]
  apply Complex.ext <;> simp [slotPoint] <;> ring

/-- Up to homotopy, layers on top of others run after them in equal halves of the time. -/
theorem homotopic_layerTracks_append {l l' : List (Layer m)} (hb : bottom l = 1)
    (hb' : bottom l' = 1) (hs : IsSigned l) (hs' : IsSigned l') (hl : l ≠ []) (hl' : l' ≠ []) :
    Homotopic (rect m) (slots m) (layerTracks (l ++ l'))
      (concat (1 / 2) (layerTracks l') (layerTracks l)) := by
  have h₁ : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
  have h₂ : (0 : ℝ) < l'.length := by exact_mod_cast List.length_pos_iff.2 hl'
  have ha : (l'.length : ℝ) / (l.length + l'.length) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  refine (Homotopic.of_eq (isTracks_layerTracks (by simp [bottom_append, hb, hb'])
    (hs.append hs')) ?_).trans ((isTracks_layerTracks hb' hs').homotopic_concat_concat
      (isTracks_layerTracks hb hs) ha ⟨by norm_num, by norm_num⟩)
  rintro _ ⟨p, rfl⟩
  exact layerTracks_append hb hl hl' p

/-- Inverse layers run backwards. -/
theorem layerTracks_inv {l : List (Layer m)} (hb : bottom l = 1) (p : Fin m) :
    layerTracks (inv l) (slotPoint p) = reverse (layerTracks l) (slotPoint p) := by
  funext z
  obtain ⟨hx, hy⟩ := coord_inv l p (l.length * (1 - z))
  rw [hb, Equiv.Perm.one_apply] at hx hy
  simp only [reverse, layerTracks_slot, length_inv, hx, hy]
  congr 2 <;> ring

end Canon.PlaneMotion
