import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.CkMonotone
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CalculusArcs
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CalculusWords

/-!
# Insertions stacked, turned over and moved into a band

Insertions of two pure braids, one in the upper and one in the lower half of the box, are an
insertion of the product; an insertion turned over is one of the inverse; the band between the
tracks of a word and of its inverse is a box whose insertions are insertions of conjugates. Two
insertions of one braid differ by a diffeomorphism of the box.

## Main results

* `Canon.SlabTangle.IsInsertion.exists_change`
* `Canon.SlabTangle.IsInsertion.stack`, `Canon.SlabTangle.IsInsertion.mirror`
* `Canon.SlabTangle.exists_conj`
-/

noncomputable section

open scoped ContDiff Manifold Topology
open Set Function
open Real (smoothTransition)
open Canon.BraidWord (strand box coordMap invWord)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {obst : Finset (Fin N)} {g g' : BraidGroup N} {X X' : Fin N → Set V}

/-! ### Changes of height and maps supported in the box -/

/-- The affine change of height `z ↦ a * z + b`. -/
def heightMap (a b : ℝ) (ha : a ≠ 0) : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V where
  toFun := coordMap id fun z => a * z + b
  invFun := coordMap id fun z => (z - b) / a
  left_inv x := by
    ext i
    fin_cases i <;> simp [coordMap]
    field_simp
  right_inv x := by
    ext i
    fin_cases i <;> simp [coordMap]
    field_simp
    ring
  contMDiff_toFun :=
    (BraidWord.contDiff_coordMap (b := fun z => a * z + b) contDiff_id (by fun_prop)).contMDiff
  contMDiff_invFun :=
    (BraidWord.contDiff_coordMap (b := fun z => (z - b) / a) contDiff_id (by fun_prop)).contMDiff

lemma heightMap_apply {a b : ℝ} (ha : a ≠ 0) (x : V) :
    heightMap a b ha x = !₂[x 0, x 1, a * x 2 + b] := by
  show coordMap id (fun z => a * z + b) x = _
  simp [coordMap]

lemma heightMap_symm_apply {a b : ℝ} (ha : a ≠ 0) (x : V) :
    (heightMap a b ha).symm x = !₂[x 0, x 1, (x 2 - b) / a] := by
  show coordMap id (fun z => (z - b) / a) x = _
  simp [coordMap]

/-- A rise of positive factor keeps the orientation, so a chart after it stays positive. -/
theorem isPositiveEmbedding_comp_heightMap {e : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) {a b : ℝ} (ha : 0 < a) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ heightMap a b ha.ne') :=
  Skein.isPositiveEmbedding_of_isOrientationPreserving
    (he.2.1.comp (heightMap a b ha.ne').contMDiff)
    (he.1.injective.comp (heightMap a b ha.ne').injective)
    (he.isOrientationPreserving.comp
      (BraidWord.isOrientationPreserving_coordMap (b := fun z => a * z + b) contDiff_id
        (by fun_prop) fun x => by simp [ha])
      (he.2.1.mdifferentiable (by simp))
      ((heightMap a b ha.ne').contMDiff.mdifferentiable (by simp)))

variable {Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V}

/-- A diffeomorphism supported in the box keeps the orientation. -/
theorem isPositiveEmbedding_comp_support {e : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e)
    (hΦ : ∀ x ∉ slotBox N, Φ x = x) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ Φ) := by
  have hc : Continuous fun y => (fderiv ℝ (Φ : V → V) y).det :=
    ContinuousLinearMap.continuous_det.comp (Φ.contMDiff.contDiff.continuous_fderiv (by simp))
  have hne : ∀ y, (fderiv ℝ (Φ : V → V) y).det ≠ 0 := fun y => by
    rw [← mfderiv_eq_fderiv]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv.isUnit_det'.ne_zero
  set y₀ : V := !₂[0, 0, 3]
  have h1 : (fderiv ℝ (Φ : V → V) y₀).det = 1 := by
    have hev : (Φ : V → V) =ᶠ[𝓝 y₀] id := by
      filter_upwards [(isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
        ).mem_nhds (show (2 : ℝ) < y₀ 2 by simp [y₀]; norm_num)] with y hy
      exact hΦ y fun hb => absurd hb.2.2.2 (not_le.2 hy)
    rw [hev.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  have hpos : ∀ x, 0 < (fderiv ℝ (Φ : V → V) x).det := fun x => by
    by_contra hx
    obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ y₀)
      hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hx, by rw [h1]; exact zero_le_one⟩)
    exact hne y hy
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving (he.2.1.comp Φ.contMDiff)
    (he.1.injective.comp Φ.injective) (he.isOrientationPreserving.comp (fun x => ?_)
      (he.2.1.mdifferentiable (by simp)) (Φ.contMDiff.mdifferentiable (by simp)))
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv]
  exact hpos x

lemma box_subset_slotBox : box N ⊆ slotBox N := fun _ ⟨h0, h1, h2⟩ =>
  ⟨h0, h1, by linarith [h2.1], by linarith [h2.2]⟩

/-! ### The arcs of an insertion -/

/-- The arcs of an insertion run in the box and meet its floor and lid in the ends of the
slots. -/
theorem IsInsertion.mem_iff (hX : IsInsertion obst g X) (hg : BraidGroup.toPerm g = 1) (p : Fin N) :
    X p ⊆ slotBox N ∧ ∀ x, x 2 ∈ ({-1, 2} : Set ℝ) →
      (x ∈ X p ↔ x = strand ([] : BraidWord N) p (x 2)) := by
  obtain ⟨w, Φ, rfl, hΦ, hXs, -⟩ := hX
  have hbox : X p ⊆ slotBox N := by
    rw [hXs]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine mapsTo_support hΦ ?_
    obtain ⟨⟨a, b⟩, c⟩ := BraidWord.strand_mem_box w p (w.length * (1 - z))
    rw [abs_le] at c
    simp [slotBox, strand]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [c.1], by linarith [c.2]⟩, hz⟩
  refine ⟨hbox, fun x hx => ?_⟩
  have hxh : x 2 ∉ Ioo (-1 : ℝ) 2 ∧ x 2 ∈ Icc (-1 : ℝ) 2 ∧ x 2 ∉ Ioo (0 : ℝ) 1 := by
    rcases hx with h | h <;> simp only [mem_singleton_iff] at h <;> rw [h] <;> norm_num
  constructor
  · intro hm
    rw [hXs] at hm
    obtain ⟨_, ⟨z, -, rfl⟩, he⟩ := hm
    have e : Φ x = x := eq_self_of_height Φ.continuous hΦ hxh.1
    have : strand w p z = x := Φ.injective (he.trans e.symm)
    rw [← this] at hxh ⊢
    rw [BraidWord.strand_two] at hxh ⊢
    exact BraidWord.strand_eq_nil w hg p hxh.2.2
  · intro e
    rw [hXs]
    refine ⟨strand w p (x 2), ⟨x 2, hxh.2.1, rfl⟩, ?_⟩
    rw [BraidWord.strand_eq_nil w hg p hxh.2.2, ← e]
    exact eq_self_of_height Φ.continuous hΦ hxh.1

/-- The straight slots insert the trivial braid. -/
theorem isInsertion_slot (obst : Finset (Fin N)) : IsInsertion obst 1 (slot : Fin N → Set V) :=
  ⟨[], Diffeomorph.refl _ _ _, by simp [BraidGroup.ofWord], fun _ _ => rfl,
    fun p => by simp [slot], fun _ _ => rfl⟩

/-- Two insertions of one braid differ by a diffeomorphism supported in the box. -/
theorem IsInsertion.exists_change (hX : IsInsertion obst g X) (hX' : IsInsertion obst g X') :
    ∃ Ψ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ slotBox N, Ψ x = x) ∧ (∀ p, Ψ '' X p = X' p) ∧
      ∀ p ∈ obst, Ψ '' slot p = slot p := by
  obtain ⟨w, Φ, rfl, hΦ, hXs, hXo⟩ := hX
  obtain ⟨w', Φ', hw', hΦ', hXs', hXo'⟩ := hX'
  obtain ⟨D, hD, hDs⟩ := carries_of_ofWord_eq hw'.symm
  set Ψ := (Φ.symm.trans D).trans Φ' with hΨ
  have hΨX : ∀ p, Ψ '' X p = X' p := fun p => by
    rw [hXs, hXs', image_image, image_image, image_image]
    refine image_congr fun z _ => ?_
    simp [Ψ, hDs]
  refine ⟨Ψ, fun x hx => trans_eq_self (fun y hy => trans_eq_self (fun u hu => symm_eq_self hΦ hu)
    (fun u hu => hD u fun hb => hu (box_subset_slotBox hb)) hy) hΦ' hx, hΨX, fun p hp => ?_⟩
  have e := hΨX p
  rwa [hXo p hp, hXo' p hp] at e

/-! ### Stacking -/

/-- The box onto its upper half. -/
def upperHalf : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V := heightMap (1 / 2) 1 (by norm_num)

/-- The box onto its lower half. -/
def lowerHalf : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V := heightMap (1 / 2) (-1 / 2) (by norm_num)

/-- Arcs in the upper half over arcs in the lower half. -/
def stack (U L : Fin N → Set V) (p : Fin N) : Set V := upperHalf '' U p ∪ lowerHalf '' L p

lemma upperHalf_apply (x : V) : upperHalf x = !₂[x 0, x 1, 1 / 2 * x 2 + 1] :=
  heightMap_apply _ x

lemma lowerHalf_apply (x : V) : lowerHalf x = !₂[x 0, x 1, 1 / 2 * x 2 + -1 / 2] :=
  heightMap_apply _ x

lemma upperHalf_mem {x : V} :
    x ∈ upperHalf '' slotBox N ↔ x ∈ slotBox N ∧ 1 / 2 ≤ x 2 := by
  constructor
  · rintro ⟨y, ⟨h0, h1, h2, h3⟩, rfl⟩
    simp [upperHalf_apply, slotBox, h0.1, h0.2, h1.1, h1.2]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4⟩
    refine ⟨upperHalf.symm x, ?_, upperHalf.apply_symm_apply x⟩
    simp [upperHalf, heightMap_symm_apply, slotBox, h0.1, h0.2, h1.1, h1.2]
    constructor <;> linarith

lemma lowerHalf_mem {x : V} :
    x ∈ lowerHalf '' slotBox N ↔ x ∈ slotBox N ∧ x 2 ≤ 1 / 2 := by
  constructor
  · rintro ⟨y, ⟨h0, h1, h2, h3⟩, rfl⟩
    simp [lowerHalf_apply, slotBox, h0.1, h0.2, h1.1, h1.2]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4⟩
    refine ⟨lowerHalf.symm x, ?_, lowerHalf.apply_symm_apply x⟩
    simp [lowerHalf, heightMap_symm_apply, slotBox, h0.1, h0.2, h1.1, h1.2]
    constructor <;> linarith

lemma strand_nil_upperHalf (p : Fin N) (z : ℝ) :
    upperHalf (strand ([] : BraidWord N) p z) = strand ([] : BraidWord N) p (1 / 2 * z + 1) := by
  simp [upperHalf_apply, BraidWord.strand_nil]

lemma strand_nil_lowerHalf (p : Fin N) (z : ℝ) :
    lowerHalf (strand ([] : BraidWord N) p z) =
      strand ([] : BraidWord N) p (1 / 2 * z + -1 / 2) := by
  simp [lowerHalf_apply, BraidWord.strand_nil]

lemma stack_slot (p : Fin N) : stack (slot : Fin N → Set V) slot p = slot p := by
  refine Subset.antisymm (union_subset ?_ ?_) ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨by linarith [hz.1], by linarith [hz.2]⟩, (strand_nil_upperHalf p z).symm⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨by linarith [hz.1], by linarith [hz.2]⟩, (strand_nil_lowerHalf p z).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases le_total (1 / 2) z with h | h
    · refine Or.inl ⟨_, ⟨2 * z - 2, ⟨by linarith, by linarith [hz.2]⟩, rfl⟩, ?_⟩
      rw [strand_nil_upperHalf]
      ring_nf
    · refine Or.inr ⟨_, ⟨2 * z + 1, ⟨by linarith [hz.1], by linarith⟩, rfl⟩, ?_⟩
      rw [strand_nil_lowerHalf]
      ring_nf

/-- Each half of a stack meets the box of that half in its own arcs. -/
theorem stack_inter (hX : IsInsertion obst g X) (hg : BraidGroup.toPerm g = 1)
    (hX' : IsInsertion obst g' X') (hg' : BraidGroup.toPerm g' = 1) (p : Fin N) :
    stack X X' p ∩ upperHalf '' slotBox N = upperHalf '' X p ∧
      stack X X' p ∩ lowerHalf '' slotBox N = lowerHalf '' X' p := by
  obtain ⟨hs, hm⟩ := hX.mem_iff hg p
  obtain ⟨hs', hm'⟩ := hX'.mem_iff hg' p
  have h₁ : upperHalf '' X p ∩ lowerHalf '' slotBox N ⊆ lowerHalf '' X' p := by
    rintro _ ⟨⟨x, hx, rfl⟩, hl⟩
    have h2 := (lowerHalf_mem.1 hl).2
    simp [upperHalf_apply] at h2
    have hx2 : x 2 = -1 := le_antisymm (by linarith) (hs hx).2.2.1
    rw [(hm x (by simp [hx2])).1 hx, hx2]
    refine ⟨strand ([] : BraidWord N) p 2, (hm' _ (by simp [BraidWord.strand_two])).2 (by
      rw [BraidWord.strand_two]), ?_⟩
    rw [strand_nil_lowerHalf, strand_nil_upperHalf]
    norm_num
  have h₂ : lowerHalf '' X' p ∩ upperHalf '' slotBox N ⊆ upperHalf '' X p := by
    rintro _ ⟨⟨x, hx, rfl⟩, hl⟩
    have h2 := (upperHalf_mem.1 hl).2
    simp [lowerHalf_apply] at h2
    have hx2 : x 2 = 2 := le_antisymm (hs' hx).2.2.2 (by linarith)
    rw [(hm' x (by simp [hx2])).1 hx, hx2]
    refine ⟨strand ([] : BraidWord N) p (-1), (hm _ (by simp [BraidWord.strand_two])).2 (by
      rw [BraidWord.strand_two]), ?_⟩
    rw [strand_nil_lowerHalf, strand_nil_upperHalf]
    norm_num
  constructor
  · rw [stack, union_inter_distrib_right,
      inter_eq_left.2 (image_mono hs), union_eq_left.2 h₂]
  · rw [stack, union_inter_distrib_right,
      inter_eq_left.2 (image_mono hs'), union_eq_right.2 h₁]

lemma conjugate_heightMap_eq_self {a b : ℝ} (ha : a ≠ 0) (hΦ : ∀ x ∉ slotBox N, Φ x = x) {x : V}
    (hx : (x 2 - b) / a ∉ Ioo (-1 : ℝ) 2) : conjugate (heightMap a b ha) Φ x = x := by
  have e : Φ ((heightMap a b ha).symm x) = (heightMap a b ha).symm x :=
    eq_self_of_height Φ.continuous hΦ (by simpa [heightMap_symm_apply] using hx)
  simp [conjugate, e]

/-- The tracks of a word taken to those at the profile that leaves them straight at the ends. -/
private theorem exists_toBand (w : BraidWord N) :
    ∃ R : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ slotBox N, R x = x) ∧ ∀ p z,
      R (timedStrand w (fun ζ => w.length * smoothTransition (1 - ζ)) p z) = strand w p z := by
  obtain ⟨R, hR, hRs⟩ := exists_retime (w := w)
    (φ := fun ζ => w.length * smoothTransition (1 - ζ))
    { contDiff := contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))
      bottom := fun z hz => by simp [smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - z)]
      top := fun z hz => by simp [smoothTransition.zero_of_nonpos (by linarith : 1 - z ≤ 0)] }
    (isProfile_linear w)
  exact ⟨R, fun x hx => hR x fun hb => hx (box_subset_slotBox hb),
    fun p z => (hRs p z).trans (by rw [strand_eq_timed])⟩

/-- An insertion in the upper half over one in the lower half inserts the product. -/
theorem IsInsertion.stack (hX : IsInsertion obst g X) (hg : BraidGroup.toPerm g = 1)
    (hX' : IsInsertion obst g' X') (hg' : BraidGroup.toPerm g' = 1) :
    IsInsertion obst (g * g') (SlabTangle.stack X X') := by
  obtain ⟨w, Φ, rfl, hΦ, hXs, hXo⟩ := hX
  obtain ⟨w', Φ', rfl, hΦ', hXs', hXo'⟩ := hX'
  set u : BraidWord N := w ++ w' with hu
  -- the depth of the tracks in the two halves, read in the box over the heights from -1 to 2
  set ψ : ℝ → ℝ := fun z => w.length * smoothTransition (3 - 2 * z) +
    w'.length * smoothTransition (-2 * z) with hψ
  obtain ⟨r, hr, hrs⟩ := exists_retime (w := u) (φ := fun ζ => u.length * (1 - (3 * ζ - 1)))
    (ψ := fun ζ => ψ (3 * ζ - 1))
    { contDiff := by fun_prop
      bottom := fun z hz => le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
      top := fun z hz => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith) }
    { contDiff := by
        simp only [ψ]
        exact (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).add
          (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))
      bottom := fun z hz => by
        simp only [ψ, u, smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 - 2 * (3 * z - 1)),
          smoothTransition.one_of_one_le (by linarith : 1 ≤ -2 * (3 * z - 1))]
        simp
      top := fun z hz => by
        simp only [ψ, smoothTransition.zero_of_nonpos (by linarith : 3 - 2 * (3 * z - 1) ≤ 0),
          smoothTransition.zero_of_nonpos (by linarith : -2 * (3 * z - 1) ≤ 0)]
        simp }
  set ν := heightMap 3 (-1) (by norm_num)
  set R := conjugate ν r
  have hR : ∀ x ∉ slotBox N, R x = x := fun x hx => conjugate_eq_self _ hr (by
    rintro ⟨y, ⟨h0, h1, h2, h3⟩, rfl⟩
    refine hx ?_
    simp [ν, heightMap_apply, slotBox, h0.1, h0.2, h1.1, h1.2]
    constructor <;> linarith)
  have hRs : ∀ p z, R (strand u p z) = timedStrand u ψ p z := fun p z => by
    have hν : ∀ φ : ℝ → ℝ, ν (timedStrand u (fun ζ => φ (3 * ζ - 1)) p ((z + 1) / 3)) =
        timedStrand u φ p z := fun φ => by
      ext i
      fin_cases i <;> simp [ν, heightMap_apply, timedStrand] <;> ring_nf
    rw [strand_eq_timed, ← hν fun z => u.length * (1 - z), conjugate_apply, hrs, hν]
  obtain ⟨Rw, hRw, hRws⟩ := exists_toBand w
  obtain ⟨Rw', hRw', hRws'⟩ := exists_toBand w'
  have hF : ∀ x ∉ slotBox N, Rw.trans Φ x = x := fun x hx => trans_eq_self hRw hΦ hx
  have hF' : ∀ x ∉ slotBox N, Rw'.trans Φ' x = x := fun x hx => trans_eq_self hRw' hΦ' hx
  set U := conjugate upperHalf (Rw.trans Φ)
  set L := conjugate lowerHalf (Rw'.trans Φ')
  have hUb : ∀ x ∉ slotBox N, U x = x := fun x hx =>
    conjugate_eq_self _ hF fun h => hx (upperHalf_mem.1 h).1
  have hLb : ∀ x ∉ slotBox N, L x = x := fun x hx =>
    conjugate_eq_self _ hF' fun h => hx (lowerHalf_mem.1 h).1
  have hUfix : ∀ x : V, x 2 ≤ 1 / 2 → U x = x := fun x hx =>
    conjugate_heightMap_eq_self _ hF fun h => by linarith [h.1]
  have hLfix : ∀ x : V, 1 / 2 ≤ x 2 → L x = x := fun x hx =>
    conjugate_heightMap_eq_self _ hF' fun h => by linarith [h.2]
  have hperm : bottomPerm w = 1 := by simp [bottomPerm, hg]
  have htop : ∀ p z, 1 / 2 ≤ z → z ≤ 2 → (R.trans (U.trans L)) (strand u p z) =
      upperHalf (Φ (strand w p (2 * z - 2))) := fun p z hz hz' => by
    have e : timedStrand u ψ p z = upperHalf
        (timedStrand w (fun ζ => w.length * smoothTransition (1 - ζ)) p (2 * z - 2)) := by
      have hd : (w.length : ℝ) * smoothTransition (3 - 2 * z) - w.length ≤ 0 :=
        sub_nonpos.2 (mul_le_of_le_one_right (Nat.cast_nonneg _) (smoothTransition.le_one _))
      simp only [timedStrand, ψ, u, strandX_append, strandY_append,
        smoothTransition.zero_of_nonpos (by linarith : -2 * z ≤ 0), mul_zero, add_zero]
      rw [BraidWord.strandX_above _ _ hd, BraidWord.strandY_above _ _ hd]
      simp [upperHalf_apply, show 1 - (2 * z - 2) = 3 - 2 * z by ring]
      ring
    show L (U (R (strand u p z))) = _
    rw [hRs, e, conjugate_apply]
    simp only [Diffeomorph.coe_trans, Function.comp_apply, hRws]
    refine hLfix _ (upperHalf_mem.1 (mem_image_of_mem _ (mapsTo_support hΦ ?_))).2
    obtain ⟨⟨a, b⟩, c⟩ := BraidWord.strand_mem_box w p (w.length * (1 - (2 * z - 2)))
    rw [abs_le] at c
    simp [slotBox, strand]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [c.1], by linarith [c.2]⟩,
      by linarith, by linarith⟩
  have hbot : ∀ p z, z ≤ 1 / 2 → (R.trans (U.trans L)) (strand u p z) =
      lowerHalf (Φ' (strand w' p (2 * z + 1))) := fun p z hz => by
    have e : timedStrand u ψ p z = lowerHalf
        (timedStrand w' (fun ζ => w'.length * smoothTransition (1 - ζ)) p (2 * z + 1)) := by
      have hd : (w.length : ℝ) ≤ w.length + w'.length * smoothTransition (-2 * z) :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (smoothTransition.nonneg _))
      simp only [timedStrand, ψ, u, strandX_append, strandY_append,
        smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 - 2 * z), mul_one]
      rw [(coord_below w p hd).1, (coord_below w p hd).2]
      simp [lowerHalf_apply, hperm, show 1 - (2 * z + 1) = -2 * z by ring]
      ring
    show L (U (R (strand u p z))) = _
    rw [hRs, hUfix _ (by simpa [timedStrand] using hz), e, conjugate_apply]
    simp only [Diffeomorph.coe_trans, Function.comp_apply, hRws']
  refine ⟨u, R.trans (U.trans L), by rw [hu, BraidGroup.ofWord_append], fun x hx =>
    trans_eq_self hR (fun y hy => trans_eq_self hUb hLb hy) hx, fun p => ?_, fun p hp => ?_⟩
  · rw [SlabTangle.stack, hXs, hXs']
    simp only [image_image]
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨1 / 2 * z + 1, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
      beta_reduce
      rw [htop _ _ (by linarith [hz.1]) (by linarith [hz.2])]
      ring_nf
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨1 / 2 * z + -1 / 2, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
      beta_reduce
      rw [hbot _ _ (by linarith [hz.2])]
      ring_nf
    · rintro _ ⟨z, hz, rfl⟩
      rcases le_total (1 / 2) z with h | h
      · exact Or.inl ⟨2 * z - 2, ⟨by linarith, by linarith [hz.2]⟩, (htop p z h hz.2).symm⟩
      · exact Or.inr ⟨2 * z + 1, ⟨by linarith [hz.1], by linarith⟩, (hbot p z h).symm⟩
  · rw [SlabTangle.stack, hXo p hp, hXo' p hp]
    exact stack_slot p

/-! ### Turning over -/

/-- The box turned upside down. -/
def turnOver : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V := heightMap (-1) 1 (by norm_num)

lemma turnOver_apply (x : V) : turnOver x = !₂[x 0, x 1, -1 * x 2 + 1] :=
  heightMap_apply _ x

/-- An insertion turned over inserts the inverse. -/
theorem IsInsertion.mirror (hX : IsInsertion obst g X) (hg : BraidGroup.toPerm g = 1) :
    IsInsertion obst g⁻¹ fun p => turnOver '' X p := by
  obtain ⟨w, Φ, rfl, hΦ, hXs, hXo⟩ := hX
  have hflip : ∀ x ∈ slotBox N, turnOver x ∈ slotBox N := fun x ⟨h0, h1, h2, h3⟩ => by
    simp [turnOver_apply, slotBox, h0.1, h0.2, h1.1, h1.2]
    constructor <;> linarith
  have key : ∀ p z, turnOver (strand w p z) = strand (invWord w) p (1 - z) := fun p z => by
    rw [BraidWord.strand_invWord hg]
    simp [turnOver_apply, coordMap]
    ring
  refine ⟨invWord w, conjugate turnOver Φ, BraidWord.braid_invWord w,
    fun x hx => conjugate_eq_self _ hΦ ?_, fun p => ?_, fun p hp => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact hx (hflip y hy)
  · beta_reduce
    rw [hXs, image_image, image_image, image_image]
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨z, hz, rfl⟩ <;>
      refine ⟨1 - z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_⟩
    · beta_reduce
      rw [← key, conjugate_apply]
    · beta_reduce
      rw [← conjugate_apply turnOver Φ, key, sub_sub_cancel]
  · beta_reduce
    rw [hXo p hp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨1 - z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_⟩
      simp [turnOver_apply, BraidWord.strand_nil]
      ring
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨_, ⟨1 - z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, rfl⟩, ?_⟩
      simp [turnOver_apply, BraidWord.strand_nil]

/-! ### A band between a word and its inverse -/

/-- Between the tracks of a word and of its inverse a band is a box, in which the slots are
portions of the slots permuted by the word, met at a ninth of their pace, and insertions there
insert the conjugates. -/
theorem exists_conj (a : BraidWord N) :
    ∃ j : V → V, (∀ e, Skein.IsPositiveEmbedding (standardOrientation 3) e →
        Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ j)) ∧
      j '' slotBox N ⊆ slotBox N ∧
      (∀ p, j '' slot (bottomPerm a p) = slot p ∩ j '' slotBox N) ∧
      (∀ p, ∀ z ∈ Icc (-1 : ℝ) 2,
        j (strand ([] : BraidWord N) (bottomPerm a p) z) =
          strand ([] : BraidWord N) p ((z + 4) / 9)) ∧
      ∀ (obst obst' : Finset (Fin N)) (g : BraidGroup N) (X : Fin N → Set V),
        (∀ p, p ∈ obst' ↔ bottomPerm a p ∈ obst) → BraidGroup.toPerm g = 1 →
        IsInsertion obst g X → IsInsertion obst'
          (BraidGroup.ofWord a * g * (BraidGroup.ofWord a)⁻¹)
          fun p => (slot p \ j '' slotBox N) ∪ j '' X (bottomPerm a p) := by
  set E : BraidWord N := a ++ ([] : BraidWord N) ++ invWord a with hE
  obtain ⟨D, hD, hDs⟩ := carries_of_ofWord_eq (v := E) (w := ([] : BraidWord N)) (by
    rw [hE, BraidGroup.ofWord_append, BraidGroup.ofWord_append, BraidWord.braid_invWord]
    simp [BraidGroup.ofWord])
  obtain ⟨r, hr, hrs⟩ := exists_retime (isProfile_blockProfile a [] (invWord a))
    (isProfile_linear E)
  set Ψ := r.trans D
  have hΨ : ∀ x ∉ slotBox N, Ψ x = x := fun x hx =>
    have hb : x ∉ box N := fun hb => hx (box_subset_slotBox hb)
    trans_eq_self hr hD hb
  have hΨs : ∀ p z, Ψ (timedStrand E (blockProfile a [] (invWord a)) p z) =
      strand ([] : BraidWord N) p z := fun p z => by
    show D (r _) = _
    rw [hrs, ← strand_eq_timed, hDs]
  have hband : bandHeight '' slotBox N ⊆ slotBox N := by
    rintro _ ⟨y, ⟨h0, h1, h2, h3⟩, rfl⟩
    simp [bandHeight_apply, slotBox, h0.1, h0.2, h1.1, h1.2]
    constructor <;> linarith
  have hbandmem : ∀ {y : V}, y ∈ bandHeight '' slotBox N → y 2 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
    rintro _ ⟨y, ⟨-, -, h2, h3⟩, rfl⟩
    simp [bandHeight_apply]
    constructor <;> linarith
  have hboxE : ∀ (v : BraidWord N) p z, z ∈ Icc (-1 : ℝ) 2 → strand v p z ∈ slotBox N :=
    fun v p z hz => by
      obtain ⟨⟨a, b⟩, c⟩ := BraidWord.strand_mem_box v p (v.length * (1 - z))
      rw [abs_le] at c
      simp [slotBox, strand]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [c.1], by linarith [c.2]⟩, hz⟩
  set j : V → V := fun x => Ψ (bandHeight x)
  -- in the band the tracks are the slots of the permuted positions
  have hmid : ∀ p z, z ∈ Icc (1 / 3 : ℝ) (2 / 3) →
      j (strand ([] : BraidWord N) (bottomPerm a p) (9 * z - 4)) =
        strand ([] : BraidWord N) p z := fun p z hz => by
    rw [← hΨs p z, hE, timedStrand_block_band a [] (invWord a) p hz]
    simp [j, strand, timedStrand]
  refine ⟨j, fun e he => ?_, ?_, fun p => ?_, fun p z hz => ?_,
    fun obst obst' g X hobst hg hX => ?_⟩
  · have e₁ : j = (Ψ : V → V) ∘ heightMap (1 / 9) (4 / 9) (by norm_num) := by
      funext x
      simp [j, heightMap_apply, bandHeight_apply]
      ring_nf
    rw [e₁, ← Function.comp_assoc]
    exact isPositiveEmbedding_comp_heightMap (isPositiveEmbedding_comp_support he hΨ) (by norm_num)
  · rintro _ ⟨x, hx, rfl⟩
    exact mapsTo_support hΨ (hband (mem_image_of_mem _ hx))
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
      refine ⟨⟨(ζ + 4) / 9, ⟨by linarith [hζ.1], by linarith [hζ.2]⟩, ?_⟩,
        mem_image_of_mem _ (hboxE _ _ _ hζ)⟩
      rw [← hmid p ((ζ + 4) / 9) ⟨by linarith [hζ.1], by linarith [hζ.2]⟩]
      ring_nf
    · rintro _ ⟨⟨z, -, rfl⟩, x, hx, hxe⟩
      have hxm := mem_image_of_mem bandHeight hx
      have e : bandHeight x = timedStrand E (blockProfile a [] (invWord a)) p z :=
        Ψ.injective (hxe.trans (hΨs p z).symm)
      have hz : z ∈ Icc (1 / 3 : ℝ) (2 / 3) := by simpa [e, timedStrand] using hbandmem hxm
      exact ⟨_, ⟨9 * z - 4, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩, hmid p z hz⟩
  · rw [← hmid p ((z + 4) / 9) ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    ring_nf
  obtain ⟨w, Φ, rfl, hΦ, hXs, hXo⟩ := hX
  obtain ⟨Rw, hRw, hRws⟩ := exists_toBand w
  set u : BraidWord N := a ++ w ++ invWord a with hu
  obtain ⟨R, hR, hRs⟩ := exists_retime (isProfile_linear u)
    (isProfile_blockProfile a w (invWord a))
  have hF : ∀ x ∉ slotBox N, Rw.trans Φ x = x := fun x hx => trans_eq_self hRw hΦ hx
  set G := conjugate bandHeight (Rw.trans Φ)
  have hG : ∀ x ∉ slotBox N, G x = x := fun x hx =>
    conjugate_eq_self _ hF fun h => hx (hband h)
  have hperm : bottomPerm w = bottomPerm ([] : BraidWord N) := by
    rw [bottomPerm, bottomPerm, hg]
    simp [BraidGroup.ofWord]
  set Θ := R.trans (G.trans Ψ)
  have hin : ∀ p z, z ∈ Icc (1 / 3 : ℝ) (2 / 3) → Θ (strand u p z) =
      j (Φ (strand w (bottomPerm a p) (9 * z - 4))) := fun p z hz => by
    show Ψ (G (R (strand u p z))) = _
    rw [strand_eq_timed, hRs, hu, timedStrand_block_band a w (invWord a) p hz, conjugate_apply]
    simp [j, hRws]
  have hout : ∀ p z, z ∉ Icc (1 / 3 : ℝ) (2 / 3) → Θ (strand u p z) =
      strand ([] : BraidWord N) p z := fun p z hz => by
    show Ψ (G (R (strand u p z))) = _
    rw [strand_eq_timed, hRs, ← hΨs]
    congr 1
    rw [conjugate_eq_self _ hF fun h => hz (by simpa [timedStrand] using hbandmem h)]
    simp only [mem_Icc, not_and_or, not_le] at hz
    rcases hz with h | h
    · rw [hu, hE, timedStrand_block_bottom a w _ p (by linarith),
        timedStrand_block_bottom a [] _ p (by linarith), hperm]
    · rw [hu, hE, timedStrand_block_top a w _ p (by linarith),
        timedStrand_block_top a [] _ p (by linarith)]
  refine ⟨u, Θ, by rw [hu, BraidGroup.ofWord_append, BraidGroup.ofWord_append,
    BraidWord.braid_invWord], fun x hx => trans_eq_self (fun y hy => hR y fun hb =>
      hy (box_subset_slotBox hb)) (fun y hy => trans_eq_self hG hΨ hy) hx,
    fun p => ?_, fun p hp => ?_⟩
  · rw [image_image]
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hn⟩
      refine ⟨z, hz, hout p z fun hm => hn ?_⟩
      exact ⟨_, hboxE _ _ _ ⟨by linarith [hm.1], by linarith [hm.2]⟩, hmid p z hm⟩
    · rw [hXs, image_image, image_image]
      rintro _ ⟨ζ, hζ, rfl⟩
      refine ⟨(ζ + 4) / 9, ⟨by linarith [hζ.1], by linarith [hζ.2]⟩, ?_⟩
      beta_reduce
      rw [hin p _ ⟨by linarith [hζ.1], by linarith [hζ.2]⟩]
      ring_nf
    · rintro _ ⟨z, hz, rfl⟩
      by_cases hm : z ∈ Icc (1 / 3 : ℝ) (2 / 3)
      · refine Or.inr ?_
        beta_reduce
        rw [hin p z hm, hXs]
        exact ⟨_, ⟨_, ⟨9 * z - 4, ⟨by linarith [hm.1], by linarith [hm.2]⟩, rfl⟩, rfl⟩, rfl⟩
      · refine Or.inl ⟨⟨z, hz, (hout p z hm).symm⟩, ?_⟩
        rintro ⟨x, hx, hxe⟩
        beta_reduce at hxe
        rw [hout p z hm, ← hΨs] at hxe
        have e := Ψ.injective hxe
        exact hm (by simpa [e, timedStrand] using hbandmem (mem_image_of_mem bandHeight hx))
  · beta_reduce
    rw [hXo _ ((hobst p).1 hp)]
    refine Subset.antisymm (union_subset sdiff_subset ?_) fun x hx => ?_
    · rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
      refine ⟨(ζ + 4) / 9, ⟨by linarith [hζ.1], by linarith [hζ.2]⟩, ?_⟩
      rw [← hmid p ((ζ + 4) / 9) ⟨by linarith [hζ.1], by linarith [hζ.2]⟩]
      ring_nf
    · by_cases hm : x ∈ j '' slotBox N
      · obtain ⟨z, hz, rfl⟩ := hx
        obtain ⟨y, hy, hye⟩ := hm
        rw [← hΨs] at hye
        have e := Ψ.injective hye
        have hzm : z ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
          simpa [e, timedStrand] using hbandmem (mem_image_of_mem bandHeight hy)
        exact Or.inr ⟨_, ⟨9 * z - 4, ⟨by linarith [hzm.1], by linarith [hzm.2]⟩, rfl⟩,
          hmid p z hzm⟩
      · exact Or.inl ⟨hx, hm⟩

end Canon.SlabTangle
