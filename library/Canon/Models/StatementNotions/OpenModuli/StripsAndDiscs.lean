/-
Gluing of strips to half-discs.
-/
import Canon.Lemmas.ChainFactorization.CellularUnion.Reindex
import Canon.Models.StatementNotions.OpenModuli.StripLengths

/-!
# Strips and half-discs

A strip that is glued to the outer boundary of half-discs in a larger one makes the latter larger.

## Main definitions

* `StatementNotions.OpenModuli.HalfDiscs.enlarge`: half-discs in a larger one.

## Main results

* `StatementNotions.OpenModuli.isStrip_strip`: the strip of length `0` is the thinnest one.
* `StatementNotions.OpenModuli.HalfDiscs.isComposite_strip`
* `StatementNotions.OpenModuli.HalfDiscs.isIso_scale`: all half-discs without smaller ones in them
  are isomorphic.
-/

open Set TopologicalSpace Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The strip of length `0` is the thinnest one. -/
theorem isStrip_strip {L : Type u} (s t : L) (n : ℕ) :
    SurfaceFamily.IsStrip (.refl _) (strip s t 1 le_rfl n) :=
  ⟨fun k b z => rfl, fun b x => ⟨(0 : Fin 1), ⟨x.1, show 1 < ‖x.1.1‖ ∧ ‖x.1.1‖ < 8 by
    simpa using (mem_region_concentric le_rfl).1 x.2⟩, Subtype.ext (affineMap_zero_one x.1)⟩⟩

namespace HalfDiscs

variable {k : ℕ} (D : HalfDiscs k) {R : ℝ} (hR : 1 ≤ R)

/-- The same half-discs in a larger one. -/
def enlarge : HalfDiscs k where
  point := D.point
  size := D.size
  outer := D.outer * R
  size_pos := D.size_pos
  outer_pos := mul_pos D.outer_pos (zero_lt_one.trans_le hR)
  abs_add_le i := (D.abs_add_le i).trans (le_mul_of_one_le_right D.outer_pos.le hR)
  add_le := D.add_le

/-- The inner part of an enlarged half-disc. -/
def inner (x : D.region) : (D.enlarge hR).region :=
  ⟨x.1, x.2.1.trans_le (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right D.outer_pos.le hR)
    (by norm_num)), x.2.2⟩

/-- The outer part of an enlarged half-disc. -/
def outerPart (x : (concentric R hR).region) : (D.enlarge hR).region :=
  ⟨affineMap 0 D.outer D.outer_pos.le x.1, by
    have h := (mem_region_concentric hR).1 x.2
    have h0 := D.outer_pos
    have hn := norm_affineMap_zero D.outer h0.le x.1
    refine ⟨?_, fun i => ?_⟩
    · show _ < 8 * (D.outer * R)
      rw [hn]
      nlinarith
    · have h1 := norm_le_norm_add_norm_sub' (affineMap 0 D.outer h0.le x.1).1
        (realPoint (D.point i))
      rw [hn, norm_realPoint] at h1
      have h2 := D.abs_add_le i
      refine lt_of_lt_of_le ?_ (sub_le_iff_le_add'.2 h1)
      show D.size i < _
      nlinarith⟩

theorem count_enlarge (t : ℝ) : (D.enlarge hR).count t = D.count t := rfl

variable {L : Type u} {α : OpenClosedBoundary L} (hα : α.numClosed = 0) (D : HalfDiscs α.numOpen)
  (a : Fin (α.numOpen + 1) → L) (hs : ∀ i, α.src i = a i.castSucc) (ht : ∀ i, α.tgt i = a i.succ)
  (n : ℕ)

/-- A strip that is glued to the outer boundary of half-discs in a larger one makes the latter
larger. -/
theorem isComposite_strip : SurfaceFamily.IsComposite (D.family hα a hs ht n)
    (strip (a 0) (a (Fin.last _)) R hR n) ((D.enlarge hR).family hα a hs ht n)
    (fun _ => D.inner hR) fun _ => D.outerPart hR where
  left := SurfaceFamily.isEmbedding_of_holomorphic
    (isEmbeddingFamily_of_coe_eq_affineMap (f := D.inner hR) one_pos
      (fun x => (affineMap_zero_one x.1).symm) n)
    (fun _ => mfderiv_planeI_of_coe_eq_affineMap (f := D.inner hR) one_pos
      fun x => (affineMap_zero_one x.1).symm)
    fun b x y h => by
      have h' : y.1.1 = x.1.1 := congrArg Subtype.val h.symm
      show a ((D.enlarge hR).count (y.1.1.1 1)) = a (D.count (x.1.1.1 1))
      rw [h', count_enlarge]
  right := SurfaceFamily.isEmbedding_of_holomorphic
    (isEmbeddingFamily_of_coe_eq_affineMap (f := D.outerPart hR) D.outer_pos (fun _ => rfl) n)
    (fun _ => mfderiv_planeI_of_coe_eq_affineMap (f := D.outerPart hR) D.outer_pos fun _ => rfl)
    fun b x y h => by
      have h' : y.1.1 = affineMap 0 D.outer D.outer_pos.le x.1.1 := congrArg Subtype.val h.symm
      show a ((D.enlarge hR).count (y.1.1.1 1)) =
        ![a 0, a (Fin.last _)] ((concentric R hR).count (x.1.1.1 1))
      have hx := (mem_region_concentric hR).1 x.1.2
      have h1 := D.outer_pos
      rw [eq_realPoint x.2, norm_realPoint] at hx
      rw [h', affineMap_apply_one, zero_add, count_concentric]
      split_ifs with h0
      · rw [abs_of_pos h0] at hx
        refine congrArg a (count_of_forall_lt _ fun i => ?_)
        have h2 := D.abs_add_le i
        have h3 := D.size_pos i
        show D.point i < _
        nlinarith [le_abs_self (D.point i)]
      · rw [abs_of_nonpos (not_lt.1 h0)] at hx
        refine congrArg a (count_of_le _ fun i => ?_)
        have h2 := D.abs_add_le i
        have h3 := D.size_pos i
        show _ ≤ D.point i
        nlinarith [neg_abs_le (D.point i)]
  mem_range b z := by
    have h0 := D.outer_pos
    rcases lt_or_ge ‖z.1.1‖ (8 * D.outer) with h | h
    · exact .inl ⟨⟨z.1, h, z.2.2⟩, rfl⟩
    · have e : affineMap 0 D.outer h0.le
          (affineMap 0 D.outer⁻¹ (inv_nonneg.2 h0.le) z.1) = z.1 := by
        rw [affineMap_affineMap]
        convert affineMap_zero_one z.1 using 2
        · simp
        · exact mul_inv_cancel₀ h0.ne'
      have hn := norm_affineMap_zero D.outer h0.le (affineMap 0 D.outer⁻¹ (inv_nonneg.2 h0.le) z.1)
      have hz : ‖z.1.1‖ < 8 * (D.outer * R) := z.2.1
      rw [e] at hn
      exact .inr ⟨⟨affineMap 0 D.outer⁻¹ (inv_nonneg.2 h0.le) z.1, (mem_region_concentric hR).2
        ⟨by nlinarith, by nlinarith⟩⟩, Subtype.ext e⟩
  eq_iff b x y := by
    have h0 := D.outer_pos
    constructor
    · intro h
      have h' : x.1 = affineMap 0 D.outer h0.le y.1 := congrArg Subtype.val h
      have hx : ‖x.1.1‖ < 8 * D.outer := x.2.1
      have hy := (mem_region_concentric hR).1 y.2
      rw [h', norm_affineMap_zero] at hx
      exact ⟨(0 : Fin 1), ⟨y.1, hy.1, by nlinarith⟩, Subtype.ext h'.symm,
        Subtype.ext (affineMap_zero_one _)⟩
    · rintro ⟨k, z, rfl, rfl⟩
      refine Subtype.ext ?_
      show affineMap 0 D.outer h0.le z.1 = affineMap 0 D.outer h0.le (affineMap 0 1 zero_le_one z.1)
      rw [affineMap_zero_one]
  incoming k b z := rfl
  outgoing k b z := by
    have h := affineMap_affineMap (p := 0) (q := 0) D.outer_pos.le (zero_le_one.trans hR) z.1
    rw [mul_zero, add_zero] at h
    exact Subtype.ext h.symm

/-- Half-discs without smaller ones in them, of different sizes. -/
def scale (D D' : HalfDiscs 0) (x : D.region) : D'.region :=
  ⟨affineMap 0 (D'.outer / D.outer) (div_pos D'.outer_pos D.outer_pos).le x.1, by
    have h := D.outer_pos
    have hx : ‖x.1.1‖ < 8 * D.outer := x.2.1
    refine ⟨?_, fun i => i.elim0⟩
    rw [norm_affineMap_zero, div_mul_eq_mul_div, div_lt_iff₀ h]
    nlinarith [D'.outer_pos]⟩

theorem scale_scale (D D' : HalfDiscs 0) (x : D.region) : D'.scale D (D.scale D' x) = x := by
  have h := affineMap_affineMap (p := 0) (q := 0) (div_pos D.outer_pos D'.outer_pos).le
    (div_pos D'.outer_pos D.outer_pos).le x.1
  refine Subtype.ext (h.trans ?_)
  convert affineMap_zero_one x.1 using 2
  · simp
  · exact div_mul_div_cancel₀ D'.outer_pos.ne' |>.trans (div_self D.outer_pos.ne')

/-- All half-discs without smaller ones in them are isomorphic. -/
theorem isIso_scale (D D' : HalfDiscs 0) (a : Fin 1 → L) {s t : Fin 0 → L} (hs ht) (n : ℕ) :
    SurfaceFamily.IsIso (D.family (α := ⟨0, 0, s, t⟩) rfl a hs ht n)
      (D'.family (α := ⟨0, 0, s, t⟩) rfl a hs ht n) fun _ => D.scale D' := by
  have hr := div_pos D'.outer_pos D.outer_pos
  have h := SurfaceFamily.isEmbedding_of_holomorphic
    (X := D.family (α := ⟨0, 0, s, t⟩) rfl a hs ht n)
    (Y := D'.family (α := ⟨0, 0, s, t⟩) rfl a hs ht n)
    (isEmbeddingFamily_of_coe_eq_affineMap (f := D.scale D') hr (fun _ => rfl) n)
    (fun _ => mfderiv_planeI_of_coe_eq_affineMap (f := D.scale D') hr fun _ => rfl)
    fun _ _ _ _ => congrArg a (Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨h.1, fun _ x => ⟨D'.scale D x, scale_scale _ _ _⟩, fun b x _ => h.2 b x, fun i => i.elim0,
    fun j b z => Subtype.ext ?_⟩
  have h := affineMap_affineMap (p := 0) (q := 0) hr.le D.outer_pos.le z.1
  refine h.trans ?_
  show _ = affineMap 0 D'.outer D'.outer_pos.le z.1
  congr 1
  · simp
  · exact div_mul_cancel₀ _ D.outer_pos.ne'

end HalfDiscs

end StatementNotions.OpenModuli

end
