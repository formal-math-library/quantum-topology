import Canon.Other.Proofs.Manifold.Surface.IdealArc
import Canon.Other.Proofs.Lemmas.Manifold.Marked.Disc
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Ideal arcs on the marked disc

Turned graphs of `x ↦ s √(1 - x²)` over an interval, for `s = 0` or `s = ± 1`, give the chords
and boundary arcs used by the examples.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

namespace SmoothDisc

/-- A quarter turn of the plane, undone. -/
def unturn (k : Fin 4) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planeTurn (turnCos k) (-turnSin k)

/-- One of the four quarter turns of the plane. -/
def turn (k : Fin 4) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planeTurn (turnCos k) (turnSin k)

lemma turn_unturn (k : Fin 4) (v : EuclideanSpace ℝ (Fin 2)) : turn k (unturn k v) = v :=
  planeTurn_planeTurn_neg k v

lemma unturn_turn (k : Fin 4) (v : EuclideanSpace ℝ (Fin 2)) : unturn k (turn k v) = v :=
  planeTurn_neg_planeTurn k v

lemma norm_turn (k : Fin 4) (v : EuclideanSpace ℝ (Fin 2)) : ‖turn k v‖ = ‖v‖ :=
  norm_planeTurn k v

lemma norm_unturn (k : Fin 4) (v : EuclideanSpace ℝ (Fin 2)) : ‖unturn k v‖ = ‖v‖ := by
  rw [← norm_turn k, turn_unturn]

/-- The coordinates of a point of the disc before the `k`-th turn. -/
def coord (k : Fin 4) (z : SmoothDisc) : EuclideanSpace ℝ (Fin 2) := unturn k z.val

lemma coord_sq_add_sq_le (k : Fin 4) (z : SmoothDisc) :
    coord k z 0 ^ 2 + coord k z 1 ^ 2 ≤ 1 := by
  rw [← norm_sq_plane, coord, norm_unturn, norm_sq_plane]
  exact z.sq_add_sq_le

/-- The point of the turned graph with parameter `t`: abscissa `a + b t`, ordinate
`s √(1 - (a + b t)²)`. -/
def graphPath (k : Fin 4) (a b s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  turn k (planePoint (a + b * t) (s * √(1 - (a + b * t) ^ 2)))

/-- The open turned graph over the open interval from `a` to `a + b`. -/
def graphSet (k : Fin 4) (a b s : ℝ) : Set SmoothDisc :=
  {z | (min a (a + b) < coord k z 0 ∧ coord k z 0 < max a (a + b)) ∧
    coord k z 1 = s * √(1 - coord k z 0 ^ 2)}

lemma norm_graphPath_le {k : Fin 4} {a b s t : ℝ} (ha : (a + b * t) ^ 2 ≤ 1) (hs : s ^ 2 ≤ 1) :
    ‖graphPath k a b s t‖ ≤ 1 := by
  rw [graphPath, norm_turn, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]
  simp [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - (a + b * t) ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ 1 - (a + b * t) ^ 2)]

lemma sq_abscissa_le {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : (a + b) ^ 2 ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (a + b * t) ^ 2 ≤ 1 := by
  rw [sq_le_one_iff_abs_le_one, abs_le] at *
  constructor <;> nlinarith [ht.1, ht.2]

lemma sq_abscissa_lt {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : (a + b) ^ 2 ≤ 1) (hb₀ : b ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (a + b * t) ^ 2 < 1 := by
  rw [sq_le_one_iff_abs_le_one, abs_le] at *
  rw [sq_lt_one_iff_abs_lt_one, abs_lt]
  rcases hb₀.lt_or_gt with h | h <;> constructor <;> nlinarith [ht.1, ht.2]

lemma coord_clamp_graphPath {k : Fin 4} {a b s t : ℝ} (ha : (a + b * t) ^ 2 ≤ 1)
    (hs : s ^ 2 ≤ 1) : coord k (clamp (graphPath k a b s t)) =
      planePoint (a + b * t) (s * √(1 - (a + b * t) ^ 2)) := by
  rw [coord, val_clamp (norm_graphPath_le ha hs), graphPath, unturn_turn]

lemma image_graphPath {k : Fin 4} {a b s : ℝ} (ha : a ^ 2 ≤ 1) (hb : (a + b) ^ 2 ≤ 1)
    (hb₀ : b ≠ 0) (hs : s ^ 2 ≤ 1) :
    (fun t => clamp (graphPath k a b s t)) '' Ioo (0 : ℝ) 1 = graphSet k a b s := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    simp only [graphSet, mem_ofPred_eq,
      coord_clamp_graphPath (sq_abscissa_le ha hb (Ioo_subset_Icc_self ht)) hs]
    refine ⟨?_, rfl⟩
    simp only [planePoint_zero, min_lt_iff, lt_max_iff]
    rcases hb₀.lt_or_gt with h | h
    · exact ⟨.inr (by nlinarith [ht.2]), .inl (by nlinarith [ht.1])⟩
    · exact ⟨.inl (by nlinarith [ht.1]), .inr (by nlinarith [ht.2])⟩
  · rintro z ⟨hx, hy⟩
    have hab : a + b * ((coord k z 0 - a) / b) = coord k z 0 := by field_simp; ring
    refine ⟨(coord k z 0 - a) / b, ?_, ?_⟩
    · rcases hb₀.lt_or_gt with h | h
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hx
        constructor
        · exact div_pos_of_neg_of_neg (by linarith) h
        · rw [div_lt_one_of_neg h]; linarith
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hx
        constructor
        · exact div_pos (by linarith) h
        · rw [div_lt_one h]; linarith
    · apply val_injective
      have : planePoint (coord k z 0) (s * √(1 - coord k z 0 ^ 2)) = coord k z :=
        plane_ext rfl hy.symm
      show (clamp _).val = z.val
      rw [graphPath, hab, this, coord, turn_unturn, clamp_val]

end SmoothDisc

open SmoothDisc

/-- The arc of the marked disc along a turned graph. -/
def discArc (P : Finset SmoothDisc) (k : Fin 4) (a b s : ℝ) (ha : a ^ 2 ≤ 1)
    (hb : (a + b) ^ 2 ≤ 1) (hb₀ : b ≠ 0) (hs : s = 0 ∨ s = 1 ∨ s = -1)
    (h₀ : clamp (graphPath k a b s 0) ∈ P) (h₁ : clamp (graphPath k a b s 1) ∈ P)
    (hP : ∀ z ∈ P, z ∉ graphSet k a b s) : IdealArc (discSurface P) where
  toFun t := clamp (graphPath k a b s t)
  continuousOn := by
    refine (continuous_clamp.comp
      ((turn k).continuous.comp (continuous_planePoint ?_ ?_))).continuousOn
    <;> fun_prop
  zero_mem := h₀
  one_mem := h₁
  injOn t ht t' ht' h := by
    have hs' : s ^ 2 ≤ 1 := by rcases hs with rfl | rfl | rfl <;> norm_num
    have h' := congrArg (fun z => coord k z 0) h
    simp only [coord_clamp_graphPath (sq_abscissa_le ha hb (Ioo_subset_Icc_self ht)) hs',
      coord_clamp_graphPath (sq_abscissa_le ha hb (Ioo_subset_Icc_self ht')) hs',
      planePoint_zero] at h'
    exact mul_left_cancel₀ hb₀ (add_left_cancel h')
  notMem_marked t ht h := hP _ h <| by
    rw [← image_graphPath ha hb hb₀ (by rcases hs with rfl | rfl | rfl <;> norm_num)]
    exact mem_image_of_mem (fun t => clamp (graphPath k a b s t)) ht
  contMDiffOn t ht := by
    refine (SmoothDisc.contMDiffAt_of_plane ?_).contMDiffWithinAt
    have hev : val ∘ (fun t => clamp (graphPath k a b s t)) =ᶠ[𝓝 t] graphPath k a b s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact val_clamp (norm_graphPath_le (sq_abscissa_le ha hb (Ioo_subset_Icc_self hu))
        (by rcases hs with rfl | rfl | rfl <;> norm_num))
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hx : ContDiffAt ℝ ∞ (fun t => a + b * t) t := by fun_prop
    exact (turn k).contDiff.contDiffAt.comp t (contDiffAt_planePoint hx (contDiffAt_const.mul
      ((contDiffAt_const.sub (hx.pow 2)).sqrt
        (by linarith [sq_abscissa_lt ha hb hb₀ ht]))))
  immersion t ht := by
    have hs' : s ^ 2 ≤ 1 := by rcases hs with rfl | rfl | rfl <;> norm_num
    have hev : val ∘ (fun t => clamp (graphPath k a b s t)) =ᶠ[𝓝 t] graphPath k a b s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact val_clamp (norm_graphPath_le (sq_abscissa_le ha hb (Ioo_subset_Icc_self hu)) hs')
    have hg : HasDerivAt (fun t : ℝ => a + b * t) b t := by
      simpa using ((hasDerivAt_id' t).const_mul b).const_add a
    have hd : DifferentiableAt ℝ (graphPath k a b s) t :=
      (turn k).differentiableAt.comp t ((contDiffAt_planePoint (n := 1) (by fun_prop)
        (contDiffAt_const.mul
          ((contDiffAt_const.sub ((by fun_prop : ContDiffAt ℝ 1 (fun t => a + b * t) t).pow 2)).sqrt
            (by linarith [sq_abscissa_lt ha hb hb₀ ht])))).differentiableAt one_ne_zero)
    refine mfderiv_apply_ne_zero (hd.congr_of_eventuallyEq hev) ?_
    rw [hev.fderiv_eq, ← deriv]
    intro h0
    have h₂ := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (unturn k)).hasFDerivAt
      |>.comp_hasDerivAt t hd.hasDerivAt
    have h₃ := (h₂.congr_of_eventuallyEq (f₁ := fun t : ℝ => a + b * t)
      (Eventually.of_forall fun u => by simp [graphPath, unturn_turn])).unique hg
    rw [h0, map_zero] at h₃
    exact hb₀ h₃.symm
  interior_or_boundary := by
    have hs' : s ^ 2 ≤ 1 := by rcases hs with rfl | rfl | rfl <;> norm_num
    have key : ∀ t ∈ Ioo (0 : ℝ) 1, ‖(clamp (graphPath k a b s t)).val‖ ^ 2 =
        (a + b * t) ^ 2 + s ^ 2 * (1 - (a + b * t) ^ 2) := fun t ht => by
      have hle := sq_abscissa_le ha hb (Ioo_subset_Icc_self ht)
      rw [val_clamp (norm_graphPath_le hle hs'), graphPath, norm_turn, norm_sq_plane]
      simp [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - (a + b * t) ^ 2)]
    rcases hs with rfl | hs
    · refine .inl fun t ht => discSurface.mem_interior_iff.2 ?_
      rw [← sq_lt_one_iff₀ (norm_nonneg _), key t ht]
      simpa using sq_abscissa_lt ha hb hb₀ ht
    · refine .inr fun t ht => discSurface.mem_boundary_iff.2 ?_
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, key t ht]
      rcases hs with rfl | rfl <;> ring

lemma inner_discArc {P : Finset SmoothDisc} {k : Fin 4} {a b s : ℝ} {ha hb hb₀ hs h₀ h₁ hP} :
    (discArc P k a b s ha hb hb₀ hs h₀ h₁ hP).inner = graphSet k a b s :=
  image_graphPath ha hb hb₀ (by rcases hs with rfl | rfl | rfl <;> norm_num)

end Canon
