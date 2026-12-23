/-
The shear of the once-punctured torus.
-/
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Lemmas.FundamentalGroup.PuncturedTorusBasis
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.TorusHomeoTwist

/-!
# The shear of the once-punctured torus

The shear `(a, b) ↦ (a, a b)` of the torus fixes `(1, 1)`, so it is a homeomorphism of the
punctured torus, and it moves the base point `(-1, -1)` to `(-1, 1)`.  Along the vertical path to
that point it carries the loop `α` to `β α` and the loop `β` to itself; the two loops do not
commute.  It preserves an orientation restricted from the torus.

This file contains lemmas and examples only.
-/

noncomputable section

namespace Surface.puncturedTorus

open Set Real unitInterval

/-- The shear `(a, b) ↦ (a, a b)` on the torus without the point `(1, 1)`, which it moves the
base point `(-1, -1)` of. -/
noncomputable def shear : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus :=
  (Homeomorph.shearMulRight Circle).subtype fun p => by
    show p ≠ 1 ↔ (p.1, p.1 * p.2) ≠ 1
    refine not_congr ⟨?_, ?_⟩
    · rintro rfl
      simp
    · intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only [Prod.fst_one, Prod.snd_one] at h1 h2
      rw [h1, one_mul] at h2
      exact Prod.ext h1 h2

/-- The coordinates of the shear. -/
theorem coe_shear (p : Surface.puncturedTorus) :
    (shear p : Circle × Circle) = (p.1.1, p.1.1 * p.1.2) := rfl

/-- The image of the base point under the shear is `(-1, 1)`. -/
theorem coe_shear_basePoint :
    (shear basePoint : Circle × Circle) = expPair (π, 2 * π) := by
  simp [coe_shear, basePoint, ← Circle.exp_add, two_mul]

/-- The vertical path from the base point to its image. -/
noncomputable def shearTrack : Path basePoint (shear basePoint) :=
  pathOfLift (Path.segment (π, π) (π, 2 * π)) (expPair_segment_snd_ne_one π (2 * π)) rfl
    coe_shear_basePoint

/-- The image of a loop at the base point has the sheared lift. -/
theorem isLift_map_shear {l : Path basePoint basePoint} {v w : ℝ × ℝ}
    (hl : IsLift l (Path.segment v w)) :
    IsLift (l.map shear.continuous)
      (Path.segment (v.1, v.1 + v.2) (w.1, w.1 + w.2)) := fun t => by
  show (shear (l t) : Circle × Circle) = _
  rw [coe_shear, hl t, segment_coord, segment_coord]
  simp only [expPair_apply, ← Circle.exp_add]
  congr 2
  ring

/-- A lift moved by whole turns is a lift. -/
theorem isLift_shearTrack_translate (m n : ℤ) {a b c : ℝ} (ha : a = π + m * (2 * π))
    (hb : b = π + n * (2 * π)) (hc : c = 2 * π + n * (2 * π)) :
    IsLift shearTrack (Path.segment (a, b) (a, c)) := fun t => by
  subst ha hb hc
  refine (isLift_pathOfLift _ _ _ _ t).trans ?_
  rw [segment_coord, segment_coord]
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨-m, ?_⟩) (Circle.exp_eq_exp.2 ⟨-n, ?_⟩) <;>
    (push_cast; ring)

/-- Conjugated along the track, the image of the second loop is the second loop. -/
theorem conj_loopSnd :
    (shearTrack.trans ((loopSnd.map shear.continuous).trans shearTrack.symm)).Homotopic
      loopSnd := by
  have hpi := pi_pos
  have h1 := isLift_shearTrack_translate 0 0 (a := π) (b := π) (c := 2 * π)
    (by simp) (by simp) (by simp)
  have h2 : IsLift (loopSnd.map shear.continuous)
      (Path.segment (π, 2 * π) (π, 4 * π)) := by
    have := isLift_map_shear (l := loopSnd) (isLift_pathOfLift _ _ _ _)
    rw [show (π + π : ℝ) = 2 * π by ring, show (π + 3 * π : ℝ) = 4 * π by ring] at this
    exact this
  have h3 := isLift_shearTrack_translate 0 1 (a := π) (b := 3 * π) (c := 4 * π)
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  refine homotopic_of_lifts ((h1.trans (h2.trans h3.symm))) (isLift_pathOfLift _ _ _ _)
    fun t s _ => ne_one_of_fst ?_
  have e : ∀ y z : ℝ, ∀ u : I, (Path.segment (π, y) (π, z) u).1 = π := fun y z u => by
    rw [segment_coord]; show (1 - (u : ℝ)) * π + u * π = π; ring
  have eP : (((Path.segment (π, π) (π, 2 * π)).trans ((Path.segment (π, 2 * π) (π, 4 * π)).trans
      (Path.segment (π, 3 * π) (π, 4 * π)).symm)) t).1 = π := by
    rw [Path.trans_apply]
    split_ifs with h
    · exact e _ _ _
    · rw [Path.trans_apply]; split_ifs <;> exact e _ _ _
  show Circle.exp ((1 - s) * _ + s * _) ≠ 1
  rw [eP, e, ← add_mul, sub_add_cancel, one_mul]
  exact exp_ne_one_of_mem hpi (by linarith)

/-- Conjugated along the track, the image of the first loop is the second loop followed by the
first. -/
theorem conj_loopFst :
    (shearTrack.trans ((loopFst.map shear.continuous).trans shearTrack.symm)).Homotopic
      (loopSnd.trans loopFst) := by
  have hpi := pi_pos
  have h1 := isLift_shearTrack_translate 0 0 (a := π) (b := π) (c := 2 * π)
    (by simp) (by simp) (by simp)
  have h2 : IsLift (loopFst.map shear.continuous)
      (Path.segment (π, 2 * π) (3 * π, 4 * π)) := by
    have := isLift_map_shear (l := loopFst) (isLift_pathOfLift _ _ _ _)
    rw [show (π + π : ℝ) = 2 * π by ring, show (3 * π + π : ℝ) = 4 * π by ring] at this
    exact this
  have h3 := isLift_shearTrack_translate 1 1 (a := 3 * π) (b := 3 * π) (c := 4 * π)
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have hQ : IsLift loopFst (Path.segment (π, 3 * π) (3 * π, 3 * π)) := fun t => by
    refine (isLift_pathOfLift _ _ _ _ t).trans ?_
    rw [segment_coord, segment_coord]
    refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
    push_cast; ring
  refine homotopic_of_lifts ((h1.trans (h2.trans h3.symm)))
    ((isLift_pathOfLift (Path.segment (π, π) (π, 3 * π)) _ _ _).trans hQ) fun t s hs => ?_
  obtain ⟨h0, h0'⟩ := hs
  -- a point of the segment between the two lifts either has an abscissa that is no whole turn, or
  -- its ordinate lies strictly between two whole turns
  suffices hxy : ∀ x y : ℝ, (π ≤ x ∧ x ≤ 3 * π ∧ (x = 2 * π → 2 * π < y ∧ y < 4 * π)) →
      expPair (x, y) ≠ 1 by
    refine (congrArg (fun v => expPair v ≠ 1) (Prod.mk.eta (p := _)).symm).mpr (hxy _ _ ?_)
    simp only [Path.trans_apply]
    have ht0 := t.2.1
    have ht1 := t.2.2
    split_ifs with ha hb <;>
      simp only [Path.symm_apply, Function.comp_apply, segment_coord, unitInterval.coe_symm_eq,
        Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · generalize hu : 2 * (t : ℝ) = u
      have e : (1 - s) * ((1 - u) * π + u * π) + s * ((1 - u) * π + u * π) = π := by ring
      rw [e]
      exact ⟨le_rfl, by linarith, fun h => absurd h (by linarith)⟩
    · obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 2 * (t : ℝ) - 1 := ⟨_, rfl⟩
      simp only [← hv] at hb ⊢
      have hv0 : 0 < v := by linarith
      have hsv : s * v ≤ v := mul_le_of_le_one_left hv0.le h0'
      have hsv0 : 0 ≤ s * v := mul_nonneg h0 hv0.le
      have ex : (1 - s) * ((1 - 2 * v) * π + 2 * v * (3 * π)) +
          s * ((1 - v) * π + v * (3 * π)) = π * (1 + 2 * (2 * v - s * v)) := by ring
      have ey : (1 - s) * ((1 - 2 * v) * (2 * π) + 2 * v * (4 * π)) +
          s * ((1 - v) * (3 * π) + v * (3 * π)) = π * (2 + 4 * v - 4 * (s * v) + s) := by ring
      rw [ex, ey]
      refine ⟨by nlinarith, by nlinarith, fun hx => ?_⟩
      have hx' : 2 * (2 * v - s * v) = 1 := by
        have h2 : π * (1 + 2 * (2 * v - s * v)) = π * 2 := by linarith
        linarith [mul_left_cancel₀ hpi.ne' h2]
      have h2v : s * v ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left hb h0
      have h4v : s * (1 - 2 * v) ≤ 1 - 2 * v := mul_le_of_le_one_left (by linarith) h0'
      constructor <;> nlinarith
    · obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 2 * (t : ℝ) - 1 := ⟨_, rfl⟩
      simp only [← hv] at hb ⊢
      generalize hw : (2 * v - 1 : ℝ) = w
      have hv1 : v ≤ 1 := by linarith
      have hv0 : 1 / 2 < v := not_le.1 hb
      have hsv : s * (1 - v) ≤ 1 - v := mul_le_of_le_one_left (by linarith) h0'
      have hsv0 : 0 ≤ s * (1 - v) := mul_nonneg h0 (by linarith)
      have ex : (1 - s) * ((1 - (1 - w)) * (3 * π) + (1 - w) * (3 * π)) +
          s * ((1 - v) * π + v * (3 * π)) = π * (3 - 2 * (s * (1 - v))) := by ring
      rw [ex]
      exact ⟨by nlinarith, by nlinarith, fun hx => absurd hx (by nlinarith)⟩
  rintro x y ⟨hx1, hx2, hy⟩
  rcases lt_trichotomy x (2 * π) with h | h | h
  · exact ne_one_of_fst (exp_ne_one_of_mem (by linarith) h)
  · obtain ⟨hy1, hy2⟩ := hy h
    exact ne_one_of_snd (exp_ne_one 1 (by push_cast; linarith) (by push_cast; linarith))
  · exact ne_one_of_fst (exp_ne_one 1 (by push_cast; linarith) (by push_cast; linarith))

/-- The two coordinate loops do not commute. -/
theorem mk_loopFst_mul_mk_loopSnd_ne :
    FundamentalGroup.Concat.mk loopFst * FundamentalGroup.Concat.mk loopSnd ≠
      FundamentalGroup.Concat.mk loopSnd * FundamentalGroup.Concat.mk loopFst := by
  intro h
  obtain ⟨ψ, hψ0, hψ1⟩ := exists_mulEquiv_freeGroup
  have h' := congrArg (fun a => ψ a.unop) h
  simp only [MulOpposite.unop_mul, map_mul] at h'
  erw [hψ0, hψ1] at h'
  have h3 := congrArg (FreeGroup.lift
    ![(Equiv.swap 0 1 : Equiv.Perm (Fin 3)), Equiv.swap 1 2]) h'
  simp only [map_mul, FreeGroup.lift_apply_of] at h3
  exact absurd h3 (by decide)

/-- The punctured torus is not compact. -/
theorem not_compactSpace : ¬ CompactSpace puncturedTorus := by
  intro h
  have hc : IsClosed ((puncturedTorus : Set (Circle × Circle))) :=
    (isCompact_iff_compactSpace.2 h).isClosed
  rcases isClopen_iff.1 ⟨hc, puncturedTorus.2⟩ with h0 | h0
  · exact Set.notMem_empty _ (h0.subset basePoint.2)
  · exact (h0.ge (Set.mem_univ (1 : Circle × Circle))) rfl

end Surface.puncturedTorus

namespace Surface

open scoped Manifold ContDiff

/-- The shear of the punctured torus preserves the orientation restricted from the torus. -/
theorem puncturedTorus.shear_mem_homeoGroup :
    puncturedTorus.shear ∈ homeoGroup (torusOrientation.restrictOpens puncturedTorus) ∅ := by
  let A : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  let S : Circle × Circle ≃ₜ Circle × Circle := Torus.slDiffeo torusOrientation A
  have hS := (Torus.slDiffeo torusOrientation A).2.1.1
  have hfun : (Subtype.val ∘ puncturedTorus.shear : puncturedTorus → Circle × Circle) =
      S ∘ Subtype.val := funext fun p => by
    show (puncturedTorus.shear p : Circle × Circle) = _
    rw [puncturedTorus.coe_shear]
    show _ = S p.1
    rw [Torus.slDiffeo_apply]
    simp [A]
  have hsm : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ puncturedTorus.shear :=
    (ContMDiff.subtypeVal_comp_iff (I := (𝓡 1).prod (𝓡 1)) (I' := (𝓡 1).prod (𝓡 1))
      (M := puncturedTorus) puncturedTorus (puncturedTorus.shear : puncturedTorus → puncturedTorus)).1
      (by rw [hfun]; exact hS.1.comp contMDiff_subtype_val)
  refine ⟨Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => hsm.mdifferentiableAt (by simp)) fun x _ => ?_, ?_, Set.image_empty _⟩
  · obtain ⟨L, hL, hLo⟩ := hS.2.2 x.1
    refine ⟨L, fun v => ?_, hLo.trans ?_⟩
    · have e1 := mfderiv_comp x
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero :
          MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
            (Subtype.val : puncturedTorus → Circle × Circle) (puncturedTorus.shear x))
        (hsm.mdifferentiableAt (by simp))
      have e2 := mfderiv_comp x (hS.1.mdifferentiableAt (by simp) : MDifferentiableAt
          ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) S (x : Circle × Circle))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      rw [Manifold.mfderiv_opens_subtype_val] at e1 e2
      rw [hfun, e2] at e1
      exact (hL v).trans (DFunLike.congr_fun e1 v)
    · rw [Manifold.Orientation.restrictOpens_toFun]
      congr 1
      exact (congrFun hfun x).symm
  · intro x hx
    exact absurd hx (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])

end Surface

end
