/-
A collar on the whole boundary of a ball.
-/
import Canon.Lemmas.FurtherNotions.AlexanderTrick
import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedUnion
import Canon.Lemmas.StatementNotions.PLCollar.Examples

/-!
# A collar on the whole boundary of a ball

A ball with an external collar on its whole boundary is homeomorphic to the ball itself, by a map
that takes the outer end of the collar to the boundary by the projection.

## Main results

* `PLBlob.exists_homeo_whole_collar`
-/

open Set PLTopology FurtherNotions.AlexanderTrick

noncomputable section

namespace PLBlob

namespace BallCollar

/-- A piecewise-linear homeomorphism of the line: numbers near `0` are halved, the other ones are
moved by `u` towards `0`. -/
def squeeze (u r : ℝ) : ℝ := max (min (r / 2) (r + u)) (r - u)

/-- The inverse of `squeeze u`. -/
def stretch (u r : ℝ) : ℝ := min (max (2 * r) (r - u)) (r + u)

variable {u : ℝ}

theorem stretch_squeeze (hu : 0 ≤ u) (r : ℝ) : stretch u (squeeze u r) = r := by
  unfold stretch squeeze
  grind

theorem squeeze_stretch (hu : 0 ≤ u) (r : ℝ) : squeeze u (stretch u r) = r := by
  unfold stretch squeeze
  grind

theorem abs_squeeze (hu : 0 ≤ u) (r : ℝ) : |squeeze u r| = max (|r| / 2) (|r| - u) := by
  unfold squeeze
  grind

theorem abs_stretch (hu : 0 ≤ u) (r : ℝ) : |stretch u r| = min (2 * |r|) (|r| + u) := by
  unfold stretch
  grind

/-- The maximum norm of a tuple after a map that changes absolute values monotonically. -/
theorem norm_apply_eq {k : ℕ} {f φ : ℝ → ℝ} (hφ : Monotone φ) (h : ∀ r, |f r| = φ |r|)
    (x : Fin (k + 1) → ℝ) : ‖fun i => f (x i)‖ = φ ‖x‖ := by
  refine (IsGreatest.pi_norm _).unique ?_
  convert hφ.map_isGreatest (IsGreatest.pi_norm x) using 1
  rw [← range_comp]
  exact congrArg range (funext fun i => h (x i))

theorem norm_squeeze {k : ℕ} (hu : 0 ≤ u) (x : Fin (k + 1) → ℝ) :
    ‖fun i => squeeze u (x i)‖ = max (‖x‖ / 2) (‖x‖ - u) :=
  norm_apply_eq (φ := fun r => max (r / 2) (r - u)) (fun r s h => by dsimp only; gcongr)
    (abs_squeeze hu) x

theorem norm_stretch {k : ℕ} (hu : 0 ≤ u) (x : Fin (k + 1) → ℝ) :
    ‖fun i => stretch u (x i)‖ = min (2 * ‖x‖) (‖x‖ + u) :=
  norm_apply_eq (φ := fun r => min (2 * r) (r + u)) (fun r s h => by dsimp only; gcongr)
    (abs_stretch hu) x

variable {k : ℕ}

/-- The collar on the boundary of the unit ball, pressed into the ball: at the height `t` the map
is `squeeze ((1 - t) / 2)` in every coordinate. -/
def squeezeBall (q : (Icc (0 : ℝ) 1 ×ˢ (unitBall (k + 1)).carrier : Set _)) : unitBall (k + 1) :=
  ⟨fun i => squeeze ((1 - q.1.1) / 2) (q.1.2 i), mem_Icc_iff.2 <| by
    have h := q.2.1.2
    have h' := mem_Icc_iff.1 q.2.2
    rw [norm_squeeze (by linarith)]
    exact max_le (by linarith [norm_nonneg q.1.2]) (by linarith)⟩

theorem isPL_squeezeBall : IsPL (squeezeBall (k := k)) := by
  refine (isPL_iff_isPLOn (f' := fun q : ℝ × (Fin (k + 1) → ℝ) => fun i =>
    squeeze ((1 - q.1) / 2) (q.2 i)) fun _ => rfl).2 fun q _ => ⟨univ, Filter.univ_mem, ?_⟩
  refine isPLOn_pi fun i => ?_
  have h1 : IsPLOn (fun q : ℝ × (Fin (k + 1) → ℝ) => q.2 i / 2) univ :=
    isPLOn_of_isLinearMap ⟨fun _ _ => add_div _ _ _, fun _ _ => mul_div_assoc _ _ _⟩ univ
  have h2 : IsPLOn (fun q : ℝ × (Fin (k + 1) → ℝ) => q.2 i) univ :=
    isPLOn_of_isLinearMap ⟨fun _ _ => rfl, fun _ _ => rfl⟩ univ
  have h3 : IsPLOn (fun q : ℝ × (Fin (k + 1) → ℝ) => (1 - q.1) / 2) univ :=
    ((isPLOn_const (1 / 2) univ).sub (isPLOn_of_isLinearMap (f := fun q => q.1 / 2)
      ⟨fun _ _ => add_div _ _ _, fun _ _ => mul_div_assoc _ _ _⟩ univ)).congr
      fun _ _ => sub_div _ _ _
  exact (h1.min (h2.add h3)).max (h2.sub h3)

/-- The height can be read off from the image. -/
theorem height_eq_of_squeezeBall {q : (Icc (0 : ℝ) 1 ×ˢ (unitBall (k + 1)).carrier : Set _)}
    (hq : q.1.1 = 0 ∨ ‖q.1.2‖ = 1) : q.1.1 = max 0 (2 * ‖(squeezeBall q).1‖ - 1) := by
  have h := q.2.1
  have h' := mem_Icc_iff.1 q.2.2
  rw [show ‖(squeezeBall q).1‖ = _ from norm_squeeze (by linarith [h.2]) _]
  generalize ‖q.1.2‖ = r at *
  generalize q.1.1 = t at *
  grind

theorem exists_squeezeBall_eq (p : unitBall (k + 1)) :
    ∃ q, (q.1.1 = 0 ∨ ‖q.1.2‖ = 1) ∧ squeezeBall q = p := by
  have hp := mem_Icc_iff.1 p.2
  have hp' := norm_nonneg p.1
  let t := max 0 (2 * ‖p.1‖ - 1)
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
  have hu : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
  have hx := norm_stretch hu p.1
  refine ⟨⟨(t, fun i => stretch ((1 - t) / 2) (p.1 i)), ht, mem_Icc_iff.2 ?_⟩, ?_,
    Subtype.ext (funext fun i => squeeze_stretch hu (p.1 i))⟩
  · rw [hx]
    grind
  · exact (show t = 0 ∨ min (2 * ‖p.1‖) (‖p.1‖ + (1 - t) / 2) = 1 by grind).imp_right hx.trans

end BallCollar

open BallCollar BoundaryPart in
/-- **A ball with a collar on its whole boundary** is homeomorphic to the ball, so that the outer
end of the collar goes to the boundary. -/
theorem exists_homeo_whole_collar {k : ℕ} {M : Manifold (k + 1)} (hM : M.IsBall) :
    ∃ a : ((whole M).collar .unit 0 (.inl rfl)).Homeo M, ∀ b,
      a ((whole M).collarCylinder .unit (.inl rfl) (M.boundary.cylinderEnd .unit b)) =
        M.incl b := by
  obtain ⟨e⟩ := hM
  let v : M.Homeo (unitBall (k + 1)) := e.trans (boxToCube fun _ => by norm_num).symm
  let F (q : (whole M).collar .unit 0 (.inl rfl)) : unitBall (k + 1) :=
    squeezeBall ⟨((collarHeight _ q).1, (v (collarProj q)).1), (collarHeight _ q).2, (v _).2⟩
  have hF : IsPL F :=
    isPL_squeezeBall.comp (isPL_collarHeight.prodMk (v.isPL.comp isPL_collarProj))
  have hv (x : M) : x ∈ M.rim ↔ ‖(v x).1‖ = 1 :=
    (Manifold.mem_rim_homeo v).symm.trans mem_rim_iff
  have hq (q : (whole M).collar .unit 0 (.inl rfl)) :
      (collarHeight _ q).1 = 0 ∨ ‖(v (collarProj q)).1‖ = 1 :=
    q.2.imp And.left fun h => (hv _).1 (h.2.imp fun b hb => Subtype.ext hb)
  have hb : Function.Bijective F := by
    refine ⟨fun q r h => ?_, fun p => ?_⟩
    · have ht : (collarHeight _ q).1 = (collarHeight _ r).1 :=
        (height_eq_of_squeezeBall (hq q)).trans
          ((congrArg (fun p : unitBall (k + 1) => max 0 (2 * ‖p.1‖ - 1)) h).trans
            (height_eq_of_squeezeBall (hq r)).symm)
      have hu : 0 ≤ (1 - (collarHeight _ q).1) / 2 :=
        div_nonneg (sub_nonneg.2 (collarHeight _ q).2.2) zero_le_two
      refine collar_ext ht (EquivLike.injective v (Subtype.ext (funext fun i => ?_)))
      have hi : squeeze ((1 - (collarHeight _ q).1) / 2) ((v (collarProj q)).1 i) =
          squeeze ((1 - (collarHeight _ r).1) / 2) ((v (collarProj r)).1 i) :=
        congrFun (congrArg Subtype.val h) i
      rw [← stretch_squeeze hu ((v (collarProj q)).1 i), hi, ← ht, stretch_squeeze hu]
    · obtain ⟨⟨⟨t, x⟩, ht, hx⟩, h, rfl⟩ := exists_squeezeBall_eq p
      refine ⟨⟨Fin.cons t (v.symm ⟨x, hx⟩).1, ?_⟩, ?_⟩
      · refine h.imp (fun h => ⟨h, (v.symm ⟨x, hx⟩).2⟩) fun h => ⟨ht, ?_⟩
        have := (hv (v.symm ⟨x, hx⟩)).2 (by rwa [v.apply_symm_apply])
        exact this.imp fun b hb => congrArg Subtype.val hb
      · have (y) (hy : y = v.symm ⟨x, hx⟩) : (v y).1 = x := by rw [hy, v.apply_symm_apply]
        refine congrArg squeezeBall (Subtype.ext (Prod.ext rfl (this _ (Subtype.ext ?_))))
        rfl
  obtain ⟨a, ha⟩ := exists_homeo_of_bijective hF hb
  refine ⟨a.trans v.symm, fun b => (congrArg v.symm ?_).trans (v.symm_apply_apply _)⟩
  refine (congrFun ha _).trans (Subtype.ext (funext fun i => ?_))
  have h (r : ℝ) : squeeze ((1 - 1) / 2) r = r := by
    unfold squeeze
    grind
  exact h _

end PLBlob

end
