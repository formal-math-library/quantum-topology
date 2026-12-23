/-
Punctured 3-cells with holes that are smooth balls.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.DiscTheorem
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.DiscTheoremFinite
import Canon.Manifold3.PuncturedCell

/-!
# Punctured cells and smooth balls

The holes of a punctured 3-cell are round.  Any disjoint smoothly embedded closed balls in the open
unit ball are carried to round ones by a diffeomorphism that is the identity near the boundary, so
their complement is a punctured cell as well.

## Main result

* `Manifold3.isPuncturedCell_iff_exists_smoothBalls`.
-/

open Set Function Metric Module Manifold
open scoped ContDiff Topology

noncomputable section

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth closed ball in an open set is the closed unit ball of an oriented embedding of the
space into the open set. -/
private theorem exists_positiveBall {f : E3 → E3} {O : Set E3} (hO : IsOpen O)
    (hf : ContDiff ℝ ∞ f) (hinj : InjOn f (closedBall 0 1))
    (hd : ∀ v ∈ closedBall (0 : E3) 1, Bijective (fderiv ℝ f v))
    (hfO : MapsTo f (closedBall 0 1) O) :
    ∃ i : E3 → E3, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i ∧ Injective i ∧
      (Orientation.euclidean 3).Preserves (Orientation.euclidean 3) i ∧ (∀ v, i v ∈ O) ∧
        i '' ball 0 1 = f '' ball 0 1 ∧ i '' closedBall 0 1 = f '' closedBall 0 1 := by
  obtain ⟨L, hL⟩ : ∃ L : E3 ≃ₗᵢ[ℝ] E3,
      0 < LinearMap.det (fderiv ℝ (f ∘ L) 0).toLinearMap := by
    rcases (FloerLinks.Ball.det_ne_zero_of_bijective
      (hd 0 (mem_closedBall_self zero_le_one))).lt_or_gt with h | h
    · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
      have hn : fderiv ℝ (f ∘ LinearIsometryEquiv.neg ℝ) 0 = (-1 : ℝ) • fderiv ℝ f 0 := by
        have h1 := (hf.differentiable (by simp) (-0)).hasFDerivAt.comp 0
          (hasFDerivAt_id (0 : E3)).neg
        refine h1.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
        simp
      rw [hn, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
      linarith
    · exact ⟨LinearIsometryEquiv.refl ℝ E3, h⟩
  have hLc : ∀ x, L x ∈ closedBall (0 : E3) 1 ↔ x ∈ closedBall (0 : E3) 1 := fun x => by
    simp only [mem_closedBall_zero_iff, L.norm_map]
  have hu : UniqueDiffOn ℝ (closedBall (0 : E3) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by simp [interior_closedBall])
  have hfL : ContDiff ℝ ∞ (f ∘ L) := hf.comp L.toContinuousLinearEquiv.contDiff
  have hfd : ∀ x ∈ closedBall (0 : E3) 1,
      fderivWithin ℝ (f ∘ L) (closedBall 0 1) x = fderiv ℝ (f ∘ L) x := fun x hx =>
    (hfL.differentiable (by simp) x).fderivWithin (hu x hx)
  obtain ⟨i, hi, hinj', hio, hiO, hif⟩ := FloerLinks.Ball.exists_extension_closedBall
    (e := f ∘ L) hO hfL.contDiffOn
    (fun x hx y hy h => L.injective (hinj ((hLc x).2 hx) ((hLc y).2 hy) h))
    (fun x hx => by
      rw [hfd x hx, fderiv_comp x (hf.differentiable (by simp) _) L.differentiableAt]
      refine (hd _ ((hLc x).2 hx)).comp ?_
      rw [L.fderiv]
      exact L.bijective)
    (by rwa [hfd 0 (mem_closedBall_self zero_le_one)])
    fun x hx => hfO ((hLc x).2 hx)
  refine ⟨i, hi, hinj', hio, hiO, ?_, ?_⟩
  · rw [image_congr fun v hv => hif v (ball_subset_closedBall hv), image_comp, L.image_ball,
      map_zero]
  · rw [image_congr hif, image_comp, L.image_closedBall, map_zero]

/-- Round balls are images of the unit ball. -/
private theorem exists_roundBall (a : E3) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (fun v : E3 => a + r • v) ∧ Injective (fun v : E3 => a + r • v) ∧
      (∀ v, Bijective (fderiv ℝ (fun v : E3 => a + r • v) v)) ∧
      (fun v : E3 => a + r • v) '' ball 0 1 = ball a r ∧
        (fun v : E3 => a + r • v) '' closedBall 0 1 = closedBall a r := by
  have hd : ∀ v, fderiv ℝ (fun v : E3 => a + r • v) v = r • ContinuousLinearMap.id ℝ E3 :=
    fun v => (((hasFDerivAt_id v).const_smul r).const_add a).fderiv
  refine ⟨contDiff_const.add (contDiff_id.const_smul r),
    (add_right_injective a).comp (smul_right_injective _ hr.ne'), fun v => ?_, ?_, ?_⟩
  · rw [hd]
    exact ⟨smul_right_injective _ hr.ne', fun y => ⟨r⁻¹ • y, smul_inv_smul₀ hr.ne' y⟩⟩
  · rw [show (fun v : E3 => a + r • v) = (a + ·) ∘ (r • ·) from rfl, image_comp, image_smul,
      _root_.smul_ball hr.ne', smul_zero, image_add_left, preimage_add_ball]
    simp [abs_of_pos hr]
  · rw [show (fun v : E3 => a + r • v) = (a + ·) ∘ (r • ·) from rfl, image_comp, image_smul,
      _root_.smul_closedBall _ _ zero_le_one, smul_zero, image_add_left, preimage_add_closedBall]
    simp [abs_of_pos hr]

/-- **The holes of a punctured 3-cell may be any smooth balls.**  A space is a punctured 3-cell if
and only if it is homeomorphic to the closed unit ball less the interiors of finitely many disjoint
closed balls that are smoothly embedded in the open unit ball. -/
theorem isPuncturedCell_iff_exists_smoothBalls (X : Type*) [TopologicalSpace X] :
    IsPuncturedCell X ↔ ∃ (n : ℕ) (b : Fin n → E3 → E3),
      (∀ j, ContDiff ℝ ∞ (b j) ∧ InjOn (b j) (closedBall 0 1) ∧
        ∀ v ∈ closedBall (0 : E3) 1, Bijective (fderiv ℝ (b j) v)) ∧
      (∀ j, b j '' closedBall 0 1 ⊆ ball 0 1) ∧
      Pairwise (fun i j => Disjoint (b i '' closedBall 0 1) (b j '' closedBall 0 1)) ∧
      Nonempty (X ≃ₜ ↥(closedBall (0 : E3) 1 \ ⋃ j, b j '' ball 0 1)) := by
  constructor
  · rintro ⟨n, a, r, hr, hsub, hdisj, ⟨e⟩⟩
    have h := fun j => exists_roundBall (a j) (hr j)
    refine ⟨n, fun j v => a j + r j • v, fun j => ⟨(h j).1, (h j).2.1.injOn,
      fun v _ => (h j).2.2.1 v⟩, fun j => (h j).2.2.2.2 ▸ hsub j, fun i j hij => ?_,
      ⟨e.trans (Homeomorph.setCongr ?_)⟩⟩
    · simp only [(h _).2.2.2.2]
      exact hdisj hij
    · simp only [(h _).2.2.2.1]
  rintro ⟨n, b, hb, hsub, hdisj, ⟨e⟩⟩
  -- disjoint open sets around the balls
  let K := fun j => b j '' closedBall (0 : E3) 1
  have hK : ∀ j, IsCompact (K j) := fun j => (isCompact_closedBall _ _).image (hb j).1.continuous
  have hKne : ∀ j, (K j).Nonempty := fun j => (nonempty_closedBall.2 zero_le_one).image _
  let O : Fin n → Set E3 := fun j =>
    ball 0 1 ∩ ⋂ i, {x | i ≠ j → infDist x (K j) < infDist x (K i)}
  have hO : ∀ j, IsOpen (O j) := fun j => by
    refine isOpen_ball.inter (isOpen_iInter_of_finite fun i => ?_)
    by_cases hij : i = j
    · simp [hij]
    · simp only [ne_eq, hij, not_false_eq_true, forall_const]
      exact isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
  have hKO : ∀ j, MapsTo (b j) (closedBall 0 1) (O j) := fun j v hv => by
    have hm : b j v ∈ K j := mem_image_of_mem _ hv
    refine ⟨hsub j hm, mem_iInter.2 fun i hij => ?_⟩
    rw [infDist_zero_of_mem hm]
    exact ((hK i).isClosed.notMem_iff_infDist_pos (hKne i)).1
      (disjoint_left.1 (hdisj hij.symm) hm)
  have hOO : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij =>
    disjoint_left.2 fun x hx hy =>
      lt_asymm (mem_iInter.1 hx.2 j hij.symm) (mem_iInter.1 hy.2 i hij)
  choose f hf hfi hfo hfO hfb hfc using fun j =>
    exists_positiveBall (hO j) (hb j).1 (hb j).2.1 (hb j).2.2 (hKO j)
  -- round balls on an axis
  let a : Fin n → E3 := fun j => EuclideanSpace.single 0 (((j : ℝ) + 1) / (n + 2))
  let r : ℝ := 1 / (4 * (n + 2))
  have hr : 0 < r := by positivity
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have hr4 : 4 * r = 1 / (n + 2) := by simp only [r]; field_simp
  have ha1 : ∀ j, ball (a j) (2 * r) ⊆ ball 0 1 := fun j => by
    refine ball_subset_ball' ?_
    have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    rw [dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    have h1 : ((j : ℝ) + 1) / (n + 2) ≤ n / (n + 2) := by gcongr
    have h2 : (n : ℝ) / (n + 2) + 2 * (1 / (n + 2)) = 1 := by field_simp
    linarith
  have haa : ∀ i j, i ≠ j → Disjoint (ball (a i) (2 * r)) (ball (a j) (2 * r)) := fun i j hij => by
    refine ball_disjoint_ball ?_
    have hd : dist (a i) (a j) = |(i : ℝ) - j| / (n + 2) := by
      rw [dist_eq_norm, show a i - a j = EuclideanSpace.single 0 (((i : ℝ) - j) / (n + 2)) by
        ext q; fin_cases q <;> simp [a]; ring, PiLp.norm_single, Real.norm_eq_abs,
        abs_div, abs_of_pos hn2]
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (sub_ne_zero.2 (by
        exact_mod_cast fun h => hij (Fin.ext h)))
      exact_mod_cast this
    rw [hd, show 2 * r + 2 * r = 1 / (n + 2) by rw [← hr4]; ring]
    gcongr
  have hball := fun j => exists_roundBall (a j) hr
  choose g hg hgi hgo hgO hgb hgc using fun j =>
    exists_positiveBall (isOpen_ball (x := a j) (ε := 2 * r)) (hball j).1 (hball j).2.1.injOn
      (fun v _ => (hball j).2.2.1 v) (fun v hv => closedBall_subset_ball (by linarith)
        ((hball j).2.2.2.2.le (mem_image_of_mem _ hv)))
  -- a diffeomorphism that carries the balls to the round ones
  obtain ⟨Φ, -, hΦW, hΦ⟩ := FieldTheoryResults.SurgeryHQFT.exists_diffeomorph_eqOn_balls_of_isPreconnected
    (by norm_num) (Orientation.euclidean 3) isOpen_ball
    (convex_ball (0 : E3) 1).isPreconnected hf hfi hfo (fun j v => (hfO j v).1)
    (fun i j hij => (hOO i j hij).mono (range_subset_iff.2 (hfO i)) (range_subset_iff.2 (hfO j)))
    hg hgi hgo (fun j v => ha1 j (hgO j v))
    (fun i j hij => (haa i j hij).mono (range_subset_iff.2 (hgO i)) (range_subset_iff.2 (hgO j)))
  have hΦc : Φ '' closedBall 0 1 = closedBall 0 1 := by
    have hiff : ∀ x, Φ x ∈ closedBall (0 : E3) 1 ↔ x ∈ closedBall (0 : E3) 1 := fun x => by
      by_contra hne
      by_cases hx : x ∈ closedBall (0 : E3) 1
      · have hy : Φ x ∉ closedBall (0 : E3) 1 := fun hy => hne (iff_of_true hy hx)
        have := Φ.injective (hΦW (Φ x) fun h => hy (ball_subset_closedBall h))
        exact hy (this.symm ▸ hx)
      · exact hne (by rw [hΦW x fun h => hx (ball_subset_closedBall h)])
    refine Subset.antisymm (image_subset_iff.2 fun x hx => (hiff x).2 hx) fun y hy =>
      ⟨Φ.symm y, (hiff _).1 ?_, Φ.apply_symm_apply y⟩
    rwa [Φ.apply_symm_apply]
  refine ⟨n, a, fun _ => r, fun _ => hr,
    fun j => (closedBall_subset_ball (by linarith)).trans (ha1 j), fun i j hij =>
      (haa i j hij).mono (closedBall_subset_ball (by linarith))
        (closedBall_subset_ball (by linarith)),
    ⟨e.trans ((Φ.toHomeomorph.image _).trans (Homeomorph.setCongr ?_))⟩⟩
  show Φ '' _ = _
  rw [image_sdiff (show Injective Φ from Φ.injective), hΦc, image_iUnion]
  congr 1
  refine iUnion_congr fun j => ?_
  rw [← hfb, ← image_comp]
  exact (image_congr fun v hv => hΦ j v (ball_subset_closedBall hv)).trans
    ((hgb j).trans (hball j).2.2.2.1)

end Manifold3
