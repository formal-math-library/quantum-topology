/-
The free region of a returning excursion: near the segment of a side between the end of one piece
of a cut curve and the start of a later piece, the curves are only these two pieces.
-/
import Canon.Lemmas.Surface.NormalCurve.UTurn.Free

/-!
# The free region of a returning excursion

Let a curve of a curve system of a triangulated surface be cut by the edges into pieces.  A
*returning excursion* is a stretch of consecutive pieces between a piece `j₁`, which ends on a
side of its face, and a later piece `j₂` of the same face, which starts on the same side, such
that no point of the curves lies on this side strictly between the two points.  A returning
piece is the shortest case; the strand which runs around a vertex through all corners but one is
another.

In the triangle of that face, near the closed segment of the side between the two points, the
only points of the curves with positive coordinates are the points of these two pieces near
their ends: they are the two strands of a U-turn (`Surface.IsUTurnData`).

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.exists_ball_stop`, `exists_ball_start`: near the
  end point, respectively the starting point, of a piece of a cut curve, the points of the
  triangle of its face over the curves are points of this piece.
* `Surface.IdealTriangulation.IsCutStructure.exists_free_of_excursion`: the free region, in the
  form of the field `free` of `Surface.IsUTurnData`.
* `Surface.IdealTriangulation.IsCutStructure.exists_isUTurnData_of_excursion`: the two strands
  of a returning excursion.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F E : Type*} {lam : IdealTriangulation S F E} {n : ℕ} {γ : Fin n → ℝ → S} {i : Fin n}
  {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- **The end of a piece.**  Near the end point of the piece `j` of a cut curve of a curve
system, the points of the triangle of its face with positive coordinates which lie over the
curves are points of that piece, after any given time of the piece. -/
theorem IsCutStructure.exists_ball_stop [T2Space S] (hγ : IsCurveSystem γ)
    (hc : lam.IsCutStructure (γ i) m t f a b y) (j : ℤ) {c₁ : ℝ}
    (h1 : c₁ ∈ Ioo (t j) (t (j + 1))) :
    ∃ r > 0, ∀ x ∈ lam.faceTrace (f j) (⋃ i', range (γ i')), (∀ i, 0 < x i) →
      dist x (y j (t (j + 1))) < r → x ∈ y j '' Icc c₁ (t (j + 1)) := by
  have hne : (f j, b j) ≠ (f (j + 1), a (j + 1)) := hc.side_ne j
  have htj : t j < t (j + 1) := hc.strictMono (by omega)
  have htj' : t (j + 1) < t (j + 1 + 1) := hc.strictMono (by omega)
  have hstop : y j (t (j + 1)) (b j + 2) = 0 := hc.stop j
  obtain ⟨hzm, hzs⟩ := hc.lift j (t (j + 1)) ⟨htj.le, le_rfl⟩
  -- the piece after the cut time stays away from the end point, if it is in the same triangle
  have hfar : ∃ δ₁ > 0, ∃ ρ > 0, ∀ s ∈ Ioo (t (j + 1)) (t (j + 1) + δ₁), f (j + 1) = f j →
      ρ ≤ dist (y (j + 1) s) (y j (t (j + 1))) := by
    by_cases hfg : f (j + 1) = f j
    · obtain ⟨hwm, -⟩ := hc.lift (j + 1) (t (j + 1)) ⟨le_rfl, htj'.le⟩
      have hwz : y (j + 1) (t (j + 1)) ≠ y j (t (j + 1)) := by
        intro h
        have hside : a (j + 1) = b j := side_unique hzm (h ▸ hc.start (j + 1)) hstop
        exact hne (by rw [hfg, hside])
      have hd : 0 < dist (y (j + 1) (t (j + 1))) (y j (t (j + 1))) := dist_pos.2 hwz
      have hcont : ContinuousWithinAt (y (j + 1)) (Icc (t (j + 1)) (t (j + 1 + 1))) (t (j + 1)) :=
        (hc.contDiffOn (j + 1)).continuousOn (t (j + 1)) ⟨le_rfl, htj'.le⟩
      obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.continuousWithinAt_iff.1 hcont _ (half_pos hd)
      refine ⟨min δ₀ (t (j + 1 + 1) - t (j + 1)), lt_min hδ₀ (by linarith), _, half_pos hd,
        fun s hs _ => ?_⟩
      have hs1 : s ∈ Icc (t (j + 1)) (t (j + 1 + 1)) :=
        ⟨hs.1.le, by linarith [hs.2, min_le_right δ₀ (t (j + 1 + 1) - t (j + 1))]⟩
      have hs2 : dist s (t (j + 1)) < δ₀ := by
        rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]
        linarith [hs.2, min_le_left δ₀ (t (j + 1 + 1) - t (j + 1))]
      have h3 := hclose hs1 hs2
      have h4 := dist_triangle_left (y (j + 1) (t (j + 1))) (y j (t (j + 1))) (y (j + 1) s)
      linarith
    · exact ⟨1, one_pos, 1, one_pos, fun s _ h => absurd h hfg⟩
  obtain ⟨δ₁, hδ₁, ρ, hρ, hρfar⟩ := hfar
  set δ : ℝ := min (min (t (j + 1) - c₁) (t (j + 1 + 1) - t (j + 1))) (min (1 / 2) δ₁) with hδdef
  have hδ : 0 < δ :=
    lt_min (lt_min (by linarith [h1.2]) (by linarith)) (lt_min (by norm_num) hδ₁)
  have hδa : δ ≤ t (j + 1) - c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ t (j + 1 + 1) - t (j + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₁, hr₁, hwin⟩ := hγ.exists_pos_forall_dist_lt_exists_mem_Ico i (t (j + 1)) hδ
    (f j) ⟨_, hzm⟩ hzs
  refine ⟨min r₁ ρ, lt_min hr₁ hρ, ?_⟩
  rintro x ⟨hxm, hxC⟩ hxpos hxd
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := hwin ⟨x, hxm⟩ (lt_of_lt_of_le hxd (min_le_left _ _)) hxC
  rcases lt_trichotomy s (t (j + 1)) with hlt | heq | hgt
  · obtain ⟨hm', hl'⟩ := hc.lift j s ⟨by linarith [h1.1], hlt.le⟩
    have h := lam.eq_of_faceMap_eq_of_pos (x := ⟨x, hxm⟩) (x' := ⟨y j s, hm'⟩) hxpos
      (hs.trans hl'.symm)
    exact ⟨s, ⟨by linarith, hlt.le⟩, (congrArg Subtype.val h.2).symm⟩
  · exfalso
    rw [heq] at hs
    have hedge : γ i (t (j + 1)) ∈ lam.edgeSet (lam.side (f j) (b j)) := by
      rw [← hzs]
      exact lam.faceMap_mem_edgeSet hstop
    exact lam.faceMap_notMem_edgeSet_of_pos (x := ⟨x, hxm⟩) hxpos _ (hs ▸ hedge)
  · exfalso
    have hsI : s ∈ Ioo (t (j + 1)) (t (j + 1 + 1)) := ⟨hgt, by linarith⟩
    obtain ⟨hm', hl'⟩ := hc.lift (j + 1) s ⟨hsI.1.le, hsI.2.le⟩
    have h := lam.eq_of_faceMap_eq_of_pos (x := ⟨x, hxm⟩) (x' := ⟨y (j + 1) s, hm'⟩) hxpos
      (hs.trans hl'.symm)
    have hx : x = y (j + 1) s := congrArg Subtype.val h.2
    have h5 := hρfar s ⟨hgt, by linarith⟩ h.1.symm
    rw [← hx] at h5
    exact absurd (lt_of_lt_of_le hxd (min_le_right _ _)) (not_lt.2 h5)

/-- **The start of a piece.**  Near the starting point of the piece `j` of a cut curve of a
curve system, the points of the triangle of its face with positive coordinates which lie over
the curves are points of that piece, before any given time of the piece. -/
theorem IsCutStructure.exists_ball_start [T2Space S] (hγ : IsCurveSystem γ)
    (hc : lam.IsCutStructure (γ i) m t f a b y) (j : ℤ) {c₂ : ℝ}
    (h2 : c₂ ∈ Ioo (t j) (t (j + 1))) :
    ∃ r > 0, ∀ x ∈ lam.faceTrace (f j) (⋃ i', range (γ i')), (∀ i, 0 < x i) →
      dist x (y j (t j)) < r → x ∈ y j '' Icc (t j) c₂ := by
  have e1 : j - 1 + 1 = j := sub_add_cancel j 1
  have hne : (f (j - 1), b (j - 1)) ≠ (f j, a j) := by
    have := hc.side_ne (j - 1)
    rwa [e1] at this
  have htj' : t (j - 1) < t j := hc.strictMono (by omega)
  have hstart : y j (t j) (a j + 2) = 0 := hc.start j
  obtain ⟨hzm, hzs⟩ := hc.lift j (t j) ⟨le_rfl, h2.1.le.trans h2.2.le⟩
  -- the piece before the cut time stays away from the starting point, if it is in the same
  -- triangle
  have hfar : ∃ δ₁ > 0, ∃ ρ > 0, ∀ s ∈ Ioo (t j - δ₁) (t j), f (j - 1) = f j →
      ρ ≤ dist (y (j - 1) s) (y j (t j)) := by
    by_cases hfg : f (j - 1) = f j
    · obtain ⟨hwm, -⟩ := hc.lift (j - 1) (t j) ⟨htj'.le, by rw [e1]⟩
      have hstop : y (j - 1) (t j) (b (j - 1) + 2) = 0 := by
        have := hc.stop (j - 1)
        rwa [e1] at this
      have hwz : y (j - 1) (t j) ≠ y j (t j) := by
        intro h
        have hside : b (j - 1) = a j := side_unique hwm hstop (h ▸ hstart)
        exact hne (by rw [hfg, hside])
      have hd : 0 < dist (y (j - 1) (t j)) (y j (t j)) := dist_pos.2 hwz
      have hcont : ContinuousWithinAt (y (j - 1)) (Icc (t (j - 1)) (t j)) (t j) := by
        have := (hc.contDiffOn (j - 1)).continuousOn
        rw [e1] at this
        exact this (t j) ⟨htj'.le, le_rfl⟩
      obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.continuousWithinAt_iff.1 hcont _ (half_pos hd)
      refine ⟨min δ₀ (t j - t (j - 1)), lt_min hδ₀ (by linarith), _, half_pos hd,
        fun s hs _ => ?_⟩
      have hs1 : s ∈ Icc (t (j - 1)) (t j) :=
        ⟨by linarith [hs.1, min_le_right δ₀ (t j - t (j - 1))], hs.2.le⟩
      have hs2 : dist s (t j) < δ₀ := by
        rw [Real.dist_eq, abs_of_neg (by linarith [hs.2])]
        linarith [hs.1, min_le_left δ₀ (t j - t (j - 1))]
      have h3 := hclose hs1 hs2
      have h4 := dist_triangle_left (y (j - 1) (t j)) (y j (t j)) (y (j - 1) s)
      linarith
    · exact ⟨1, one_pos, 1, one_pos, fun s _ h => absurd h hfg⟩
  obtain ⟨δ₁, hδ₁, ρ, hρ, hρfar⟩ := hfar
  set δ : ℝ := min (min (c₂ - t j) ((t j - t (j - 1)) / 2)) (min (1 / 2) (δ₁ / 2))
    with hδdef
  have hδ : 0 < δ :=
    lt_min (lt_min (by linarith [h2.1]) (by linarith)) (lt_min (by norm_num) (half_pos hδ₁))
  have hδa : δ ≤ c₂ - t j := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ (t j - t (j - 1)) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₁, hr₁, hwin⟩ := hγ.exists_pos_forall_dist_lt_exists_mem_Ico i (t j) hδ
    (f j) ⟨_, hzm⟩ hzs
  refine ⟨min r₁ ρ, lt_min hr₁ hρ, ?_⟩
  rintro x ⟨hxm, hxC⟩ hxpos hxd
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := hwin ⟨x, hxm⟩ (lt_of_lt_of_le hxd (min_le_left _ _)) hxC
  rcases lt_trichotomy s (t j) with hlt | heq | hgt
  · exfalso
    have hsI : s ∈ Ioo (t (j - 1)) (t j) := ⟨by linarith, hlt⟩
    obtain ⟨hm', hl'⟩ := hc.lift (j - 1) s ⟨hsI.1.le, by rw [e1]; exact hsI.2.le⟩
    have h := lam.eq_of_faceMap_eq_of_pos (x := ⟨x, hxm⟩) (x' := ⟨y (j - 1) s, hm'⟩) hxpos
      (hs.trans hl'.symm)
    have hx : x = y (j - 1) s := congrArg Subtype.val h.2
    have h5 := hρfar s ⟨by linarith, hlt⟩ h.1.symm
    rw [← hx] at h5
    exact absurd (lt_of_lt_of_le hxd (min_le_right _ _)) (not_lt.2 h5)
  · exfalso
    rw [heq] at hs
    have hedge : γ i (t j) ∈ lam.edgeSet (lam.side (f j) (a j)) := by
      rw [← hzs]
      exact lam.faceMap_mem_edgeSet hstart
    exact lam.faceMap_notMem_edgeSet_of_pos (x := ⟨x, hxm⟩) hxpos _ (hs ▸ hedge)
  · obtain ⟨hm', hl'⟩ := hc.lift j s ⟨hgt.le, by linarith [h2.2]⟩
    have h := lam.eq_of_faceMap_eq_of_pos (x := ⟨x, hxm⟩) (x' := ⟨y j s, hm'⟩) hxpos
      (hs.trans hl'.symm)
    exact ⟨s, ⟨hgt.le, by linarith⟩, (congrArg Subtype.val h.2).symm⟩

/-- **The free region of a returning excursion.**  Let the piece `j₁` of a cut curve of a curve
system end on the side on which the piece `j₂` of the same face starts, and let no point of
the curves lie on this side strictly between the two points.  In the triangle of the face,
every point with positive coordinates which lies over the curves, at a height less than `η`
above this side and at a position along it within `η` of the segment between the two points,
is a point of the piece `j₁` after the time `c₁` or of the piece `j₂` before the time `c₂`. -/
theorem IsCutStructure.exists_free_of_excursion [T2Space S] (hγ : IsCurveSystem γ)
    (hc : lam.IsCutStructure (γ i) m t f a b y) {j₁ j₂ : ℤ} (hf : f j₂ = f j₁)
    (hab : a j₂ = b j₁)
    (hmid : ∀ x : idealTriangle, (x : Fin 3 → ℝ) (b j₁ + 2) = 0 →
      min (y j₁ (t (j₁ + 1)) (b j₁ + 1)) (y j₂ (t j₂) (b j₁ + 1)) < (x : Fin 3 → ℝ) (b j₁ + 1) →
      (x : Fin 3 → ℝ) (b j₁ + 1) < max (y j₁ (t (j₁ + 1)) (b j₁ + 1)) (y j₂ (t j₂) (b j₁ + 1)) →
      lam.faceMap (f j₁) x ∉ ⋃ i', range (γ i'))
    {c₁ c₂ : ℝ} (h1 : c₁ ∈ Ioo (t j₁) (t (j₁ + 1))) (h2 : c₂ ∈ Ioo (t j₂) (t (j₂ + 1))) :
    ∃ η > 0, ∀ x ∈ lam.faceTrace (f j₁) (⋃ i', range (γ i')), (∀ i, 0 < x i) →
      x (b j₁ + 2) < η →
      min (y j₁ (t (j₁ + 1)) (b j₁ + 1)) (y j₂ (t j₂) (b j₁ + 1)) - η < x (b j₁ + 1) →
      x (b j₁ + 1) < max (y j₁ (t (j₁ + 1)) (b j₁ + 1)) (y j₂ (t j₂) (b j₁ + 1)) + η →
      x ∈ y j₁ '' Icc c₁ (t (j₁ + 1)) ∪ y j₂ '' Icc (t j₂) c₂ := by
  have htj : t j₁ < t (j₁ + 1) := hc.strictMono (by omega)
  have htj'' : t j₂ < t (j₂ + 1) := hc.strictMono (by omega)
  have hstop : y j₁ (t (j₁ + 1)) (b j₁ + 2) = 0 := hc.stop j₁
  have hstart : y j₂ (t j₂) (b j₁ + 2) = 0 := by
    have := hc.start j₂
    rwa [hab] at this
  obtain ⟨hzm, -⟩ := hc.lift j₁ (t (j₁ + 1)) ⟨htj.le, le_rfl⟩
  obtain ⟨hzm', -⟩ := hc.lift j₂ (t j₂) ⟨le_rfl, htj''.le⟩
  set l : Fin 3 := b j₁ with hl
  set P : ℝ := y j₁ (t (j₁ + 1)) (l + 1) with hP
  set Q : ℝ := y j₂ (t j₂) (l + 1) with hQ
  have hzP : y j₁ (t (j₁ + 1)) = sideAt l P := eq_sideAt hzm hstop
  have hzQ : y j₂ (t j₂) = sideAt l Q := eq_sideAt hzm' hstart
  have hP0 := (idealTriangle_pos_of_side hzm hstop).2
  have hP1 := idealTriangle_lt_one hzm (l + 1)
  have hQ0 := (idealTriangle_pos_of_side hzm' hstart).2
  have hQ1 := idealTriangle_lt_one hzm' (l + 1)
  have hclosed : IsClosed (⋃ i', range (γ i')) :=
    isClosed_iUnion_of_finite fun i' =>
      (Function.Periodic.compact_of_continuous (hγ.periodic i') one_ne_zero
        (hγ.contMDiff i').continuous).isClosed
  -- every point of the segment has a ball in which the claim holds
  have hloc : ∀ τ₀ ∈ Icc (min P Q) (max P Q), ∃ r > 0,
      ∀ x ∈ lam.faceTrace (f j₁) (⋃ i', range (γ i')), (∀ i, 0 < x i) →
        dist x (sideAt l τ₀) < r →
        x ∈ y j₁ '' Icc c₁ (t (j₁ + 1)) ∪ y j₂ '' Icc (t j₂) c₂ := by
    intro τ₀ hτ₀
    by_cases hτP : τ₀ = P
    · obtain ⟨r, hr, h⟩ := hc.exists_ball_stop hγ j₁ h1
      exact ⟨r, hr, fun x hx hxpos hxd => Or.inl (h x hx hxpos (by rwa [hzP, ← hτP]))⟩
    by_cases hτQ : τ₀ = Q
    · obtain ⟨r, hr, h⟩ := hc.exists_ball_start hγ j₂ h2
      rw [hf] at h
      exact ⟨r, hr, fun x hx hxpos hxd => Or.inr (h x hx hxpos (by rwa [hzQ, ← hτQ]))⟩
    have hlo : min P Q < τ₀ := by
      refine lt_of_le_of_ne hτ₀.1 fun h => ?_
      rcases min_choice P Q with h' | h'
      · exact hτP (by rw [← h, h'])
      · exact hτQ (by rw [← h, h'])
    have hhi : τ₀ < max P Q := by
      refine lt_of_le_of_ne hτ₀.2 fun h => ?_
      rcases max_choice P Q with h' | h'
      · exact hτP (by rw [h, h'])
      · exact hτQ (by rw [h, h'])
    have h0 : 0 < τ₀ := lt_of_le_of_lt (le_min hP0.le hQ0.le) hlo
    have h1' : τ₀ < 1 := lt_of_lt_of_le hhi (max_le hP1.le hQ1.le)
    have hnot : lam.faceMap (f j₁) ⟨sideAt l τ₀, sideAt_mem _ h0 h1'⟩ ∉ ⋃ i', range (γ i') := by
      refine hmid _ (sideAt_add_two l τ₀) ?_ ?_
      · change min P Q < sideAt l τ₀ (l + 1)
        rwa [sideAt_add_one]
      · change sideAt l τ₀ (l + 1) < max P Q
        rwa [sideAt_add_one]
    obtain ⟨r, hr, hball⟩ := exists_pos_forall_dist_lt_faceMap_notMem (f j₁) hclosed _ hnot
    exact ⟨r, hr, fun x hx _ hxd => absurd hx.2 (hball ⟨x, hx.1⟩ hxd)⟩
  choose! r hr hloc using hloc
  -- a Lebesgue number of the cover of the segment by these balls
  have hcomp : IsCompact (sideAt l '' Icc (min P Q) (max P Q)) :=
    isCompact_Icc.image (continuous_sideAt l)
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric hcomp
    (c := fun τ₀ : Icc (min P Q) (max P Q) => Metric.ball (sideAt l τ₀) (r τ₀))
    (fun _ => Metric.isOpen_ball) (by
      rintro _ ⟨τ₀, hτ₀, rfl⟩
      exact mem_iUnion.2 ⟨⟨τ₀, hτ₀⟩, Metric.mem_ball_self (hr τ₀ hτ₀)⟩)
  refine ⟨δ / 2, half_pos hδ, fun x hx hxpos hx2 hxlo hxhi => ?_⟩
  -- the nearest point of the segment
  set τ : ℝ := max (min P Q) (min (max P Q) (x (l + 1))) with hτ
  have hτmem : τ ∈ Icc (min P Q) (max P Q) :=
    ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
  have hτd : |x (l + 1) - τ| < δ / 2 := by
    rw [abs_lt]
    rcases le_total (x (l + 1)) (min P Q) with h | h
    · have : τ = min P Q := by
        rw [hτ]
        exact max_eq_left ((min_le_right _ _).trans h)
      constructor <;> linarith
    · rcases le_total (x (l + 1)) (max P Q) with h' | h'
      · have : τ = x (l + 1) := by
          rw [hτ, min_eq_right h']
          exact max_eq_right h
        constructor <;> linarith
      · have : τ = max P Q := by
          rw [hτ, min_eq_left h']
          exact max_eq_right min_le_max
        constructor <;> linarith
  have hsum := idealTriangle_sum hx.1 l
  have hxd : dist x (sideAt l τ) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro k
    rw [Real.dist_eq]
    obtain ⟨hτd1, hτd2⟩ := abs_lt.1 hτd
    rcases fin3_eq_or_eq_add l k with hk | hk | hk
    · rw [hk, sideAt_self, abs_lt]
      constructor <;> linarith [hxpos (l + 2)]
    · rw [hk, sideAt_add_one, abs_lt]
      constructor <;> linarith
    · rw [hk, sideAt_add_two, sub_zero, abs_of_pos (hxpos _)]
      linarith
  obtain ⟨τ₀, hsub⟩ := hL _ ⟨τ, hτmem, rfl⟩
  exact hloc τ₀ τ₀.2 x hx hxpos (hsub (Metric.mem_ball.2 hxd))

/-- **The two strands of a returning excursion.**  Let the piece `j₁` of a cut curve of a curve
system end on the side on which a later piece `j₂` of the same face starts, less than a period
later, and let no point of the curves lie on this side strictly between the two points.  For
suitable times `c₁` before the end of the piece `j₁` and `c₂` after the start of the piece
`j₂`, less than a period apart, the two pieces are the two strands of a U-turn near this side,
for the trace of the curves in the triangle of the face. -/
theorem IsCutStructure.exists_isUTurnData_of_excursion [T2Space S] (hγ : IsCurveSystem γ)
    (hc : lam.IsCutStructure (γ i) m t f a b y) {j₁ j₂ : ℤ} (h12 : j₁ + 1 < j₂)
    (hm : j₂ ≤ j₁ + m) (hf : f j₂ = f j₁) (hab : a j₂ = b j₁)
    (hmid : ∀ x : idealTriangle, (x : Fin 3 → ℝ) (b j₁ + 2) = 0 →
      min (y j₁ (t (j₁ + 1)) (b j₁ + 1)) (y j₂ (t j₂) (b j₁ + 1)) < (x : Fin 3 → ℝ) (b j₁ + 1) →
      (x : Fin 3 → ℝ) (b j₁ + 1) < max (y j₁ (t (j₁ + 1)) (b j₁ + 1)) (y j₂ (t j₂) (b j₁ + 1)) →
      lam.faceMap (f j₁) x ∉ ⋃ i', range (γ i')) :
    ∃ c₁ c₂ : ℝ, t j₁ < c₁ ∧ c₂ < t (j₂ + 1) ∧ c₂ < c₁ + 1 ∧
      IsUTurnData (b j₁) c₁ (t (j₁ + 1)) (t j₂) c₂ (y j₁) (y j₂)
        (lam.faceTrace (f j₁) (⋃ i', range (γ i'))) := by
  have h0 : t j₁ < t (j₁ + 1) := hc.strictMono (by omega)
  have h1 : t (j₁ + 1) < t j₂ := hc.strictMono h12
  have h2 : t j₂ < t (j₂ + 1) := hc.strictMono (by omega)
  have hper : t j₂ < t (j₁ + 1) + 1 := by
    rw [← hc.t_add]
    exact hc.strictMono (by omega)
  -- the two times
  obtain ⟨ε, hε, hε0, hε2, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < t (j₁ + 1) - t j₁ ∧
      ε < t (j₂ + 1) - t j₂ ∧ 2 * ε < t (j₁ + 1) + 1 - t j₂ := by
    refine ⟨min (min (t (j₁ + 1) - t j₁) (t (j₂ + 1) - t j₂)) (t (j₁ + 1) + 1 - t j₂) / 3,
      ?_, ?_, ?_, ?_⟩
    · have : 0 < min (min (t (j₁ + 1) - t j₁) (t (j₂ + 1) - t j₂)) (t (j₁ + 1) + 1 - t j₂) :=
        lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      linarith
    · have h3 := min_le_left (min (t (j₁ + 1) - t j₁) (t (j₂ + 1) - t j₂))
        (t (j₁ + 1) + 1 - t j₂)
      have h4 := min_le_left (t (j₁ + 1) - t j₁) (t (j₂ + 1) - t j₂)
      linarith
    · have h3 := min_le_left (min (t (j₁ + 1) - t j₁) (t (j₂ + 1) - t j₂))
        (t (j₁ + 1) + 1 - t j₂)
      have h4 := min_le_right (t (j₁ + 1) - t j₁) (t (j₂ + 1) - t j₂)
      linarith
    · have h3 := min_le_right (min (t (j₁ + 1) - t j₁) (t (j₂ + 1) - t j₂))
        (t (j₁ + 1) + 1 - t j₂)
      linarith
  have hsub₁ : Icc (t (j₁ + 1) - ε) (t (j₁ + 1)) ⊆ Icc (t j₁) (t (j₁ + 1)) :=
    fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hsub₂ : Icc (t j₂) (t j₂ + ε) ⊆ Icc (t j₂) (t (j₂ + 1)) :=
    fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hstop : y j₁ (t (j₁ + 1)) (b j₁ + 2) = 0 := hc.stop j₁
  have hstart : y j₂ (t j₂) (b j₁ + 2) = 0 := by
    have := hc.start j₂
    rwa [hab] at this
  refine ⟨t (j₁ + 1) - ε, t j₂ + ε, by linarith, by linarith, by linarith, ?_⟩
  refine
    { lt_left := by linarith
      lt := h1
      lt_right := by linarith
      contDiffOn_left := (hc.contDiffOn j₁).mono hsub₁
      contDiffOn_right := (hc.contDiffOn j₂).mono hsub₂
      mem_left := fun s hs => (hc.lift j₁ s (hsub₁ hs)).1
      mem_right := fun s hs => (hc.lift j₂ s (hsub₂ hs)).1
      pos_left := fun s hs => hc.pos_of_mem_Ioo j₁ s ⟨by linarith [hs.1], hs.2⟩
      pos_right := fun s hs => hc.pos_of_mem_Ioo j₂ s ⟨hs.1, by linarith [hs.2]⟩
      left_zero := hstop
      right_zero := hstart
      deriv_left := ?_
      deriv_right := ?_
      ne := ?_
      free := hc.exists_free_of_excursion hγ hf hab hmid ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ }
  · -- the derivative of the height at the end of the first strand
    have hd := hc.deriv_stop j₁
    have hset : Icc (t (j₁ + 1) - ε) (t (j₁ + 1)) =ᶠ[𝓝 (t (j₁ + 1))]
        Icc (t j₁) (t (j₁ + 1)) := by
      have hmem : Ioi (t (j₁ + 1) - ε) ∈ 𝓝 (t (j₁ + 1)) := Ioi_mem_nhds (by linarith)
      filter_upwards [hmem] with z hz
      exact propext ⟨fun hz' => ⟨by linarith [hz'.1], hz'.2⟩,
        fun hz' => ⟨(mem_Ioi.1 hz).le, hz'.2⟩⟩
    rwa [derivWithin_congr_set hset]
  · -- the derivative of the height at the start of the second strand
    have hd := hc.deriv_start j₂
    rw [hab] at hd
    have hset : Icc (t j₂) (t j₂ + ε) =ᶠ[𝓝 (t j₂)] Icc (t j₂) (t (j₂ + 1)) := by
      have hmem : Iio (t j₂ + ε) ∈ 𝓝 (t j₂) := Iio_mem_nhds (by linarith)
      filter_upwards [hmem] with z hz
      exact propext ⟨fun hz' => ⟨hz'.1, by linarith [hz'.2]⟩,
        fun hz' => ⟨hz'.1, (mem_Iio.1 hz).le⟩⟩
    rwa [derivWithin_congr_set hset]
  · -- the two strands are disjoint
    intro s hs s' hs' heq
    obtain ⟨hy, hys⟩ := hc.lift j₁ s (hsub₁ hs)
    obtain ⟨hy', hys'⟩ := hc.lift j₂ s' (hsub₂ hs')
    have hpt : γ i s = γ i s' := by
      rw [← hys, ← hys']
      have hsub : (⟨y j₁ s, hy⟩ : idealTriangle) = ⟨y j₂ s', hy'⟩ := Subtype.ext heq
      rw [hsub, hf]
    obtain ⟨-, k, hk⟩ := hγ.eq_imp i i s s' hpt
    have hk1 : (0 : ℝ) < k := by linarith [hs.2, hs'.1]
    have hk2 : (k : ℝ) < 1 := by linarith [hs.1, hs'.2]
    have hk3 : 0 < k := by exact_mod_cast hk1
    have hk4 : k < 1 := by exact_mod_cast hk2
    omega

end IdealTriangulation

end Surface
