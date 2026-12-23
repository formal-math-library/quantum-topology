/-
The free region of a U-turn: near the segment of the far side between the two ends of an
innermost returning piece, the curves are only the two strands.
-/
import Canon.Lemmas.Surface.NormalCurve.UTurn.Defs
import Canon.Lemmas.Surface.NormalCurve.CutPoints
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The free region of a U-turn

Let the piece `j` of a curve of a curve system be an innermost returning piece
(`Surface.IdealTriangulation.IsInnermostReturn`).  The pieces `j - 1` and `j + 1` lie in the far
face `f (j - 1)`, where they end, respectively start, on the side `b (j - 1)`.  In the triangle of
this face, near the closed segment of that side between the two end points, the only points of
the curves with positive coordinates are the points of these two pieces near their ends.

## Main statements

* `Surface.IsCurveSystem.exists_pos_forall_dist_lt_exists_mem_Ico`: near a point of a face over
  the point `γ i s₀` of a curve system, the points of the face over the curves are over the
  curve `γ i` at parameters near `s₀`.
* `Surface.IdealTriangulation.IsInnermostReturn.exists_ball_left`, `exists_ball_right`,
  `exists_ball_mid`: the three kinds of points of the segment.
* `Surface.IdealTriangulation.IsInnermostReturn.exists_free`: the free region, in the form of the
  field `free` of `Surface.IsUTurnData`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

/-- Every index of `Fin 3` is one of `l`, `l + 1`, `l + 2`. -/
theorem fin3_eq_or_eq_add (l i : Fin 3) : i = l ∨ i = l + 1 ∨ i = l + 2 := by
  revert l i
  decide

/-- The point of a side at a given parameter depends continuously on the parameter. -/
theorem continuous_sideAt (k : Fin 3) : Continuous (sideAt k) := by
  refine continuous_pi fun i => ?_
  simp only [sideAt]
  split_ifs <;> fun_prop

namespace IdealTriangulation

section Topological

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- A point of a triangle which the face map sends outside a closed subset of the surface is the
centre of a ball all of whose points are sent outside this subset. -/
theorem exists_pos_forall_dist_lt_faceMap_notMem (g : F) {A : Set S} (hA : IsClosed A)
    (z : idealTriangle) (hz : lam.faceMap g z ∉ A) :
    ∃ r > 0, ∀ x : idealTriangle, dist (x : Fin 3 → ℝ) (z : Fin 3 → ℝ) < r →
      lam.faceMap g x ∉ A := by
  have ho : IsOpen {x : idealTriangle | lam.faceMap g x ∈ Aᶜ} :=
    hA.isOpen_compl.preimage (lam.continuous_faceMap g)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 ho z hz
  exact ⟨r, hr, fun x hx => hsub (by rwa [Metric.mem_ball, Subtype.dist_eq])⟩

end Topological

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F E : Type*} {lam : IdealTriangulation S F E}

/-- Near a point `z` of the triangle of a face which lies over the point `γ i s₀` of a curve
system, every point of the triangle over the curves lies over the curve `γ i`, at a parameter
within `δ` of `s₀`. -/
theorem _root_.Surface.IsCurveSystem.exists_pos_forall_dist_lt_exists_mem_Ico [T2Space S] {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (i : Fin n) (s₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (g : F) (z : idealTriangle) (hz : lam.faceMap g z = γ i s₀) :
    ∃ r > 0, ∀ x : idealTriangle, dist (x : Fin 3 → ℝ) (z : Fin 3 → ℝ) < r →
      lam.faceMap g x ∈ ⋃ i', range (γ i') →
      ∃ s ∈ Ico (s₀ - δ) (s₀ + δ), lam.faceMap g x = γ i s := by
  classical
  set A : Set S :=
    (⋃ i' ∈ {i' : Fin n | i' ≠ i}, range (γ i')) ∪ γ i '' Icc (s₀ + δ) (s₀ + 1 - δ) with hA
  have hAc : IsClosed A := by
    refine IsClosed.union ((Set.toFinite _).isClosed_biUnion fun i' _ => ?_) ?_
    · exact (Function.Periodic.compact_of_continuous (hγ.periodic i') one_ne_zero
        (hγ.contMDiff i').continuous).isClosed
    · exact (isCompact_Icc.image (hγ.contMDiff i).continuous).isClosed
  have hzA : lam.faceMap g z ∉ A := by
    rw [hz]
    rintro (h | ⟨s', hs', h⟩)
    · simp only [mem_iUnion, mem_ofPred_eq, mem_range] at h
      obtain ⟨i', hi', s', h⟩ := h
      exact hi' (hγ.eq_imp i' i s' s₀ h).1
    · obtain ⟨-, k, hk⟩ := hγ.eq_imp i i s' s₀ h
      have h1 : (k : ℝ) < 0 := by linarith [hs'.1]
      have h2 : (-1 : ℝ) < k := by linarith [hs'.2]
      have h3 : k < 0 := by exact_mod_cast h1
      have h4 : -1 < k := by exact_mod_cast h2
      omega
  obtain ⟨r, hr, hball⟩ := exists_pos_forall_dist_lt_faceMap_notMem g hAc z hzA
  refine ⟨r, hr, fun x hx hxC => ?_⟩
  have hxA := hball x hx
  obtain ⟨i', s', hs'⟩ := mem_iUnion.1 hxC
  have hi' : i' = i := by
    by_contra hne
    exact hxA (Or.inl (mem_biUnion (show i' ∈ {i' : Fin n | i' ≠ i} from hne) ⟨s', hs'⟩))
  rw [hi'] at hs'
  have e : γ i (s' - ⌊s' - (s₀ - δ)⌋) = γ i s' := by
    have := Function.Periodic.sub_int_mul_eq (hγ.periodic i) ⌊s' - (s₀ - δ)⌋ (x := s')
    rwa [mul_one] at this
  have h1 : s₀ - δ ≤ s' - ⌊s' - (s₀ - δ)⌋ := by
    have := Int.floor_le (s' - (s₀ - δ))
    linarith
  have h2 : s' - ⌊s' - (s₀ - δ)⌋ < s₀ - δ + 1 := by
    have := Int.lt_floor_add_one (s' - (s₀ - δ))
    linarith
  refine ⟨s' - ⌊s' - (s₀ - δ)⌋, ⟨h1, ?_⟩, by rw [e, hs']⟩
  by_contra hge
  push Not at hge
  exact hxA (Or.inr ⟨s' - ⌊s' - (s₀ - δ)⌋, ⟨hge, by linarith⟩, by rw [e, hs']⟩)

variable {n : ℕ} {γ : Fin n → ℝ → S} {i : Fin n} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
  {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} {j : ℤ}

/-- **The end of the first strand.**  Near the end point of the piece before an innermost
returning piece, the points of the far triangle with positive coordinates which lie over the
curves are points of that piece. -/
theorem IsInnermostReturn.exists_ball_left [T2Space S] (hγ : IsCurveSystem γ)
    (hI : lam.IsInnermostReturn γ i m t f a b y j) {c₁ : ℝ} (h1 : c₁ ∈ Ioo (t (j - 1)) (t j)) :
    ∃ r > 0, ∀ x ∈ lam.faceTrace (f (j - 1)) (⋃ i', range (γ i')), (∀ i, 0 < x i) →
      dist x (y (j - 1) (t j)) < r → x ∈ y (j - 1) '' Icc c₁ (t j) := by
  have hc := hI.cut
  obtain ⟨-, -, hne, -, -⟩ := hc.far_eq hI.side_eq
  have htj : t (j - 1) < t j := hc.strictMono (by omega)
  have htj' : t j < t (j + 1) := hc.strictMono (by omega)
  have hstop : y (j - 1) (t j) (b (j - 1) + 2) = 0 := by
    have := hc.stop (j - 1)
    rwa [sub_add_cancel] at this
  obtain ⟨hzm, hzs⟩ := hc.lift (j - 1) (t j) ⟨htj.le, by rw [sub_add_cancel]⟩
  -- the piece after the cut time stays away from the end point, if it is in the same triangle
  have hfar : ∃ δ₁ > 0, ∃ ρ > 0, ∀ s ∈ Ioo (t j) (t j + δ₁), f j = f (j - 1) →
      ρ ≤ dist (y j s) (y (j - 1) (t j)) := by
    by_cases hfg : f j = f (j - 1)
    · obtain ⟨hwm, -⟩ := hc.lift j (t j) ⟨le_rfl, htj'.le⟩
      have hwz : y j (t j) ≠ y (j - 1) (t j) := by
        intro h
        have hside : a j = b (j - 1) := side_unique hzm (h ▸ hc.start j) hstop
        exact hne (by rw [hfg, hside])
      have hd : 0 < dist (y j (t j)) (y (j - 1) (t j)) := dist_pos.2 hwz
      have hcont : ContinuousWithinAt (y j) (Icc (t j) (t (j + 1))) (t j) :=
        (hc.contDiffOn j).continuousOn (t j) ⟨le_rfl, htj'.le⟩
      obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.continuousWithinAt_iff.1 hcont _ (half_pos hd)
      refine ⟨min δ₀ (t (j + 1) - t j), lt_min hδ₀ (by linarith), _, half_pos hd,
        fun s hs _ => ?_⟩
      have hs1 : s ∈ Icc (t j) (t (j + 1)) :=
        ⟨hs.1.le, by linarith [hs.2, min_le_right δ₀ (t (j + 1) - t j)]⟩
      have hs2 : dist s (t j) < δ₀ := by
        rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]
        linarith [hs.2, min_le_left δ₀ (t (j + 1) - t j)]
      have h3 := hclose hs1 hs2
      have h4 := dist_triangle_left (y j (t j)) (y (j - 1) (t j)) (y j s)
      linarith
    · exact ⟨1, one_pos, 1, one_pos, fun s _ h => absurd h hfg⟩
  obtain ⟨δ₁, hδ₁, ρ, hρ, hρfar⟩ := hfar
  set δ : ℝ := min (min (t j - c₁) (t (j + 1) - t j)) (min (1 / 2) δ₁) with hδdef
  have hδ : 0 < δ :=
    lt_min (lt_min (by linarith [h1.2]) (by linarith)) (lt_min (by norm_num) hδ₁)
  have hδa : δ ≤ t j - c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ t (j + 1) - t j := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₁, hr₁, hwin⟩ := hγ.exists_pos_forall_dist_lt_exists_mem_Ico i (t j) hδ
    (f (j - 1)) ⟨_, hzm⟩ hzs
  refine ⟨min r₁ ρ, lt_min hr₁ hρ, ?_⟩
  rintro x ⟨hxm, hxC⟩ hxpos hxd
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := hwin ⟨x, hxm⟩ (lt_of_lt_of_le hxd (min_le_left _ _)) hxC
  rcases lt_trichotomy s (t j) with hlt | heq | hgt
  · obtain ⟨hm', hl'⟩ := hc.lift (j - 1) s
      ⟨by linarith [h1.1], by rw [sub_add_cancel]; exact hlt.le⟩
    have h := lam.eq_of_faceMap_eq_of_pos (x := ⟨x, hxm⟩) (x' := ⟨y (j - 1) s, hm'⟩) hxpos
      (hs.trans hl'.symm)
    exact ⟨s, ⟨by linarith, hlt.le⟩, (congrArg Subtype.val h.2).symm⟩
  · exfalso
    rw [heq] at hs
    have hedge : γ i (t j) ∈ lam.edgeSet (lam.side (f (j - 1)) (b (j - 1))) := by
      rw [← hzs]
      exact lam.faceMap_mem_edgeSet hstop
    exact lam.faceMap_notMem_edgeSet_of_pos (x := ⟨x, hxm⟩) hxpos _ (hs ▸ hedge)
  · exfalso
    have hsI : s ∈ Ioo (t j) (t (j + 1)) := ⟨hgt, by linarith⟩
    obtain ⟨hm', hl'⟩ := hc.lift j s ⟨hsI.1.le, hsI.2.le⟩
    have h := lam.eq_of_faceMap_eq_of_pos (x := ⟨x, hxm⟩) (x' := ⟨y j s, hm'⟩) hxpos
      (hs.trans hl'.symm)
    have hx : x = y j s := congrArg Subtype.val h.2
    have h5 := hρfar s ⟨hgt, by linarith⟩ h.1.symm
    rw [← hx] at h5
    exact absurd (lt_of_lt_of_le hxd (min_le_right _ _)) (not_lt.2 h5)

/-- **The start of the second strand.**  Near the starting point of the piece after an innermost
returning piece, the points of the far triangle with positive coordinates which lie over the
curves are points of that piece. -/
theorem IsInnermostReturn.exists_ball_right [T2Space S] (hγ : IsCurveSystem γ)
    (hI : lam.IsInnermostReturn γ i m t f a b y j) {c₂ : ℝ}
    (h2 : c₂ ∈ Ioo (t (j + 1)) (t (j + 2))) :
    ∃ r > 0, ∀ x ∈ lam.faceTrace (f (j - 1)) (⋃ i', range (γ i')), (∀ i, 0 < x i) →
      dist x (y (j + 1) (t (j + 1))) < r → x ∈ y (j + 1) '' Icc (t (j + 1)) c₂ := by
  have hc := hI.cut
  obtain ⟨hf1, -, -, -, -⟩ := hc.far_eq hI.side_eq
  have htj' : t j < t (j + 1) := hc.strictMono (by omega)
  have e2 : j + 1 + 1 = j + 2 := by ring
  have hstart : y (j + 1) (t (j + 1)) (a (j + 1) + 2) = 0 := hc.start (j + 1)
  obtain ⟨hzm, hzs⟩ := hc.lift (j + 1) (t (j + 1)) ⟨le_rfl, by rw [e2]; exact h2.1.le.trans h2.2.le⟩
  rw [hf1] at hzs
  -- the piece before the cut time stays away from the starting point, if it is in the same
  -- triangle
  have hfar : ∃ δ₁ > 0, ∃ ρ > 0, ∀ s ∈ Ioo (t (j + 1) - δ₁) (t (j + 1)), f j = f (j - 1) →
      ρ ≤ dist (y j s) (y (j + 1) (t (j + 1))) := by
    by_cases hfg : f j = f (j - 1)
    · obtain ⟨hwm, -⟩ := hc.lift j (t (j + 1)) ⟨htj'.le, le_rfl⟩
      have hwz : y j (t (j + 1)) ≠ y (j + 1) (t (j + 1)) := by
        intro h
        have hside : b j = a (j + 1) := side_unique hwm (hc.stop j) (h ▸ hstart)
        exact hc.side_ne j (by rw [hfg, hf1, hside])
      have hd : 0 < dist (y j (t (j + 1))) (y (j + 1) (t (j + 1))) := dist_pos.2 hwz
      have hcont : ContinuousWithinAt (y j) (Icc (t j) (t (j + 1))) (t (j + 1)) :=
        (hc.contDiffOn j).continuousOn (t (j + 1)) ⟨htj'.le, le_rfl⟩
      obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.continuousWithinAt_iff.1 hcont _ (half_pos hd)
      refine ⟨min δ₀ (t (j + 1) - t j), lt_min hδ₀ (by linarith), _, half_pos hd,
        fun s hs _ => ?_⟩
      have hs1 : s ∈ Icc (t j) (t (j + 1)) :=
        ⟨by linarith [hs.1, min_le_right δ₀ (t (j + 1) - t j)], hs.2.le⟩
      have hs2 : dist s (t (j + 1)) < δ₀ := by
        rw [Real.dist_eq, abs_of_neg (by linarith [hs.2])]
        linarith [hs.1, min_le_left δ₀ (t (j + 1) - t j)]
      have h3 := hclose hs1 hs2
      have h4 := dist_triangle_left (y j (t (j + 1))) (y (j + 1) (t (j + 1))) (y j s)
      linarith
    · exact ⟨1, one_pos, 1, one_pos, fun s _ h => absurd h hfg⟩
  obtain ⟨δ₁, hδ₁, ρ, hρ, hρfar⟩ := hfar
  set δ : ℝ := min (min (c₂ - t (j + 1)) ((t (j + 1) - t j) / 2)) (min (1 / 2) (δ₁ / 2))
    with hδdef
  have hδ : 0 < δ :=
    lt_min (lt_min (by linarith [h2.1]) (by linarith)) (lt_min (by norm_num) (half_pos hδ₁))
  have hδa : δ ≤ c₂ - t (j + 1) := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ (t (j + 1) - t j) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₁, hr₁, hwin⟩ := hγ.exists_pos_forall_dist_lt_exists_mem_Ico i (t (j + 1)) hδ
    (f (j - 1)) ⟨_, hzm⟩ hzs
  refine ⟨min r₁ ρ, lt_min hr₁ hρ, ?_⟩
  rintro x ⟨hxm, hxC⟩ hxpos hxd
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := hwin ⟨x, hxm⟩ (lt_of_lt_of_le hxd (min_le_left _ _)) hxC
  rcases lt_trichotomy s (t (j + 1)) with hlt | heq | hgt
  · exfalso
    have hsI : s ∈ Ioo (t j) (t (j + 1)) := ⟨by linarith, hlt⟩
    obtain ⟨hm', hl'⟩ := hc.lift j s ⟨hsI.1.le, hsI.2.le⟩
    have h := lam.eq_of_faceMap_eq_of_pos (x := ⟨x, hxm⟩) (x' := ⟨y j s, hm'⟩) hxpos
      (hs.trans hl'.symm)
    have hx : x = y j s := congrArg Subtype.val h.2
    have h5 := hρfar s ⟨by linarith, hlt⟩ h.1.symm
    rw [← hx] at h5
    exact absurd (lt_of_lt_of_le hxd (min_le_right _ _)) (not_lt.2 h5)
  · exfalso
    rw [heq] at hs
    have hedge : γ i (t (j + 1)) ∈ lam.edgeSet (lam.side (f (j - 1)) (a (j + 1))) := by
      rw [← hzs]
      exact lam.faceMap_mem_edgeSet hstart
    exact lam.faceMap_notMem_edgeSet_of_pos (x := ⟨x, hxm⟩) hxpos _ (hs ▸ hedge)
  · obtain ⟨hm', hl'⟩ := hc.lift (j + 1) s
      ⟨hgt.le, by rw [e2]; linarith [h2.2]⟩
    rw [hf1] at hl'
    have h := lam.eq_of_faceMap_eq_of_pos (x := ⟨x, hxm⟩) (x' := ⟨y (j + 1) s, hm'⟩) hxpos
      (hs.trans hl'.symm)
    exact ⟨s, ⟨hgt.le, by linarith⟩, (congrArg Subtype.val h.2).symm⟩

/-- **Between the two ends.**  A point of the far side strictly between the end points of the two
strands of an innermost returning piece has a ball which contains no point over the curves. -/
theorem IsInnermostReturn.exists_ball_mid [T2Space S] (hγ : IsCurveSystem γ)
    (hI : lam.IsInnermostReturn γ i m t f a b y j) {τ₀ : ℝ}
    (h₁ : min (y (j - 1) (t j) (b (j - 1) + 1)) (y (j + 1) (t (j + 1)) (b (j - 1) + 1)) < τ₀)
    (h₂ : τ₀ < max (y (j - 1) (t j) (b (j - 1) + 1)) (y (j + 1) (t (j + 1)) (b (j - 1) + 1))) :
    ∃ r > 0, ∀ x ∈ lam.faceTrace (f (j - 1)) (⋃ i', range (γ i')),
      ¬ dist x (sideAt (b (j - 1)) τ₀) < r := by
  have hc := hI.cut
  obtain ⟨hf1, ha1, hne, hside, -⟩ := hc.far_eq hI.side_eq
  have htj : t (j - 1) < t j := hc.strictMono (by omega)
  have htj' : t j < t (j + 1) := hc.strictMono (by omega)
  have htj'' : t (j + 1) < t (j + 2) := hc.strictMono (by omega)
  have e2 : j + 1 + 1 = j + 2 := by ring
  -- the two end points are points of the side
  have hstop : y (j - 1) (t j) (b (j - 1) + 2) = 0 := by
    have := hc.stop (j - 1)
    rwa [sub_add_cancel] at this
  have hstart : y (j + 1) (t (j + 1)) (b (j - 1) + 2) = 0 := by
    have := hc.start (j + 1)
    rwa [ha1] at this
  obtain ⟨hzm, -⟩ := hc.lift (j - 1) (t j) ⟨htj.le, by rw [sub_add_cancel]⟩
  obtain ⟨hzm', -⟩ := hc.lift (j + 1) (t (j + 1)) ⟨le_rfl, by rw [e2]; exact htj''.le⟩
  have hP0 := (idealTriangle_pos_of_side hzm hstop).2
  have hP1 := idealTriangle_lt_one hzm (b (j - 1) + 1)
  have hQ0 := (idealTriangle_pos_of_side hzm' hstart).2
  have hQ1 := idealTriangle_lt_one hzm' (b (j - 1) + 1)
  have h0 : 0 < τ₀ := lt_of_le_of_lt (le_min hP0.le hQ0.le) h₁
  have h1 : τ₀ < 1 := lt_of_lt_of_le h₂ (max_le hP1.le hQ1.le)
  -- the parameters of the two ends of the returning piece on its side
  have eP : y j (t j) (a j + 1) = 1 - y (j - 1) (t j) (b (j - 1) + 1) := by
    have := hc.start_succ (j - 1)
    rwa [sub_add_cancel] at this
  have eQ : y j (t (j + 1)) (a j + 1) = 1 - y (j + 1) (t (j + 1)) (b (j - 1) + 1) := by
    have := hc.start_succ j
    rw [ha1, ← hI.side_eq] at this
    linarith
  -- the point of the far side is a point of the side of the returning piece, between its ends
  obtain ⟨x', hx'0, hx'1, hx's⟩ :=
    (lam.isSidePoint_faceMap_sideAt (f (j - 1)) (b (j - 1)) h0 h1).opposite hne hside
  have hnot : lam.faceMap (f (j - 1)) ⟨sideAt (b (j - 1)) τ₀, sideAt_mem _ h0 h1⟩ ∉
      ⋃ i', range (γ i') := by
    rw [← hx's]
    refine hI.notMem x' hx'0 ?_ ?_
    · rw [hx'1, eP, eQ, min_sub_sub_left]
      linarith
    · rw [hx'1, eP, eQ, max_sub_sub_left]
      linarith
  have hclosed : IsClosed (⋃ i', range (γ i')) :=
    isClosed_iUnion_of_finite fun i' =>
      (Function.Periodic.compact_of_continuous (hγ.periodic i') one_ne_zero
        (hγ.contMDiff i').continuous).isClosed
  obtain ⟨r, hr, hball⟩ := exists_pos_forall_dist_lt_faceMap_notMem (f (j - 1)) hclosed _ hnot
  exact ⟨r, hr, fun x hx hxd => hball ⟨x, hx.1⟩ hxd hx.2⟩

/-- **The free region of a U-turn.**  Let the piece `j` of a curve of a curve system be an
innermost returning piece.  In the triangle of the far face `f (j - 1)`, every point with
positive coordinates which lies over the curves, at a height less than `η` above the side
`b (j - 1)` and at a position along this side within `η` of the segment between the end point of
the piece `j - 1` and the starting point of the piece `j + 1`, is a point of the piece `j - 1`
after the time `c₁` or of the piece `j + 1` before the time `c₂`. -/
theorem IsInnermostReturn.exists_free [T2Space S] (hγ : IsCurveSystem γ)
    (hI : lam.IsInnermostReturn γ i m t f a b y j) {c₁ c₂ : ℝ}
    (h1 : c₁ ∈ Ioo (t (j - 1)) (t j)) (h2 : c₂ ∈ Ioo (t (j + 1)) (t (j + 2))) :
    ∃ η > 0, ∀ x ∈ lam.faceTrace (f (j - 1)) (⋃ i', range (γ i')), (∀ i, 0 < x i) →
      x (b (j - 1) + 2) < η →
      min (y (j - 1) (t j) (b (j - 1) + 1)) (y (j + 1) (t (j + 1)) (b (j - 1) + 1)) - η <
        x (b (j - 1) + 1) →
      x (b (j - 1) + 1) <
        max (y (j - 1) (t j) (b (j - 1) + 1)) (y (j + 1) (t (j + 1)) (b (j - 1) + 1)) + η →
      x ∈ y (j - 1) '' Icc c₁ (t j) ∪ y (j + 1) '' Icc (t (j + 1)) c₂ := by
  have hc := hI.cut
  obtain ⟨-, ha1, -, -, -⟩ := hc.far_eq hI.side_eq
  have htj : t (j - 1) < t j := hc.strictMono (by omega)
  have htj'' : t (j + 1) < t (j + 2) := hc.strictMono (by omega)
  have e2 : j + 1 + 1 = j + 2 := by ring
  have hstop : y (j - 1) (t j) (b (j - 1) + 2) = 0 := by
    have := hc.stop (j - 1)
    rwa [sub_add_cancel] at this
  have hstart : y (j + 1) (t (j + 1)) (b (j - 1) + 2) = 0 := by
    have := hc.start (j + 1)
    rwa [ha1] at this
  obtain ⟨hzm, -⟩ := hc.lift (j - 1) (t j) ⟨htj.le, by rw [sub_add_cancel]⟩
  obtain ⟨hzm', -⟩ := hc.lift (j + 1) (t (j + 1)) ⟨le_rfl, by rw [e2]; exact htj''.le⟩
  set l : Fin 3 := b (j - 1) with hl
  set P : ℝ := y (j - 1) (t j) (l + 1) with hP
  set Q : ℝ := y (j + 1) (t (j + 1)) (l + 1) with hQ
  have hzP : y (j - 1) (t j) = sideAt l P := eq_sideAt hzm hstop
  have hzQ : y (j + 1) (t (j + 1)) = sideAt l Q := eq_sideAt hzm' hstart
  -- every point of the segment has a ball in which the claim holds
  have hloc : ∀ τ₀ ∈ Icc (min P Q) (max P Q), ∃ r > 0,
      ∀ x ∈ lam.faceTrace (f (j - 1)) (⋃ i', range (γ i')), (∀ i, 0 < x i) →
        dist x (sideAt l τ₀) < r →
        x ∈ y (j - 1) '' Icc c₁ (t j) ∪ y (j + 1) '' Icc (t (j + 1)) c₂ := by
    intro τ₀ hτ₀
    by_cases hτP : τ₀ = P
    · obtain ⟨r, hr, h⟩ := hI.exists_ball_left hγ h1
      exact ⟨r, hr, fun x hx hxpos hxd => Or.inl (h x hx hxpos (by rwa [hzP, ← hτP]))⟩
    by_cases hτQ : τ₀ = Q
    · obtain ⟨r, hr, h⟩ := hI.exists_ball_right hγ h2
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
    obtain ⟨r, hr, h⟩ := hI.exists_ball_mid hγ hlo hhi
    exact ⟨r, hr, fun x hx _ hxd => absurd hxd (h x hx)⟩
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

end IdealTriangulation

end Surface
