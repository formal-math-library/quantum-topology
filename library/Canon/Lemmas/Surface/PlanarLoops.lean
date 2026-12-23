/-
Every loop of a surface of finite type can be pushed off the boundary circles.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Pushing loops off the boundary of a surface

A surface of finite type with boundary circles deforms into its interior: a collar of each
boundary circle can be pushed inwards.  Hence every closed curve on the surface is freely
homotopic to a closed curve through interior points only, that is, through points with a
neighbourhood homeomorphic to an open subset of the plane.

## Main statements

* `RadialCollapse.collarPush`: the radial map of a normed space that pushes the collar
  `1 ≤ ‖x‖ ≤ 1 + ε` of the unit ball outwards.
* `RadialCollapse.exists_collarPush`: the collar push transported along an open embedding, as a
  homotopy of the ambient space.
* `Surface.exists_homotopic_id_off_closedDiscs`: the complement of finitely many open discs with
  pairwise disjoint closures deforms into the complement of the closed discs.
* `Surface.IsOfType.exists_homotopic_id_isPlanarAt`: the identity of a surface of finite type is
  homotopic to a map into the planar points.
* `Surface.IsOfType.exists_representsLoop_isPlanarAt`: every element of the fundamental group of
  a compact surface with boundary is represented by a closed curve through planar points.
-/

open Topology Set Metric

namespace RadialCollapse

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial map of a normed space, at time `t`, that moves a point `x` with
`1 ≤ ‖x‖ ≤ 1 + ε` outwards by `t (1 + ε - ‖x‖) / 2`, fixes the points of norm at least `1 + ε`
and multiplies a point of the unit ball by `1 + t (1 + ε - ‖x‖) / 2`. -/
noncomputable def collarPush (ε t : ℝ) (x : E) : E :=
  x + (t * (max 0 (1 + ε - ‖x‖) / 2) / max 1 ‖x‖) • x

/-- The collar push is continuous in the time and the point. -/
theorem continuous_collarPush (ε : ℝ) :
    Continuous fun p : ℝ × E => collarPush ε p.1 p.2 := by
  unfold collarPush
  have h : ∀ p : ℝ × E, max 1 ‖p.2‖ ≠ 0 := fun p =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  fun_prop (disch := exact h _)

/-- At time `0` the collar push is the identity. -/
theorem collarPush_zero (ε : ℝ) (x : E) : collarPush ε 0 x = x := by
  simp [collarPush]

/-- The collar push fixes the points of norm at least `1 + ε`. -/
theorem collarPush_of_le {ε : ℝ} (t : ℝ) {x : E} (hx : 1 + ε ≤ ‖x‖) : collarPush ε t x = x := by
  have h : max 0 (1 + ε - ‖x‖) = 0 := max_eq_left (by linarith)
  simp [collarPush, h]

/-- The collar push moves a point of norm at least `1` outwards by `t (1 + ε - ‖x‖) / 2`, or not
at all if its norm is at least `1 + ε`. -/
theorem norm_collarPush (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : 1 ≤ ‖x‖) :
    ‖collarPush ε t x‖ = ‖x‖ + t * (max 0 (1 + ε - ‖x‖) / 2) := by
  have h0 : 0 < ‖x‖ := by linarith
  have h1 : max 1 ‖x‖ = ‖x‖ := max_eq_right hx
  have h2 : 0 ≤ t * (max 0 (1 + ε - ‖x‖) / 2) :=
    mul_nonneg ht (div_nonneg (le_max_left _ _) zero_le_two)
  have h3 : collarPush ε t x = (1 + t * (max 0 (1 + ε - ‖x‖) / 2) / ‖x‖) • x := by
    rw [collarPush, h1, add_smul, one_smul]
  rw [h3, norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg zero_le_one (div_nonneg h2 h0.le)),
    add_mul, one_mul, div_mul_cancel₀ _ h0.ne']

end Collar

section Transport

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]

/-- **Pushing a collar of a disc.**  Let `D` be an open embedding of a finite-dimensional normed
space into a Hausdorff space `M` and `C` a closed subset of `M` that does not meet the image of
the closed unit ball.  There is a homotopy of `M`, starting at the identity, under which the
complement of the image of the open unit ball stays inside itself and ends off the image of the
closed unit ball, and which sends each point of this complement to itself or to a point off
`C`. -/
theorem exists_collarPush [FiniteDimensional ℝ E] [T2Space M] {D : E → M}
    (hD : IsOpenEmbedding D) {C : Set M} (hC : IsClosed C)
    (hDC : Disjoint (D '' closedBall 0 1) C) :
    ∃ G : C(unitInterval × M, M), (∀ y, G (0, y) = y) ∧
      (∀ t y, y ∉ D '' ball 0 1 → G (t, y) ∉ D '' ball 0 1) ∧
      (∀ y, y ∉ D '' ball 0 1 → G (1, y) ∉ D '' closedBall 0 1) ∧
      ∀ t y, y ∉ D '' ball 0 1 → G (t, y) = y ∨ G (t, y) ∉ C := by
  obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : E) 1).exists_cthickening_subset_open
    (hC.preimage hD.continuous).isOpen_compl (fun x hx hxC =>
      (Set.disjoint_left.1 hDC) (mem_image_of_mem D hx) hxC)
  rw [cthickening_closedBall hε.le zero_le_one, add_comm] at hsub
  -- the collar push as one map of the product with the unit interval, transported along `D`
  have hD' : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) D) :=
    IsOpenEmbedding.id.prodMap hD
  set F : unitInterval × E → unitInterval × E := fun p => (p.1, collarPush ε p.1 p.2)
  have hFc : Continuous F :=
    continuous_fst.prodMk ((continuous_collarPush ε).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hFK : ∀ p, p ∉ (univ : Set unitInterval) ×ˢ closedBall (0 : E) (1 + ε) → F p = p := by
    intro p hp
    have hp2 : 1 + ε ≤ ‖p.2‖ := by
      have : ¬ ‖p.2‖ ≤ 1 + ε := by simpa using hp
      linarith
    exact Prod.ext rfl (collarPush_of_le _ hp2)
  have hcont : Continuous (transport hD' F) := by
    have h := continuousOn_transport hD' isOpen_univ
      (isCompact_univ.prod (isCompact_closedBall (0 : E) (1 + ε))) hFc.continuousOn hFK
    rwa [compl_univ, image_empty, compl_empty, continuousOn_univ] at h
  obtain ⟨G, hG1, hG2⟩ : ∃ G : C(unitInterval × M, M),
      (∀ (t : unitInterval) (x : E), G (t, D x) = D (collarPush ε t x)) ∧
        ∀ (t : unitInterval) (y : M), y ∉ range D → G (t, y) = y := by
    refine ⟨⟨fun p => (transport hD' F p).2, continuous_snd.comp hcont⟩, fun t x => ?_,
      fun t y hy => ?_⟩
    · exact congrArg Prod.snd (transport_apply hD' F (t, x))
    · have h : (t, y) ∉ range (Prod.map (id : unitInterval → unitInterval) D) := by
        rintro ⟨q, hq⟩
        exact hy ⟨q.2, congrArg Prod.snd hq⟩
      exact congrArg Prod.snd (transport_of_notMem hD' F h)
  have hnorm : ∀ x : E, D x ∉ D '' ball 0 1 → 1 ≤ ‖x‖ := by
    intro x hx
    by_contra hlt
    exact hx (mem_image_of_mem D (mem_ball_zero_iff.2 (not_le.1 hlt)))
  refine ⟨G, fun y => ?_, fun t y hy => ?_, fun y hy => ?_, fun t y hy => ?_⟩
  · by_cases hyD : y ∈ range D
    · obtain ⟨x, rfl⟩ := hyD
      rw [hG1, Set.Icc.coe_zero, collarPush_zero]
    · exact hG2 0 y hyD
  · by_cases hyD : y ∈ range D
    · obtain ⟨x, rfl⟩ := hyD
      have hx := hnorm x hy
      rintro ⟨x', hx', hxx⟩
      have h1 : x' = collarPush ε t x := hD.injective (hxx.trans (hG1 t x))
      have h2 := norm_collarPush ε t.2.1 hx
      have h3 : 0 ≤ (t : ℝ) * (max 0 (1 + ε - ‖x‖) / 2) :=
        mul_nonneg t.2.1 (div_nonneg (le_max_left _ _) zero_le_two)
      rw [h1, mem_ball_zero_iff] at hx'
      linarith
    · rwa [hG2 t y hyD]
  · by_cases hyD : y ∈ range D
    · obtain ⟨x, rfl⟩ := hyD
      have hx := hnorm x hy
      rintro ⟨x', hx', hxx⟩
      have h1 : x' = collarPush ε ((1 : unitInterval) : ℝ) x :=
        hD.injective (hxx.trans (hG1 1 x))
      have h2 := norm_collarPush ε (t := ((1 : unitInterval) : ℝ)) zero_le_one hx
      have h3 : 1 + ε - ‖x‖ ≤ max 0 (1 + ε - ‖x‖) := le_max_right _ _
      rw [h1, mem_closedBall_zero_iff, h2, Set.Icc.coe_one] at hx'
      linarith
    · rintro ⟨x', -, hxx⟩
      exact hyD ⟨x', hxx.trans (hG2 1 y hyD)⟩
  · by_cases hyD : y ∈ range D
    · obtain ⟨x, rfl⟩ := hyD
      have hx := hnorm x hy
      by_cases hx' : ‖x‖ ≤ 1 + ε
      · refine Or.inr fun hc => ?_
        have h2 := norm_collarPush ε t.2.1 hx
        have h3 : max 0 (1 + ε - ‖x‖) = 1 + ε - ‖x‖ := max_eq_right (by linarith)
        have h4 : (t : ℝ) * ((1 + ε - ‖x‖) / 2) ≤ 1 * ((1 + ε - ‖x‖) / 2) :=
          mul_le_mul_of_nonneg_right t.2.2 (by linarith)
        have h5 : collarPush ε t x ∈ closedBall (0 : E) (1 + ε) := by
          rw [mem_closedBall_zero_iff, h2, h3]
          linarith
        rw [hG1 t x] at hc
        exact hsub h5 hc
      · refine Or.inl ((hG1 t x).trans ?_)
        rw [collarPush_of_le _ (not_le.1 hx').le]
    · exact Or.inl (hG2 t y hyD)

end Transport

end RadialCollapse

namespace Surface

section Discs

variable {M : Type*} [TopologicalSpace M] [T2Space M] {ι : Type*} [Finite ι]
  (D : ι → EuclideanSpace ℝ (Fin 2) → M) (P : Set M)

/-- Let `D j` be open embeddings of the plane into a Hausdorff space `M` whose images of the
closed unit disc are pairwise disjoint, and `P` a closed set off these images.  For every finite
set `s` of indices, the identity of the complement of the open discs and of `P` is homotopic to
a map whose values lie off the closed discs with index in `s`. -/
theorem exists_homotopic_id_off_closedDiscs_finset (hD : ∀ j, IsOpenEmbedding (D j))
    (hdisj : Pairwise (fun i j =>
      Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)))
    (hP : IsClosed P) (hDP : ∀ j, Disjoint (D j '' closedBall 0 1) P) (s : Finset ι) :
    ∃ r : C(↥((⋃ j, D j '' ball 0 1) ∪ P)ᶜ, ↥((⋃ j, D j '' ball 0 1) ∪ P)ᶜ),
      (ContinuousMap.id _).Homotopic r ∧ ∀ y, ∀ j ∈ s, (r y : M) ∉ D j '' closedBall 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨ContinuousMap.id _, ContinuousMap.Homotopic.refl _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hr, hrs⟩ := ih
    have hC : IsClosed ((⋃ j ∈ ({a} : Set ι)ᶜ, D j '' closedBall 0 1) ∪ P) := by
      refine IsClosed.union ?_ hP
      exact (Set.toFinite _).isClosed_biUnion fun j _ =>
        ((isCompact_closedBall _ _).image (hD j).continuous).isClosed
    have hDC : Disjoint (D a '' closedBall 0 1)
        ((⋃ j ∈ ({a} : Set ι)ᶜ, D j '' closedBall 0 1) ∪ P) := by
      rw [Set.disjoint_left]
      rintro x hx (hx' | hx')
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
        have hja : a ≠ j := fun h => hj h.symm
        exact (hdisj hja).le_bot ⟨hx, hxj⟩
      · exact (hDP a).le_bot ⟨hx, hx'⟩
    obtain ⟨G, hG0, hGball, hG1, hGC⟩ := RadialCollapse.exists_collarPush (hD a) hC hDC
    -- what the push does to the other discs and to `P`
    have hother : ∀ (t : unitInterval) (y : M) (j : ι), j ≠ a → y ∉ D a '' ball 0 1 →
        ∀ K ⊆ D j '' closedBall 0 1, y ∉ K → G (t, y) ∉ K := by
      intro t y j hj hy K hK hyK
      rcases hGC t y hy with h | h
      · rwa [h]
      · exact fun hc => h (Or.inl (mem_iUnion₂.2 ⟨j, hj, hK hc⟩))
    have hmem : ∀ (t : unitInterval) (y : ↥((⋃ j, D j '' ball 0 1) ∪ P)ᶜ),
        G (t, y) ∈ ((⋃ j, D j '' ball 0 1) ∪ P)ᶜ := by
      intro t y
      have hy := y.2
      simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hy ⊢
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = a
        · subst hj
          exact hGball t y (hy.1 j)
        · exact hother t y j hj (hy.1 a) _ (image_mono ball_subset_closedBall) (hy.1 j)
      · rcases hGC t y (hy.1 a) with h | h
        · rw [h]
          exact hy.2
        · exact fun hc => h (Or.inr hc)
    set ρ : C(↥((⋃ j, D j '' ball 0 1) ∪ P)ᶜ, ↥((⋃ j, D j '' ball 0 1) ∪ P)ᶜ) :=
      ⟨fun y => ⟨G (1, y), hmem 1 y⟩, by fun_prop⟩
    have hidρ : (ContinuousMap.id _).Homotopic ρ :=
      ⟨{ toFun := fun p => ⟨G (p.1, p.2), hmem p.1 p.2⟩
         continuous_toFun := by fun_prop
         map_zero_left := fun y => Subtype.ext (hG0 y)
         map_one_left := fun y => rfl }⟩
    refine ⟨ρ.comp r, ?_, ?_⟩
    · have h := hidρ.comp hr
      rwa [ContinuousMap.id_comp] at h
    · intro y j hj
      have hry := (r y).2
      simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hry
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · exact hG1 (r y) (hry.1 j)
      · have hja : j ≠ a := fun h => ha (h ▸ hjs)
        exact hother 1 (r y) j hja (hry.1 a) _ subset_rfl (hrs y j hjs)

/-- **Pushing a surface off its boundary circles.**  Let `D j` be finitely many open embeddings
of the plane into a Hausdorff space `M` whose images of the closed unit disc are pairwise
disjoint, and `P` a closed set off these images.  The identity of the complement of the open
discs and of `P` is homotopic to a map whose values lie off the closed discs. -/
theorem exists_homotopic_id_off_closedDiscs (hD : ∀ j, IsOpenEmbedding (D j))
    (hdisj : Pairwise (fun i j =>
      Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)))
    (hP : IsClosed P) (hDP : ∀ j, Disjoint (D j '' closedBall 0 1) P) :
    ∃ r : C(↥((⋃ j, D j '' ball 0 1) ∪ P)ᶜ, ↥((⋃ j, D j '' ball 0 1) ∪ P)ᶜ),
      (ContinuousMap.id _).Homotopic r ∧ ∀ y j, (r y : M) ∉ D j '' closedBall 0 1 := by
  cases nonempty_fintype ι
  obtain ⟨r, hr, hrs⟩ := exists_homotopic_id_off_closedDiscs_finset D P hD hdisj hP hDP Finset.univ
  exact ⟨r, hr, fun y j => hrs y j (Finset.mem_univ j)⟩

end Discs

variable {S : Type*} [TopologicalSpace S] {g n p : ℕ}

/-- **A surface of finite type deforms into its interior.**  The identity of a surface with
boundary circles and punctures is homotopic to a map all of whose values are planar points,
that is, points with a neighbourhood homeomorphic to an open subset of the plane. -/
theorem IsOfType.exists_homotopic_id_isPlanarAt (h : IsOfType S g n p) :
    ∃ r : C(S, S), (ContinuousMap.id S).Homotopic r ∧ ∀ x, IsPlanarAt (r x) := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  obtain ⟨r, hr, hoff⟩ := exists_homotopic_id_off_closedDiscs D (P : Set (standard g)) hD hdisj
    P.finite_toSet.isClosed hDP
  have hM : ∀ x : standard g, IsPlanarAt x := StandardModel.exists_chart g
  refine ⟨(toContinuousMap e.symm).comp (r.comp (toContinuousMap e)), ?_, fun x => ?_⟩
  · have h1 := (ContinuousMap.Homotopic.refl (toContinuousMap e.symm)).comp
      (hr.comp (ContinuousMap.Homotopic.refl (toContinuousMap e)))
    rwa [ContinuousMap.id_comp, Homeomorph.symm_comp_toContinuousMap] at h1
  · refine (isPlanarAt_homeomorph_iff e.symm).2 ((isPlanarAt_compl_discs_iff D _ hM
      (fun j => (hD j).continuous) P.finite_toSet _).2 ?_)
    have hmem := (r (e x)).2
    simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hmem ⊢
    exact ⟨fun j => hoff (e x) j, hmem.2⟩

/-- **Every loop of a compact surface with boundary can be pushed off the boundary.**  Every
element of the fundamental group of a compact surface with boundary circles is represented by a
closed curve through planar points only, that is, through points with a neighbourhood
homeomorphic to an open subset of the plane. -/
theorem IsOfType.exists_representsLoop_isPlanarAt {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) {x₀ : S} (γ : FundamentalGroup S x₀) :
    ∃ c : C(Circle, S), (∀ z, IsPlanarAt (c z)) ∧ FundamentalGroup.RepresentsLoop γ c := by
  obtain ⟨r, hr, hpl⟩ := h.exists_homotopic_id_isPlanarAt
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : C(Circle, S), FundamentalGroup.RepresentsLoop γ c₀ := by
    induction γ using Quotient.inductionOn with
    | _ q =>
      obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap q
      exact ⟨c, FundamentalGroup.representsLoop_fromPath q c hc⟩
  refine ⟨r.comp c₀, fun z => hpl _, hc₀.of_homotopic ?_⟩
  have h1 := hr.comp (ContinuousMap.Homotopic.refl c₀)
  rwa [ContinuousMap.id_comp] at h1

end Surface
