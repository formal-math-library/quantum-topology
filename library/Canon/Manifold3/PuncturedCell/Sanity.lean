/-
Tests for punctured 3-cells.
-/
import Canon.Manifold3.PuncturedCell
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.UnitInterval

/-!
# Tests for `Manifold3.IsPuncturedCell`

The closed ball, the thickened sphere `S² × [0, 1]` and a ball with two holes are punctured
3-cells, and the number of holes can be any.  A punctured 3-cell is a compact, non-empty, connected
space that embeds in `ℝ³`, but neither in the plane nor in the 2-sphere, so the empty space, `ℝ³`,
two points, the sphere and the disc are none.  Its boundary consists of finitely many 2-spheres.
-/

namespace Manifold3.PuncturedCellSanity

open Metric Set Topology Module

/-- Euclidean space of dimension three. -/
abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit 2-sphere. -/
abbrev S₂ : Type := sphere (0 : E₃) 1

/-- The plane. -/
abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem of_homeomorph (e : X ≃ₜ Y) (h : IsPuncturedCell X) : IsPuncturedCell Y := by
  obtain ⟨n, a, r, hr, ha, hd, ⟨g⟩⟩ := h
  exact ⟨n, a, r, hr, ha, hd, ⟨e.symm.trans g⟩⟩

/-! ### Examples -/

/-- A 3-cell is a punctured 3-cell with no hole. -/
theorem isPuncturedCell_closedBall : IsPuncturedCell (closedBall (0 : E₃) 1) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    ⟨Homeomorph.setCongr (by simp)⟩⟩

/-- Any 3-cell is one. -/
theorem isPuncturedCell_of_homeomorph_closedBall (e : X ≃ₜ closedBall (0 : E₃) 1) :
    IsPuncturedCell X :=
  of_homeomorph e.symm isPuncturedCell_closedBall

/-- The unit ball less the open ball of half the radius is a punctured 3-cell with one hole. -/
theorem isPuncturedCell_shell :
    IsPuncturedCell (closedBall (0 : E₃) 1 \ ball 0 (1 / 2) : Set E₃) :=
  ⟨1, fun _ => 0, fun _ => 1 / 2, fun _ => by norm_num,
    fun _ => closedBall_subset_ball (by norm_num),
    fun i j h => absurd (Subsingleton.elim i j) h,
    ⟨Homeomorph.setCongr (by rw [iUnion_const])⟩⟩

/-- The region between two parallel spheres is a punctured 3-cell. -/
theorem isPuncturedCell_thickSphere : IsPuncturedCell (S₂ × unitInterval) := by
  let F : S₂ × unitInterval → (closedBall (0 : E₃) 1 \ ball 0 (1 / 2) : Set E₃) := fun p =>
    ⟨((1 + (p.2 : ℝ)) / 2) • (p.1 : E₃), by
      have hp := norm_eq_of_mem_sphere p.1
      have h0 := p.2.2.1
      have h1 := p.2.2.2
      simp only [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, norm_smul,
        Real.norm_eq_abs, hp, mul_one, not_lt]
      rw [abs_of_nonneg (by linarith)]
      constructor <;> linarith⟩
  have hF : Continuous F := by fun_prop
  have hn : ∀ p : S₂ × unitInterval, ‖(F p : E₃)‖ = (1 + (p.2 : ℝ)) / 2 := fun p => by
    simp only [F, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one]
    exact abs_of_nonneg (by linarith [p.2.2.1])
  have hinj : Function.Injective F := fun p q h => by
    have h2 : (p.2 : ℝ) = q.2 := by
      have := hn p
      rw [h, hn q] at this
      linarith
    have hv : ((1 + (p.2 : ℝ)) / 2) • (p.1 : E₃) = ((1 + (q.2 : ℝ)) / 2) • (q.1 : E₃) :=
      congrArg Subtype.val h
    rw [h2] at hv
    exact Prod.ext (Subtype.ext (smul_right_injective E₃
      (by linarith [q.2.2.1] : (1 + (q.2 : ℝ)) / 2 ≠ 0) hv)) (Subtype.ext h2)
  have hsurj : Function.Surjective F := by
    rintro ⟨v, hv⟩
    simp only [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hv
    have hv0 : (0 : ℝ) < ‖v‖ := by linarith [hv.2]
    refine ⟨(⟨‖v‖⁻¹ • v, by simp [norm_smul, hv0.ne']⟩,
      ⟨2 * ‖v‖ - 1, by linarith [hv.2], by linarith [hv.1]⟩), Subtype.ext ?_⟩
    simp [F, smul_smul, hv0.ne']
  exact of_homeomorph ((Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hF).symm) isPuncturedCell_shell

/-- The first basis vector. -/
noncomputable def e₀ : E₃ := EuclideanSpace.single 0 1

theorem norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

/-- A ball with two holes. -/
theorem isPuncturedCell_twoHoles :
    IsPuncturedCell (closedBall (0 : E₃) 1 \
      (ball ((1 / 2 : ℝ) • e₀) (1 / 4) ∪ ball ((-1 / 2 : ℝ) • e₀) (1 / 4)) : Set E₃) := by
  refine ⟨2, ![(1 / 2 : ℝ) • e₀, (-1 / 2 : ℝ) • e₀], fun _ => 1 / 4, fun _ => by norm_num,
    fun j => closedBall_subset_ball' ?_, ?_, ⟨Homeomorph.setCongr ?_⟩⟩
  · fin_cases j <;> simp [norm_smul, norm_e₀] <;> norm_num
  · have : dist ((1 / 2 : ℝ) • e₀) ((-1 / 2 : ℝ) • e₀) = 1 := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, norm_e₀]; norm_num
    intro i j h
    refine closedBall_disjoint_closedBall ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | skip
    · change _ < dist ((1 / 2 : ℝ) • e₀) ((-1 / 2 : ℝ) • e₀)
      rw [this]; norm_num
    · change _ < dist ((-1 / 2 : ℝ) • e₀) ((1 / 2 : ℝ) • e₀)
      rw [dist_comm, this]; norm_num
  · congr 1
    ext v
    simp [Fin.exists_fin_two]

/-! ### Properties -/

theorem compactSpace (h : IsPuncturedCell X) : CompactSpace X := by
  obtain ⟨n, a, r, -, -, -, ⟨g⟩⟩ := h
  have := isCompact_iff_compactSpace.1
    ((isCompact_closedBall (0 : E₃) 1).diff (isOpen_iUnion fun j => isOpen_ball (x := a j)
      (ε := r j)))
  exact g.symm.compactSpace

theorem nonempty (h : IsPuncturedCell X) : Nonempty X := by
  obtain ⟨n, a, r, -, ha, -, ⟨g⟩⟩ := h
  refine ⟨g.symm ⟨e₀, by simp [norm_e₀], ?_⟩⟩
  simp only [mem_iUnion, not_exists]
  intro j hj
  exact absurd (mem_ball_zero_iff.1 (ha j (ball_subset_closedBall hj))) (by simp [norm_e₀])

/-- Two closed sets with preconnected union and intersection are preconnected. -/
theorem isPreconnected_left {A B : Set E₃} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : IsPreconnected (A ∪ B)) (hi : IsPreconnected (A ∩ B)) : IsPreconnected A := by
  rw [isPreconnected_closed_iff]
  intro s t hs ht hsub ⟨x, hxA, hxs⟩ ⟨y, hyA, hyt⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hor : A ∩ B ⊆ s ∨ A ∩ B ⊆ t := by
    by_contra hno
    simp only [not_or, not_subset] at hno
    obtain ⟨⟨u, hu, hus⟩, v, hv, hvt⟩ := hno
    obtain ⟨z, hz, hzst⟩ := isPreconnected_closed_iff.1 hi s t hs ht
      (inter_subset_left.trans hsub) ⟨v, hv, (hsub hv.1).resolve_right hvt⟩
      ⟨u, hu, (hsub hu.1).resolve_left hus⟩
    exact absurd hne (nonempty_iff_ne_empty.1 ⟨z, hz.1, hzst⟩)
  rcases hor with h | h
  · obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 hAB (A ∩ s ∪ B) (A ∩ t)
      ((hA.inter hs).union hB) (hA.inter ht)
      (by rintro z (hz | hz)
          · exact (hsub hz).elim (fun h => .inl (.inl ⟨hz, h⟩)) fun h => .inr ⟨hz, h⟩
          · exact .inl (.inr hz))
      ⟨x, .inl hxA, .inl ⟨hxA, hxs⟩⟩ ⟨y, .inl hyA, hyA, hyt⟩
    rcases hz1 with hz1 | hz1
    · exact absurd hne (nonempty_iff_ne_empty.1 ⟨z, hz1.1, hz1.2, hz2.2⟩)
    · exact absurd hne (nonempty_iff_ne_empty.1 ⟨z, hz2.1, h ⟨hz2.1, hz1⟩, hz2.2⟩)
  · obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 hAB (A ∩ s) (A ∩ t ∪ B)
      (hA.inter hs) ((hA.inter ht).union hB)
      (by rintro z (hz | hz)
          · exact (hsub hz).elim (fun h => .inl ⟨hz, h⟩) fun h => .inr (.inl ⟨hz, h⟩)
          · exact .inr (.inr hz))
      ⟨x, .inl hxA, hxA, hxs⟩ ⟨y, .inl hyA, .inl ⟨hyA, hyt⟩⟩
    rcases hz2 with hz2 | hz2
    · exact absurd hne (nonempty_iff_ne_empty.1 ⟨z, hz2.1, hz1.2, hz2.2⟩)
    · exact absurd hne (nonempty_iff_ne_empty.1 ⟨z, hz1.1, hz1.2, h ⟨hz1.1, hz2⟩⟩)

/-- Disjoint holes do not disconnect the ball. -/
theorem isPreconnected_model {n : ℕ} (a : Fin n → E₃) (r : Fin n → ℝ)
    (ha : ∀ j, closedBall (a j) (r j) ⊆ ball 0 1)
    (hd : Pairwise fun i j => Disjoint (closedBall (a i) (r i)) (closedBall (a j) (r j))) :
    IsPreconnected (closedBall (0 : E₃) 1 \ ⋃ j, ball (a j) (r j)) := by
  classical
  suffices h : ∀ s : Finset (Fin n),
      IsPreconnected (closedBall (0 : E₃) 1 \ ⋃ j ∈ s, ball (a j) (r j)) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using (convex_closedBall (0 : E₃) 1).isPreconnected
  | @insert j t hjt ih =>
    set K := closedBall (0 : E₃) 1 \ ⋃ i ∈ t, ball (a i) (r i)
    have hKc : IsClosed K :=
      isClosed_closedBall.sdiff (isOpen_biUnion fun i _ => isOpen_ball)
    have hsub : closedBall (a j) (r j) ⊆ K := fun x hx =>
      ⟨ball_subset_closedBall (ha j hx), by
        simp only [mem_iUnion, not_exists]
        intro i hi hxi
        exact Set.disjoint_left.1 (hd (show j ≠ i by rintro rfl; exact hjt hi)) hx (ball_subset_closedBall hxi)⟩
    have hEq : closedBall (0 : E₃) 1 \ (⋃ i ∈ insert j t, ball (a i) (r i)) =
        K \ ball (a j) (r j) := by
      rw [Finset.set_biUnion_insert, union_comm, ← Set.sdiff_sdiff]
    rw [hEq]
    refine isPreconnected_left (hKc.sdiff isOpen_ball) (isClosed_closedBall (x := a j) (ε := r j))
      ?_ ?_
    · convert ih using 1
      refine Subset.antisymm (union_subset sdiff_subset hsub) fun x hx => ?_
      by_cases h : x ∈ ball (a j) (r j)
      exacts [.inr (ball_subset_closedBall h), .inl ⟨hx, h⟩]
    · have : (K \ ball (a j) (r j)) ∩ closedBall (a j) (r j) = sphere (a j) (r j) := by
        ext x
        simp only [mem_inter_iff, mem_sdiff, mem_ball, mem_closedBall, mem_sphere, not_lt]
        exact ⟨fun h => le_antisymm h.2 h.1.2,
          fun h => ⟨⟨hsub (mem_closedBall.2 h.le), h.ge⟩, h.le⟩⟩
      rw [this]
      exact isPreconnected_sphere (by rw [rank_eq_card_basis (PiLp.basisFun 2 ℝ (Fin 3))]; simp)
        (a j) (r j)

theorem connectedSpace (h : IsPuncturedCell X) : ConnectedSpace X := by
  have := nonempty h
  obtain ⟨n, a, r, -, ha, hd, ⟨g⟩⟩ := h
  have := Subtype.preconnectedSpace (isPreconnected_model a r ha hd)
  have : PreconnectedSpace X := g.symm.surjective.denseRange.preconnectedSpace g.symm.continuous
  exact ⟨‹_›⟩

/-- Some open set of `ℝ³` goes injectively into a punctured 3-cell. -/
theorem exists_open_piece (h : IsPuncturedCell X) :
    ∃ (U : Set E₃) (j : U → X), IsOpen U ∧ U.Nonempty ∧ Continuous j ∧ Function.Injective j := by
  obtain ⟨n, a, r, -, ha, -, ⟨g⟩⟩ := h
  set K := closedBall (0 : E₃) 1 \ ⋃ i, ball (a i) (r i)
  let U : Set E₃ := ball 0 1 \ ⋃ i, closedBall (a i) (r i)
  have hUK : U ⊆ K := fun x hx =>
    ⟨ball_subset_closedBall hx.1, fun hm => hx.2 (iUnion_mono (fun i => ball_subset_closedBall) hm)⟩
  refine ⟨U, fun u => g.symm ⟨u, hUK u.2⟩,
    isOpen_ball.sdiff (isClosed_iUnion_of_finite fun i => isClosed_closedBall), ?_,
    by fun_prop, fun u v h => Subtype.ext (congrArg Subtype.val (g.symm.injective h) :)⟩
  have hc : IsClosed (⋃ i, closedBall (a i) (r i)) :=
    isClosed_iUnion_of_finite fun i => isClosed_closedBall
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hc.isOpen_compl e₀ (by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro i hi
    exact absurd (mem_ball_zero_iff.1 (ha i hi)) (by simp [norm_e₀]))
  set t := min (ε / 2) (1 / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
  refine ⟨(1 - t) • e₀, ?_, hball ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, norm_e₀, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)])]
    linarith
  · rw [mem_ball, dist_eq_norm]
    have : (1 - t) • e₀ - e₀ = (-t) • e₀ := by module
    rw [this, norm_smul, norm_e₀, mul_one, norm_neg, Real.norm_eq_abs, abs_of_pos ht0]
    linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]

/-- The plane inside `ℝ³`. -/
noncomputable def flat (v : E₂) : E₃ := WithLp.toLp 2 ![v 0, v 1, 0]

theorem flat_continuous : Continuous flat := by
  unfold flat
  fun_prop

theorem flat_injective : Function.Injective flat := fun v w h => by
  ext i
  fin_cases i
  · simpa [flat] using congrArg (fun u : E₃ => u 0) h
  · simpa [flat] using congrArg (fun u : E₃ => u 1) h

/-- A punctured 3-cell does not embed in the plane. -/
theorem not_injective_to_plane (h : IsPuncturedCell X) (f : X → E₂) (hf : Continuous f) :
    ¬ Function.Injective f := by
  classical
  intro hinj
  obtain ⟨U, j, hU, ⟨u, hu⟩, hj, hji⟩ := exists_open_piece h
  let φ : E₃ → E₃ := fun x => if hx : x ∈ U then flat (f (j ⟨x, hx⟩)) else 0
  have hres : U.domRestrict φ = fun y => flat (f (j y)) := funext fun y => dif_pos y.2
  have hopen : IsOpen (φ '' U) := Brouwer.isOpen_image_of_injOn hU
    (continuousOn_iff_continuous_domRestrict.2 (hres ▸ flat_continuous.comp (hf.comp hj)))
    fun x hx y hy hxy => by
      simp only [φ, dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (hji (hinj (flat_injective hxy)))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (φ u) (mem_image_of_mem φ hu)
  have hmem : φ u + (ε / 2) • EuclideanSpace.single 2 1 ∈ φ '' U := hball (by
    simp [norm_smul, abs_of_pos hε]
    linarith)
  obtain ⟨x, hx, hxu⟩ := hmem
  have := congrArg (fun w : E₃ => w 2) hxu
  simp [φ, dif_pos hx, dif_pos hu, flat] at this
  linarith

/-- A punctured 3-cell does not embed in the 2-sphere. -/
theorem not_injective_to_sphere (h : IsPuncturedCell X) (f : X → S₂) (hf : Continuous f) :
    ¬ Function.Injective f := by
  classical
  intro hinj
  obtain ⟨U, j, hU, ⟨u, hu⟩, hj, hji⟩ := exists_open_piece h
  let φ : E₃ → E₃ := fun x => if hx : x ∈ U then (f (j ⟨x, hx⟩) : E₃) else 0
  have hres : U.domRestrict φ = fun y => (f (j y) : E₃) := funext fun y => dif_pos y.2
  have hopen : IsOpen (φ '' U) := Brouwer.isOpen_image_of_injOn hU
    (continuousOn_iff_continuous_domRestrict.2
      (hres ▸ continuous_subtype_val.comp (hf.comp hj)))
    fun x hx y hy hxy => by
      simp only [φ, dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (hji (hinj (Subtype.ext hxy)))
  have hsub : φ '' U ⊆ interior (sphere (0 : E₃) 1) :=
    interior_maximal (image_subset_iff.2 fun x hx => by simp [φ, dif_pos hx]) hopen
  rw [interior_sphere _ one_ne_zero] at hsub
  exact hsub (mem_image_of_mem φ hu)

/-- The points of a subset of `ℝ³` without a chart are those outside its interior. -/
theorem forall_notMem_source_iff {K : Set E₃} (x : K) :
    (∀ e : OpenPartialHomeomorph K E₃, x ∉ e.source) ↔ (x : E₃) ∉ interior K := by
  classical
  refine ⟨fun h hx => h
    { toFun := Subtype.val
      invFun := fun y => if hy : y ∈ K then ⟨y, hy⟩ else x
      source := Subtype.val ⁻¹' interior K
      target := interior K
      map_source' := fun _ hy => hy
      map_target' := fun y hy => by simpa [interior_subset hy] using hy
      left_inv' := fun y _ => by simp
      right_inv' := fun y hy => by simp [interior_subset hy]
      open_source := isOpen_interior.preimage continuous_subtype_val
      open_target := isOpen_interior
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        (continuousOn_id.congr fun y hy => by simp [interior_subset hy]) } hx, fun h e hx => h ?_⟩
  have ho := Brouwer.isOpen_image_of_injOn e.open_target (f := fun y => (e.symm y : E₃))
    (continuous_subtype_val.comp_continuousOn e.continuousOn_symm)
    fun y hy z hz hyz => e.symm.injOn hy hz (Subtype.ext hyz)
  exact interior_maximal (image_subset_iff.2 fun y _ => (e.symm y).2) ho
    ⟨e x, e.map_source hx, congrArg Subtype.val (e.left_inv hx)⟩

/-- The boundary of the ball less round holes is the union of the spheres. -/
theorem notMem_interior_iff {n : ℕ} {a : Fin n → E₃} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) {x : E₃}
    (hx : x ∈ closedBall (0 : E₃) 1 \ ⋃ j, ball (a j) (r j)) :
    x ∉ interior (closedBall (0 : E₃) 1 \ ⋃ j, ball (a j) (r j)) ↔
      x ∈ sphere (0 : E₃) 1 ∨ ∃ j, x ∈ sphere (a j) (r j) := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! hn
    refine h (interior_maximal (s := closedBall (0 : E₃) 1 \ ⋃ j, ball (a j) (r j))
      (t := ball 0 1 \ ⋃ j, closedBall (a j) (r j)) (sdiff_subset_sdiff ball_subset_closedBall
        (iUnion_mono fun j => ball_subset_closedBall))
      (isOpen_ball.sdiff (isClosed_iUnion_of_finite fun j => isClosed_closedBall)) ⟨?_, ?_⟩)
    · exact lt_of_le_of_ne hx.1 hn.1
    · rw [mem_iUnion]
      rintro ⟨j, hj⟩
      exact hx.2 (mem_iUnion.2 ⟨j, lt_of_le_of_ne hj (hn.2 j)⟩)
  · rintro (h | ⟨j, h⟩) hi
    · have := interior_mono (sdiff_subset (t := ⋃ j, ball (a j) (r j))) hi
      rw [interior_closedBall _ one_ne_zero] at this
      exact (mem_ball.1 this).ne h
    · obtain ⟨y, hy, hya⟩ := mem_closure_iff.1 (closure_ball (a j) (hr j).ne' ▸
        sphere_subset_closedBall h) _ isOpen_interior hi
      exact (interior_subset hy).2 (mem_iUnion.2 ⟨j, hya⟩)

/-- The points without a chart to `ℝ³` of the ball less `n` round holes make up `n + 1` disjoint
2-spheres. -/
theorem boundary_homeomorph {n : ℕ} {a : Fin n → E₃} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (ha : ∀ j, closedBall (a j) (r j) ⊆ ball 0 1)
    (hd : Pairwise fun i j => Disjoint (closedBall (a i) (r i)) (closedBall (a j) (r j)))
    (g : X ≃ₜ (closedBall (0 : E₃) 1 \ ⋃ j, ball (a j) (r j) : Set E₃)) :
    Nonempty ({x : X | ∀ e : OpenPartialHomeomorph X E₃, x ∉ e.source} ≃ₜ Fin (n + 1) × S₂) := by
  set K := closedBall (0 : E₃) 1 \ ⋃ j, ball (a j) (r j)
  let c : Fin (n + 1) → E₃ := Fin.cons 0 a
  let ρ : Fin (n + 1) → ℝ := Fin.cons 1 r
  have hρ : ∀ i, 0 < ρ i := Fin.cases one_pos hr
  have hb (x : X) : (∀ e : OpenPartialHomeomorph X E₃, x ∉ e.source) ↔
      ∃ i, (g x : E₃) ∈ sphere (c i) (ρ i) := by
    rw [Fin.exists_fin_succ]
    refine Iff.trans ⟨fun h e he => h (g.transOpenPartialHomeomorph e) he, fun h e he =>
      h (g.symm.transOpenPartialHomeomorph e) (by simpa using he)⟩
        ((forall_notMem_source_iff (g x)).trans (notMem_interior_iff hr (g x).2))
  have hdisj : ∀ i k, i ≠ k → Disjoint (sphere (c i) (ρ i)) (sphere (c k) (ρ k)) := by
    have h0 : ∀ j, Disjoint (sphere (0 : E₃) 1) (sphere (a j) (r j)) := fun j =>
      Set.disjoint_left.2 fun x h h' => (mem_ball.1 (ha j (sphere_subset_closedBall h'))).ne h
    exact Fin.cases (Fin.cases (fun h => absurd rfl h) fun k _ => h0 k) fun i =>
      Fin.cases (fun _ => (h0 i).symm) fun k h =>
        (hd fun e => h (congrArg Fin.succ e)).mono sphere_subset_closedBall sphere_subset_closedBall
  have hmem : ∀ i, sphere (c i) (ρ i) ⊆ K := by
    refine Fin.cases (fun x hx => ⟨sphere_subset_closedBall hx, fun h => ?_⟩) fun i x hx =>
      ⟨ball_subset_closedBall (ha i (sphere_subset_closedBall hx)), fun h => ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact (mem_ball.1 (ha j (ball_subset_closedBall hj))).ne hx
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      obtain rfl | hij := eq_or_ne j i
      · exact (mem_ball.1 hj).ne hx
      · exact Set.disjoint_left.1 (hd hij) (ball_subset_closedBall hj) (sphere_subset_closedBall hx)
  have hq (p : Fin (n + 1) × S₂) : c p.1 + ρ p.1 • (p.2 : E₃) ∈ sphere (c p.1) (ρ p.1) := by
    simp [norm_smul, abs_of_pos (hρ _)]
  let F : Fin (n + 1) × S₂ → {x : X | ∀ e : OpenPartialHomeomorph X E₃, x ∉ e.source} := fun p =>
    ⟨g.symm ⟨_, hmem p.1 (hq p)⟩, (hb _).2 ⟨p.1, by rw [g.apply_symm_apply]; exact hq p⟩⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk (g.symm.continuous.comp (Continuous.subtype_mk ?_ _)) _
    have hc : Continuous c := continuous_of_discreteTopology
    have hρc : Continuous ρ := continuous_of_discreteTopology
    fun_prop
  have hinj : Function.Injective F := fun p q h => by
    have h' : c p.1 + ρ p.1 • (p.2 : E₃) = c q.1 + ρ q.1 • (q.2 : E₃) :=
      congrArg Subtype.val (g.symm.injective (congrArg Subtype.val h))
    have h1 : p.1 = q.1 := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj _ _ hne) (hq p) (h' ▸ hq q)
    refine Prod.ext h1 (Subtype.ext (smul_right_injective E₃ (hρ p.1).ne' ?_))
    rw [← h1] at h'
    exact add_left_cancel h'
  have hsurj : Function.Surjective F := fun x => by
    obtain ⟨i, hi⟩ := (hb x.1).1 x.2
    refine ⟨(i, ⟨(ρ i)⁻¹ • ((g x.1 : E₃) - c i), ?_⟩), Subtype.ext (g.injective (Subtype.ext ?_))⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (hρ i).le,
        ← dist_eq_norm, hi, inv_mul_cancel₀ (hρ i).ne']
    · simp only [F, g.apply_symm_apply]
      rw [smul_inv_smul₀ (hρ i).ne', add_sub_cancel]
  have : T2Space X := g.isEmbedding.t2Space
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hF).symm⟩

/-- Property. The points of a punctured 3-cell without a chart to `ℝ³`, its boundary, make up a
positive finite number of disjoint 2-spheres. -/
theorem exists_boundary_homeomorph (h : IsPuncturedCell X) :
    ∃ n : ℕ, Nonempty ({x : X | ∀ e : OpenPartialHomeomorph X E₃, x ∉ e.source} ≃ₜ
      Fin (n + 1) × S₂) := by
  obtain ⟨n, a, r, hr, ha, hd, ⟨g⟩⟩ := h
  exact ⟨n, boundary_homeomorph hr ha hd g⟩

/-- Example. The number of holes is arbitrary: for every `n` some punctured 3-cell has exactly
`n + 1` boundary spheres. -/
theorem exists_isPuncturedCell_holes (n : ℕ) : ∃ K : Set E₃, IsPuncturedCell K ∧
    Nonempty ({x : K | ∀ e : OpenPartialHomeomorph K E₃, x ∉ e.source} ≃ₜ
      Fin (n + 1) × S₂) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  let a : Fin n → E₃ := fun j => ((j : ℝ) / (n + 1)) • e₀
  have hr : ∀ j : Fin n, 0 < (fun _ => 1 / (3 * ((n : ℝ) + 1)) : Fin n → ℝ) j := fun _ => by
    positivity
  have ha : ∀ j : Fin n, closedBall (a j) (1 / (3 * ((n : ℝ) + 1))) ⊆ ball 0 1 := fun j => by
    refine closedBall_subset_ball' ?_
    have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    rw [dist_zero_right, norm_smul, norm_e₀, mul_one, Real.norm_of_nonneg (by positivity),
      show 1 / (3 * ((n : ℝ) + 1)) + (j : ℝ) / (n + 1) = (1 + 3 * j) / (3 * (n + 1)) by field_simp,
      div_lt_one (by positivity)]
    linarith
  have hd : Pairwise fun i j => Disjoint (closedBall (a i) (1 / (3 * ((n : ℝ) + 1))))
      (closedBall (a j) (1 / (3 * ((n : ℝ) + 1)))) := fun i j hij => by
    refine closedBall_disjoint_closedBall ?_
    have hz : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 fun h : ((i : ℕ) : ℤ) = (j : ℕ) =>
        hij (Fin.ext (by exact_mod_cast h)))
    rw [dist_eq_norm, ← sub_smul, norm_smul, norm_e₀, mul_one, ← sub_div, norm_div,
      Real.norm_of_nonneg hn.le, Real.norm_eq_abs, ← add_div, div_lt_div_iff₀ (by positivity) hn]
    nlinarith
  exact ⟨_, ⟨n, a, _, hr, ha, hd, ⟨.refl _⟩⟩, boundary_homeomorph hr ha hd (.refl _)⟩

/-- Property. A punctured 3-cell embeds in `ℝ³`.  A compact 3-manifold bounded by 2-spheres need
not: it may be a closed 3-manifold less a ball. -/
theorem exists_isEmbedding (h : IsPuncturedCell X) : ∃ f : X → E₃, IsEmbedding f := by
  obtain ⟨n, a, r, -, -, -, ⟨g⟩⟩ := h
  exact ⟨_, IsEmbedding.subtypeVal.comp g.isEmbedding⟩

/-- A hole is seen: the shell is not a 3-cell. -/
theorem isEmpty_homeomorph_shell_closedBall :
    IsEmpty ((closedBall (0 : E₃) 1 \ ball 0 (1 / 2) : Set E₃) ≃ₜ closedBall (0 : E₃) 1) := by
  classical
  refine ⟨fun g => ?_⟩
  let K : Set E₃ := closedBall 0 1 \ ball 0 (1 / 2)
  let neg : K → K := fun v => ⟨-(v : E₃), by simpa [K] using v.2⟩
  let f : E₃ → E₃ := fun x =>
    if hx : x ∈ closedBall (0 : E₃) 1 then (g (neg (g.symm ⟨x, hx⟩)) : E₃) else 0
  have hres : (closedBall (0 : E₃) 1).domRestrict f = fun y => (g (neg (g.symm y)) : E₃) :=
    funext fun y => dif_pos y.2
  obtain ⟨x, hx, hfix⟩ := Brouwer.exists_fixedPoint_closedBall (f := f)
    (continuousOn_iff_continuous_domRestrict.2 (hres ▸ by fun_prop))
    fun x hx => by simp only [f, dif_pos hx]; exact Subtype.coe_prop _
  simp only [f, dif_pos hx] at hfix
  have := congrArg g.symm (Subtype.ext hfix :
    g (neg (g.symm ⟨x, hx⟩)) = (⟨x, hx⟩ : closedBall (0 : E₃) 1))
  rw [g.symm_apply_apply] at this
  set v := g.symm ⟨x, hx⟩
  have h0 : (v : E₃) = 0 := by
    have hneg : -(v : E₃) = v := congrArg Subtype.val this
    have h2 : (2 : ℝ) • (v : E₃) = 0 := by
      rw [two_smul]
      conv_lhs => arg 1; rw [← hneg]
      exact neg_add_cancel _
    simpa using h2
  exact v.2.2 (by simp [h0])

/-! ### Non-examples -/

theorem not_isPuncturedCell_empty : ¬ IsPuncturedCell Empty := fun h => (nonempty h).some.elim

theorem not_isPuncturedCell_space : ¬ IsPuncturedCell E₃ := fun h => by
  have := compactSpace h
  exact not_compactSpace_iff.2 inferInstance this

theorem not_isPuncturedCell_bool : ¬ IsPuncturedCell Bool := fun h => by
  have := connectedSpace h
  obtain ⟨x, hx⟩ := isPreconnected_univ (α := Bool) {true} {false} (isOpen_discrete _)
    (isOpen_discrete _) (fun b _ => by cases b <;> simp) ⟨true, by simp⟩ ⟨false, by simp⟩
  simp at hx

theorem not_isPuncturedCell_sphere : ¬ IsPuncturedCell S₂ :=
  fun h => not_injective_to_sphere h id continuous_id Function.injective_id

theorem not_isPuncturedCell_disc : ¬ IsPuncturedCell (closedBall (0 : E₂) 1) :=
  fun h => not_injective_to_plane h _ continuous_subtype_val Subtype.val_injective

end Manifold3.PuncturedCellSanity
