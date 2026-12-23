/-
Spaces that are built from cubes are CW complexes.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Cells
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.UnitInterval

/-!
# Spaces that are built from cubes

If a Hausdorff space is built from finitely many cells, and these cells are cubes, then it is a CW
complex relative to its base point.
-/

open Set Topology Metric
open scoped unitInterval

namespace StatementNotions.KhovanovFlow

universe u

/-- The inverse of a continuous injective map on a part `U` of a compact set `K` is continuous if the
other points of `K` are sent to other points. -/
theorem continuousOn_invFunOn {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] [T2Space X]
    [Nonempty A] {f : A → X} {U K : Set A} (hK : IsCompact K) (hU : U ⊆ K) (hf : ContinuousOn f K)
    (hinj : InjOn f U) (h : ∀ a ∈ U, ∀ b ∈ K, f a = f b → b ∈ U) :
    ContinuousOn (Function.invFunOn f U) (f '' U) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨f '' (K ∩ t), ?_, ?_⟩
  · exact ((hK.inter_right ht).image_of_continuousOn (hf.mono inter_subset_left)).isClosed
  · ext y
    refine and_congr_left ?_
    rintro ⟨a, ha, rfl⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn ha]
    refine ⟨fun hat => ⟨a, ⟨hU ha, hat⟩, rfl⟩, ?_⟩
    rintro ⟨b, ⟨hb, hbt⟩, hba⟩
    rwa [hinj ha (h a ha b hb hba.symm) hba.symm]

/-- The point of the unit cube with the coordinates `(vᵢ + 1) / 2`. -/
noncomputable def unitCubePoint {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : I :=
  projIcc 0 1 zero_le_one ((v i + 1) / 2)

theorem continuous_unitCubePoint {n : ℕ} : Continuous (unitCubePoint (n := n)) :=
  continuous_pi fun i => continuous_projIcc.comp (by fun_prop)

theorem unitCubePoint_apply {n : ℕ} {v : Fin n → ℝ} (hv : v ∈ closedBall 0 1) (i : Fin n) :
    (unitCubePoint v i : ℝ) = (v i + 1) / 2 := by
  have h := abs_le.1 ((pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 hv) i)
  exact congrArg Subtype.val (projIcc_of_mem _ ⟨by linarith [h.1], by linarith [h.2]⟩)

theorem injOn_unitCubePoint {n : ℕ} : InjOn (unitCubePoint (n := n)) (closedBall 0 1) := by
  intro v hv w hw h
  funext i
  have h1 := congrArg (fun s : Fin n → I => (s i : ℝ)) h
  simp only [unitCubePoint_apply hv, unitCubePoint_apply hw] at h1
  linarith

theorem surjOn_unitCubePoint {n : ℕ} : SurjOn (unitCubePoint (n := n)) (closedBall 0 1) univ := by
  intro s _
  have hv : (fun i => 2 * (s i : ℝ) - 1) ∈ closedBall (0 : Fin n → ℝ) 1 := by
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
    exact abs_le.2 ⟨by linarith [(s i).2.1], by linarith [(s i).2.2]⟩
  refine ⟨_, hv, funext fun i => Subtype.ext ?_⟩
  rw [unitCubePoint_apply hv]
  ring

theorem mem_ball_iff_unitCubePoint {n : ℕ} {v : Fin n → ℝ} (hv : v ∈ closedBall 0 1) :
    v ∈ ball 0 1 ↔ ∀ i, unitCubePoint v i ≠ 0 ∧ unitCubePoint v i ≠ 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
  refine forall_congr' fun i => ?_
  have h := unitCubePoint_apply hv i
  rw [← unitInterval.pos_iff_ne_zero, ← unitInterval.lt_one_iff_ne_one, ← unitInterval.coe_pos,
    ← unitInterval.coe_lt_one, h, Real.norm_eq_abs, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

namespace IsCellular

variable {ι X : Type u} {K : ι → Type*} [∀ x, TopologicalSpace (K x)] [TopologicalSpace X]
  {g : ι → ℕ} {B : ∀ x, Set (K x)} {pt : X} {q : ∀ x, K x → X}

/-- A point of a cell with the same image as a point outside the boundary is such a point too. -/
theorem notMem_boundary (h : IsCellular g B pt q) {x : ι} {a b : K x} (ha : a ∉ B x)
    (hab : q x a = q x b) : b ∉ B x := by
  have h1 := h.map_mem_part_iff (S := {z | g z < g x}) (fun y hy z hz => lt_trans hz hy)
    (fun hx => lt_irrefl (g x) hx) fun z hz => hz
  rwa [← h1 b, ← hab, h1 a]

/-- The characteristic map of a cell that is a cube. -/
noncomputable def cubeMap (q : ∀ x, K x → X) {D : ℕ} (e : ∀ x, (Fin (g x + D) → I) ≃ₜ K x) {n : ℕ}
    (x : {x : ι // g x + D = n}) (v : Fin n → ℝ) : X :=
  q x (e x (unitCubePoint v ∘ Fin.cast x.2))

section

variable {D : ℕ} {e : ∀ x, (Fin (g x + D) → I) ≃ₜ K x} {n : ℕ}

theorem continuous_cubeMap (h : IsCellular g B pt q) (x : {x : ι // g x + D = n}) :
    Continuous (cubeMap q e x) := by
  obtain ⟨x, rfl⟩ := x
  exact (h.continuous x).comp ((e x).continuous.comp continuous_unitCubePoint)

omit [TopologicalSpace X] in
theorem cubeMap_image (x : {x : ι // g x + D = n}) :
    cubeMap q e x '' closedBall 0 1 = range (q x) := by
  obtain ⟨x, rfl⟩ := x
  refine subset_antisymm (by rintro _ ⟨v, -, rfl⟩; exact ⟨_, rfl⟩) ?_
  rintro _ ⟨a, rfl⟩
  obtain ⟨v, hv, h⟩ := surjOn_unitCubePoint (mem_univ ((e x).symm a))
  exact ⟨v, hv, congrArg (q x) (((e x).symm_apply_eq.1 h.symm).symm)⟩

theorem injOn_cubeMap (h : IsCellular g B pt q)
    (he : ∀ x s, e x s ∉ B x ↔ ∀ i, s i ≠ 0 ∧ s i ≠ 1) (x : {x : ι // g x + D = n}) :
    InjOn (cubeMap q e x) (ball 0 1) := by
  obtain ⟨x, rfl⟩ := x
  intro v hv w hw hvw
  have hv' := ball_subset_closedBall hv
  have hw' := ball_subset_closedBall hw
  have h1 := h.sigma_eq x x _ ((he x _).2 ((mem_ball_iff_unitCubePoint hv').1 hv)) _
    ((he x _).2 ((mem_ball_iff_unitCubePoint hw').1 hw)) hvw
  exact injOn_unitCubePoint hv' hw' ((e x).injective (eq_of_heq (Sigma.mk.inj h1).2))

theorem cubeMap_notMem (he : ∀ x s, e x s ∉ B x ↔ ∀ i, s i ≠ 0 ∧ s i ≠ 1) {x : ι}
    {v : Fin (g x + D) → ℝ} (hv : v ∈ ball 0 1) : e x (unitCubePoint v ∘ Fin.cast rfl) ∉ B x :=
  (he x _).2 ((mem_ball_iff_unitCubePoint (ball_subset_closedBall hv)).1 hv)

theorem mem_ball_of_cubeMap_eq (h : IsCellular g B pt q)
    (he : ∀ x s, e x s ∉ B x ↔ ∀ i, s i ≠ 0 ∧ s i ≠ 1) (x : {x : ι // g x + D = n})
    {v w : Fin n → ℝ} (hv : v ∈ ball 0 1) (hw : w ∈ closedBall 0 1)
    (hvw : cubeMap q e x v = cubeMap q e x w) : w ∈ ball 0 1 := by
  obtain ⟨x, rfl⟩ := x
  refine (mem_ball_iff_unitCubePoint hw).2 ((he x _).1 (h.notMem_boundary ((he x _).2 ?_) hvw))
  exact (mem_ball_iff_unitCubePoint (ball_subset_closedBall hv)).1 hv

end

/-- A Hausdorff space that is built from finitely many cubes is a CW complex relative to its base
point. -/
@[instance_reducible]
noncomputable def relCWComplex [Finite ι] [T2Space X] (h : IsCellular g B pt q) {D : ℕ}
    (e : ∀ x, (Fin (g x + D) → I) ≃ₜ K x)
    (he : ∀ x s, e x s ∉ B x ↔ ∀ i, s i ≠ 0 ∧ s i ≠ 1) :
    RelCWComplex (univ : Set X) {pt} :=
  RelCWComplex.mkFinite univ {pt} (fun n => {x : ι // g x + D = n})
    (fun n x => (h.injOn_cubeMap he x).bijOn_image.toPartialEquiv)
    (by
      obtain ⟨m, hm⟩ := (Set.finite_range fun x : ι => g x + D).bddAbove
      refine Filter.eventually_atTop.2 ⟨m + 1, fun n hn => ⟨fun x => ?_⟩⟩
      have h1 := hm ⟨x.1, x.2⟩
      omega)
    (fun n => inferInstance)
    (fun n x => rfl)
    (fun n x => (h.continuous_cubeMap x).continuousOn)
    (fun n x => continuousOn_invFunOn (isCompact_closedBall 0 1) ball_subset_closedBall
      (h.continuous_cubeMap x).continuousOn (h.injOn_cubeMap he x)
      fun v hv w hw => h.mem_ball_of_cubeMap_eq he x hv hw)
    (by
      rintro ⟨_, x, rfl⟩ - ⟨_, y, rfl⟩ - hxy
      refine disjoint_iff_inter_eq_empty.2 (eq_empty_of_forall_notMem ?_)
      rintro _ ⟨⟨v, hv, rfl⟩, w, hw, hvw⟩
      have h1 := h.sigma_eq y x _ (cubeMap_notMem he hw) _ (cubeMap_notMem he hv) hvw
      cases (Sigma.mk.inj h1).1
      exact hxy rfl)
    (by
      rintro _ ⟨x, rfl⟩
      rw [disjoint_singleton_right]
      rintro ⟨v, hv, hvx⟩
      exact h.ne_pt x _ (cubeMap_notMem he hv) hvx)
    (by
      rintro _ ⟨x, rfl⟩ v hv
      have h1 : e x (unitCubePoint v ∘ Fin.cast rfl) ∈ B x := by
        by_contra h1
        have h2 := (mem_ball_iff_unitCubePoint (sphere_subset_closedBall hv)).2 ((he x _).1 h1)
        exact (mem_ball.1 h2).ne (mem_sphere.1 hv)
      rcases h.boundary x _ h1 with h2 | ⟨y, hy, b, hb⟩
      · exact .inl h2
      · exact .inr (mem_iUnion₂.2 ⟨g y + D, Nat.add_lt_add_right hy D, mem_iUnion.2 ⟨⟨y, rfl⟩,
          (cubeMap_image (⟨y, rfl⟩ : {z : ι // g z + D = g y + D})).ge ⟨b, hb⟩⟩⟩))
    isClosed_singleton
    (by
      refine eq_univ_of_forall fun p => ?_
      rcases mem_part_iff.1 (h.part_univ.ge (mem_univ p)) with rfl | ⟨x, -, a, ha⟩
      · exact .inl rfl
      · exact .inr (mem_iUnion₂.2 ⟨g x + D, ⟨x, rfl⟩,
          (cubeMap_image (⟨x, rfl⟩ : {z : ι // g z + D = g x + D})).ge ⟨a, ha⟩⟩))

end IsCellular

end StatementNotions.KhovanovFlow
