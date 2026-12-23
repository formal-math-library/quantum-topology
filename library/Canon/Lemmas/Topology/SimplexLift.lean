/-
Lifting and extending maps of a simplex.
-/
import Canon.Lemmas.EilenbergMacLane.Filling
import Canon.Lemmas.Topology.SimplexToClosedBallBijective
import Canon.Topology.Category.DeltaGenerated.Quillen.Box

/-!
# Lifting and extending maps of a simplex

* `stdSimplex.cubeHomeomorph`: the cube and the simplex are homeomorphic as pairs.
* `stdSimplex.exists_homotopy_extend`: a homotopy of the boundary of a simplex extends.
* `stdSimplex.exists_lift_rel_horn`: a Serre fibration lifts a map of a simplex relative to the
  horn at the vertex `0`.
* `stdSimplex.homotopicRel_of_eqOn_boundary`: two maps of a simplex into a path connected space
  with trivial homotopy groups that agree on the boundary are homotopic relative to it.
-/

noncomputable section

open Set Metric DeltaGeneratedQuillen
open scoped unitInterval Topology Topology.Homotopy

namespace stdSimplex

/-- The cube as the closed unit ball of the supremum norm. -/
def cubeBallHomeomorph (n : ℕ) : (I^(Fin n)) ≃ₜ closedBall (0 : Fin n → ℝ) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun c => (⟨fun i => 2 * (c i : ℝ) - 1, mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [(c i).2.1, (c i).2.2])⟩ : closedBall (0 : Fin n → ℝ) 1))
      ⟨fun c d h => funext fun i => Subtype.ext (by
          have := congrFun (congrArg Subtype.val h) i
          simp only at this
          linarith),
        fun y => by
          have hy := fun i => abs_le.1 ((Real.norm_eq_abs _).symm.le.trans
            ((norm_le_pi_norm y.1 i).trans (mem_closedBall_zero_iff.1 y.2)))
          refine ⟨fun i => ⟨(y.1 i + 1) / 2, by linarith [(hy i).1], by linarith [(hy i).2]⟩, ?_⟩
          exact Subtype.ext (funext fun i => by change 2 * ((y.1 i + 1) / 2) - 1 = _; ring)⟩)
    (Continuous.subtype_mk (continuous_pi fun i => by fun_prop) _)

/-- The homeomorphism of the cube and the simplex. -/
def cubeHomeomorph (n : ℕ) : (I^(Fin n)) ≃ₜ stdSimplex ℝ (Fin (n + 1)) :=
  (cubeBallHomeomorph n).trans (toClosedBallHomeomorph n).symm

/-- It carries the boundary of the cube to the points with a vanishing coordinate. -/
theorem exists_cubeHomeomorph_eq_zero_iff (n : ℕ) (c : I^(Fin n)) :
    (∃ i, (cubeHomeomorph n c).1 i = 0) ↔ c ∈ Cube.boundary (Fin n) := by
  rw [← norm_toClosedBall_eq_one_iff]
  change ‖((toClosedBallHomeomorph n) ((toClosedBallHomeomorph n).symm _) : Fin n → ℝ)‖ = 1 ↔ _
  rw [Homeomorph.apply_symm_apply]
  change ‖fun i => 2 * (c i : ℝ) - 1‖ = 1 ↔ _
  have habs : ∀ i, ‖2 * (c i : ℝ) - 1‖ ≤ 1 := fun i => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(c i).2.1, (c i).2.2]
  constructor
  · intro h
    by_contra hne
    simp only [Cube.boundary, mem_ofPred_eq, not_exists, not_or] at hne
    have : ‖fun i => 2 * (c i : ℝ) - 1‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun i => by
      have h0 : (0 : ℝ) < c i := lt_of_le_of_ne (c i).2.1 fun e => (hne i).1 (Subtype.ext e.symm)
      have h1 : (c i : ℝ) < 1 := lt_of_le_of_ne (c i).2.2 fun e => (hne i).2 (Subtype.ext e)
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    exact this.ne h
  · rintro ⟨i, hi⟩
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 habs) ?_
    refine le_trans ?_ (norm_le_pi_norm _ i)
    rcases hi with hi | hi <;> (simp [hi]; try norm_num)

variable {Y : Type*} [TopologicalSpace Y]

/-- A homotopy of the restriction of a map to the boundary of a simplex extends to the simplex. -/
theorem exists_homotopy_extend {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), Y))
    (H : C({x : stdSimplex ℝ (Fin (n + 1)) | ∃ i, x.1 i = 0} × I, Y))
    (h : ∀ x, H (x, 0) = f x.1) :
    ∃ G : C(stdSimplex ℝ (Fin (n + 1)) × I, Y),
      (∀ x, G (x, 0) = f x) ∧ ∀ x t, G (x.1, t) = H (x, t) := by
  classical
  let e := cubeHomeomorph n
  let K₁ : Set ↥(openBox n) := {z | z.1.2 = 0}
  let K₂ : Set ↥(openBox n) := {z | z.1.1 ∈ Cube.boundary (Fin n)}
  have hK₁ : IsClosed K₁ :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hK₂ : IsClosed K₂ :=
    (isClosed_boundary n).preimage (continuous_fst.comp continuous_subtype_val)
  let φ : ↥(openBox n) → Y := fun z =>
    if hz : z.1.1 ∈ Cube.boundary (Fin n) then
      H (⟨e z.1.1, (exists_cubeHomeomorph_eq_zero_iff n z.1.1).2 hz⟩, z.1.2)
    else f (e z.1.1)
  have hcover : K₁ ∪ K₂ = univ := eq_univ_of_forall fun z => z.2
  have hφ : Continuous φ := by
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK₁ hK₂
    · refine (f.continuous.comp (e.continuous.comp (continuous_fst.comp
        continuous_subtype_val))).continuousOn.congr fun z hz => ?_
      simp only [φ]
      split_ifs with hb
      · rw [show z.1.2 = 0 from hz]
        exact h _
      · rfl
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (H.continuous.comp (Continuous.prodMk (Continuous.subtype_mk
        (e.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp
          continuous_subtype_val))) fun z : K₂ => (exists_cubeHomeomorph_eq_zero_iff n _).2 z.2)
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) fun z => ?_
      change _ = dite (z.1.1.1 ∈ Cube.boundary (Fin n)) _ _
      rw [dif_pos (show z.1.1.1 ∈ Cube.boundary (Fin n) from z.2)]
      rfl
  refine ⟨⟨fun z => φ ⟨boxProj n (e.symm z.1, z.2), boxProj_mem _⟩, hφ.comp
    (Continuous.subtype_mk ((boxProj n).continuous.comp (by fun_prop)) _)⟩, fun x => ?_,
    fun x t => ?_⟩
  · simp only [ContinuousMap.coe_mk, φ, boxProj_of_mem (Or.inl (rfl : ((e.symm x, (0 : I))).2 = 0))]
    split_ifs with hb
    · simp only [h, Homeomorph.apply_symm_apply]
    · rw [Homeomorph.apply_symm_apply]
  · have hb : e.symm x.1 ∈ Cube.boundary (Fin n) :=
      (exists_cubeHomeomorph_eq_zero_iff n _).1 (by
        change ∃ i, (e (e.symm x.1)).1 i = 0
        rw [Homeomorph.apply_symm_apply]
        exact x.2)
    simp only [ContinuousMap.coe_mk, φ, boxProj_of_mem (Or.inr hb :
      (e.symm x.1, t) ∈ openBox n), dif_pos hb]
    exact congrArg (fun y => H (y, t)) (Subtype.ext (e.apply_symm_apply x.1))

/-- The cone of the cube over the vertex `0` of the simplex. -/
def coneMap (n : ℕ) : C((I^(Fin n)) × I, stdSimplex ℝ (Fin (n + 2))) where
  toFun z := ⟨Fin.cons (1 - (z.2 : ℝ)) fun i => (z.2 : ℝ) * (cubeHomeomorph n z.1).1 i,
    fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        linarith [z.2.2.2]
      · simp only [Fin.cons_succ]
        exact mul_nonneg z.2.2.1 ((cubeHomeomorph n z.1).2.1 j), by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, (cubeHomeomorph n z.1).2.2,
        mul_one, sub_add_cancel]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      exact (continuous_subtype_val.comp continuous_snd).mul ((continuous_apply j).comp
        (continuous_subtype_val.comp ((cubeHomeomorph n).continuous.comp continuous_fst)))

theorem coneMap_zero (n : ℕ) (z : (I^(Fin n)) × I) : (coneMap n z).1 0 = 1 - (z.2 : ℝ) :=
  rfl

theorem coneMap_succ (n : ℕ) (z : (I^(Fin n)) × I) (i : Fin (n + 1)) :
    (coneMap n z).1 i.succ = (z.2 : ℝ) * (cubeHomeomorph n z.1).1 i :=
  rfl

theorem coneMap_surjective (n : ℕ) : Function.Surjective (coneMap n) := fun x => by
  have hsum : (1 : ℝ) - x.1 0 = ∑ j : Fin (n + 1), x.1 j.succ := by
    have := x.2.2
    rw [Fin.sum_univ_succ] at this
    linarith
  by_cases h : x.1 0 = 1
  · refine ⟨((cubeHomeomorph n).symm (stdSimplex.vertex 0), 0), Subtype.ext (funext fun i => ?_)⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [coneMap_zero, h, Icc.coe_zero, sub_zero]
    · rw [coneMap_succ, Icc.coe_zero, zero_mul]
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => x.2.1 (Fin.succ j)).1
        (by rw [← hsum, h, sub_self])
      exact (this j (Finset.mem_univ j)).symm
  · have hle : x.1 0 ≤ 1 := by
      linarith [hsum, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => x.2.1 (Fin.succ j)]
    have hs : 0 < 1 - x.1 0 := sub_pos.2 (lt_of_le_of_ne hle h)
    let s : I := ⟨1 - x.1 0, hs.le, by linarith [x.2.1 0]⟩
    let y : stdSimplex ℝ (Fin (n + 1)) := ⟨fun j => x.1 j.succ / (1 - x.1 0),
      fun j => div_nonneg (x.2.1 _) hs.le, by rw [← Finset.sum_div, ← hsum, div_self hs.ne']⟩
    refine ⟨((cubeHomeomorph n).symm y, s), Subtype.ext (funext fun i => ?_)⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [coneMap_zero]
      simp [s]
    · rw [coneMap_succ, Homeomorph.apply_symm_apply]
      simp only [s, y]
      field_simp

/-- A Serre fibration lifts a map of a simplex relative to the horn at the vertex `0`, the points
with a vanishing coordinate other than the one at `0`. -/
theorem exists_lift_rel_horn {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X, B)} (hp : IsSerreFibration p) {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 2)), B))
    (ℓ : C({x : stdSimplex ℝ (Fin (n + 2)) | ∃ i, i ≠ 0 ∧ x.1 i = 0}, X))
    (h : ∀ x, p (ℓ x) = f x.1) :
    ∃ g : C(stdSimplex ℝ (Fin (n + 2)), X), (∀ x, g x.1 = ℓ x) ∧ p.comp g = f := by
  classical
  have hbox : ∀ z : openBox n, ∃ i, i ≠ 0 ∧ (coneMap n z.1).1 i = 0 := fun z => by
    rcases z.2 with hz | hz
    · exact ⟨(0 : Fin (n + 1)).succ, Fin.succ_ne_zero _, by
        rw [coneMap_succ, hz, Icc.coe_zero, zero_mul]⟩
    · obtain ⟨i, hi⟩ := (exists_cubeHomeomorph_eq_zero_iff n z.1.1).2 hz
      exact ⟨i.succ, Fin.succ_ne_zero _, by rw [coneMap_succ, hi, mul_zero]⟩
  obtain ⟨L, hL, hpL⟩ := exists_lift_openBox hp n
    (ℓ.comp ⟨fun z => ⟨coneMap n z.1, hbox z⟩,
      ((coneMap n).continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (f.comp (coneMap n)) fun z => (h ⟨coneMap n z.1, hbox z⟩).symm
  have hfac : ∀ z z', coneMap n z = coneMap n z' → L z = L z' := by
    intro z z' hzz
    have hs : z.2 = z'.2 := Subtype.ext (by
      have := congrArg (fun x => x.1 0) hzz
      simp only [coneMap_zero] at this
      linarith)
    by_cases h0 : z.2 = 0
    · rw [hL ⟨z, Or.inl h0⟩, hL ⟨z', Or.inl (hs ▸ h0)⟩]
      exact congrArg ℓ (Subtype.ext hzz)
    · refine congrArg L (Prod.ext ((cubeHomeomorph n).injective
        (Subtype.ext (funext fun i => ?_))) hs)
      have := congrArg (fun x => x.1 i.succ) hzz
      simp only [coneMap_succ, ← hs] at this
      exact mul_left_cancel₀ (fun e => h0 (Subtype.ext e)) this
  let g : C(stdSimplex ℝ (Fin (n + 2)), X) :=
    (((coneMap n).continuous.isClosedMap).isQuotientMap (coneMap n).continuous
      (coneMap_surjective n)).lift L fun z z' e => hfac z z' e
  have hg : ∀ z, g (coneMap n z) = L z := fun z => by
    change (g.comp (coneMap n)) z = L z
    rw [show g.comp (coneMap n) = L from Topology.IsQuotientMap.lift_comp _ _ _]
  refine ⟨g, fun x => ?_, ContinuousMap.ext fun x => ?_⟩
  · obtain ⟨z, hz⟩ := coneMap_surjective n x.1
    obtain ⟨i, hi, hxi⟩ := x.2
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    have hzb : z ∈ openBox n := by
      rw [← hz, coneMap_succ] at hxi
      rcases mul_eq_zero.1 hxi with e | e
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr ((exists_cubeHomeomorph_eq_zero_iff n z.1).1 ⟨j, e⟩)
    rw [← hz, hg, hL ⟨z, hzb⟩]
    exact congrArg ℓ (Subtype.ext hz)
  · obtain ⟨z, rfl⟩ := coneMap_surjective n x
    change p (g (coneMap n z)) = _
    rw [hg]
    exact DFunLike.congr_fun hpL z

/-- Two maps of a simplex into a path connected space with trivial homotopy groups that agree on
the boundary are homotopic relative to it. -/
theorem homotopicRel_of_eqOn_boundary [PathConnectedSpace Y]
    (hπ : ∀ k, 0 < k → ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y)) {n : ℕ}
    (f f' : C(stdSimplex ℝ (Fin (n + 1)), Y))
    (h : ∀ x, (∃ i, x.1 i = 0) → f x = f' x) :
    f.HomotopicRel f' {x | ∃ i, x.1 i = 0} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hne : ∀ x : stdSimplex ℝ (Fin 1), ¬ ∃ i, x.1 i = 0 := fun x ⟨i, hi⟩ => by
      have h1 := x.2.2
      rw [Fin.sum_univ_one] at h1
      rw [Subsingleton.elim i 0] at hi
      simp [hi] at h1
    obtain ⟨γ⟩ := PathConnectedSpace.joined (f default) (f' default)
    exact ⟨{
      toFun := fun z => γ z.1
      continuous_toFun := γ.continuous.comp continuous_fst
      map_zero_left := fun x => by rw [γ.source, Subsingleton.elim default x]
      map_one_left := fun x => by rw [γ.target, Subsingleton.elim default x]
      prop' := fun t x hx => absurd hx (hne x) }⟩
  · classical
    let S : Set (stdSimplex ℝ (Fin (n + 1)) × I) :=
      {p | (∃ a, p.1.1 a = 0) ∨ p.2 = 0 ∨ p.2 = 1}
    let φ : S → Y := fun p => if p.1.2 = 1 then f' p.1.1 else f p.1.1
    have hA : IsClosed {p : S | p.1.2 = 1} :=
      isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    have hB : IsClosed {p : S | (∃ a, p.1.1.1 a = 0) ∨ p.1.2 = 0} := by
      rw [show {p : S | (∃ a, p.1.1.1 a = 0) ∨ p.1.2 = 0} =
        (⋃ a, {p : S | p.1.1.1 a = 0}) ∪ {p : S | p.1.2 = 0} by ext; simp]
      refine IsClosed.union ?_
        (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)
      exact isClosed_iUnion_of_finite fun a => isClosed_eq ((continuous_apply a).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) continuous_const
    have hφ : Continuous φ := by
      rw [← continuousOn_univ, ← show {p : S | p.1.2 = 1} ∪
          {p : S | (∃ a, p.1.1.1 a = 0) ∨ p.1.2 = 0} = univ from eq_univ_of_forall fun p => by
        rcases p.2 with e | e | e
        exacts [Or.inr (Or.inl e), Or.inr (Or.inr e), Or.inl e]]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
      · exact (f'.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr
          fun p hp => if_pos hp
      · refine (f.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr
          fun p hp => ?_
        simp only [φ]
        split_ifs with h1
        · rcases hp with e | e
          · exact (h _ e).symm
          · exact absurd (congrArg Subtype.val (e.symm.trans h1)) zero_ne_one
        · rfl
    obtain ⟨g, hg⟩ := exists_extend_prism_boundary hn (hπ n hn) ⟨φ, hφ⟩
    refine ⟨{
      toFun := fun z => g (z.2, z.1)
      continuous_toFun := g.continuous.comp continuous_swap
      map_zero_left := fun x => (hg ⟨(x, 0), Or.inr (Or.inl rfl)⟩).trans
        (if_neg fun e => zero_ne_one (congrArg Subtype.val e))
      map_one_left := fun x => (hg ⟨(x, 1), Or.inr (Or.inr rfl)⟩).trans (if_pos rfl)
      prop' := fun t x hx => ?_ }⟩
    refine (hg ⟨(x, t), Or.inl hx⟩).trans ?_
    change (if t = 1 then f' x else f x) = f x
    split_ifs
    exacts [(h x hx).symm, rfl]

end stdSimplex
