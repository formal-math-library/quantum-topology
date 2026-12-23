import Canon.Lemmas.Topology.CWComplex.LineCells
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Orbit maps of cells

A set is a cell with trivial group when a map of the closed disc restricts to a homeomorphism of
the open disc onto it, and a half-open interval is a cell whose group is the reflection; in both
cases the orbit map extends to the closed disc.  The closed disc is homeomorphic to the closed
cube.  The cells of the real line with the integers as vertices satisfy the conditions of a CW
complex.
-/

namespace Topology

open Set

variable {X : Type*} [TopologicalSpace X]

/-- The coordinate is a homeomorphism of `ℝ¹` with the line. -/
noncomputable def lineHomeomorph : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ where
  toFun v := v 0
  invFun r := WithLp.toLp 2 fun _ => r
  left_inv v := by ext i; fin_cases i; simp
  right_inv r := by simp
  continuous_toFun := by fun_prop
  continuous_invFun :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)

/-- The norm on `ℝ¹` is the absolute value of the coordinate. -/
theorem norm_eq_abs_coord (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- The closed unit ball of `ℝⁿ` is homeomorphic to the closed cube, interiors corresponding, by
a homeomorphism of the ambient spaces. -/
theorem exists_homeomorph_image_ball_closedBall (n : ℕ) :
    ∃ k : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ),
      k '' Metric.ball 0 1 = Metric.ball 0 1 ∧
        k '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
  let L := EuclideanSpace.equiv (Fin n) ℝ
  let L' : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := L.toHomeomorph
  have hi : interior (L' '' Metric.closedBall 0 1) = L' '' Metric.ball 0 1 := by
    rw [← L'.image_interior, interior_closedBall _ one_ne_zero]
  obtain ⟨h, h₁, h₂, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := L' '' Metric.closedBall 0 1) ((convex_closedBall _ _).linear_image L.toLinearMap)
    (hi ▸ (Metric.nonempty_ball.2 one_pos).image _)
    ((isCompact_closedBall _ _).image L'.continuous).isBounded
  refine ⟨L'.trans h, ?_, ?_⟩
  · rw [show ⇑(L'.trans h) = h ∘ L' from rfl, image_comp, ← hi, h₁]
  · rw [((isCompact_closedBall _ _).image L'.continuous).isClosed.closure_eq] at h₂
    rw [show ⇑(L'.trans h) = h ∘ L' from rfl, image_comp, h₂]

/-- A map of the closed unit disc which on the open disc is a homeomorphism onto a set makes
this set a cell with trivial group. -/
theorem exists_orbitMap_of_ball {n : ℕ} {s : Set X} (f : EuclideanSpace ℝ (Fin n) → X)
    (hf : ContinuousOn f (Metric.closedBall 0 1))
    (e : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ s) (he : ∀ w, (e w : X) = f w) :
    ∃ (Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)))
      (φ : EuclideanSpace ℝ (Fin n) → s),
      Finite Γ ∧ IsQuotientMap φ ∧ (∀ v w, φ v = φ w ↔ ∃ g ∈ Γ, g v = w) ∧
        ∃ Φ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, X),
          ∀ v, Φ (inclusion Metric.ball_subset_closedBall (Homeomorph.unitBall v)) = φ v := by
  refine ⟨⊥, Homeomorph.unitBall.trans e, inferInstance, (Homeomorph.isQuotientMap _),
    fun v w => ⟨fun h => ⟨1, one_mem _, (Homeomorph.injective _) h⟩, ?_⟩,
    ⟨_, hf.domRestrict⟩, fun v => (he _).symm⟩
  rintro ⟨g, hg, rfl⟩
  rw [Subgroup.mem_bot] at hg
  rw [hg]
  rfl

/-- A point is a cell of dimension zero with trivial group. -/
theorem exists_orbitMap_singleton (a : X) :
    ∃ (Γ : Subgroup (EuclideanSpace ℝ (Fin 0) ≃ₜ EuclideanSpace ℝ (Fin 0)))
      (φ : EuclideanSpace ℝ (Fin 0) → ({a} : Set X)),
      Finite Γ ∧ IsQuotientMap φ ∧ (∀ v w, φ v = φ w ↔ ∃ g ∈ Γ, g v = w) ∧
        ∃ Φ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1, X),
          ∀ v, Φ (inclusion Metric.ball_subset_closedBall (Homeomorph.unitBall v)) = φ v :=
  exists_orbitMap_of_ball (fun _ => a) continuousOn_const
    { toFun := fun _ => ⟨a, rfl⟩
      invFun := fun _ => ⟨0, Metric.mem_ball_self one_pos⟩
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun x => Subtype.ext x.2.symm }
    fun _ => rfl

/-- An open interval of length one is a cell with trivial group. -/
theorem exists_orbitMap_Ioo (a : ℝ) :
    ∃ (Γ : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1)))
      (φ : EuclideanSpace ℝ (Fin 1) → Ioo a (a + 1)),
      Finite Γ ∧ IsQuotientMap φ ∧ (∀ v w, φ v = φ w ↔ ∃ g ∈ Γ, g v = w) ∧
        ∃ Φ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, ℝ),
          ∀ v, Φ (inclusion Metric.ball_subset_closedBall (Homeomorph.unitBall v)) = φ v := by
  have hto : ∀ w : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      a + ((w : EuclideanSpace ℝ (Fin 1)) 0 + 1) / 2 ∈ Ioo a (a + 1) := fun w => by
    have := w.2
    rw [mem_ball_zero_iff, norm_eq_abs_coord, abs_lt] at this
    constructor <;> linarith
  have hinv : ∀ y : Ioo a (a + 1),
      lineHomeomorph.symm (2 * ((y : ℝ) - a) - 1) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun y => by
    have := y.2
    rw [mem_Ioo] at this
    rw [mem_ball_zero_iff, norm_eq_abs_coord, abs_lt]
    constructor <;> simp [lineHomeomorph] <;> linarith
  exact exists_orbitMap_of_ball (fun w => a + (w 0 + 1) / 2) (by fun_prop)
    { toFun := fun w => ⟨_, hto w⟩
      invFun := fun y => ⟨_, hinv y⟩
      left_inv := fun w => Subtype.ext (by
        ext i; fin_cases i; simp [lineHomeomorph]; ring)
      right_inv := fun y => Subtype.ext (by simp [lineHomeomorph])
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      continuous_invFun := Continuous.subtype_mk
        (lineHomeomorph.symm.continuous.comp (by fun_prop)) _ }
    fun _ => rfl

/-- A map from `ℝ¹` with a continuous right inverse which identifies exactly opposite points and
extends to the closed unit disc exhibits its target as a cell whose group is the reflection. -/
theorem exists_orbitMap_of_even {s : Set X}
    (φ : EuclideanSpace ℝ (Fin 1) → s) (hφ : Continuous φ) (σ : s → EuclideanSpace ℝ (Fin 1))
    (hσ : Continuous σ) (hsec : Function.LeftInverse φ σ)
    (heq : ∀ v w, φ v = φ w ↔ w = v ∨ w = -v)
    (Φ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, X))
    (hΦ : ∀ v, Φ (inclusion Metric.ball_subset_closedBall (Homeomorph.unitBall v)) = φ v) :
    ∃ (Γ : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1)))
      (φ : EuclideanSpace ℝ (Fin 1) → s),
      Finite Γ ∧ IsQuotientMap φ ∧ (∀ v w, φ v = φ w ↔ ∃ g ∈ Γ, g v = w) ∧
        ∃ Φ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, X),
          ∀ v, Φ (inclusion Metric.ball_subset_closedBall (Homeomorph.unitBall v)) = φ v := by
  let r : EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1) := Homeomorph.neg _
  have hr : r * r = 1 := Homeomorph.ext fun v => neg_neg v
  let Γ : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1)) :=
    { carrier := {1, r}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hr]
      inv_mem' := by
        rintro a (rfl | rfl)
        · simp
        · exact Or.inr (inv_eq_of_mul_eq_one_right hr) }
  refine ⟨Γ, φ, ((finite_singleton r).insert 1).to_subtype,
    IsQuotientMap.of_inverse hσ hφ hsec, fun v w => ?_, Φ, hΦ⟩
  rw [heq]
  constructor
  · rintro (h | h)
    · exact ⟨1, Or.inl rfl, h.symm⟩
    · exact ⟨r, Or.inr rfl, h.symm⟩
  · rintro ⟨g, (rfl | rfl), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Two points of `ℝ¹` have the same absolute value exactly when they are equal or opposite. -/
theorem abs_coord_eq_iff (v w : EuclideanSpace ℝ (Fin 1)) : |v 0| = |w 0| ↔ w = v ∨ w = -v := by
  constructor
  · intro h
    rcases abs_eq_abs.1 h with h | h
    · exact Or.inl (by ext i; fin_cases i; exact h.symm)
    · exact Or.inr (by ext i; fin_cases i; simp [h])
  · rintro (rfl | rfl) <;> simp

/-- The identification of `ℝⁿ` with the open unit disc commutes with the reflection. -/
theorem unitBall_neg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (Homeomorph.unitBall (-v) : EuclideanSpace ℝ (Fin n)) = -(Homeomorph.unitBall v) := by
  change (√(1 + ‖-v‖ ^ 2))⁻¹ • -v = -((√(1 + ‖v‖ ^ 2))⁻¹ • v)
  rw [norm_neg, smul_neg]

/-- In a subset of the line that contains the interval `[a, a + 1]`, the half-open interval
`[a, a + 1)` is a cell whose group is the reflection. -/
theorem exists_orbitMap_Ico {S : Set ℝ} (a : ℝ) (hS : Icc a (a + 1) ⊆ S) :
    ∃ (Γ : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 1)))
      (φ : EuclideanSpace ℝ (Fin 1) → ((↑) ⁻¹' Ico a (a + 1) : Set S)),
      Finite Γ ∧ IsQuotientMap φ ∧ (∀ v w, φ v = φ w ↔ ∃ g ∈ Γ, g v = w) ∧
        ∃ Φ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, S),
          ∀ v, Φ (inclusion Metric.ball_subset_closedBall (Homeomorph.unitBall v)) = φ v := by
  have hlt : ∀ v : EuclideanSpace ℝ (Fin 1),
      |(Homeomorph.unitBall v : EuclideanSpace ℝ (Fin 1)) 0| < 1 := fun v => by
    rw [← norm_eq_abs_coord, ← mem_ball_zero_iff]
    exact (Homeomorph.unitBall v).2
  have hmem : ∀ w : EuclideanSpace ℝ (Fin 1), a + min |w 0| 1 ∈ Icc a (a + 1) := fun w =>
    ⟨by linarith [le_min (abs_nonneg (w 0)) zero_le_one], by linarith [min_le_right (|w 0|) 1]⟩
  have hto : ∀ v : EuclideanSpace ℝ (Fin 1),
      a + min |(Homeomorph.unitBall v : EuclideanSpace ℝ (Fin 1)) 0| 1 ∈ Ico a (a + 1) :=
    fun v => ⟨(hmem _).1, by rw [min_eq_left (hlt v).le]; linarith [hlt v]⟩
  have hinv : ∀ y : ((↑) ⁻¹' Ico a (a + 1) : Set S),
      lineHomeomorph.symm ((y : S) - a) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    fun y => by
      have := y.2
      rw [mem_preimage, mem_Ico] at this
      rw [mem_ball_zero_iff, norm_eq_abs_coord, abs_lt]
      constructor <;> simp [lineHomeomorph] <;> linarith
  let Φ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1, S) :=
    ⟨fun w => ⟨a + min |(w : EuclideanSpace ℝ (Fin 1)) 0| 1, hS (hmem _)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  refine exists_orbitMap_of_even
    (fun v => ⟨Φ (inclusion Metric.ball_subset_closedBall (Homeomorph.unitBall v)), hto v⟩)
    (Continuous.subtype_mk (Φ.continuous.comp
      ((continuous_inclusion Metric.ball_subset_closedBall).comp Homeomorph.unitBall.continuous)) _)
    (fun y => Homeomorph.unitBall.symm ⟨_, hinv y⟩)
    (Homeomorph.unitBall.symm.continuous.comp
      (Continuous.subtype_mk (lineHomeomorph.symm.continuous.comp (by fun_prop)) _))
    (fun y => ?_) (fun v w => ?_) Φ fun v => rfl
  · obtain ⟨⟨y, hy⟩, h1, h2⟩ := y
    refine Subtype.ext (Subtype.ext ?_)
    simp only [Φ, ContinuousMap.coe_mk, inclusion, Homeomorph.apply_symm_apply]
    simp [lineHomeomorph, abs_of_nonneg (sub_nonneg.2 h1), min_eq_left (by linarith : y - a ≤ 1)]
  · simp only [Φ, ContinuousMap.coe_mk, Subtype.ext_iff, inclusion,
      add_right_inj, min_eq_left (hlt _).le, abs_coord_eq_iff]
    rw [← unitBall_neg]
    simp only [← Subtype.ext_iff, Homeomorph.unitBall.injective.eq_iff]

/-- The closed interval between consecutive integers is the closure of the open one. -/
theorem closure_lineCell_true (n : ℤ) :
    closure (Real.lineCell (true, n)) = Icc (n : ℝ) (n + 1) :=
  closure_Ioo (by linarith : (n : ℝ) < n + 1).ne

/-- Every cell of the line with the integers as vertices has a characteristic map. -/
theorem exists_orbitMap_lineCell : ∀ j : Bool × ℤ,
    ∃ (Γ : Subgroup (EuclideanSpace ℝ (Fin (Real.lineCellDim j)) ≃ₜ
      EuclideanSpace ℝ (Fin (Real.lineCellDim j))))
      (φ : EuclideanSpace ℝ (Fin (Real.lineCellDim j)) → Real.lineCell j),
      Finite Γ ∧ IsQuotientMap φ ∧ (∀ v w, φ v = φ w ↔ ∃ g ∈ Γ, g v = w) ∧
        ∃ Φ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Real.lineCellDim j))) 1, ℝ),
          ∀ v, Φ (inclusion Metric.ball_subset_closedBall (Homeomorph.unitBall v)) = φ v
  | (false, n) => exists_orbitMap_singleton (n : ℝ)
  | (true, n) => exists_orbitMap_Ioo (n : ℝ)

/-- Two different cells of the line with the integers as vertices are disjoint. -/
theorem pairwise_disjoint_lineCell :
    Pairwise fun j k => Disjoint (Real.lineCell j) (Real.lineCell k) := by
  intro j k hne
  rw [Set.disjoint_left]
  intro x hj hk
  refine hne ?_
  have aux : ∀ {m n : ℤ}, (n : ℝ) < m → (m : ℝ) < n + 1 → False := fun {m n} h h' => by
    have h1 : n < m := by exact_mod_cast h
    have h2 : m < n + 1 := by exact_mod_cast h'
    omega
  rcases j with ⟨_ | _, m⟩ <;> rcases k with ⟨_ | _, n⟩
  · have h : (m : ℝ) = n := by rw [← mem_singleton_iff.1 hj, mem_singleton_iff.1 hk]
    simpa using h
  · exact (aux (mem_singleton_iff.1 hj ▸ hk.1) (mem_singleton_iff.1 hj ▸ hk.2)).elim
  · exact (aux (mem_singleton_iff.1 hk ▸ hj.1) (mem_singleton_iff.1 hk ▸ hj.2)).elim
  · have h : (m : ℝ) < n + 1 := hj.1.trans hk.2
    have h' : (n : ℝ) < m + 1 := hk.1.trans hj.2
    have h1 : m < n + 1 := by exact_mod_cast h
    have h2 : n < m + 1 := by exact_mod_cast h'
    rw [show m = n by omega]

/-- Every real number lies in a cell of the line with the integers as vertices. -/
theorem exists_mem_lineCell (x : ℝ) : ∃ j, x ∈ Real.lineCell j := by
  by_cases hx : x = ⌊x⌋
  · exact ⟨(false, ⌊x⌋), hx⟩
  · exact ⟨(true, ⌊x⌋), lt_of_le_of_ne (Int.floor_le x) (Ne.symm hx), Int.lt_floor_add_one x⟩

/-- The frontier of a cell of the line with the integers as vertices consists of vertices. -/
theorem exists_dim_lt_lineCell (j : Bool × ℤ) (x : ℝ) (hx : x ∈ closure (Real.lineCell j))
    (hne : x ∉ Real.lineCell j) :
    ∃ k, Real.lineCellDim k < Real.lineCellDim j ∧ x ∈ Real.lineCell k := by
  rcases j with ⟨_ | _, n⟩
  · exact absurd (by simpa [Real.lineCell] using hx) hne
  · rw [closure_lineCell_true] at hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · exact ⟨(false, n), Nat.zero_lt_one, h.symm⟩
    · rcases eq_or_lt_of_le hx.2 with h' | h'
      · exact ⟨(false, n + 1), Nat.zero_lt_one, by simpa [Real.lineCell] using h'⟩
      · exact absurd ⟨h, h'⟩ hne

/-- The closure of a cell of the line with the integers as vertices meets finitely many. -/
theorem finite_inter_closure_lineCell (j : Bool × ℤ) :
    {k | (closure (Real.lineCell j) ∩ Real.lineCell k).Nonempty}.Finite := by
  refine ((finite_univ (α := Bool)).prod (finite_Icc (j.2 - 2) (j.2 + 2))).subset ?_
  rintro ⟨c, m⟩ ⟨x, hx, hk⟩
  refine ⟨mem_univ _, ?_⟩
  have hb : (j.2 : ℝ) ≤ x ∧ x ≤ j.2 + 1 := by
    rcases j with ⟨_ | _, n⟩
    · have h : x = n := by simpa [Real.lineCell] using hx
      constructor <;> simp [h]
    · rwa [closure_lineCell_true] at hx
  have hc : (m : ℝ) ≤ x ∧ x ≤ m + 1 := by
    cases c
    · rw [mem_singleton_iff.1 hk]; constructor <;> simp
    · exact ⟨hk.1.le, hk.2.le⟩
  constructor
  · have : ((j.2 - 2 : ℤ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  · have : (m : ℝ) ≤ ((j.2 + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- The line has the weak topology of the closed intervals between consecutive integers. -/
theorem isClosed_of_inter_closure_lineCell (A : Set ℝ)
    (hA : ∀ j, IsClosed (A ∩ closure (Real.lineCell j))) : IsClosed A := by
  have heq : A = ⋃ n : ℤ, A ∩ Icc (n : ℝ) (n + 1) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, exists_and_left, iff_self_and]
    exact fun _ => ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have hfin : LocallyFinite fun n : ℤ => A ∩ Icc (n : ℝ) (n + 1) := by
    intro x
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 2)).subset ?_⟩
    rintro n ⟨y, ⟨-, h1, h2⟩, h3, h4⟩
    have f1 := Int.floor_le x
    have f2 := Int.lt_floor_add_one x
    constructor
    · have : ((⌊x⌋ - 2 : ℤ) : ℝ) ≤ n := by push_cast; linarith
      exact_mod_cast this
    · have : (n : ℝ) ≤ ((⌊x⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  rw [heq]
  exact hfin.isClosed_iUnion fun n => closure_lineCell_true n ▸ hA (true, n)

end Topology
