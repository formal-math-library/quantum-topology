/-
Embedded annuli and their boundary circles; the open annulus `Circle × ℝ`.
-/
import Canon.Surface.Curve
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Topology.CircleMaps
import Mathlib.Topology.UnitInterval

/-!
# Embedded annuli

Facts about maps of the closed annulus `Circle × [0, 1]` and about the level circles of the open
annulus `Circle × ℝ`, used to test the notion of curves cobounding an annulus and of primitive
diagrams.

* `Surface.Annulus.eq_of_subset`: a simple closed curve inside a simple closed curve is all of it.
* `Surface.Annulus.subset_of_subset_iUnion`: a simple closed curve inside a finite disjoint union
  of closed sets lies in one of them.
* `Surface.Annulus.isContractibleCurve_ends_iff`: the boundary circles of an embedded annulus are
  both contractible or both not.
* `Surface.Annulus.isEmbedding_straight`: the straight annulus between two levels of
  `Circle × ℝ`.
-/

open Topology Set

namespace Surface.Annulus

variable {X : Type*} [TopologicalSpace X]

/-! ### Simple closed curves inside unions of simple closed curves -/

/-- A simple closed curve has two distinct points. -/
theorem exists_ne_of_isSimpleClosedCurve {S : Set X} (hS : IsSimpleClosedCurve S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  obtain ⟨γ, hγ, rfl⟩ := hS
  exact ⟨γ 1, mem_range_self 1, γ (-1), mem_range_self (-1),
    fun h => Circle.neg_ne_self 1 (hγ.injective h).symm⟩

/-- A simple closed curve contained in a simple closed curve is the whole curve. -/
theorem eq_of_subset {S T : Set X} (hS : IsSimpleClosedCurve S)
    (hT : IsSimpleClosedCurve T) (hTS : T ⊆ S) : T = S := by
  obtain ⟨γ, hγ, rfl⟩ := hS
  obtain ⟨τ, hτ, rfl⟩ := hT
  refine Subset.antisymm hTS ?_
  let e := hγ.toHomeomorph
  let h : Circle → Circle := fun w => e.symm ⟨τ w, hTS (mem_range_self w)⟩
  have hc : Continuous h := e.symm.continuous.comp (hτ.continuous.subtype_mk _)
  have hi : Function.Injective h := by
    intro w w' hww
    have := e.symm.injective hww
    exact hτ.injective (Subtype.mk.inj this)
  rintro x ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := Circle.surjective_of_continuous_of_injective hc hi z
  refine ⟨w, ?_⟩
  have h1 : e (h w) = ⟨τ w, hTS (mem_range_self w)⟩ := e.apply_symm_apply _
  have h2 : (e (h w) : X) = γ (h w) := rfl
  rw [← hw, ← h2, h1]

/-- A simple closed curve contained in a finite union of pairwise disjoint closed sets lies in
one of them. -/
theorem subset_of_subset_iUnion {n : ℕ} {c : Fin n → Set X} (hc : ∀ i, IsClosed (c i))
    (hd : Pairwise (Function.onFun Disjoint c)) {S : Set X} (hS : IsSimpleClosedCurve S)
    (hSc : S ⊆ ⋃ i, c i) : ∃ i, S ⊆ c i := by
  have hconn : IsPreconnected S := by
    obtain ⟨γ, hγ, rfl⟩ := hS
    exact (isConnected_range hγ.continuous).isPreconnected
  obtain ⟨x, hx, -⟩ := exists_ne_of_isSimpleClosedCurve hS
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hSc hx)
  refine ⟨i, ?_⟩
  have hv : IsClosed (⋃ j ∈ {j | j ≠ i}, c j) :=
    (Set.toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => hc j
  have hcover : S ⊆ c i ∪ ⋃ j ∈ {j | j ≠ i}, c j := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hSc hy)
    by_cases hji : j = i
    · left
      exact hji ▸ hj
    · right
      exact mem_biUnion (show j ∈ {j | j ≠ i} from hji) hj
  have hdisj : S ∩ (c i ∩ ⋃ j ∈ {j | j ≠ i}, c j) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨-, hyi, hyj⟩
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hyj
    exact (Set.disjoint_left.mp (hd hj) hyj) hyi
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hconn) _ _ (hc i) hv hcover hdisj with
    h | h
  · exact h
  · exfalso
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (h hx)
    exact (Set.disjoint_left.mp (hd hj) hxj) hi

/-! ### Maps of the annulus -/

/-- The loop at height `t` of the annulus `Circle × [0, 1]`. -/
def level (t : unitInterval) : C(Circle, Circle × unitInterval) :=
  ⟨fun z => (z, t), by fun_prop⟩

/-- The loop at height `t` of the annulus is an embedding. -/
theorem isEmbedding_level (t : unitInterval) : IsEmbedding (level t) :=
  isEmbedding_prodMkLeft t

/-- The image of the loop at height `t` is the circle of points of height `t`. -/
theorem range_level (t : unitInterval) :
    range (level t) = {p : Circle × unitInterval | p.2 = t} := by
  ext ⟨z, s⟩
  simp [level, eq_comm]

/-- The two boundary loops of a continuous map of the annulus are homotopic. -/
theorem homotopic_ends (f : C(Circle × unitInterval, X)) :
    (f.comp (level 0)).Homotopic (f.comp (level 1)) := by
  refine ⟨⟨⟨fun p => f (p.2, p.1), by fun_prop⟩, ?_, ?_⟩⟩
  · intro z
    rfl
  · intro z
    rfl

/-- Every level of an embedded annulus is a simple closed curve. -/
theorem isSimpleClosedCurve_image_level {f : Circle × unitInterval → X} (hf : IsEmbedding f)
    (t : unitInterval) : IsSimpleClosedCurve (f '' {p | p.2 = t}) := by
  refine ⟨f ∘ level t, hf.comp (isEmbedding_level t), ?_⟩
  rw [range_comp, range_level]

omit [TopologicalSpace X] in
/-- Distinct levels of an injective map of the annulus are disjoint. -/
theorem disjoint_image_levels {f : Circle × unitInterval → X} (hf : Function.Injective f)
    {s t : unitInterval} (hst : s ≠ t) :
    Disjoint (f '' {p | p.2 = s}) (f '' {p | p.2 = t}) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  have := hf hqp
  subst this
  exact hst (hp.symm.trans hq)

/-- The two boundary circles of an embedded annulus are both contractible or both not. -/
theorem isContractibleCurve_ends_iff {f : Circle × unitInterval → X} (hf : IsEmbedding f) :
    IsContractibleCurve (f '' {p | p.2 = 0}) ↔ IsContractibleCurve (f '' {p | p.2 = 1}) := by
  let F : C(Circle × unitInterval, X) := ⟨f, hf.continuous⟩
  have h0 : IsEmbedding (F.comp (level 0)) := hf.comp (isEmbedding_level 0)
  have h1 : IsEmbedding (F.comp (level 1)) := hf.comp (isEmbedding_level 1)
  have r0 : range (F.comp (level 0)) = f '' {p | p.2 = 0} := by
    rw [ContinuousMap.coe_comp, range_comp, range_level]; rfl
  have r1 : range (F.comp (level 1)) = f '' {p | p.2 = 1} := by
    rw [ContinuousMap.coe_comp, range_comp, range_level]; rfl
  have hom := homotopic_ends F
  constructor
  · rintro ⟨γ, hγ, hr, hn⟩
    refine ⟨F.comp (level 1), h1, r1, ?_⟩
    have hn0 : (F.comp (level 0)).Nullhomotopic :=
      Circle.nullhomotopic_of_range_eq hγ h0 (hr.trans r0.symm) hn
    obtain ⟨c, hc⟩ := hn0
    exact ⟨c, hom.symm.trans hc⟩
  · rintro ⟨γ, hγ, hr, hn⟩
    refine ⟨F.comp (level 0), h0, r0, ?_⟩
    have hn1 : (F.comp (level 1)).Nullhomotopic :=
      Circle.nullhomotopic_of_range_eq hγ h1 (hr.trans r1.symm) hn
    obtain ⟨c, hc⟩ := hn1
    exact ⟨c, hom.trans hc⟩

/-! ### The open annulus `Circle × ℝ` -/

/-- The straight annulus between the levels `a ≠ b` of `Circle × ℝ` is embedded. -/
theorem isEmbedding_straight {a b : ℝ} (hab : a ≠ b) :
    IsEmbedding fun p : Circle × unitInterval => ((p.1, a + p.2 * (b - a)) : Circle × ℝ) := by
  have hc : Continuous fun p : Circle × unitInterval =>
      ((p.1, a + p.2 * (b - a)) : Circle × ℝ) := by
    fun_prop
  refine (hc.isClosedEmbedding ?_).isEmbedding
  rintro ⟨z, s⟩ ⟨w, t⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : (s : ℝ) * (b - a) = t * (b - a) := by linarith
  have h4 : (s : ℝ) = t := mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hab)) h3
  exact Prod.ext h1 (Subtype.ext h4)

/-- The boundary circle at height `0` of the straight annulus is the level `a`. -/
theorem image_straight_zero (a b : ℝ) :
    (fun p : Circle × unitInterval => ((p.1, a + p.2 * (b - a)) : Circle × ℝ)) '' {p | p.2 = 0} =
      {q | q.2 = a} := by
  ext ⟨z, x⟩
  constructor
  · rintro ⟨⟨w, t⟩, ht, h⟩
    simp only [mem_ofPred_eq] at ht
    simp only [Prod.mk.injEq] at h
    subst ht
    simpa using h.2.symm
  · intro h
    simp only [mem_ofPred_eq] at h
    subst h
    exact ⟨(z, 0), rfl, by simp⟩

/-- The boundary circle at height `1` of the straight annulus is the level `b`. -/
theorem image_straight_one (a b : ℝ) :
    (fun p : Circle × unitInterval => ((p.1, a + p.2 * (b - a)) : Circle × ℝ)) '' {p | p.2 = 1} =
      {q | q.2 = b} := by
  ext ⟨z, x⟩
  constructor
  · rintro ⟨⟨w, t⟩, ht, h⟩
    simp only [mem_ofPred_eq] at ht
    simp only [Prod.mk.injEq] at h
    subst ht
    simpa using h.2.symm
  · intro h
    simp only [mem_ofPred_eq] at h
    subst h
    exact ⟨(z, 1), rfl, by simp⟩

/-- Every level circle of the open annulus `Circle × ℝ` is a simple closed curve. -/
theorem isSimpleClosedCurve_level (a : ℝ) : IsSimpleClosedCurve {q : Circle × ℝ | q.2 = a} := by
  refine ⟨fun z => (z, a), isEmbedding_prodMkLeft a, ?_⟩
  ext ⟨z, x⟩
  simp [eq_comm]

/-- No level circle of the open annulus `Circle × ℝ` is contractible. -/
theorem not_isContractibleCurve_level (a : ℝ) :
    ¬ IsContractibleCurve {q : Circle × ℝ | q.2 = a} := by
  rintro ⟨γ, hγ, hr, hn⟩
  let γ₀ : C(Circle, Circle × ℝ) := ⟨fun z => (z, a), by fun_prop⟩
  have h0 : IsEmbedding γ₀ := isEmbedding_prodMkLeft a
  have r0 : range γ₀ = {q : Circle × ℝ | q.2 = a} := by
    ext ⟨z, x⟩
    simp [γ₀, eq_comm]
  have hn0 : γ₀.Nullhomotopic := Circle.nullhomotopic_of_range_eq hγ h0 (hr.trans r0.symm) hn
  exact Circle.not_nullhomotopic_of_comp_eq_id γ₀ ⟨Prod.fst, continuous_fst⟩ (fun z => rfl) hn0

/-- Distinct level circles of `Circle × ℝ` are disjoint. -/
theorem disjoint_levels {a b : ℝ} (hab : a ≠ b) :
    Disjoint {q : Circle × ℝ | q.2 = a} {q : Circle × ℝ | q.2 = b} := by
  rw [Set.disjoint_left]
  intro q hqa hqb
  exact hab (hqa.symm.trans hqb)

end Surface.Annulus
