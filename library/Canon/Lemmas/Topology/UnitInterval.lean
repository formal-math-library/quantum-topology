/-
The unit interval as a fibre: trivialisations, spaces that are not arcs, and charts of products.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# The unit interval as a fibre

Supporting facts for bundles with fibre the unit interval, stated without any notion of this
library.

## Local trivialisations

* A trivialisation over the whole base is the same thing as a global product structure
  (`IsHomeomorphicTrivialFiberBundle.exists_trivialization`,
  `Bundle.Trivialization.isHomeomorphicTrivialFiberBundle`).
* A trivialisation of a product projection `B × F → B` with fibre `F'` forces `F ≃ₜ F'`
  (`Bundle.Trivialization.nonempty_homeomorph_of_fst`).

## Spaces that are not arcs

The unit interval is not homeomorphic to a point, to the real line or to the circle.  These
facts tell an interval bundle apart from bundles with other fibres.

## A product cut in two along a partition of the base

For complementary subsets `s`, `t` of a space `X` and a fibre `F`, the disjoint union of the two
pieces `s × F` and `t × F` still maps continuously onto `X`, and each of its fibres is still a
copy of `F`.  But the two pieces are set apart, so the total space is disconnected and the map is
not locally trivial along the common frontier of `s` and `t`: the fibres alone do not make a
bundle.

## Charts of `ℝ^m × [0, 1]` in a half-space

The product of Euclidean space `ℝ^m` with the unit interval is locally a half-space of dimension
`m + 1`: near the lower end of the interval by `(y, t) ↦ (t, y)`, and near the upper end by the
same map after the flip `t ↦ 1 - t` (`unitInterval.prodLowerChart`,
`unitInterval.exists_prod_chart`).
-/

open Bundle Set Topology

/-! ### Local trivialisations -/

section Trivialization

variable {B F F' Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace F']
  [TopologicalSpace Z] {p : Z → B}

/-- A global product structure on a bundle gives a local trivialisation whose base set is the
whole base. -/
theorem IsHomeomorphicTrivialFiberBundle.exists_trivialization
    (h : IsHomeomorphicTrivialFiberBundle F p) :
    ∃ e : Trivialization F p, e.baseSet = univ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨{ toOpenPartialHomeomorph := f.toOpenPartialHomeomorph
           baseSet := univ
           open_baseSet := isOpen_univ
           source_eq := by simp
           target_eq := by simp
           proj_toFun := fun x _ => hf x }, rfl⟩

/-- A local trivialisation whose base set is the whole base is a global product structure. -/
theorem Bundle.Trivialization.isHomeomorphicTrivialFiberBundle (e : Trivialization F p)
    (h : e.baseSet = univ) : IsHomeomorphicTrivialFiberBundle F p := by
  have hs : e.source = univ := by rw [e.source_eq, h, preimage_univ]
  have ht : e.target = univ := by rw [e.target_eq, h, univ_prod_univ]
  refine ⟨e.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht, fun x => ?_⟩
  exact e.coe_fst (hs ▸ mem_univ x)

/-- A local trivialisation with fibre `F'` of the product projection `B × F → B` identifies `F`
with `F'`. -/
theorem Bundle.Trivialization.nonempty_homeomorph_of_fst
    (e : Trivialization F' (Prod.fst : B × F → B)) {b : B} (hb : b ∈ e.baseSet) :
    Nonempty (F ≃ₜ F') := by
  let g : F ≃ₜ (Prod.fst : B × F → B) ⁻¹' {b} :=
    { toFun := fun f => ⟨(b, f), rfl⟩
      invFun := fun x => x.1.2
      left_inv := fun _ => rfl
      right_inv := fun x => by
        obtain ⟨⟨b', f⟩, hx⟩ := x
        have : b' = b := hx
        subst this
        rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨g.trans (e.preimageSingletonHomeomorph hb)⟩

end Trivialization

/-! ### Spaces that are not arcs -/

section NotArc

/-- A space with at most one point is not homeomorphic to the unit interval. -/
theorem not_nonempty_homeomorph_unitInterval_of_subsingleton (X : Type*) [TopologicalSpace X]
    [Subsingleton X] : ¬ Nonempty (X ≃ₜ unitInterval) := by
  rintro ⟨f⟩
  have h := Subsingleton.elim (f.symm 0) (f.symm 1)
  have h01 : (0 : unitInterval) = 1 := f.symm.injective h
  exact zero_ne_one h01

/-- The real line is not homeomorphic to the unit interval: it is not compact. -/
theorem not_nonempty_homeomorph_real_unitInterval : ¬ Nonempty (ℝ ≃ₜ unitInterval) := by
  rintro ⟨f⟩
  have : CompactSpace ℝ := f.symm.compactSpace
  exact not_compactSpace_iff.2 inferInstance this

/-- The circle with one point removed is the continuous image of an open interval. -/
theorem Circle.compl_singleton_eq_image (c : Circle) :
    {z : Circle | z ≠ c} = (fun t : ℝ => -c * Circle.exp t) '' Ioo (-Real.pi) Real.pi := by
  ext z
  constructor
  · intro hz
    refine ⟨Complex.arg ((-c)⁻¹ * z : Circle), ⟨Complex.neg_pi_lt_arg _, ?_⟩, ?_⟩
    · refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hz ?_
      have h1 : (-c)⁻¹ * z = Circle.exp Real.pi := by
        rw [← h, Circle.exp_arg]
      have h2 : Circle.exp Real.pi = -1 := by
        apply Circle.ext
        rw [Circle.coe_exp, Complex.exp_pi_mul_I]
        simp
      rw [h2, inv_mul_eq_iff_eq_mul] at h1
      rw [h1]
      simp
    · simp only [Circle.exp_arg]
      rw [mul_inv_cancel_left]
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩ h
    have h' : -c * Circle.exp t = c := h
    have h1 : Circle.exp t = -1 := by
      have : -c * Circle.exp t = -c * -1 := by rw [h']; simp
      exact mul_left_cancel this
    have h2 : Complex.arg (Circle.exp t : Circle) = t := Circle.arg_exp ht1 ht2.le
    rw [h1] at h2
    have h3 : Complex.arg ((-1 : Circle) : ℂ) = Real.pi := by simp
    rw [h3] at h2
    exact absurd h2.symm (ne_of_lt ht2)

/-- The circle is not homeomorphic to the unit interval: removing a point never disconnects
the circle, while the interval falls apart when its midpoint is removed. -/
theorem not_nonempty_homeomorph_circle_unitInterval : ¬ Nonempty (Circle ≃ₜ unitInterval) := by
  rintro ⟨f⟩
  have hhalf : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  set c : Circle := f.symm ⟨1 / 2, hhalf⟩ with hc
  have hpre : IsPreconnected {z : Circle | z ≠ c} := by
    rw [Circle.compl_singleton_eq_image]
    have hcont : Continuous fun t : ℝ => -c * Circle.exp t := by fun_prop
    exact isPreconnected_Ioo.image _ hcont.continuousOn
  have hpre' : IsPreconnected ((fun z : Circle => ((f z : unitInterval) : ℝ)) '' {z | z ≠ c}) :=
    hpre.image _ (continuous_subtype_val.comp f.continuous).continuousOn
  have h0 : (0 : ℝ) ∈ (fun z : Circle => ((f z : unitInterval) : ℝ)) '' {z | z ≠ c} := by
    refine ⟨f.symm 0, fun h => ?_, by simp⟩
    have := congrArg (fun z => ((f z : unitInterval) : ℝ)) h
    simp [hc] at this
  have h1 : (1 : ℝ) ∈ (fun z : Circle => ((f z : unitInterval) : ℝ)) '' {z | z ≠ c} := by
    refine ⟨f.symm 1, fun h => ?_, by simp⟩
    have := congrArg (fun z => ((f z : unitInterval) : ℝ)) h
    simp [hc] at this
  obtain ⟨z, hz, hzc⟩ := hpre'.Icc_subset h0 h1 hhalf
  apply hz
  rw [hc, Homeomorph.eq_symm_apply]
  exact Subtype.ext hzc

end NotArc

/-! ### A product cut in two along a partition of the base -/

section CutProduct

variable {X F : Type*} [TopologicalSpace X] [TopologicalSpace F] {s t : Set X}

/-- The map from the cut product `s × F ⊔ t × F` to the base is continuous. -/
theorem continuous_sumElim_prod_fst :
    Continuous (Sum.elim (fun x : s × F => (x.1 : X)) (fun x : t × F => (x.1 : X))) :=
  Continuous.sumElim (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_fst)

/-- Every fibre of the cut product `s × F ⊔ t × F` over the base is a copy of `F`, when `s` and
`t` are complementary. -/
theorem nonempty_fiber_sumElim_prod_fst_homeomorph (h : IsCompl s t) (b : X) :
    Nonempty
      (Sum.elim (fun x : s × F => (x.1 : X)) (fun x : t × F => (x.1 : X)) ⁻¹' {b} ≃ₜ
        F) := by
  have hdisj : ∀ x, x ∈ s → x ∈ t → False := fun x hs ht =>
    (Set.disjoint_left.1 h.disjoint) hs ht
  have hb : b ∈ s ∨ b ∈ t := by
    have hu : s ∪ t = univ := h.sup_eq_top
    have hmem : b ∈ s ∪ t := hu ▸ mem_univ b
    exact hmem
  rcases hb with hb | hb
  · refine ⟨
      { toFun := fun x => Sum.elim Prod.snd Prod.snd x.1
        invFun := fun f => ⟨Sum.inl (⟨b, hb⟩, f), rfl⟩
        left_inv := ?_
        right_inv := fun f => rfl
        continuous_toFun := (Continuous.sumElim continuous_snd continuous_snd).comp
          continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk
          (continuous_inl.comp (continuous_const.prodMk continuous_id)) _ }⟩
    rintro ⟨(⟨c, f⟩ | ⟨c, f⟩), hx⟩
    · have hc : (c : X) = b := hx
      have hc' : c = ⟨b, hb⟩ := Subtype.ext hc
      subst hc'
      rfl
    · have hc : (c : X) = b := hx
      exact (hdisj b hb (hc ▸ c.2)).elim
  · refine ⟨
      { toFun := fun x => Sum.elim Prod.snd Prod.snd x.1
        invFun := fun f => ⟨Sum.inr (⟨b, hb⟩, f), rfl⟩
        left_inv := ?_
        right_inv := fun f => rfl
        continuous_toFun := (Continuous.sumElim continuous_snd continuous_snd).comp
          continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk
          (continuous_inr.comp (continuous_const.prodMk continuous_id)) _ }⟩
    rintro ⟨(⟨c, f⟩ | ⟨c, f⟩), hx⟩
    · have hc : (c : X) = b := hx
      exact (hdisj b (hc ▸ c.2) hb).elim
    · have hc : (c : X) = b := hx
      have hc' : c = ⟨b, hb⟩ := Subtype.ext hc
      subst hc'
      rfl

/-- A disjoint union of two nonempty spaces is not connected. -/
theorem not_connectedSpace_sum (α β : Type*) [TopologicalSpace α] [TopologicalSpace β]
    [Nonempty α] [Nonempty β] : ¬ ConnectedSpace (α ⊕ β) := by
  intro h
  have hclopen : IsClopen (Set.range (Sum.inl : α → α ⊕ β)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  rcases isClopen_iff.1 hclopen with h0 | h1
  · have : Sum.inl (Classical.arbitrary α) ∈ (∅ : Set (α ⊕ β)) := h0 ▸ mem_range_self _
    exact this
  · have : Sum.inr (Classical.arbitrary β) ∈ Set.range (Sum.inl : α → α ⊕ β) :=
      h1 ▸ mem_univ _
    obtain ⟨a, ha⟩ := this
    exact Sum.inl_ne_inr ha

end CutProduct

/-! ### Charts of `ℝ^m × [0, 1]` in a half-space -/

noncomputable section

namespace unitInterval

/-- The chart `(y, t) ↦ (t, y)` of `ℝ^m × [0, 1]`, from the part `t < 1` onto the part `x 0 < 1`
of the half-space of dimension `m + 1`. -/
def prodLowerChart (m : ℕ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m) × unitInterval)
      (EuclideanHalfSpace (m + 1)) where
  toFun q := ⟨WithLp.toLp 2 (Fin.cons (q.2 : ℝ) q.1.ofLp), by simpa using q.2.2.1⟩
  invFun x := (WithLp.toLp 2 fun i => x.1 i.succ, projIcc 0 1 zero_le_one (x.1 0))
  source := {q | (q.2 : ℝ) < 1}
  target := {x | x.1 0 < 1}
  map_source' q hq := by
    have : (q.2 : ℝ) < 1 := hq
    simpa using this
  map_target' x hx := by
    have h1 : x.1 0 < 1 := hx
    have h0 : 0 ≤ x.1 0 := x.2
    change ((projIcc 0 1 zero_le_one (x.1 0) : unitInterval) : ℝ) < 1
    rw [projIcc_of_mem zero_le_one ⟨h0, h1.le⟩]
    exact h1
  left_inv' q hq := by
    refine Prod.ext ?_ ?_
    · ext i
      simp
    · apply Subtype.ext
      simp [projIcc_of_mem zero_le_one q.2.2]
  right_inv' x hx := by
    have h1 : x.1 0 < 1 := hx
    have h0 : 0 ≤ x.1 0 := x.2
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [projIcc_of_mem zero_le_one ⟨h0, h1.le⟩]
    · simp
  open_source := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  open_target := by
    have h : Continuous fun x : EuclideanHalfSpace (m + 1) => x.1 0 := by fun_prop
    exact isOpen_lt h continuous_const
  continuousOn_toFun := by
    apply Continuous.continuousOn
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      fun_prop
  continuousOn_invFun := by
    apply Continuous.continuousOn
    have h0 : Continuous fun x : EuclideanHalfSpace (m + 1) => x.1 0 := by fun_prop
    have hs : Continuous fun x : EuclideanHalfSpace (m + 1) =>
        (WithLp.toLp 2 fun i : Fin m => x.1 i.succ : EuclideanSpace ℝ (Fin m)) := by fun_prop
    exact hs.prodMk (continuous_projIcc.comp h0)

/-- Every point of `ℝ^m × [0, 1]` lies in the domain of a chart with values in the half-space of
dimension `m + 1`. -/
theorem exists_prod_chart (m : ℕ) (q : EuclideanSpace ℝ (Fin m) × unitInterval) :
    ∃ χ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m) × unitInterval)
      (EuclideanHalfSpace (m + 1)), q ∈ χ.source := by
  by_cases hq : (q.2 : ℝ) < 1
  · exact ⟨prodLowerChart m, hq⟩
  · refine ⟨((Homeomorph.refl _).prodCongr symmHomeomorph).transOpenPartialHomeomorph
      (prodLowerChart m), ?_⟩
    have h1 : (q.2 : ℝ) = 1 := le_antisymm q.2.2.2 (not_lt.1 hq)
    change ((σ q.2 : unitInterval) : ℝ) < 1
    rw [coe_symm_eq, h1]
    norm_num

end unitInterval
