/-
The collapse of the space of a triangulation to a flag of one tetrahedron modulo its boundary.
-/
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.DualSurface

/-!
# The collapse to a flag

The space of a triangulation without its vertices is mapped to one triangle of the barycentric
subdivision modulo its boundary.  The map collapses the boundary of this triangle and nothing else
of it, and sends the other triangles of the dual surfaces to the boundary.

## Main definitions

* `TriangulatedSpace.CollapsedTriangle`, `TriangulatedSpace.collapse`: the standard triangle modulo
  its boundary.
* `TriangulatedSpace.flagCollapse`: the map.

## Main results

* `TriangulatedSpace.flagCollapse_comp_flagSimplex`: on the triangle itself.
* `TriangulatedSpace.eq_of_collapse_mem_range`: on the others.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Finsupp QuantumTeichmuller Set SingularSubdivision Topology
  TuraevViro

namespace StatementNotions.TriangulatedSpace

/-- A point of the plane of the standard triangle scaled by the product of its coordinates: the
boundary of the triangle is collapsed to the origin. -/
def scaled (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (u 0 * u 1 * u 2) • u

/-- The standard triangle modulo its boundary. -/
def CollapsedTriangle : Type :=
  {y : Fin 3 → ℝ // ∃ u : Splx 2, scaled u = y}

instance : TopologicalSpace CollapsedTriangle :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance : T2Space CollapsedTriangle :=
  inferInstanceAs (T2Space (Subtype _))

theorem continuous_scaled : Continuous scaled := by
  unfold scaled
  fun_prop

/-- The collapse of the boundary of the triangle. -/
def collapse : C(Splx 2, CollapsedTriangle) where
  toFun u := ⟨scaled u, u, rfl⟩
  continuous_toFun := (continuous_scaled.comp continuous_subtype_val).subtype_mk _

theorem collapse_surjective : Function.Surjective collapse := by
  rintro ⟨_, u, rfl⟩
  exact ⟨u, rfl⟩

theorem eq_of_collapse_eq {u v : Splx 2} (h : collapse u = collapse v) :
    u = v ∨ ((∃ i, u i = 0) ∧ ∃ i, v i = 0) := by
  have h' : scaled u = scaled v := congrArg Subtype.val h
  have hu : ∀ u : Splx 2, ∑ i, scaled u i = u 0 * u 1 * u 2 := fun u => by
    simp only [scaled, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [stdSimplex.sum_eq_one, mul_one]
  have h0 : u 0 * u 1 * u 2 = v 0 * v 1 * v 2 := by rw [← hu, ← hu, h']
  have hz : ∀ u : Splx 2, u 0 * u 1 * u 2 = 0 → ∃ i, u i = 0 := fun u h => by
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      exacts [⟨0, h⟩, ⟨1, h⟩]
    · exact ⟨2, h⟩
  by_cases hp : u 0 * u 1 * u 2 = 0
  · exact Or.inr ⟨hz u hp, hz v (h0 ▸ hp)⟩
  · refine Or.inl (Subtype.ext (funext fun i => ?_))
    have := congrFun h' i
    simp only [scaled, Pi.smul_apply, smul_eq_mul, ← h0] at this
    exact mul_left_cancel₀ hp this

/-- Three numbers that are the coordinates in the flag for the points of the flag. -/
def flagCoord (i : Fin 4) (k : Fin 3) (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![2 * max (min (x (i.succAbove (k.succAbove 0))) (x (i.succAbove (k.succAbove 1))) -
      x (i.succAbove k)) 0, 3 * max (x (i.succAbove k) - x i) 0, 4 * x i]

theorem continuous_flagCoord (i : Fin 4) (k : Fin 3) : Continuous (flagCoord i k) := by
  unfold flagCoord
  refine continuous_pi fun j => ?_
  fin_cases j <;> simp <;> fun_prop

theorem flagCoord_flag (i : Fin 4) (k : Fin 3) (s : Splx 2) : flagCoord i k (flag i k s) = s := by
  have h0 := stdSimplex.zero_le s 0
  have h1 := stdSimplex.zero_le s 1
  funext j
  fin_cases j
  · show 2 * max (min (flag i k s _) (flag i k s _) - flag i k s _) 0 = s 0
    rw [flag_apply_succAbove_succAbove, flag_apply_succAbove_succAbove, min_self,
      flag_apply_succAbove, max_eq_left (by linarith)]
    ring
  · show 3 * max (flag i k s _ - flag i k s _) 0 = s 1
    rw [flag_apply_succAbove, flag_apply_self, max_eq_left (by linarith)]
    ring
  · show 4 * flag i k s i = s 2
    rw [flag_apply_self]
    ring

/-- Off the vertices the three numbers are not negative and do not all vanish. -/
theorem flagCoord_nonneg_and_sum_pos (i : Fin 4) (k : Fin 3) {x : Splx 3} (hx : ∀ a, x a ≠ 1) :
    (∀ j, 0 ≤ flagCoord i k x j) ∧ 0 < ∑ j, flagCoord i k x j := by
  have hx0 := stdSimplex.zero_le x
  have h : ∀ j, 0 ≤ flagCoord i k x j := fun j => by
    fin_cases j
    · exact mul_nonneg zero_le_two (le_max_right _ _)
    · exact mul_nonneg zero_le_three (le_max_right _ _)
    · exact mul_nonneg zero_le_four (hx0 i)
  refine ⟨h, (Finset.sum_nonneg fun j _ => h j).lt_of_ne' fun h0 => ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => h j] at h0
  have hs := stdSimplex.sum_eq_one x
  rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ k, Fin.sum_univ_two] at hs
  have h2 : 4 * x i = 0 := h0 2 (Finset.mem_univ _)
  have h1 : 3 * max (x (i.succAbove k) - x i) 0 = 0 := h0 1 (Finset.mem_univ _)
  have h3 : 2 * max (min (x (i.succAbove (k.succAbove 0))) (x (i.succAbove (k.succAbove 1))) -
      x (i.succAbove k)) 0 = 0 := h0 0 (Finset.mem_univ _)
  have hk := le_max_left (x (i.succAbove k) - x i) 0
  have hm := le_max_left (min (x (i.succAbove (k.succAbove 0)))
    (x (i.succAbove (k.succAbove 1))) - x (i.succAbove k)) 0
  have hk0 := hx0 (i.succAbove k)
  rcases min_choice (x (i.succAbove (k.succAbove 0))) (x (i.succAbove (k.succAbove 1))) with e | e
  · exact hx (i.succAbove (k.succAbove 1)) (by
      linarith [hx0 (i.succAbove (k.succAbove 0))])
  · exact hx (i.succAbove (k.succAbove 0)) (by
      linarith [hx0 (i.succAbove (k.succAbove 1))])

variable {X : OrderedTriangulation}

open Classical in
/-- The value of the collapse at a point of a tetrahedron. -/
def flagValue (t : X.Tet) (i : Fin 4) (k : Fin 3) (p : Σ _ : X.Tet, stdSimplex ℝ (Fin 4)) :
    Fin 3 → ℝ :=
  if p.1 = t then scaled ((∑ j, flagCoord i k p.2 j)⁻¹ • flagCoord i k p.2) else 0

/-- The collapse is constant on the sides of the tetrahedra. -/
theorem flagValue_eq_zero (t : X.Tet) (i : Fin 4) (k : Fin 3)
    {p : Σ _ : X.Tet, stdSimplex ℝ (Fin 4)} {a : Fin 4} (ha : p.2 a = 0) :
    flagValue t i k p = 0 := by
  have hx := stdSimplex.zero_le p.2
  have h : ∃ j, flagCoord i k p.2 j = 0 := by
    rcases eq_or_exists_eq i k a with rfl | rfl | ⟨j, rfl⟩
    · exact ⟨2, (congrArg (4 * ·) ha).trans (mul_zero _)⟩
    · exact ⟨1, (congrArg (3 * ·) (max_eq_right (by linarith [hx i]))).trans (mul_zero _)⟩
    · refine ⟨0, (congrArg (2 * ·) (max_eq_right ?_)).trans (mul_zero _)⟩
      have : min (p.2 (i.succAbove (k.succAbove 0))) (p.2 (i.succAbove (k.succAbove 1))) ≤ 0 := by
        fin_cases j
        · exact (min_le_left _ _).trans ha.le
        · exact (min_le_right _ _).trans ha.le
      exact (sub_le_self _ (hx _)).trans this
  obtain ⟨j, hj⟩ := h
  rw [flagValue]
  split_ifs
  · have : ∏ l, ((∑ j, flagCoord i k p.2 j)⁻¹ • flagCoord i k p.2) l = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Pi.smul_apply, hj, smul_zero])
    rw [Fin.prod_univ_three] at this
    rw [scaled, this, zero_smul]
  · rfl

/-- The collapse as a map to the space of three coordinates. -/
def flagMap (t : X.Tet) (i : Fin 4) (k : Fin 3) : TriangulatedSpace X → Fin 3 → ℝ :=
  Quot.lift (flagValue t i k) fun _ _ ⟨_, _, h, h', _⟩ =>
    (flagValue_eq_zero t i k h).trans (flagValue_eq_zero t i k h').symm

theorem exists_scaled_eq_flagMap (t : X.Tet) (i : Fin 4) (k : Fin 3) (y : ↥(vertices X)ᶜ) :
    ∃ u : Splx 2, scaled u = flagMap t i k y := by
  obtain ⟨⟨⟨t', x⟩⟩, hy⟩ := y
  have hx : ∀ a, x a ≠ 1 := fun a ha => hy (toSpace_mem_vertices_iff.2 ⟨a, ha⟩)
  obtain ⟨h0, hpos⟩ := flagCoord_nonneg_and_sum_pos i k hx
  show ∃ u : Splx 2, scaled u = flagValue t i k ⟨t', x⟩
  rw [flagValue]
  split_ifs
  · exact ⟨⟨_, fun j => mul_nonneg (inv_nonneg.2 hpos.le) (h0 j), by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hpos.ne'⟩, rfl⟩
  · refine ⟨stdSimplex.vertex 0, ?_⟩
    simp [scaled]

theorem isQuotientMap_toSpace :
    IsQuotientMap fun p : Σ _ : X.Tet, stdSimplex ℝ (Fin 4) => toSpace p.1 p.2 :=
  isQuotientMap_quot_mk

theorem isOpen_compl_vertices : IsOpen (vertices X)ᶜ := by
  refine isQuotientMap_toSpace.isOpen_preimage.1 ?_
  have : (fun p : Σ _ : X.Tet, stdSimplex ℝ (Fin 4) => toSpace p.1 p.2) ⁻¹' (vertices X)ᶜ =
      ⋂ a : Fin 4, {p | p.2 a ≠ 1} := by
    ext ⟨t, x⟩
    rw [mem_iInter]
    exact (not_congr toSpace_mem_vertices_iff).trans not_exists
  rw [this]
  exact isOpen_iInter_of_finite fun a => isOpen_ne_fun
    (continuous_sigma fun _ => (continuous_apply a).comp continuous_subtype_val) continuous_const

theorem continuous_flagMap (t : X.Tet) (i : Fin 4) (k : Fin 3) :
    Continuous fun y : ↥(vertices X)ᶜ => flagMap t i k y := by
  refine (isQuotientMap_toSpace.restrictPreimage_isOpen isOpen_compl_vertices).continuous_iff.2 ?_
  refine continuous_iff_continuousAt.2 fun ⟨⟨t', x⟩, hx⟩ => ?_
  refine ContinuousAt.comp (g := flagValue t i k) (f := Subtype.val) ?_ continuousAt_subtype_val
  have hx : ∀ a, x a ≠ 1 := fun a ha => hx (toSpace_mem_vertices_iff.2 ⟨a, ha⟩)
  have hpos := (flagCoord_nonneg_and_sum_pos i k hx).2
  rw [ContinuousAt, Sigma.nhds_mk, Filter.tendsto_map'_iff]
  by_cases h : t' = t
  · have hc : Continuous fun x : Splx 3 => flagCoord i k x :=
      (continuous_flagCoord i k).comp continuous_subtype_val
    have : flagValue t i k ∘ Sigma.mk t' = fun x : Splx 3 =>
        scaled ((∑ j, flagCoord i k x j)⁻¹ • flagCoord i k x) := funext fun x => if_pos h
    rw [this, show flagValue t i k ⟨t', x⟩ = _ from congrFun this x]
    refine ContinuousAt.tendsto (f := fun x : Splx 3 =>
      scaled ((∑ j, flagCoord i k x j)⁻¹ • flagCoord i k x)) ?_
    have hs : Continuous fun x : Splx 3 => ∑ j, flagCoord i k x j :=
      continuous_finsetSum _ fun j _ => (continuous_apply j).comp hc
    exact continuous_scaled.continuousAt.comp
      ((hs.continuousAt.inv₀ hpos.ne').smul hc.continuousAt)
  · have : flagValue t i k ∘ Sigma.mk t' = fun _ => 0 := funext fun x => if_neg h
    rw [this, show flagValue t i k ⟨t', x⟩ = 0 from congrFun this x]
    exact tendsto_const_nhds

/-- **The collapse to a flag.**  The space without the vertices is mapped to the triangle modulo its
boundary. -/
def flagCollapse (t : X.Tet) (i : Fin 4) (k : Fin 3) : C(↥(vertices X)ᶜ, CollapsedTriangle) where
  toFun y := ⟨flagMap t i k y, exists_scaled_eq_flagMap t i k y⟩
  continuous_toFun := (continuous_flagMap t i k).subtype_mk _

/-- The flag itself is mapped by the collapse of its boundary. -/
theorem flagCollapse_comp_flagSimplex (t : X.Tet) (i : Fin 4) (k : Fin 3) :
    (flagCollapse t i k).comp (flagSimplex t i k) = collapse :=
  ContinuousMap.ext fun s => Subtype.ext <| by
    show flagValue t i k ⟨t, flag i k s⟩ = scaled s
    rw [flagValue, if_pos rfl, flagCoord_flag, stdSimplex.sum_eq_one, inv_one, one_smul]

/-- The other flags miss the interior of the triangle. -/
theorem eq_of_collapse_mem_range {t t' : X.Tet} {i i' : Fin 4} {k k' : Fin 3} {q : Splx 2}
    (hq : ∀ j, 0 < q j)
    (h : collapse q ∈ range ((flagCollapse t i k).comp (flagSimplex t' i' k'))) :
    t' = t ∧ i' = i ∧ k' = k := by
  obtain ⟨s, hs⟩ := h
  have hs : flagValue t i k ⟨t', flag i' k' s⟩ = scaled q := congrArg Subtype.val hs
  have hq0 : scaled q ≠ 0 := fun h0 =>
    (mul_pos (mul_pos (mul_pos (hq 0) (hq 1)) (hq 2)) (hq 0)).ne' (congrFun h0 0)
  by_cases ht : t' = t
  swap
  · exact absurd (hs.symm.trans (if_neg ht)) hq0
  rw [flagValue, if_pos ht] at hs
  set x := flag i' k' s with hx
  have hc : ∀ j, flagCoord i k x j ≠ 0 := fun j hj => hq0 <| hs.symm.trans <| by
    have : ∏ l, ((∑ j, flagCoord i k x j)⁻¹ • flagCoord i k x) l = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Pi.smul_apply, hj, smul_zero])
    rw [Fin.prod_univ_three] at this
    rw [scaled, this, zero_smul]
  -- the coordinates of the point are in the order of the flag
  have h1 : x i < x (i.succAbove k) := lt_of_not_ge fun h => hc 1 <|
    (congrArg (3 * ·) (max_eq_right (sub_nonpos.2 h))).trans (mul_zero _)
  have h0 : x (i.succAbove k) <
      min (x (i.succAbove (k.succAbove 0))) (x (i.succAbove (k.succAbove 1))) :=
    lt_of_not_ge fun h => hc 0 <|
      (congrArg (2 * ·) (max_eq_right (sub_nonpos.2 h))).trans (mul_zero _)
  have h0' : ∀ j : Fin 2, x (i.succAbove k) < x (i.succAbove (k.succAbove j)) := by
    refine Fin.forall_fin_two.2 (lt_min_iff.1 h0)
  have hs0 := stdSimplex.zero_le s
  have hi : i' = i := by
    have hle : ∀ a, x i' ≤ x a := fun a => by
      rw [hx, flag_apply_self]
      rcases eq_or_exists_eq i' k' a with rfl | rfl | ⟨j, rfl⟩
      · rw [flag_apply_self]
      · rw [flag_apply_succAbove]
        linarith [hs0 1]
      · rw [flag_apply_succAbove_succAbove]
        linarith [hs0 0, hs0 1]
    rcases eq_or_exists_eq i k i' with h | h | ⟨j, h⟩
    · exact h
    · exact absurd (hle i) (not_le.2 (h ▸ h1))
    · exact absurd (hle i) (not_le.2 (h ▸ h1.trans (h0' j)))
  subst hi
  refine ⟨ht, rfl, ?_⟩
  rcases Fin.eq_self_or_eq_succAbove k k' with h | ⟨j, h⟩
  · exact h
  · have hle : x (i'.succAbove k') ≤ x (i'.succAbove k) := by
      rw [hx, flag_apply_succAbove]
      rcases Fin.eq_self_or_eq_succAbove k' k with e | ⟨l, e⟩
      · rw [e, flag_apply_succAbove]
      · rw [e, flag_apply_succAbove_succAbove]
        linarith [hs0 0]
    exact absurd hle (not_le.2 (h ▸ h0' j))

end StatementNotions.TriangulatedSpace
