/-
Coordinates that tell the sheets of a flow category apart.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Sheets
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.SetWeight

/-!
# Coordinates that tell the sheets of a flow category apart

A sheet of one step gives a number for every morphism of the flow category: zero if the sheet is
not a factor of the morphism, and otherwise a number that depends smoothly on the point of the
permutohedron and that is positive if the point is near the faces to which the objects of the sheet
belong. These numbers are additive for the composition, and they determine the sheet of a morphism.

## Main definitions

* `StatementNotions.KhovanovFlow.factorWeight lam e γ p`: the number that belongs to the sheet `e`.

## Main results

* `StatementNotions.KhovanovFlow.factorWeight_comp_right`,
  `StatementNotions.KhovanovFlow.factorWeight_comp_left`: the numbers of a composite.
* `StatementNotions.KhovanovFlow.eq_of_factorWeight`: the numbers determine the sheet.
-/

universe u

open CategoryTheory Finset Burnside
open scoped ContDiff

namespace StatementNotions.KhovanovFlow

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  {a b x x' y y' z : FlowCategory F} {lam : Fin n → ℝ}

/-- An arrow of the cube in terms of the coordinates that drop. -/
theorem nonempty_hom_of_dropped_subset {u v w : Cube n} (f : u ⟶ w) (g : v ⟶ w)
    (h : dropped v w ⊆ dropped u w) : Nonempty (u ⟶ v) := by
  refine ⟨⟨⟨fun i => ?_⟩⟩⟩
  have h₁ := f.down.down i
  have h₂ := g.down.down i
  have h₃ := @h i
  simp only [dropped, mem_filter, mem_univ, true_and] at h₃
  revert h₁ h₂ h₃
  generalize u.vertex i = a
  generalize v.vertex i = b
  generalize w.vertex i = c
  revert a b c
  decide

/-- The coordinates that drop from `v` to `w` drop from `u` to `w`, if there is an arrow from `u`
to `v`. -/
theorem dropped_subset_dropped {u v w : Cube n} (f : u ⟶ v) (g : v ⟶ w) :
    dropped v w ⊆ dropped u w :=
  subset_union_right.trans_eq (dropped_union_dropped f g)

open Classical in
/-- The number that belongs to the sheet `e` from `a` to `b`, at the point `p` over the sheet `γ`:
zero if `e` is not a factor of `γ`, and the product of the weights of the vertices of `a` and `b`
otherwise. -/
noncomputable def factorWeight (lam : Fin n → ℝ) (e : a.Sheet b) (γ : x.Sheet y) (p : Fin n → ℝ) :
    ℝ :=
  if e.IsFactor γ then setWeight lam (dropped x.vertex y.vertex) p (dropped a.vertex y.vertex) *
    setWeight lam (dropped x.vertex y.vertex) p (dropped b.vertex y.vertex) else 0

/-- The number of a factor of the first sheet vanishes at the second one. -/
theorem factorWeight_eq_zero_of_weight (e : a.Sheet b) (γ : x.Sheet y) (p : Fin n → ℝ)
    (h : ¬ (y.vertex.weight ≤ b.vertex.weight ∧ a.vertex.weight ≤ x.vertex.weight)) :
    factorWeight lam e γ p = 0 := by
  refine if_neg fun ⟨α, β, _⟩ => h ⟨?_, ?_⟩
  · exact (Nat.le_add_left _ _).trans_eq (FlowCategory.card_dropped_add_weight β.1)
  · exact (Nat.le_add_left _ _).trans_eq (FlowCategory.card_dropped_add_weight α.1)

/-- At a composite, the number of a sheet that does not begin above the object in the middle is its
number at the second morphism. -/
theorem factorWeight_comp_right (hlam : StrictMono lam) (e : a.Sheet b) (f : x ⟶ z) (h : z ⟶ y)
    (ha : a.vertex.weight ≤ z.vertex.weight) :
    factorWeight lam e (f ≫ h).1 (f ≫ h).2 = factorWeight lam e h.1 h.2 := by
  have hB := dropped_subset_dropped f.1.1 h.1.1
  have h0 := slack_comp f h
  have hp := (mem_permutohedron_iff.1 (f ≫ h).2.2).2
  have hw (c : FlowCategory F) (hc : dropped c.vertex y.vertex ⊆ dropped z.vertex y.vertex) :
      setWeight lam (dropped x.vertex y.vertex) (f ≫ h).2 (dropped c.vertex y.vertex) =
        setWeight lam (dropped z.vertex y.vertex) h.2 (dropped c.vertex y.vertex) := by
    rw [setWeight_lower hB h0 hp hc]
    exact setWeight_congr (fun i hi => if_neg (Finset.disjoint_right.1 (disjoint_dropped _ _ _) hi))
      _
  by_cases he : e.IsFactor h.1
  · obtain ⟨α, β, hαβ⟩ := id he
    have he' : e.IsFactor (f ≫ h).1 :=
      (FlowCategory.Sheet.isFactor_comp_iff_right e f.1 h.1 α.1).2 he
    have ha' := dropped_subset_dropped α.1 (e.comp β).1
    rw [factorWeight, if_pos he', factorWeight, if_pos he, hw a ha',
      hw b ((dropped_subset_dropped e.1 β.1).trans ha')]
  · rw [factorWeight, factorWeight, if_neg he]
    split_ifs with he'
    · obtain ⟨α, β, hαβ⟩ := id he'
      refine mul_eq_zero_of_left (setWeight_mixed hB h0 (hlam.strictMonoOn _) hp
        (dropped_subset_dropped α.1 (e.comp β).1) (fun hc => he ?_) fun hc => he ?_) _
      · obtain ⟨g⟩ := nonempty_hom_of_dropped_subset h.1.1 (e.comp β).1 hc
        exact (FlowCategory.Sheet.isFactor_comp_iff_right e f.1 h.1 g).1 he'
      · have h₁ := FlowCategory.card_dropped_add_weight h.1.1
        have h₂ := FlowCategory.card_dropped_add_weight (e.comp β).1
        obtain ⟨g⟩ := nonempty_hom_of_dropped_subset h.1.1 (e.comp β).1
          (eq_of_subset_of_card_le hc (by omega)).ge
        exact (FlowCategory.Sheet.isFactor_comp_iff_right e f.1 h.1 g).1 he'
    · rfl

/-- At a composite, the number of a sheet that does not end below the object in the middle is its
number at the first morphism. -/
theorem factorWeight_comp_left (hlam : StrictMono lam) (e : a.Sheet b) (f : x ⟶ z) (h : z ⟶ y)
    (hb : z.vertex.weight ≤ b.vertex.weight) :
    factorWeight lam e (f ≫ h).1 (f ≫ h).2 = factorWeight lam e f.1 f.2 := by
  have hB := dropped_subset_dropped f.1.1 h.1.1
  have h0 := slack_comp f h
  have hp := (mem_permutohedron_iff.1 (f ≫ h).2.2).2
  have hS {c : FlowCategory F} (g : c.vertex ⟶ z.vertex) :
      dropped c.vertex y.vertex \ dropped z.vertex y.vertex = dropped c.vertex z.vertex := by
    rw [← dropped_union_dropped g h.1.1, union_sdiff_right]
    exact sdiff_eq_self_of_disjoint (disjoint_dropped _ _ _)
  have hw (c : FlowCategory F) (g : c.vertex ⟶ z.vertex) :
      setWeight lam (dropped x.vertex y.vertex) (f ≫ h).2 (dropped c.vertex y.vertex) =
        setWeight lam (dropped x.vertex z.vertex) f.2 (dropped c.vertex z.vertex) := by
    rw [setWeight_upper hB h0 (hlam.strictMonoOn _) hp (dropped_subset_dropped g h.1.1), hS g,
      hS f.1.1]
    exact setWeight_congr (fun i hi => sub_eq_of_eq_add (if_pos hi)) _
  by_cases he : e.IsFactor f.1
  · obtain ⟨α, β, hαβ⟩ := id he
    have he' : e.IsFactor (f ≫ h).1 :=
      (FlowCategory.Sheet.isFactor_comp_iff_left e f.1 h.1 β.1).2 he
    rw [factorWeight, if_pos he', factorWeight, if_pos he, hw a (e.comp β).1, hw b β.1]
  · rw [factorWeight, factorWeight, if_neg he]
    split_ifs with he'
    · obtain ⟨α, β, hαβ⟩ := id he'
      refine mul_eq_zero_of_right _ (setWeight_mixed hB h0 (hlam.strictMonoOn _) hp
        (dropped_subset_dropped (α.comp e).1 β.1) (fun hc => he ?_) fun hc => he ?_)
      · have h₁ := FlowCategory.card_dropped_add_weight h.1.1
        have h₂ := FlowCategory.card_dropped_add_weight β.1
        obtain ⟨g⟩ := nonempty_hom_of_dropped_subset β.1 h.1.1
          (eq_of_subset_of_card_le hc (by omega)).ge
        exact (FlowCategory.Sheet.isFactor_comp_iff_left e f.1 h.1 g).1 he'
      · obtain ⟨g⟩ := nonempty_hom_of_dropped_subset β.1 h.1.1 hc
        exact (FlowCategory.Sheet.isFactor_comp_iff_left e f.1 h.1 g).1 he'
    · rfl

/-- **The numbers determine the sheet**: two morphisms between the same two levels with the same
numbers for all sheets of one step have the same sheet. -/
theorem eq_of_factorWeight (hlam : StrictMono lam) (f : x ⟶ y) (f' : x' ⟶ y')
    (hx : x.vertex.weight = x'.vertex.weight) (hy : y.vertex.weight = y'.vertex.weight)
    (hxy : y.vertex.weight < x.vertex.weight)
    (h : ∀ ⦃a b : FlowCategory F⦄ (e : a.Sheet b), b.vertex.weight + 1 = a.vertex.weight →
      factorWeight lam e f.1 f.2 = factorWeight lam e f'.1 f'.2) :
    (⟨x, y, f.1⟩ : Σ x y : FlowCategory F, x.Sheet y) = ⟨x', y', f'.1⟩ := by
  obtain ⟨r, hr, hpos⟩ := exists_setWeight_pos (hlam.strictMonoOn _)
    (mem_permutohedron_iff.1 f.2.2).2
  refine FlowCategory.Sheet.eq_of_isFactor f.1 f'.1 hx hy hxy hr fun a b e i hi ha hb he => ?_
  have hcard : ∀ i ≤ (dropped x.vertex y.vertex).card,
      ({c ∈ dropped x.vertex y.vertex | r c < i} : Finset (Fin n)).card = i := fun i hi => by
    refine (card_nbij r (fun c hc => mem_range.mpr (mem_filter.mp hc).2) (fun c hc d hd e => ?_)
      fun l hl => ?_).trans (card_range i)
    · exact hr.injOn (mem_filter.mp hc).1 (mem_filter.mp hd).1 e
    · obtain ⟨c, hc, rfl⟩ := hr.surjOn (mem_range.mpr ((mem_range.mp hl).trans_le hi))
      exact ⟨c, mem_filter.mpr ⟨hc, mem_range.mp hl⟩, rfl⟩
  obtain ⟨α, β, -⟩ := id he
  have h₁ := FlowCategory.card_dropped_add_weight (e.comp β).1
  have h₂ := FlowCategory.card_dropped_add_weight β.1
  rw [ha, hcard _ hi] at h₁
  rw [hb, hcard _ hi.le] at h₂
  by_contra he'
  have h₃ := h e (by omega)
  rw [factorWeight, if_pos he, factorWeight, if_neg he', ha, hb] at h₃
  exact (mul_pos (hpos _ hi) (hpos _ hi.le)).ne' h₃

section Smooth

theorem contDiffOn_factorWeight (e : a.Sheet b) (γ : x.Sheet y) : ContDiffOn ℝ ∞
    (factorWeight lam e γ) (smoothDomain lam (dropped x.vertex y.vertex)) := by
  unfold factorWeight
  split_ifs
  · exact (contDiffOn_setWeight _).mul (contDiffOn_setWeight _)
  · exact contDiffOn_const

variable (hlam : StrictMono lam) (e : a.Sheet b) (γ : x.Sheet y) {p δ : Fin n → ℝ}
  (hp : p ∈ permutohedron (dropped x.vertex y.vertex))
include hlam hp

/-- The numbers do not change to first order in a direction in which the squares of the entries of
the rows do not change to first order. -/
theorem fderiv_factorWeight_eq_zero (h : ∀ i < (dropped x.vertex y.vertex).card,
      ∀ c ∈ dropped x.vertex y.vertex,
        row (unitCoord lam (dropped x.vertex y.vertex) p) (dropped x.vertex y.vertex) i c *
          fderiv ℝ (fun p => row (unitCoord lam (dropped x.vertex y.vertex) p)
            (dropped x.vertex y.vertex) i c) p δ = 0) :
    fderiv ℝ (factorWeight lam e γ) p δ = 0 := by
  unfold factorWeight
  by_cases he : e.IsFactor γ
  · simp only [if_pos he]
    obtain ⟨α, β, -⟩ := id he
    have hp' := (mem_permutohedron_iff.1 hp).2
    have h₁ (c : FlowCategory F) (hc : dropped c.vertex y.vertex ⊆ dropped x.vertex y.vertex) :=
      fderiv_setWeight_eq_zero (hlam.strictMonoOn _) hp' hc h
    have h₂ (U : Finset (Fin n)) :=
      (contDiffAt_setWeight (hlam.strictMonoOn _) hp' U).differentiableAt
      (by simp)
    rw [fderiv_fun_mul (h₂ _) (h₂ _)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      h₁ a (dropped_subset_dropped α.1 (e.comp β).1),
      h₁ b (dropped_subset_dropped (α.comp e).1 β.1), mul_zero, add_zero]
  · simp only [if_neg he, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply]

end Smooth

end StatementNotions.KhovanovFlow
