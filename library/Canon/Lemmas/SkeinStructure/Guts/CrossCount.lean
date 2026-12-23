/-
The signed crossings of a path with a two-sided set, and retractions onto one of its sides.
-/
import Canon.Lemmas.SkeinStructure.Guts.CrossingParity
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.TietzeExtension

/-!
# Signed crossings with a two-sided set

Let `c : Z × ℝ → X` be an open embedding whose core `c '' (Z × {0})` is closed.  The signed number
of crossings of a path with the core is the holonomy of local primitives with integer values, the
refinement of the crossing parity.  When it vanishes on all loops of a path connected space the
core separates the space into two sides, and when moreover the core is an absolute retract the
space retracts onto either side.

## Main definitions

* `SkeinStructure.Guts.crossPrimitives`, `SkeinStructure.Guts.crossCount`.

## Main results

* `SkeinStructure.Guts.crossCount_trans`, `SkeinStructure.Guts.crossCount_eq_of_homotopic`.
* `SkeinStructure.Guts.exists_sides_of_crossCount_eq_zero`: the two sides.
* `SkeinStructure.Guts.exists_retraction_of_isClosed_cover`: the retraction onto one side.
-/

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

universe u v

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {c : Z × ℝ → X}

open scoped Classical in
/-- The upper half of a product neighbourhood, as an integer function with values zero and one. -/
def upperCount (c : Z × ℝ → X) (x : X) : ℤ :=
  if x ∈ c '' {p | 0 ≤ p.2} then 1 else 0

/-- The mark of a point of the neighbourhood tells the sign of its height. -/
theorem upperCount_apply (hc : IsOpenEmbedding c) (z : Z) (t : ℝ) :
    upperCount c (c (z, t)) = if 0 ≤ t then 1 else 0 := by
  by_cases h : 0 ≤ t <;> simp [upperCount, hc.injective.mem_set_image, h]

/-- Off the core the mark is locally constant on the neighbourhood. -/
theorem eventually_upperCount_eq (hc : IsOpenEmbedding c) {x : X} (hx : x ∈ range c)
    (hx' : x ∉ core c) : ∀ᶠ y in 𝓝 x, upperCount c y = upperCount c x := by
  filter_upwards [eventually_upperMark_eq hc hx hx'] with y hy
  simp only [upperMark, upperCount] at hy ⊢
  split_ifs at hy ⊢ <;> simp_all

/-- The integer primitives that are trivial off the core and jump by one along it. -/
def crossPrimitives (hc : IsOpenEmbedding c) (hm : IsClosed (core c)) :
    Topology.LocalPrimitives Bool X (Multiplicative ℤ) where
  U b := if b then range c else (core c)ᶜ
  g b x := Multiplicative.ofAdd (if b then upperCount c x else 0)
  isOpen_U b := by
    cases b
    exacts [hm.isOpen_compl, hc.isOpen_range]
  exists_mem_U x := by
    by_cases h : x ∈ core c
    · obtain ⟨p, -, rfl⟩ := h
      exact ⟨true, mem_range_self p⟩
    · exact ⟨false, h⟩
  eventually_eq a b x hxa hxb := by
    cases a <;> cases b
    · exact ⟨univ, univ_mem, fun y _ _ _ => rfl⟩
    · exact ⟨_, eventually_upperCount_eq hc hxb hxa, fun y hy _ _ => by simp [show _ = _ from hy]⟩
    · exact ⟨_, eventually_upperCount_eq hc hxa hxb, fun y hy _ _ => by simp [show _ = _ from hy]⟩
    · exact ⟨univ, univ_mem, fun y _ _ _ => by simp⟩

variable {hc : IsOpenEmbedding c} {hm : IsClosed (core c)} {a b d : X}

variable (hc hm) in
/-- The signed number of crossings of a path with the core. -/
def crossCount (γ : Path a b) : ℤ :=
  ((crossPrimitives hc hm).hol γ).toAdd

/-- Crossing numbers add along a concatenation. -/
theorem crossCount_trans (γ : Path a b) (γ' : Path b d) :
    crossCount hc hm (γ.trans γ') = crossCount hc hm γ + crossCount hc hm γ' :=
  congrArg Multiplicative.toAdd ((crossPrimitives hc hm).hol_trans γ γ')

/-- A reversed path has the opposite crossing number. -/
theorem crossCount_symm (γ : Path a b) : crossCount hc hm γ.symm = -crossCount hc hm γ := by
  simp [crossCount, (crossPrimitives hc hm).hol_symm γ]

/-- Homotopic paths have one crossing number. -/
theorem crossCount_eq_of_homotopic {γ γ' : Path a b} (h : γ.Homotopic γ') :
    crossCount hc hm γ = crossCount hc hm γ' :=
  congrArg Multiplicative.toAdd ((crossPrimitives hc hm).hol_eq_of_homotopic h)

/-- A path off the core has crossing number zero. -/
theorem crossCount_of_forall_notMem (γ : Path a b) (h : ∀ t, γ t ∉ core c) :
    crossCount hc hm γ = 0 := by
  rw [crossCount, (crossPrimitives hc hm).hol_eq_of_forall_mem false γ h]
  simp [crossPrimitives]

/-- A path inside the neighbourhood has the difference of the marks of its ends. -/
theorem crossCount_of_forall_mem_range (γ : Path a b) (h : ∀ t, γ t ∈ range c) :
    crossCount hc hm γ = upperCount c b - upperCount c a := by
  rw [crossCount, (crossPrimitives hc hm).hol_eq_of_forall_mem true γ h]
  simp [crossPrimitives, sub_eq_neg_add]

/-- **A core crossed zero times by every loop separates.** -/
theorem exists_sides_of_crossCount_eq_zero [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [PathConnectedSpace Z] (hc : IsOpenEmbedding c) (hm : IsClosed (core c))
    (h0 : ∀ (x : X) (γ : Path x x), crossCount hc hm γ = 0) :
    ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧ A ∩ B = core c ∧
      (∀ z t, 0 < t → c (z, t) ∈ A) ∧ ∀ z t, t < 0 → c (z, t) ∈ B := by
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  set y₀ := c (z₀, 1)
  let n : X → ℤ := fun y => crossCount hc hm (PathConnectedSpace.somePath y₀ y)
  have hn : ∀ {y} (γ : Path y₀ y), crossCount hc hm γ = n y := fun {y} γ => by
    have h := h0 _ (γ.trans (PathConnectedSpace.somePath y₀ y).symm)
    rw [crossCount_trans, crossCount_symm] at h
    exact eq_of_sub_eq_zero h
  have hloc : ∀ y ∉ core c, ∀ᶠ y' in 𝓝 y, n y' = n y := by
    intro y hy
    obtain ⟨V, ⟨hV, hVpc⟩, hVc⟩ :=
      (path_connected_basis y).mem_iff.1 (hm.isOpen_compl.mem_nhds hy)
    filter_upwards [hV] with y' hy'
    have hj := hVpc.joinedIn y (mem_of_mem_nhds hV) y' hy'
    rw [← hn ((PathConnectedSpace.somePath y₀ y).trans hj.somePath), crossCount_trans,
      crossCount_of_forall_notMem (hc := hc) hj.somePath fun t => hVc (hj.somePath_mem t), hn,
      add_zero]
  have hval : ∀ z t, n (c (z, t)) = upperCount c (c (z, t)) - 1 := by
    intro z t
    obtain ⟨ρ⟩ := PathConnectedSpace.joined (z₀, (1 : ℝ)) (z, t)
    rw [← hn (ρ.map hc.continuous),
      crossCount_of_forall_mem_range _ fun s => by simp,
      upperCount_apply hc z₀ 1, if_pos zero_le_one]
  refine ⟨core c ∪ {y | 0 ≤ n y}, core c ∪ {y | n y < 0}, ?_, ?_, ?_, ?_, fun z t ht => ?_,
    fun z t ht => ?_⟩
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_le] at hy
    filter_upwards [hloc y hy.1, hm.isOpen_compl.mem_nhds hy.1] with y' h' h''
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_le]
    exact ⟨h'', h' ▸ hy.2⟩
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt] at hy
    filter_upwards [hloc y hy.1, hm.isOpen_compl.mem_nhds hy.1] with y' h' h''
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt]
    exact ⟨h'', h' ▸ hy.2⟩
  · exact eq_univ_of_forall fun y => (le_or_gt 0 (n y)).imp Or.inr Or.inr
  · rw [← union_inter_distrib_left]
    refine union_eq_left.2 fun y ⟨h₁, h₂⟩ => ?_
    simp only [mem_ofPred_eq] at h₁ h₂
    omega
  · exact Or.inr (by simp [hval, upperCount_apply hc, ht.le])
  · exact Or.inr (by simp [hval, upperCount_apply hc, not_le.2 ht])

/-- **Retraction onto one side.**  Two closed sets covering a normal space meet in an absolute
retract; the space retracts onto the first, sending the second into the intersection. -/
theorem exists_retraction_of_isClosed_cover {X : Type u} {E : Type v} [TopologicalSpace X]
    [TopologicalSpace E] [NormalSpace X] [TietzeExtension.{u, v} E]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (e : ↥(A ∩ B) ≃ₜ E) :
    ∃ r : C(X, X), (∀ x ∈ A, r x = x) ∧ ∀ x ∈ B, r x ∈ A ∩ B := by
  classical
  obtain ⟨φ, hφ⟩ := ContinuousMap.exists_restrict_eq (hA.inter hB) ⟨e, e.continuous⟩
  have hfix : ∀ x (h : x ∈ A ∩ B), (e.symm (φ x) : X) = x := fun x h => by
    rw [show φ x = e ⟨x, h⟩ from congr($hφ ⟨x, h⟩), e.symm_apply_apply]
  refine ⟨⟨A.piecewise id fun x => (e.symm (φ x) : X), ?_⟩, fun x hx => show A.piecewise id (fun x => (e.symm (φ x) : X)) x = x from
    piecewise_eq_of_mem _ _ _ hx, ?_⟩
  · refine continuous_piecewise (fun x hx => (hfix x ⟨hA.frontier_subset hx, ?_⟩).symm) (by
      fun_prop) (Continuous.continuousOn (by fun_prop))
    rw [frontier_eq_closure_inter_closure] at hx
    exact hB.closure_subset_iff.2 (fun y hy => (hAB.symm.subset (mem_univ y)).resolve_left hy) hx.2
  · intro x hx
    show A.piecewise id (fun x => (e.symm (φ x) : X)) x ∈ A ∩ B
    by_cases hA' : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hA']
      exact ⟨hA', hx⟩
    · rw [piecewise_eq_of_notMem _ _ _ hA']
      exact (e.symm (φ x)).2

end SkeinStructure.Guts

end
