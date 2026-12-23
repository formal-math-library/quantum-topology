import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

universe u

open CategoryTheory Simplicial SimplicialCategory

namespace Canon.Models.SimplicialThickeningHoms

/-- When `j < i` there is no path from `i` to `j`, so the hom-space from `i` to `j` of the
simplicial thickening has no simplex in any degree. -/
theorem sHom_isEmpty {J : Type u} [LinearOrder J] (i j : SimplicialThickening J)
    (h : j.as < i.as) (n : SimplexCategoryᵒᵖ) : IsEmpty ((sHom i j : SSet.{u}).obj n) :=
  ⟨fun s ↦ absurd (SimplicialThickening.Path.le (J := J)
    ((show ComposableArrows (i ⟶ j) n.unop.len from s).obj 0)) (not_le.mpr h)⟩

/-- The only path from `i` to itself is the singleton `{i}`. -/
theorem path_self_subsingleton {J : Type u} [LinearOrder J] (i : J) :
    Subsingleton (SimplicialThickening.Path i i) := by
  have key : ∀ (p : SimplicialThickening.Path i i) (k : J), k ∈ p.I ↔ k = i := fun p k ↦
    ⟨fun hk ↦ le_antisymm (p.le_right k hk) (p.left_le k hk), fun hk ↦ hk ▸ p.left⟩
  exact ⟨fun p q ↦ SimplicialThickening.Path.ext (Set.ext fun k ↦ by rw [key p, key q])⟩

/-- The nerve of a category of paths with at most one path has at most one simplex in each
degree. -/
theorem sHom_subsingleton_of {J : Type u} [LinearOrder J] (i j : SimplicialThickening J)
    (h : Subsingleton (SimplicialThickening.Path i.as j.as)) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((sHom i j : SSet.{u}).obj n) :=
  ⟨fun _ _ ↦ CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim (α := i ⟶ j) _ _)
    fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩

/-- The hom-space from `i` to itself of the simplicial thickening is a point: exactly one simplex
in each degree. -/
theorem sHom_self {J : Type u} [LinearOrder J] (i : SimplicialThickening J)
    (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((sHom i i : SSet.{u}).obj n) ∧ Nonempty ((sHom i i : SSet.{u}).obj n) :=
  ⟨sHom_subsingleton_of i i (path_self_subsingleton i.as) n,
    ⟨(show ComposableArrows (i ⟶ i) n.unop.len from (Functor.const _).obj (𝟙 i))⟩⟩

/-- A simplicial set with at most one `(n + 1)`-simplex and some `n`-simplex has no
non-degenerate `(n + 1)`-simplex: the only one is a degeneracy. -/
theorem nonDegenerate_succ_eq_empty (X : SSet.{u}) (n : ℕ)
    (h : Subsingleton (X _⦋n + 1⦌)) (y : X _⦋n⦌) : X.nonDegenerate (n + 1) = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx ↦ hx (Subsingleton.elim (X.σ 0 y) x ▸
    X.σ_mem_degenerate 0 y)

/-- In the simplicial thickening of a one-element order (`C∆0`) no hom-space has a non-degenerate
`1`-simplex. -/
theorem sHom_nonDegenerate_one_of_unique (a b : SimplicialThickening (ULift.{u} (Fin 1))) :
    (sHom a b : SSet.{u}).nonDegenerate 1 = ∅ := by
  obtain rfl : a = b := by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    rw [Subsingleton.elim a b]
  obtain ⟨hs, -⟩ := sHom_self a (Opposite.op ⦋1⦌)
  obtain ⟨-, ⟨y⟩⟩ := sHom_self a (Opposite.op ⦋0⦌)
  exact nonDegenerate_succ_eq_empty _ 0 hs y

/-- The path from `0` to `3` in `[3]` through the vertices of a subset `F` of `{0, 1, 2, 3}`
containing `0` and `3`. -/
def pathThree (F : Finset (Fin 4)) (h0 : (0 : Fin 4) ∈ F) (h3 : (3 : Fin 4) ∈ F) :
    (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 4))) ⟶ ⟨⟨3⟩⟩ where
  I := {k | k.down ∈ F}
  left := h0
  right := h3
  left_le k _ := Fin.zero_le k.down
  le_right k _ := Fin.le_last k.down

/-- The `2`-simplex `{0, 3} ⊆ {0, 1, 3} ⊆ {0, 1, 2, 3}` of the hom-space from `0` to `3` of the
simplicial thickening of `[3]`. -/
def squareSimplex :
    (sHom (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 4))) ⟨⟨3⟩⟩ : SSet.{u}) _⦋2⦌ :=
  (ComposableArrows.mk₂ (X₀ := pathThree {0, 3} (by decide) (by decide))
    (X₁ := pathThree {0, 1, 3} (by decide) (by decide))
    (X₂ := pathThree Finset.univ (by decide) (by decide))
    (InducedCategory.homMk (homOfLE fun k (hk : k.down ∈ ({0, 3} : Finset (Fin 4))) ↦
      (by decide : ∀ j : Fin 4, j ∈ ({0, 3} : Finset (Fin 4)) → j ∈ ({0, 1, 3} : Finset (Fin 4)))
        k.down hk))
    (InducedCategory.homMk (homOfLE fun k _ ↦ Finset.mem_univ k.down)) :
    ComposableArrows ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 4))) ⟶ ⟨⟨3⟩⟩) 2)

/-- The set of vertices of the `j`-th path of a `2`-simplex of the hom-space from `0` to `3`. -/
def vertexSet (s : (sHom (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 4))) ⟨⟨3⟩⟩ : SSet.{u}) _⦋2⦌)
    (j : Fin 3) : Set (ULift.{u} (Fin 4)) :=
  ((show ComposableArrows ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 4))) ⟶ ⟨⟨3⟩⟩) 2
    from s).obj j).I

/-- The `2`-simplex `{0, 3} ⊆ {0, 1, 3} ⊆ {0, 1, 2, 3}` is non-degenerate: its three paths are
distinct, so it is no degeneracy `σ₀ t` or `σ₁ t`. -/
theorem squareSimplex_mem_nonDegenerate :
    squareSimplex.{u} ∈ (sHom (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 4))) ⟨⟨3⟩⟩ :
      SSet.{u}).nonDegenerate 2 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ,
    Set.mem_iUnion]
  rintro ⟨i, t, ht⟩
  fin_cases i
  · have key : vertexSet squareSimplex.{u} 0 = vertexSet squareSimplex.{u} 1 := by
      rw [← ht]; rfl
    have h1 : (⟨1⟩ : ULift.{u} (Fin 4)) ∈ vertexSet squareSimplex.{u} 0 :=
      key ▸ (show (1 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) by decide)
    exact absurd (show (1 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) from h1) (by decide)
  · have key : vertexSet squareSimplex.{u} 1 = vertexSet squareSimplex.{u} 2 := by
      rw [← ht]; rfl
    have h2 : (⟨2⟩ : ULift.{u} (Fin 4)) ∈ vertexSet squareSimplex.{u} 1 :=
      key ▸ (show (2 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) from Finset.mem_univ _)
    exact absurd (show (2 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) from h2) (by decide)

/-- A `2`-simplex of a hom-space of a simplicial thickening whose first two paths are equal is
a degeneracy `σ₀`. -/
theorem mem_range_σ_zero {J : Type u} [LinearOrder J] (a b : SimplicialThickening J)
    (s : (sHom a b : SSet.{u}) _⦋2⦌)
    (h : (show ComposableArrows (a ⟶ b) 2 from s).obj 0 =
      (show ComposableArrows (a ⟶ b) 2 from s).obj 1) :
    s ∈ Set.range ((sHom a b : SSet.{u}).σ 0) :=
  ⟨(sHom a b : SSet.{u}).δ 1 s, CategoryTheory.Functor.ext
    (fun k ↦ by fin_cases k <;> first | rfl | exact h)
    fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩

/-- A `2`-simplex of a hom-space of a simplicial thickening whose last two paths are equal is
a degeneracy `σ₁`. -/
theorem mem_range_σ_one {J : Type u} [LinearOrder J] (a b : SimplicialThickening J)
    (s : (sHom a b : SSet.{u}) _⦋2⦌)
    (h : (show ComposableArrows (a ⟶ b) 2 from s).obj 1 =
      (show ComposableArrows (a ⟶ b) 2 from s).obj 2) :
    s ∈ Set.range ((sHom a b : SSet.{u}).σ 1) :=
  ⟨(sHom a b : SSet.{u}).δ 2 s, CategoryTheory.Functor.ext
    (fun k ↦ by fin_cases k <;> first | rfl | exact h)
    fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩

/-- In the simplicial thickening of `[2]` (`C∆2`) no hom-space has a non-degenerate `2`-simplex:
the paths from `a` to `b` differ at most in the middle vertex `1`, so of three refining paths two
consecutive ones are equal. -/
theorem sHom_nonDegenerate_two_of_three (a b : SimplicialThickening (ULift.{u} (Fin 3))) :
    (sHom a b : SSet.{u}).nonDegenerate 2 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun s hs ↦ hs ?_
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  let c : ComposableArrows (a ⟶ b) 2 := s
  have h01 : (c.obj 0).I ⊆ (c.obj 1).I := leOfHom (c.map' 0 1).hom
  have h12 : (c.obj 1).I ⊆ (c.obj 2).I := leOfHom (c.map' 1 2).hom
  by_cases e : (c.obj 0).I = (c.obj 1).I
  · exact ⟨0, mem_range_σ_zero a b s (SimplicialThickening.Path.ext e)⟩
  refine ⟨1, mem_range_σ_one a b s (SimplicialThickening.Path.ext ?_)⟩
  by_contra e'
  obtain ⟨x, hx1, hx0⟩ := Set.exists_of_ssubset (h01.ssubset_of_ne e)
  obtain ⟨y, hy2, hy1⟩ := Set.exists_of_ssubset (h12.ssubset_of_ne e')
  have ha0 := (c.obj 0).left
  have hb0 := (c.obj 0).right
  have ha1 := (c.obj 1).left
  have hb1 := (c.obj 1).right
  have hax : a.as.down.val ≤ x.down.val := (c.obj 1).left_le x hx1
  have hxb : x.down.val ≤ b.as.down.val := (c.obj 1).le_right x hx1
  have hay : a.as.down.val ≤ y.down.val := (c.obj 2).left_le y hy2
  have hyb : y.down.val ≤ b.as.down.val := (c.obj 2).le_right y hy2
  have hxa : x.down.val ≠ a.as.down.val := fun h ↦ hx0 (ULift.ext _ _ (Fin.ext h) ▸ ha0)
  have hxb' : x.down.val ≠ b.as.down.val := fun h ↦ hx0 (ULift.ext _ _ (Fin.ext h) ▸ hb0)
  have hya : y.down.val ≠ a.as.down.val := fun h ↦ hy1 (ULift.ext _ _ (Fin.ext h) ▸ ha1)
  have hyb' : y.down.val ≠ b.as.down.val := fun h ↦ hy1 (ULift.ext _ _ (Fin.ext h) ▸ hb1)
  have := b.as.down.isLt
  have hxy : x = y := ULift.ext _ _ (Fin.ext (by omega))
  exact hy1 (hxy ▸ hx1)

end Canon.Models.SimplicialThickeningHoms
