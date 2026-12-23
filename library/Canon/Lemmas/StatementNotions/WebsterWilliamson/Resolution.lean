import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Resolutions in a triangulated category

Let `Q` be a class of objects of a triangulated category that is stable under shifts. A sequence
`⋯ → P 2 → P 1 → P 0 → U` of morphisms between objects of `Q` and an object `U` that the functors
`Hom(T, -)`, for `T` in `Q`, turn into exact sequences comes from a tower of distinguished
triangles `N (j + 1) → P j → N j → (N (j + 1))⟦1⟧` with `N 0 = U`: the map `P (j + 1) → P j` is
the composite of `P (j + 1) → N (j + 1)` and `N (j + 1) → P j`. If `U` has no nonzero map to an
object that receives no nonzero map from `Q`, and the sequence ends, then so does the tower.
-/

open CategoryTheory Limits Pretriangulated

namespace StatementNotions.WebsterWilliamson

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A tower of distinguished triangles over a sequence of morphisms `d j : P (j + 1) ⟶ P j`. -/
structure TriangleTower {P : ℕ → C} (d : ∀ j, P (j + 1) ⟶ P j) where
  /-- The objects of the tower. -/
  N : ℕ → C
  /-- The maps from the objects of the tower. -/
  incl : ∀ j, N (j + 1) ⟶ P j
  /-- The maps to the objects of the tower. -/
  proj : ∀ j, P j ⟶ N j
  /-- The boundary maps. -/
  bound : ∀ j, N j ⟶ (N (j + 1))⟦(1 : ℤ)⟧
  distinguished : ∀ j, Triangle.mk (incl j) (proj j) (bound j) ∈ distTriang C
  proj_incl : ∀ j, proj (j + 1) ≫ incl j = d j

namespace TriangleTower

variable {P : ℕ → C} {d : ∀ j, P (j + 1) ⟶ P j} {Q : ObjectProperty C}

variable (d Q) in
/-- A map to a term of the sequence whose image, for the functors `Hom(T, -)` with `T` in `Q`, is
that of the next term. -/
structure Stage (j : ℕ) where
  /-- The source of the map. -/
  N : C
  /-- The map. -/
  incl : N ⟶ P j
  eq_zero : ∀ ⦃T⦄, Q T → ∀ y : T ⟶ N, y ≫ incl = 0 → y = 0
  exists_comp_incl : ∀ ⦃T⦄, Q T → ∀ f : T ⟶ P (j + 1), ∃ y : T ⟶ N, y ≫ incl = f ≫ d j
  exists_comp_d : ∀ ⦃T⦄, Q T → ∀ y : T ⟶ N, ∃ f : T ⟶ P (j + 1), f ≫ d j = y ≫ incl

variable [Q.IsStableUnderShift ℤ]

/-- The fibre of a map out of a term of the sequence that continues the sequence exactly. -/
theorem exists_stage {j : ℕ} {M : C} (p : P j ⟶ M) (hp : ∀ ⦃T⦄, Q T → ∀ y : T ⟶ M, ∃ f, f ≫ p = y)
    (hd : d j ≫ p = 0)
    (hf : ∀ ⦃T⦄, Q T → ∀ f : T ⟶ P j, f ≫ p = 0 → ∃ g : T ⟶ P (j + 1), g ≫ d j = f) :
    ∃ (S : Stage d Q j) (b : M ⟶ S.N⟦(1 : ℤ)⟧), Triangle.mk S.incl p b ∈ distTriang C := by
  obtain ⟨N, i, b, hT⟩ := distinguished_cocone_triangle₁ p
  have hi : i ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
  refine ⟨⟨N, i, fun T hT' y hy => ?_, fun T _ f => ?_, fun T hT' y => ?_⟩, b, hT⟩
  · have h1 : y⟦(1 : ℤ)⟧' ≫ i⟦(1 : ℤ)⟧' = 0 := by rw [← Functor.map_comp, hy, Functor.map_zero]
    obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₁ _ hT _ h1
    obtain ⟨f, rfl⟩ := hp (Q.le_shift 1 _ hT') w
    have h2 : y⟦(1 : ℤ)⟧' = 0 := hw.trans ((Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) (comp_distTriang_mor_zero₂₃ _ hT)).trans comp_zero))
    exact (shiftFunctor C (1 : ℤ)).map_injective (h2.trans (Functor.map_zero _ _ _).symm)
  · obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ hT (f ≫ d j)
      ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hd).trans comp_zero))
    exact ⟨y, hy.symm⟩
  · exact hf hT' _ (by rw [Category.assoc, hi, comp_zero])

variable (hP : ∀ j, Q (P j)) (hdd : ∀ j, d (j + 1) ≫ d j = 0)
  (hex : ∀ j ⦃T⦄, Q T → ∀ f : T ⟶ P (j + 1), f ≫ d j = 0 → ∃ g : T ⟶ P (j + 2), g ≫ d (j + 1) = f)

include hP hdd hex

theorem exists_next {j : ℕ} (S : Stage d Q j) :
    ∃ (p : P (j + 1) ⟶ S.N) (S' : Stage d Q (j + 1)) (b : S.N ⟶ S'.N⟦(1 : ℤ)⟧),
      (∀ ⦃T⦄, Q T → ∀ y : T ⟶ S.N, ∃ f, f ≫ p = y) ∧ p ≫ S.incl = d j ∧
        Triangle.mk S'.incl p b ∈ distTriang C := by
  obtain ⟨p, hp⟩ := S.exists_comp_incl (hP (j + 1)) (𝟙 _)
  rw [Category.id_comp] at hp
  have h1 : ∀ ⦃T⦄, Q T → ∀ y : T ⟶ S.N, ∃ f, f ≫ p = y := fun T hT y => by
    obtain ⟨f, hf⟩ := S.exists_comp_d hT y
    refine ⟨f, sub_eq_zero.mp (S.eq_zero hT _ ?_)⟩
    rw [Preadditive.sub_comp, Category.assoc, hp, hf, sub_self]
  obtain ⟨S', b, h⟩ := exists_stage p h1
    (S.eq_zero (hP _) _ (by rw [Category.assoc, hp, hdd]))
    fun T hT f hf => hex j hT f (by rw [← hp, ← Category.assoc, hf, zero_comp])
  exact ⟨p, S', b, h1, hp, h⟩

/-- A resolution of an object comes from a tower of distinguished triangles. If the object has no
nonzero map to an object that receives none from `Q`, then the tower ends where the resolution
ends. -/
theorem exists_of_resolution {U : C} (u : P 0 ⟶ U)
    (hu : ∀ ⦃T⦄, Q T → ∀ y : T ⟶ U, ∃ f, f ≫ u = y) (hdu : d 0 ≫ u = 0)
    (hex₀ : ∀ ⦃T⦄, Q T → ∀ f : T ⟶ P 0, f ≫ u = 0 → ∃ g : T ⟶ P 1, g ≫ d 0 = f)
    (hU : Q.rightOrthogonal.leftOrthogonal U) :
    ∃ (T : TriangleTower d) (e : T.N 0 ≅ U), T.proj 0 ≫ e.hom = u ∧
      ∀ j, IsZero (P j) → IsZero (T.N j) := by
  obtain ⟨S₀, b₀, h₀⟩ := exists_stage (Q := Q) (d := d) u hu hdu hex₀
  choose p S b hS hp hb using fun (j : ℕ) (S : Stage d Q j) => exists_next hP hdd hex S
  let s (j : ℕ) : Stage d Q j := Nat.rec S₀ (fun j => S j) j
  let T : TriangleTower d :=
    { N := fun j => j.casesOn U fun j => (s j).N
      incl := fun j => (s j).incl
      proj := fun j => j.casesOn u fun j => p j (s j)
      bound := fun j => j.casesOn b₀ fun j => b j (s j)
      distinguished := fun j => j.casesOn h₀ fun j => hb j (s j)
      proj_incl := fun j => hp j (s j) }
  have hT (j : ℕ) : Q.rightOrthogonal.leftOrthogonal (T.N j) := by
    induction j with
    | zero => exact hU
    | succ j ih =>
      exact Q.rightOrthogonal.leftOrthogonal.ext_of_isTriangulatedClosed₁ _ (T.distinguished j)
        (fun Y f hY => hY f (hP j)) ih
  have hs (j : ℕ) : ∀ ⦃Y⦄, Q Y → ∀ f : Y ⟶ T.N j, ∃ g, g ≫ T.proj j = f := by
    cases j with
    | zero => exact hu
    | succ j => exact hS j (s j)
  refine ⟨T, Iso.refl _, Category.comp_id _, fun j hj => (IsZero.iff_id_eq_zero _).2 ?_⟩
  refine hT j (𝟙 _) fun Y f hY => ?_
  obtain ⟨g, rfl⟩ := hs j hY f
  rw [hj.eq_of_tgt g 0, zero_comp]

end TriangleTower

end StatementNotions.WebsterWilliamson
