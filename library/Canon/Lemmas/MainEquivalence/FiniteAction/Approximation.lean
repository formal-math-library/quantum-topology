import Canon.Lemmas.MainEquivalence.FiniteAction.Induction
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.CategoryTheory.Triangulated.Triangulated

/-!
# Approximation by pullbacks along a closed map

Let `F ⊣ G` be pullback and pushforward along a closed map and `P` a class of connective objects of
the target that is closed under tensor products and contains the ideal sheaf. The fibre of
`F (G N) ⟶ N` is `K⟦1⟧` with `G K` in `P` if `G N` is in `P`. So such an `N` is built from pullbacks
of objects of `P`, up to an object in arbitrarily low degrees.

## Main result

* `SatakeTheory.MainEquivalence.exists_triangle_of_adjunction`
-/

universe v u v' u'

open CategoryTheory Limits Pretriangulated MonoidalCategory ZeroObject Triangulated

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ M : C, (tensorLeft M).CommShift ℤ] [∀ M : C, (tensorLeft M).IsTriangulated]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {F : C ⥤ D} [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated] {G : D ⥤ C} (adj : F ⊣ G)
  {Q : C} {q : G.obj (F.obj (𝟙_ C)) ⟶ Q⟦(1 : ℤ)⟧} {δ : Q⟦(1 : ℤ)⟧ ⟶ (𝟙_ C)⟦(1 : ℤ)⟧}
  (h : Triangle.mk (adj.unit.app (𝟙_ C)) q δ ∈ distTriang C)

include h

/-- **Approximation along a closed map**: an object whose pushforward is in `P` is an extension of
an object in degrees at most `-n` by one built from pullbacks of objects of `P`. -/
theorem SatakeTheory.MainEquivalence.exists_triangle_of_adjunction {P : ObjectProperty C}
    [P.IsClosedUnderIsomorphisms] (hP : ∀ A B, P A → P B → P (A ⊗ B)) (hQ : P Q)
    (hproj : ∀ A, IsIso (adj.projectionMap A (F.obj (𝟙_ C)))) (t : TStructure D)
    (h₀ : ∀ N, P (G.obj N) → t.IsLE N 0) (R : ObjectProperty D) [R.IsTriangulated]
    [R.IsClosedUnderIsomorphisms] (hR : ∀ A, P A → R (F.obj A)) (n : ℕ) {N : D}
    (hN : P (G.obj N)) :
    ∃ (A B : D) (f : A ⟶ N) (g : N ⟶ B) (γ : B ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g γ ∈ distTriang D ∧ R A ∧ t.IsLE B (-n) := by
  induction n generalizing N with
  | zero =>
    refine ⟨0, N, 0, 𝟙 N, 0, contractible_distinguished₁ N, R.prop_of_isZero (isZero_zero D), ?_⟩
    simpa using h₀ N hN
  | succ n ih =>
    have := hproj (G.obj N)
    obtain ⟨K, f, δ', hK, ⟨i⟩⟩ := adj.exists_triangle_counit h N
    obtain ⟨A', B', a, b, γ, hT, hA, hB⟩ := ih (P.prop_of_iso i.symm (hP _ _ hN hQ))
    let e : K⟦(1 : ℤ)⟧ ≅ K⟦(-1 : ℤ)⟧⟦(2 : ℤ)⟧ := (shiftFunctorAdd' D (-1) 2 1 (by norm_num)).app K
    have h₁ : Triangle.mk (adj.counit.app N) (δ' ≫ e.hom) (e.inv ≫ (-f⟦(1 : ℤ)⟧' )) ∈
        distTriang D := by
      refine isomorphic_distinguished _ (rot_of_distTriang _ hK) _
        (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm ?_ ?_ ?_)
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · exact ((Category.assoc _ _ _).trans ((congrArg (δ' ≫ ·) e.hom_inv_id).trans
          (Category.comp_id _))).trans (Category.id_comp _).symm
      · exact (congrArg (_ ≫ ·) ((shiftFunctor D (1 : ℤ)).map_id _)).trans (Category.comp_id _)
    obtain ⟨a₂, b₂, γ₂, h₂⟩ : ∃ (a₂ : A'⟦(2 : ℤ)⟧ ⟶ K⟦(-1 : ℤ)⟧⟦(2 : ℤ)⟧)
        (b₂ : _ ⟶ B'⟦(2 : ℤ)⟧) (γ₂ : _ ⟶ _), Triangle.mk a₂ b₂ γ₂ ∈ distTriang D :=
      ⟨_, _, _, Triangle.shift_distinguished _ hT 2⟩
    obtain ⟨A, c, γ', h₃⟩ := distinguished_cocone_triangle₁ ((δ' ≫ e.hom) ≫ b₂)
    exact ⟨A, B'⟦(2 : ℤ)⟧, c, _, γ', h₃, R.ext_of_isTriangulatedClosed₂ _
      (someOctahedron' rfl h₁ h₂ h₃).mem (hR _ hN) (R.le_shift 2 _ hA), by
        have := t.isLE_shift B' (-n) 2 (-n - 2)
        exact t.isLE_of_le _ (-n - 2) _⟩
