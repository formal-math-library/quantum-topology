import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Translation

/-!
# Composites of adjointable morphisms are adjointable

In an injectively fibrant `n`-fold Segal space, if `f ⊣ g` and `f' ⊣ g'` then composites of `f`
and `f'` and of `g'` and `g` are adjoint. The data are read off a `6`-simplex whose spine is
`f f' g' g f f'` and one with the two halves exchanged.

## Main results

* `Canon.MultiSimplicialSpace.IsComposite.isAdjointPair`.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.MultiSimplicialSpace

open TriangleCalculus

section Polygon

variable {m : ℕ} {S : MultiSimplicialSpace.{0} (m + 1)} {a : ℕ}

/-- A triangle in a simplex exhibits a composite of its edges. -/
theorem isComposite_mkOfLeComp (Q : S.Simplices a) (i j k : Fin (a + 1)) (h₁ : i ≤ j) (h₂ : j ≤ k)
    {x y z : S.Object} {p : (Hom x y).Object} {q : (Hom y z).Object} {r : (Hom x z).Object}
    (hp : subsimplex (SimplexCategory.mkOfLe i j h₁) Q = p.1)
    (hq : subsimplex (SimplexCategory.mkOfLe j k h₂) Q = q.1)
    (hr : subsimplex (SimplexCategory.mkOfLe i k (h₁.trans h₂)) Q = r.1) :
    IsComposite p q r (subsimplex (SimplexCategory.mkOfLeComp i j k h₁ h₂) Q) :=
  isComposite_subsimplex Q _
    ((congrArg (subsimplex · Q) (by ext t; fin_cases t <;> rfl)).trans hp)
    ((congrArg (subsimplex · Q) (by ext t; fin_cases t <;> rfl)).trans hq)
    ((congrArg (subsimplex · Q) (by ext t; fin_cases t <;> rfl)).trans hr)

/-- The four triangles on four vertices of a simplex are the faces of a tetrahedron. -/
theorem exists_tetrahedron (Q : S.Simplices a) (i j k l : Fin (a + 1)) (h₁ : i ≤ j) (h₂ : j ≤ k)
    (h₃ : k ≤ l) : ∃ T : S.Simplices 3,
      face 0 T = subsimplex (SimplexCategory.mkOfLeComp j k l h₂ h₃) Q ∧
      face 1 T = subsimplex (SimplexCategory.mkOfLeComp i k l (h₁.trans h₂) h₃) Q ∧
      face 2 T = subsimplex (SimplexCategory.mkOfLeComp i j l h₁ (h₂.trans h₃)) Q ∧
      face 3 T = subsimplex (SimplexCategory.mkOfLeComp i j k h₁ h₂) Q := by
  let θ : (⦋3⦌ : SimplexCategory) ⟶ ⦋a⦌ :=
    SimplexCategory.Hom.mk ⟨![i, j, k, l], Fin.monotone_iff_le_succ.2 fun t ↦ by
      fin_cases t
      exacts [h₁, h₂, h₃]⟩
  refine ⟨subsimplex θ Q, ?_, ?_, ?_, ?_⟩ <;>
    exact (subsimplex_subsimplex _ _ Q).trans
      (congrArg (subsimplex · Q) (by ext t; fin_cases t <;> rfl))

/-- An edge read through a composite of maps of ordinals. -/
theorem edge_congr {κ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌} {Q : S.Simplices a} {e : S.Simplices 1}
    (h : subsimplex κ Q = e) {i j : Fin (a + 1)} {hij : i ≤ j}
    (hκ : SimplexCategory.mkOfLe i j hij = κ := by decide) :
    subsimplex (SimplexCategory.mkOfLe i j hij) Q = e :=
  hκ ▸ h

/-- Simplices with a common part have the parts within it in common. -/
theorem subsimplex_congr_part {a' c d : ℕ} {θ : (⦋c⦌ : SimplexCategory) ⟶ ⦋a'⦌}
    {θ' : (⦋c⦌ : SimplexCategory) ⟶ ⦋a⦌} {Q' : S.Simplices a'} {Q : S.Simplices a}
    (e : subsimplex θ Q' = subsimplex θ' Q) {η : (⦋d⦌ : SimplexCategory) ⟶ ⦋c⦌}
    {κ' : (⦋d⦌ : SimplexCategory) ⟶ ⦋a'⦌} {κ : (⦋d⦌ : SimplexCategory) ⟶ ⦋a⦌}
    (h' : η ≫ θ = κ') (h : η ≫ θ' = κ) : subsimplex κ' Q' = subsimplex κ Q :=
  (subsimplex_of_part e h').trans (by rw [← h]; exact subsimplex_subsimplex _ _ Q)

end Polygon

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 2)} {x y z : X.Object}

variable {f : (Hom x y).Object} {g : (Hom y x).Object} {f2 : (Hom y z).Object}
  {g2 : (Hom z y).Object} {h : (Hom x z).Object} {k : (Hom z x).Object} {σ τ : X.Simplices 2}
  {b : (Hom x x).Object} {a : (Hom y y).Object} {b' : (Hom y y).Object} {a' : (Hom z z).Object}
  {β : Triangle f g b} {α : Triangle g f a} {β' : Triangle f2 g2 b'} {α' : Triangle g2 f2 a'}

/-- A polygon with spine `f f' g' g f f'` through the given triangles exists. -/
theorem exists_polygon (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    (hσ : IsComposite f f2 h σ) (hτ : IsComposite g2 g k τ) (β' : Triangle f2 g2 b')
    (α : Triangle g f a) :
    ∃ Q : X.Simplices 6,
      (∀ i, simplexVertex i Q =
        objectSimplex (![x, y, z, y, x, y, z] i) (MultiSimplex.zero (n + 1))) ∧
      subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 7) 1 2 (by decide) (by decide)) Q = σ ∧
      subsimplex (SimplexCategory.mkOfLeComp (1 : Fin 7) 2 3 (by decide) (by decide)) Q = β'.1 ∧
      subsimplex (SimplexCategory.mkOfLeComp (2 : Fin 7) 3 4 (by decide) (by decide)) Q = τ ∧
      subsimplex (SimplexCategory.mkOfLeComp (3 : Fin 7) 4 5 (by decide) (by decide)) Q = α.1 ∧
      subsimplex (SimplexCategory.mkOfLeComp (4 : Fin 7) 5 6 (by decide) (by decide)) Q = σ := by
  have hS := hN.isSegalSpace_direction_zero
  have agree : ∀ {s t : X.Simplices 2} {e : X.Simplices 1}, face 0 s = e → face 2 t = e →
      subsimplex (SimplexCategory.δ (0 : Fin 3)) s = subsimplex (SimplexCategory.δ (2 : Fin 3)) t :=
    fun h h' ↦ h.trans h'.symm
  obtain ⟨Q₃, a₃, b₃⟩ := exists_glue hX hS 1 1 1 σ β'.1
    ((congrArg (subsimplex · σ) (show frontOverlap 1 1 = SimplexCategory.δ (0 : Fin 3) by
      decide)).trans ((agree hσ.2.1 β'.2.1).trans (congrArg (subsimplex · β'.1)
        (show SimplexCategory.δ (2 : Fin 3) = backOverlap 1 1 by decide))))
  obtain ⟨Q₄, a₄, b₄⟩ := exists_glue hX hS 2 1 1 Q₃ τ
    ((subsimplex_of_part b₃ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans
      ((agree β'.2.2.1 hτ.1).trans (congrArg (subsimplex · τ)
        (show SimplexCategory.δ (2 : Fin 3) = backOverlap 1 1 by decide))))
  obtain ⟨Q₅, a₅, b₅⟩ := exists_glue hX hS 3 1 1 Q₄ α.1
    ((subsimplex_of_part b₄ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans
      ((agree hτ.2.1 α.2.1).trans (congrArg (subsimplex · α.1)
        (show SimplexCategory.δ (2 : Fin 3) = backOverlap 1 1 by decide))))
  obtain ⟨Q, a₆, b₆⟩ := exists_glue hX hS 4 1 1 Q₅ σ
    ((subsimplex_of_part b₅ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans
      ((agree α.2.2.1 hσ.1).trans (congrArg (subsimplex · σ)
        (show SimplexCategory.δ (2 : Fin 3) = backOverlap 1 1 by decide))))
  let m (i : Fin 5) : (⦋2⦌ : SimplexCategory) ⟶ ⦋6⦌ :=
    SimplexCategory.mkOfLeComp ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩
      (Nat.le_succ _) (Nat.le_succ _)
  have p₄ : subsimplex (m 4) Q = σ :=
    (congrArg (subsimplex · Q) (show m 4 = backPart 4 1 1 by decide)).trans b₆
  have p₃ : subsimplex (m 3) Q = α.1 :=
    (subsimplex_of_part a₆ (η := backPart 3 1 1) (by decide)).trans b₅
  have p₂ : subsimplex (m 2) Q = τ :=
    (subsimplex_of_part a₆ (η := backPart 2 1 1 ≫ frontPart 3 1 1) (by decide)).trans
      ((subsimplex_of_part a₅ rfl).trans b₄)
  have p₁ : subsimplex (m 1) Q = β'.1 :=
    (subsimplex_of_part a₆ (η := (backPart 1 1 1 ≫ frontPart 2 1 1) ≫ frontPart 3 1 1)
      (by decide)).trans ((subsimplex_of_part a₅ rfl).trans ((subsimplex_of_part a₄ rfl).trans b₃))
  have p₀ : subsimplex (m 0) Q = σ :=
    (subsimplex_of_part a₆ (η := (frontPart 1 1 1 ≫ frontPart 2 1 1) ≫ frontPart 3 1 1)
      (by decide)).trans ((subsimplex_of_part a₅ rfl).trans ((subsimplex_of_part a₄ rfl).trans a₃))
  have hQ : ∀ i, simplexVertex i Q =
      objectSimplex (![x, y, z, y, x, y, z] i) (MultiSimplex.zero (n + 1)) := fun i ↦ by
    fin_cases i
    · exact simplexVertex_of_part p₀ 0 (hσ.simplexVertex_eq 0)
    · exact simplexVertex_of_part p₀ 1 (hσ.simplexVertex_eq 1)
    · exact simplexVertex_of_part p₀ 2 (hσ.simplexVertex_eq 2)
    · exact simplexVertex_of_part p₁ 2 (β'.2.simplexVertex_eq 2)
    · exact simplexVertex_of_part p₂ 2 (hτ.simplexVertex_eq 2)
    · exact simplexVertex_of_part p₄ 1 (hσ.simplexVertex_eq 1)
    · exact simplexVertex_of_part p₄ 2 (hσ.simplexVertex_eq 2)
  exact ⟨Q, hQ, p₀, p₁, p₂, p₃, p₄⟩

/-- The polygon with the two halves exchanged. -/
theorem exists_exchange (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    {Q : X.Simplices 6}
    (hQ : ∀ i, simplexVertex i Q =
      objectSimplex (![x, y, z, y, x, y, z] i) (MultiSimplex.zero (n + 1)))
    (p₀ : subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 7) 1 2 (by decide) (by decide)) Q = σ)
    (p₄ : subsimplex (SimplexCategory.mkOfLeComp (4 : Fin 7) 5 6 (by decide) (by decide)) Q = σ) :
    ∃ Q' : X.Simplices 6,
      (∀ i, simplexVertex i Q' =
        objectSimplex (![z, y, x, y, z, y, x] i) (MultiSimplex.zero (n + 1))) ∧
      subsimplex (frontPart 2 2 2) Q' =
        subsimplex (segment 2 4 (by omega) : (⦋4⦌ : SimplexCategory) ⟶ ⦋6⦌) Q ∧
      subsimplex (backPart 2 2 2) Q' =
        subsimplex (segment 0 4 (by omega) : (⦋4⦌ : SimplexCategory) ⟶ ⦋6⦌) Q := by
  have hS := hN.isSegalSpace_direction_zero
  obtain ⟨Q', hlow, hhigh⟩ := exists_glue hX hS 2 2 2
    (subsimplex (segment 2 4 (by omega) : (⦋4⦌ : SimplexCategory) ⟶ ⦋6⦌) Q)
    (subsimplex (segment 0 4 (by omega) : (⦋4⦌ : SimplexCategory) ⟶ ⦋6⦌) Q) (by
      refine (subsimplex_subsimplex _ _ Q).trans
        (Eq.trans ?_ (subsimplex_subsimplex _ _ Q).symm)
      refine (congrArg (subsimplex · Q) (show _ =
        SimplexCategory.mkOfLeComp (4 : Fin 7) 5 6 _ _ by decide)).trans
          (p₄.trans (p₀.symm.trans ?_))
      exact congrArg (subsimplex · Q)
        (show SimplexCategory.mkOfLeComp (0 : Fin 7) 1 2 _ _ = _ by decide))
  have hQ' : ∀ i, simplexVertex i Q' =
      objectSimplex (![z, y, x, y, z, y, x] i) (MultiSimplex.zero (n + 1)) := fun i ↦ by
    fin_cases i
    · exact (subsimplex_congr_part hlow (η := SimplexCategory.const _ _ 0)
        (κ := SimplexCategory.const _ _ 2)
        (by decide) (by decide)).trans (hQ 2)
    · exact (subsimplex_congr_part hlow (η := SimplexCategory.const _ _ 1)
        (κ := SimplexCategory.const _ _ 3)
        (by decide) (by decide)).trans (hQ 3)
    · exact (subsimplex_congr_part hlow (η := SimplexCategory.const _ _ 2)
        (κ := SimplexCategory.const _ _ 4)
        (by decide) (by decide)).trans (hQ 4)
    · exact (subsimplex_congr_part hlow (η := SimplexCategory.const _ _ 3)
        (κ := SimplexCategory.const _ _ 5)
        (by decide) (by decide)).trans (hQ 5)
    · exact (subsimplex_congr_part hlow (η := SimplexCategory.const _ _ 4)
        (κ := SimplexCategory.const _ _ 6)
        (by decide) (by decide)).trans (hQ 6)
    · exact (subsimplex_congr_part hhigh (η := SimplexCategory.const _ _ 3)
        (κ := SimplexCategory.const _ _ 3)
        (by decide) (by decide)).trans (hQ 3)
    · exact (subsimplex_congr_part hhigh (η := SimplexCategory.const _ _ 4)
        (κ := SimplexCategory.const _ _ 4)
        (by decide) (by decide)).trans (hQ 4)
  exact ⟨Q', hQ', hlow, hhigh⟩

/-- The first triangle identity of the composite, read off a polygon. -/
theorem isZigzag_polygon (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    {u : SSet.π₀ ((Hom (identity x) b).obj (op (MultiSimplex.zero n)))}
    {v : SSet.π₀ ((Hom a (identity y)).obj (op (MultiSimplex.zero n)))}
    {u' : SSet.π₀ ((Hom (identity y) b').obj (op (MultiSimplex.zero n)))}
    {v' : SSet.π₀ ((Hom a' (identity z)).obj (op (MultiSimplex.zero n)))}
    (z₁ : IsZigzag (A := triangleCalculus hX hN) f g β α u v)
    (z₂ : IsZigzag (A := triangleCalculus hX hN) f2 g2 β' α' u' v')
    (hσ : IsComposite f f2 h σ) {Q : X.Simplices 6}
    (hQ : ∀ i, simplexVertex i Q =
      objectSimplex (![x, y, z, y, x, y, z] i) (MultiSimplex.zero (n + 1)))
    (p₀ : subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 7) 1 2 (by decide) (by decide)) Q = σ)
    (p₁ : subsimplex (SimplexCategory.mkOfLeComp (1 : Fin 7) 2 3 (by decide) (by decide)) Q = β'.1)
    (p₃ : subsimplex (SimplexCategory.mkOfLeComp (3 : Fin 7) 4 5 (by decide) (by decide)) Q = α.1)
    (p₄ : subsimplex (SimplexCategory.mkOfLeComp (4 : Fin 7) 5 6 (by decide) (by decide)) Q = σ)
    {b₂ : (Hom x x).Object} {a₂ : (Hom z z).Object} {c : (Hom y x).Object} {c' : (Hom z y).Object}
    {β'' : Triangle h k b₂} {α'' : Triangle k h a₂} {t₁₃₄ : Triangle b' g c}
    {t₀₁₄ : Triangle f c b₂} {t₂₃₅ : Triangle g2 a c'} {t₂₅₆ : Triangle c' f2 a₂}
    (e₀₂₄ : β''.1 =
      subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 7) 2 4 (by decide) (by decide)) Q)
    (e₂₄₆ : α''.1 =
      subsimplex (SimplexCategory.mkOfLeComp (2 : Fin 7) 4 6 (by decide) (by decide)) Q)
    (e₁₃₄ : t₁₃₄.1 =
      subsimplex (SimplexCategory.mkOfLeComp (1 : Fin 7) 3 4 (by decide) (by decide)) Q)
    (e₀₁₄ : t₀₁₄.1 =
      subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 7) 1 4 (by decide) (by decide)) Q)
    (e₂₃₅ : t₂₃₅.1 =
      subsimplex (SimplexCategory.mkOfLeComp (2 : Fin 7) 3 5 (by decide) (by decide)) Q)
    (e₂₅₆ : t₂₅₆.1 =
      subsimplex (SimplexCategory.mkOfLeComp (2 : Fin 7) 5 6 (by decide) (by decide)) Q) :
    letI A := triangleCalculus hX hN
    IsZigzag (A := A) h k β'' α''
      (CategoryStruct.comp (self := (A.cat x x).toCategoryStruct) u
        (A.hcomp β t₀₁₄ ((A.cat x y).id f)
          (A.hcomp (A.left g) t₁₃₄ u' ((A.cat y x).id g))))
      (CategoryStruct.comp (self := (A.cat z z).toCategoryStruct)
        (A.hcomp t₂₅₆ α' (A.hcomp t₂₃₅ (A.right g2) ((A.cat z y).id g2) v)
          ((A.cat y z).id f2)) v') := by
  let d := polygonEdge hQ 1 5 (by decide)
  let e := polygonEdge hQ 0 5 (by decide)
  let l := polygonEdge hQ 0 6 (by decide)
  have E02 := (congrArg (subsimplex (SimplexCategory.δ (2 : Fin 3))) e₀₂₄).symm.trans β''.2.1
  have E01 := (congrArg (subsimplex (SimplexCategory.δ (2 : Fin 3))) e₀₁₄).symm.trans t₀₁₄.2.1
  have E04 := (congrArg (subsimplex (SimplexCategory.δ (1 : Fin 3))) e₀₁₄).symm.trans t₀₁₄.2.2.2
  have E14 := (congrArg (subsimplex (SimplexCategory.δ (1 : Fin 3))) e₁₃₄).symm.trans t₁₃₄.2.2.2
  have E13 := (congrArg (subsimplex (SimplexCategory.δ (2 : Fin 3))) e₁₃₄).symm.trans t₁₃₄.2.1
  have E35 := (congrArg (subsimplex (SimplexCategory.δ (0 : Fin 3))) e₂₃₅).symm.trans t₂₃₅.2.2.1
  have E25 := (congrArg (subsimplex (SimplexCategory.δ (1 : Fin 3))) e₂₃₅).symm.trans t₂₃₅.2.2.2
  have E26 := (congrArg (subsimplex (SimplexCategory.δ (1 : Fin 3))) e₂₅₆).symm.trans t₂₅₆.2.2.2
  have E56 := (congrArg (subsimplex (SimplexCategory.δ (0 : Fin 3))) e₂₅₆).symm.trans t₂₅₆.2.2.1
  have E46 := (congrArg (subsimplex (SimplexCategory.δ (0 : Fin 3))) e₂₄₆).symm.trans α''.2.2.1
  have E12 := (subsimplex_of_part p₀ (η := SimplexCategory.δ (0 : Fin 3)) rfl).trans hσ.2.1
  have E45 := (subsimplex_of_part p₄ (η := SimplexCategory.δ (2 : Fin 3)) rfl).trans hσ.1
  simp only [subsimplex_subsimplex] at E02 E01 E04 E14 E13 E35 E25 E26 E56 E46
  refine isZigzag_pasting (A := triangleCalculus hX hN) z₁ z₂ (σ := ⟨σ, hσ⟩)
    (t₀₄₆ := ⟨_, isComposite_mkOfLeComp Q 0 4 6 (by decide) (by decide)
      (edge_congr E04) (edge_congr E46) (r := l) rfl⟩)
    (t₁₄₅ := ⟨_, isComposite_mkOfLeComp Q 1 4 5 (by decide) (by decide)
      (edge_congr E14) (edge_congr E45) (r := d) rfl⟩)
    (t₀₄₅ := ⟨_, isComposite_mkOfLeComp Q 0 4 5 (by decide) (by decide)
      (edge_congr E04) (edge_congr E45) (r := e) rfl⟩)
    (t₀₁₅ := ⟨_, isComposite_mkOfLeComp Q 0 1 5 (by decide) (by decide)
      (edge_congr E01) (q := d) rfl rfl⟩)
    (t₀₅₆ := ⟨_, isComposite_mkOfLeComp Q 0 5 6 (by decide) (by decide)
      rfl (edge_congr E56) rfl⟩)
    (t₁₃₅ := ⟨_, isComposite_mkOfLeComp Q 1 3 5 (by decide) (by decide)
      (edge_congr E13) (edge_congr E35) rfl⟩)
    (t₀₂₅ := ⟨_, isComposite_mkOfLeComp Q 0 2 5 (by decide) (by decide)
      (edge_congr E02) (edge_congr E25) rfl⟩)
    (t₁₂₅ := ⟨_, isComposite_mkOfLeComp Q 1 2 5 (by decide) (by decide)
      (edge_congr E12) (edge_congr E25) rfl⟩)
    (t₀₂₆ := ⟨_, isComposite_mkOfLeComp Q 0 2 6 (by decide) (by decide)
      (edge_congr E02) (edge_congr E26) rfl⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 0 4 5 6 (by decide) (by decide) (by decide)
    exact ⟨T, h₀.trans p₄, h₁, h₂, h₃⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 0 1 4 5 (by decide) (by decide) (by decide)
    exact ⟨T, h₀, h₁, h₂, h₃.trans e₀₁₄.symm⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 1 3 4 5 (by decide) (by decide) (by decide)
    exact ⟨T, h₀.trans p₃, h₁, h₂, h₃.trans e₁₃₄.symm⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 0 2 5 6 (by decide) (by decide) (by decide)
    exact ⟨T, h₀.trans e₂₅₆.symm, h₁, h₂, h₃⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 0 1 2 5 (by decide) (by decide) (by decide)
    exact ⟨T, h₀, h₁, h₂, h₃.trans p₀⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 1 2 3 5 (by decide) (by decide) (by decide)
    exact ⟨T, h₀.trans e₂₃₅.symm, h₁, h₂, h₃.trans p₁⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 0 2 4 6 (by decide) (by decide) (by decide)
    exact ⟨T, h₀.trans e₂₄₆.symm, h₁, h₂, h₃.trans e₀₂₄.symm⟩

/-- The second triangle identity of the composite, read off the exchanged polygon. -/
theorem isZigzag_exchange (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    {u : SSet.π₀ ((Hom (identity x) b).obj (op (MultiSimplex.zero n)))}
    {v : SSet.π₀ ((Hom a (identity y)).obj (op (MultiSimplex.zero n)))}
    {u' : SSet.π₀ ((Hom (identity y) b').obj (op (MultiSimplex.zero n)))}
    {v' : SSet.π₀ ((Hom a' (identity z)).obj (op (MultiSimplex.zero n)))}
    (z₁ : IsZigzag (A := (triangleCalculus hX hN).op) g f β α u v)
    (z₂ : IsZigzag (A := (triangleCalculus hX hN).op) g2 f2 β' α' u' v')
    (hτ : IsComposite g2 g k τ) {Q : X.Simplices 6}
    (hQ : ∀ i, simplexVertex i Q =
      objectSimplex (![z, y, x, y, z, y, x] i) (MultiSimplex.zero (n + 1)))
    (p₀ : subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 7) 1 2 (by decide) (by decide)) Q = τ)
    (p₁ : subsimplex (SimplexCategory.mkOfLeComp (1 : Fin 7) 2 3 (by decide) (by decide)) Q = α.1)
    (p₃ : subsimplex (SimplexCategory.mkOfLeComp (3 : Fin 7) 4 5 (by decide) (by decide)) Q = β'.1)
    (p₄ : subsimplex (SimplexCategory.mkOfLeComp (4 : Fin 7) 5 6 (by decide) (by decide)) Q = τ)
    {b₂ : (Hom x x).Object} {a₂ : (Hom z z).Object} {c : (Hom x y).Object} {c' : (Hom y z).Object}
    {β'' : Triangle h k b₂} {α'' : Triangle k h a₂} {t₁₃₄ : Triangle f b' c}
    {t₀₁₄ : Triangle c g b₂} {t₂₃₅ : Triangle a f2 c'} {t₂₅₆ : Triangle g2 c' a₂}
    (e₀₂₄ : β''.1 =
      subsimplex (SimplexCategory.mkOfLeComp (2 : Fin 7) 4 6 (by decide) (by decide)) Q)
    (e₂₄₆ : α''.1 =
      subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 7) 2 4 (by decide) (by decide)) Q)
    (e₁₃₄ : t₁₃₄.1 =
      subsimplex (SimplexCategory.mkOfLeComp (2 : Fin 7) 3 5 (by decide) (by decide)) Q)
    (e₀₁₄ : t₀₁₄.1 =
      subsimplex (SimplexCategory.mkOfLeComp (2 : Fin 7) 5 6 (by decide) (by decide)) Q)
    (e₂₃₅ : t₂₃₅.1 =
      subsimplex (SimplexCategory.mkOfLeComp (1 : Fin 7) 3 4 (by decide) (by decide)) Q)
    (e₂₅₆ : t₂₅₆.1 =
      subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 7) 1 4 (by decide) (by decide)) Q) :
    letI A := triangleCalculus hX hN
    IsZigzag (A := A.op) k h β'' α''
      (CategoryStruct.comp (self := (A.cat x x).toCategoryStruct) u
        (A.hcomp β t₀₁₄ (A.hcomp (A.right f) t₁₃₄ ((A.cat x y).id f) u')
          ((A.cat y x).id g)))
      (CategoryStruct.comp (self := (A.cat z z).toCategoryStruct)
        (A.hcomp t₂₅₆ α' ((A.cat z y).id g2)
          (A.hcomp t₂₃₅ (A.left f2) v ((A.cat y z).id f2))) v') := by
  let d := polygonEdge hQ 1 5 (by decide)
  let e := polygonEdge hQ 1 6 (by decide)
  let l := polygonEdge hQ 0 6 (by decide)
  have E02 := (congrArg (subsimplex (SimplexCategory.δ (2 : Fin 3))) e₂₄₆).symm.trans α''.2.1
  have E46 := (congrArg (subsimplex (SimplexCategory.δ (0 : Fin 3))) e₀₂₄).symm.trans β''.2.2.1
  have E56 := (congrArg (subsimplex (SimplexCategory.δ (0 : Fin 3))) e₀₁₄).symm.trans t₀₁₄.2.2.1
  have E26 := (congrArg (subsimplex (SimplexCategory.δ (1 : Fin 3))) e₀₁₄).symm.trans t₀₁₄.2.2.2
  have E25 := (congrArg (subsimplex (SimplexCategory.δ (1 : Fin 3))) e₁₃₄).symm.trans t₁₃₄.2.2.2
  have E35 := (congrArg (subsimplex (SimplexCategory.δ (0 : Fin 3))) e₁₃₄).symm.trans t₁₃₄.2.2.1
  have E13 := (congrArg (subsimplex (SimplexCategory.δ (2 : Fin 3))) e₂₃₅).symm.trans t₂₃₅.2.1
  have E14 := (congrArg (subsimplex (SimplexCategory.δ (1 : Fin 3))) e₂₃₅).symm.trans t₂₃₅.2.2.2
  have E04 := (congrArg (subsimplex (SimplexCategory.δ (1 : Fin 3))) e₂₅₆).symm.trans t₂₅₆.2.2.2
  have E01 := (congrArg (subsimplex (SimplexCategory.δ (2 : Fin 3))) e₂₅₆).symm.trans t₂₅₆.2.1
  have E12 := (subsimplex_of_part p₀ (η := SimplexCategory.δ (0 : Fin 3)) rfl).trans hτ.2.1
  have E45 := (subsimplex_of_part p₄ (η := SimplexCategory.δ (2 : Fin 3)) rfl).trans hτ.1
  simp only [subsimplex_subsimplex] at E02 E01 E04 E14 E13 E35 E25 E26 E56 E46
  refine isZigzag_pasting (A := (triangleCalculus hX hN).op) z₁ z₂ (σ := ⟨τ, hτ⟩)
    (t₀₄₆ := ⟨_, isComposite_mkOfLeComp Q 0 2 6 (by decide) (by decide)
      (edge_congr E02) (edge_congr E26) (r := l) rfl⟩)
    (t₁₄₅ := ⟨_, isComposite_mkOfLeComp Q 1 2 5 (by decide) (by decide)
      (edge_congr E12) (edge_congr E25) (r := d) rfl⟩)
    (t₀₄₅ := ⟨_, isComposite_mkOfLeComp Q 1 2 6 (by decide) (by decide)
      (edge_congr E12) (edge_congr E26) (r := e) rfl⟩)
    (t₀₁₅ := ⟨_, isComposite_mkOfLeComp Q 1 5 6 (by decide) (by decide)
      (p := d) rfl (edge_congr E56) rfl⟩)
    (t₀₅₆ := ⟨_, isComposite_mkOfLeComp Q 0 1 6 (by decide) (by decide)
      (edge_congr E01) (q := e) rfl rfl⟩)
    (t₁₃₅ := ⟨_, isComposite_mkOfLeComp Q 1 3 5 (by decide) (by decide)
      (edge_congr E13) (edge_congr E35) rfl⟩)
    (t₀₂₅ := ⟨_, isComposite_mkOfLeComp Q 1 4 6 (by decide) (by decide)
      (edge_congr E14) (edge_congr E46) rfl⟩)
    (t₁₂₅ := ⟨_, isComposite_mkOfLeComp Q 1 4 5 (by decide) (by decide)
      (edge_congr E14) (edge_congr E45) rfl⟩)
    (t₀₂₆ := ⟨_, isComposite_mkOfLeComp Q 0 4 6 (by decide) (by decide)
      (edge_congr E04) (edge_congr E46) rfl⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 0 1 2 6 (by decide) (by decide) (by decide)
    exact ⟨T, h₀, h₁, h₂, h₃.trans p₀⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 1 2 5 6 (by decide) (by decide) (by decide)
    exact ⟨T, h₀.trans e₀₁₄.symm, h₁, h₂, h₃⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 1 2 3 5 (by decide) (by decide) (by decide)
    exact ⟨T, h₀.trans e₁₃₄.symm, h₁, h₂, h₃.trans p₁⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 0 1 4 6 (by decide) (by decide) (by decide)
    exact ⟨T, h₀, h₁, h₂, h₃.trans e₂₅₆.symm⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 1 4 5 6 (by decide) (by decide) (by decide)
    exact ⟨T, h₀.trans p₄, h₁, h₂, h₃⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 1 3 4 5 (by decide) (by decide) (by decide)
    exact ⟨T, h₀.trans p₃, h₁, h₂, h₃.trans e₂₃₅.symm⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 0 2 4 6 (by decide) (by decide) (by decide)
    exact ⟨T, h₀.trans e₀₂₄.symm, h₁, h₂, h₃.trans e₂₄₆.symm⟩

/-- Composites of two adjoint pairs form an adjoint pair. -/
theorem IsComposite.isAdjointPair (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    {f : (Hom x y).Object} {g : (Hom y x).Object} {f2 : (Hom y z).Object} {g2 : (Hom z y).Object}
    {h : (Hom x z).Object} {k : (Hom z x).Object} {σ τ : X.Simplices 2}
    (hσ : IsComposite f f2 h σ) (hτ : IsComposite g2 g k τ) (hf : IsAdjointPair f g)
    (hf2 : IsAdjointPair f2 g2) : IsAdjointPair h k := by
  have hS := hN.isSegalSpace_direction_zero
  obtain ⟨b, a, β, α, u, v, z₁, z₁'⟩ := exists_isZigzag_of_isAdjointPair hX hN hf
  obtain ⟨b', a', β', α', u', v', z₂, z₂'⟩ := exists_isZigzag_of_isAdjointPair hX hN hf2
  obtain ⟨Q, hQ, p₀, p₁, p₂, p₃, p₄⟩ := exists_polygon hX hN hσ hτ β' α
  obtain ⟨Q', hQ', hlow, hhigh⟩ := exists_exchange hX hN hQ p₀ p₄
  have E01 := (subsimplex_of_part p₀ (η := SimplexCategory.δ (2 : Fin 3)) rfl).trans hσ.1
  have E02 := (subsimplex_of_part p₀ (η := SimplexCategory.δ (1 : Fin 3)) rfl).trans hσ.2.2
  have E13 := (subsimplex_of_part p₁ (η := SimplexCategory.δ (1 : Fin 3)) rfl).trans β'.2.2.2
  have E23 := (subsimplex_of_part p₂ (η := SimplexCategory.δ (2 : Fin 3)) rfl).trans hτ.1
  have E24 := (subsimplex_of_part p₂ (η := SimplexCategory.δ (1 : Fin 3)) rfl).trans hτ.2.2
  have E34 := (subsimplex_of_part p₂ (η := SimplexCategory.δ (0 : Fin 3)) rfl).trans hτ.2.1
  have E35 := (subsimplex_of_part p₃ (η := SimplexCategory.δ (1 : Fin 3)) rfl).trans α.2.2.2
  have E46 := (subsimplex_of_part p₄ (η := SimplexCategory.δ (1 : Fin 3)) rfl).trans hσ.2.2
  have E56 := (subsimplex_of_part p₄ (η := SimplexCategory.δ (0 : Fin 3)) rfl).trans hσ.2.1
  let β'' : Triangle h k (polygonEdge hQ 0 4 (by decide)) :=
    ⟨_, isComposite_mkOfLeComp Q 0 2 4 (by decide) (by decide) (edge_congr E02) (edge_congr E24)
      rfl⟩
  let α'' : Triangle k h (polygonEdge hQ 2 6 (by decide)) :=
    ⟨_, isComposite_mkOfLeComp Q 2 4 6 (by decide) (by decide) (edge_congr E24) (edge_congr E46)
      rfl⟩
  let t₁₃₄ : Triangle b' g (polygonEdge hQ 1 4 (by decide)) :=
    ⟨_, isComposite_mkOfLeComp Q 1 3 4 (by decide) (by decide) (edge_congr E13) (edge_congr E34)
      rfl⟩
  let t₀₁₄ : Triangle f (polygonEdge hQ 1 4 (by decide)) (polygonEdge hQ 0 4 (by decide)) :=
    ⟨_, isComposite_mkOfLeComp Q 0 1 4 (by decide) (by decide) (edge_congr E01) rfl rfl⟩
  let t₂₃₅ : Triangle g2 a (polygonEdge hQ 2 5 (by decide)) :=
    ⟨_, isComposite_mkOfLeComp Q 2 3 5 (by decide) (by decide) (edge_congr E23) (edge_congr E35)
      rfl⟩
  let t₂₅₆ : Triangle (polygonEdge hQ 2 5 (by decide)) f2 (polygonEdge hQ 2 6 (by decide)) :=
    ⟨_, isComposite_mkOfLeComp Q 2 5 6 (by decide) (by decide) rfl (edge_congr E56) rfl⟩
  let s₀₁₃ : Triangle f b' (polygonEdge hQ 0 3 (by decide)) :=
    ⟨_, isComposite_mkOfLeComp Q 0 1 3 (by decide) (by decide) (edge_congr E01) (edge_congr E13)
      rfl⟩
  let s₀₃₄ : Triangle (polygonEdge hQ 0 3 (by decide)) g (polygonEdge hQ 0 4 (by decide)) :=
    ⟨_, isComposite_mkOfLeComp Q 0 3 4 (by decide) (by decide) rfl (edge_congr E34) rfl⟩
  let s₃₅₆ : Triangle a f2 (polygonEdge hQ 3 6 (by decide)) :=
    ⟨_, isComposite_mkOfLeComp Q 3 5 6 (by decide) (by decide) (edge_congr E35) (edge_congr E56)
      rfl⟩
  let s₂₃₆ : Triangle g2 (polygonEdge hQ 3 6 (by decide)) (polygonEdge hQ 2 6 (by decide)) :=
    ⟨_, isComposite_mkOfLeComp Q 2 3 6 (by decide) (by decide) (edge_congr E23) rfl rfl⟩
  have first := isZigzag_polygon hX hN z₁ z₂ hσ hQ p₀ p₁ p₃ p₄ (β'' := β'') (α'' := α'')
    (t₁₃₄ := t₁₃₄) (t₀₁₄ := t₀₁₄) (t₂₃₅ := t₂₃₅) (t₂₅₆ := t₂₅₆) rfl rfl rfl rfl rfl rfl
  have second := isZigzag_exchange hX hN z₁' z₂' hτ hQ'
    ((subsimplex_congr_part hlow
      (η := SimplexCategory.mkOfLeComp 0 1 2 (by decide) (by decide)) (by decide)
      (by decide)).trans p₂)
    ((subsimplex_congr_part hlow
      (η := SimplexCategory.mkOfLeComp 1 2 3 (by decide) (by decide)) (by decide)
      (by decide)).trans p₃)
    ((subsimplex_congr_part hhigh
      (η := SimplexCategory.mkOfLeComp 1 2 3 (by decide) (by decide)) (by decide)
      (by decide)).trans p₁)
    ((subsimplex_congr_part hhigh
      (η := SimplexCategory.mkOfLeComp 2 3 4 (by decide) (by decide)) (by decide)
      (by decide)).trans p₂)
    (β'' := β'') (α'' := α'') (t₁₃₄ := s₀₁₃) (t₀₁₄ := s₀₃₄) (t₂₃₅ := s₃₅₆) (t₂₅₆ := s₂₃₆)
    (subsimplex_congr_part hhigh
      (η := SimplexCategory.mkOfLeComp 0 2 4 (by decide) (by decide)) (by decide)
      (by decide)).symm
    (subsimplex_congr_part hlow
      (η := SimplexCategory.mkOfLeComp 0 2 4 (by decide) (by decide)) (by decide)
      (by decide)).symm
    (subsimplex_congr_part hhigh
      (η := SimplexCategory.mkOfLeComp 0 1 3 (by decide) (by decide)) (by decide)
      (by decide)).symm
    (subsimplex_congr_part hhigh
      (η := SimplexCategory.mkOfLeComp 0 3 4 (by decide) (by decide)) (by decide)
      (by decide)).symm
    (subsimplex_congr_part hlow
      (η := SimplexCategory.mkOfLeComp 1 3 4 (by decide) (by decide)) (by decide)
      (by decide)).symm
    (subsimplex_congr_part hlow
      (η := SimplexCategory.mkOfLeComp 0 1 4 (by decide) (by decide)) (by decide)
      (by decide)).symm
  have eu := unit_pasting_eq (A := triangleCalculus hX hN) (β := β) (t₁₃₄ := t₁₃₄)
    (t₀₁₄ := t₀₁₄) (t₀₁₃ := s₀₁₃) (t₀₃₄ := s₀₃₄)
    (exists_tetrahedron Q 0 1 3 4 (by decide) (by decide) (by decide)) u'
  have ev := counit_pasting_eq (A := triangleCalculus hX hN) (α' := α') (t₂₃₅ := t₂₃₅)
    (t₂₅₆ := t₂₅₆) (t₃₅₆ := s₃₅₆) (t₂₃₆ := s₂₃₆)
    (exists_tetrahedron Q 2 3 5 6 (by decide) (by decide) (by decide)) v
  refine isAdjointPair_of_isZigzag hX hN first ?_
  exact cast (by rw [eu, ev]) second

end Canon.MultiSimplicialSpace
