import Canon.Lemmas.TensorCat.MignardSchauenburg.ShiftEntries

/-!
# Double braidings as functions of shifts, and braided functors

Let `η` be one-dimensional and act trivially at the degrees of a central object `X`, and let
`φ : η ⊗ X ≅ X` be diagonal with scalars `c`. If the double braiding of `X` with itself is
diagonal and its entry at `(i, y)` is a fixed polynomial in `c i / c y`, the same polynomial
gives the double braiding of the image of `X` under a linear braided functor, in the scalars of
the transported isomorphism.
-/

universe u v v'

open CategoryTheory MonoidalCategory groupCohomology Functor.LaxMonoidal

namespace TensorCat

/-- An invertible `φ : η ⊗ X ⟶ X` has a shift. -/
theorem exists_isShift {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {η X : C} (φ : η ⊗ X ⟶ X) [IsIso φ] : ∃ R : End (X ⊗ X), IsShift φ R := by
  refine ⟨X ◁ inv φ ≫ (α_ X η X).inv ≫ (β_ η X).inv ▷ X ≫ φ ▷ X, ?_⟩
  unfold IsShift
  simp [← MonoidalCategory.whiskerLeft_comp_assoc]

namespace VecG

open DrinfeldCenter

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The data of a diagonal morphism `φ : η ⊗ X ⟶ X` out of a one-dimensional `η` that acts
trivially at the degrees of `X`, with non-zero scalars `c`. -/
structure IsDiagonalAction (η X : DrinfeldCenter (VecG k ω)) (φ : η ⊗ X ⟶ X)
    (e₀ : centerι η) (c : centerι X → k) : Prop where
  /-- The object `η` is one-dimensional. -/
  unique : ∀ e : centerι η, e = e₀
  /-- The morphism is diagonal. -/
  entry_self : ∀ i, centerMat φ (e₀, i) i = c i
  /-- The morphism has no entry off the diagonal. -/
  entry_ne : ∀ i i', i ≠ i' → centerMat φ (e₀, i) i' = 0
  /-- The scalars are not zero. -/
  ne_zero : ∀ i, c i ≠ 0
  /-- The object `η` acts trivially at the degrees of `X`. -/
  lineMat : ∀ i, centerLineMat η (centerDeg X i) e₀ e₀ = 1
  /-- The associator is trivial between the degrees involved. -/
  cocycle : ∀ i y, ω.1 (centerDeg X i) (centerDeg η e₀) (centerDeg X y) = 1

open scoped Classical in
/-- The shift of a diagonal action is diagonal, with the ratios of the scalars. -/
theorem IsDiagonalAction.centerMat_shift {η X : DrinfeldCenter (VecG k ω)} {φ : η ⊗ X ⟶ X}
    {e₀ : centerι η} {c : centerι X → k} (h : IsDiagonalAction η X φ e₀ c) {R : End (X ⊗ X)}
    (hR : IsShift φ R) (p q : centerι X × centerι X) :
    centerMat R p q = if p = q then c p.1 / c p.2 else 0 := by
  have hφ : ∀ i i', centerMat φ (e₀, i) i' = if i = i' then c i else 0 := fun i i' => by
    by_cases hi : i = i'
    · subst hi
      rw [if_pos rfl]
      exact h.entry_self i
    · rw [if_neg hi]
      exact h.entry_ne i i' hi
  have e := centerMat_isShift hR e₀ h.unique c hφ h.lineMat h.cocycle p.1 p.2 q.1 q.2
  by_cases hpq : p = q
  · rw [if_pos hpq]
    subst hpq
    rw [if_pos ⟨rfl, rfl⟩] at e
    exact eq_div_iff_mul_eq (h.ne_zero p.2) |>.mpr ((mul_comm _ _).trans e)
  · rw [if_neg hpq]
    rw [if_neg fun h' => hpq (Prod.ext h'.1 h'.2)] at e
    exact (mul_eq_zero.mp e).resolve_left (h.ne_zero p.2)

variable {G' : Type v'} [Group G'] {ω' : mulCocycles₃ G' kˣ}

open scoped Classical in
/-- A polynomial dependence of the double braiding on the ratios of a diagonal action is carried
by a linear braided functor, and isomorphisms with the images, to the transported diagonal
action. -/
theorem doubleBraiding_eq_eval_map
    (F : DrinfeldCenter (VecG k ω) ⥤ DrinfeldCenter (VecG k ω')) [F.Braided] [F.Additive]
    [F.Linear k] {η X : DrinfeldCenter (VecG k ω)} {φ : η ⊗ X ⟶ X} [IsIso φ]
    {e₀ : centerι η} {c : centerι X → k} (h : IsDiagonalAction η X φ e₀ c)
    {η' X' : DrinfeldCenter (VecG k ω')} (a : F.obj η ≅ η') (b : F.obj X ≅ X')
    {e₀' : centerι η'} {c' : centerι X' → k}
    (h' : IsDiagonalAction η' X' ((a.inv ⊗ₘ b.inv) ≫ (μ F η X ≫ F.map φ) ≫ b.hom) e₀' c')
    (P : Polynomial k)
    (hP : ∀ p q : centerι X × centerι X,
      centerMat ((β_ X X).hom ≫ (β_ X X).hom) p q =
        if p = q then P.eval (c p.1 / c p.2) else 0)
    (p q : centerι X' × centerι X') :
    centerMat ((β_ X' X').hom ≫ (β_ X' X').hom) p q =
      if p = q then P.eval (c' p.1 / c' p.2) else 0 := by
  obtain ⟨R, hR⟩ := exists_isShift φ
  have hsrc : Polynomial.aeval R P = (β_ X X).hom ≫ (β_ X X).hom := by
    refine DrinfeldCenter.hom_ext (hom_ext fun p q => ?_)
    exact (centerMat_aeval R _ (fun p q => h.centerMat_shift hR p q) P p q).trans (hP p q).symm
  obtain ⟨R₁, hR₁, hR₁P⟩ := exists_isShift_map_aeval k F hR hsrc
  obtain ⟨R', hR', hR'P⟩ := exists_isShift_congr_iso_aeval k a b hR₁ hR₁P
  exact (congrArg (fun f : End (X' ⊗ X') => centerMat f p q) hR'P).symm.trans
    (centerMat_aeval R' _ (fun p q => h'.centerMat_shift hR' p q) P p q)

end VecG

end TensorCat
