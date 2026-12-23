import Canon.Lemmas.MatrixFactorization.Cancellation

/-!
# Gaussian elimination down to one summand

A split cochain complex whose matrix of the differential has invertible entries along two
injections `a, b : J → T` with disjoint images, and vanishing entries from `a j` to `b j'` for
`j ≠ j'`, and whose summands outside the two images and one index `k₀` are zero objects, is
isomorphic in the homotopy category to its summand at `k₀`, placed in its degree
(`Splitting.nonempty_iso_single_of_cancel`).  This is `Splitting.nonempty_iso_quotient_of_cancel`
after the summands are reindexed as `(Unit ⊕ Z) ⊕ (J ⊕ J)`; the reduced matrix vanishes for
degree reasons.

The file also has the transport of a splitting along isomorphisms of its summands
(`Splitting.ofIso`) and the splitting with further zero summands (`Splitting.sumZero`).
-/

open CategoryTheory

universe v u

namespace MatrixFactorization

namespace Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] {X : CochainComplex C ℤ}

/-- Transport of a splitting along isomorphisms of its summands. -/
def ofIso {T : Type} [Fintype T] (S : Splitting X T) (obj' : T → C)
    (α : ∀ t, S.obj t ≅ obj' t) : Splitting X T where
  obj := obj'
  deg := S.deg
  ι k t := (α t).inv ≫ S.ι k t
  π k t := S.π k t ≫ (α t).hom
  ι_π_self t := by
    rw [Category.assoc, ← Category.assoc (S.ι _ _), S.ι_π_self, Category.id_comp,
      Iso.inv_hom_id]
  ι_π_of_ne k t t' h := by
    rw [Category.assoc, ← Category.assoc (S.ι _ _), S.ι_π_of_ne k t t' h, Limits.zero_comp,
      Limits.comp_zero]
  ι_eq_zero k t h := by rw [S.ι_eq_zero k t h, Limits.comp_zero]
  π_eq_zero k t h := by rw [S.π_eq_zero k t h, Limits.zero_comp]
  sum_π_ι k := by
    rw [← S.sum_π_ι k]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Category.assoc, Iso.hom_inv_id_assoc]

/-- The matrix of the differential for a splitting transported along isomorphisms of the
summands: the old matrix, conjugated. -/
theorem ofIso_mat {T : Type} [Fintype T] (S : Splitting X T) (obj' : T → C)
    (α : ∀ t, S.obj t ≅ obj' t) (t t' : T) :
    (S.ofIso obj' α).mat t t' = (α t).inv ≫ S.mat t t' ≫ (α t').hom := by
  show ((α t).inv ≫ S.ι (S.deg t) t) ≫ X.d (S.deg t) (S.deg t + 1) ≫
    S.π (S.deg t + 1) t' ≫ (α t').hom = _
  unfold mat
  simp only [Category.assoc]

/-- A splitting with further summands that are zero objects, in any degrees. -/
def sumZero {T Z : Type} [Fintype T] [Fintype Z] (S : Splitting X T) (obj₀ : Z → C)
    (deg₀ : Z → ℤ) (h₀ : ∀ z, Limits.IsZero (obj₀ z)) : Splitting X (T ⊕ Z) where
  obj := Sum.elim S.obj obj₀
  deg := Sum.elim S.deg deg₀
  ι k x := match x with
    | Sum.inl t => S.ι k t
    | Sum.inr _ => 0
  π k x := match x with
    | Sum.inl t => S.π k t
    | Sum.inr _ => 0
  ι_π_self x := by
    cases x with
    | inl t => exact S.ι_π_self t
    | inr z => exact (h₀ z).eq_of_src _ _
  ι_π_of_ne k x x' h := by
    cases x with
    | inl t =>
      cases x' with
      | inl t' => exact S.ι_π_of_ne k t t' fun h' => h (congrArg Sum.inl h')
      | inr z' => exact Limits.comp_zero
    | inr z => exact Limits.zero_comp
  ι_eq_zero k x h := by
    cases x with
    | inl t => exact S.ι_eq_zero k t h
    | inr z => rfl
  π_eq_zero k x h := by
    cases x with
    | inl t => exact S.π_eq_zero k t h
    | inr z => rfl
  sum_π_ι k := by
    rw [Fintype.sum_sum_type, ← S.sum_π_ι k]
    refine (add_eq_left.mpr (Finset.sum_eq_zero fun z _ => ?_))
    exact Limits.zero_comp

variable [Limits.HasZeroObject C]

/-- **Gaussian elimination down to one summand.**  Let `X` be a complex split over `T`, and let
`a, b : J → T` be two injections with disjoint images that miss `k₀`, such that the matrix of
the differential has invertible entries from `a j` to `b j` and vanishes from `a j` to `b j'`
for `j ≠ j'`, and such that the summands outside `k₀` and the two images are zero objects.
Then `X` is isomorphic, in the homotopy category, to the summand at `k₀` placed in its degree. -/
theorem nonempty_iso_single_of_cancel {T : Type} [Fintype T] [DecidableEq T] (S : Splitting X T)
    {J : Type} [Fintype J] [DecidableEq J] (k₀ : T) (a b : J → T)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ j j', a j ≠ b j') (hka : ∀ j, a j ≠ k₀) (hkb : ∀ j, b j ≠ k₀)
    (hzero : ∀ t, t ≠ k₀ → (∀ j, a j ≠ t) → (∀ j, b j ≠ t) → Limits.IsZero (S.obj t))
    (hdeg : ∀ j, S.deg (b j) = S.deg (a j) + 1)
    (Ψ : ∀ j, S.obj (b j) ⟶ S.obj (a j))
    (h₁ : ∀ j, S.mat (a j) (b j) ≫ Ψ j = 𝟙 (S.obj (a j)))
    (h₂ : ∀ j, Ψ j ≫ S.mat (a j) (b j) = 𝟙 (S.obj (b j)))
    (hoff : ∀ j j', j ≠ j' → S.mat (a j) (b j') = 0) :
    Nonempty ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj X ≅
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single C (ComplexShape.up ℤ) (S.deg k₀)).obj (S.obj k₀))) := by
  classical
  -- the summands other than `k₀` and the two images
  let Z : Type := {t : T // t ≠ k₀ ∧ (∀ j, a j ≠ t) ∧ ∀ j, b j ≠ t}
  let f : (Unit ⊕ Z) ⊕ (J ⊕ J) → T :=
    Sum.elim (Sum.elim (fun _ => k₀) Subtype.val) (Sum.elim a b)
  have hf : Function.Bijective f := by
    constructor
    · rintro ((⟨⟩ | z) | (j | j)) ((⟨⟩ | z') | (j' | j')) h
      · rfl
      · exact absurd h.symm z'.2.1
      · exact absurd h.symm (hka j')
      · exact absurd h.symm (hkb j')
      · exact absurd h z.2.1
      · exact congrArg (fun z => Sum.inl (Sum.inr z)) (Subtype.ext h)
      · exact absurd h.symm (z.2.2.1 j')
      · exact absurd h.symm (z.2.2.2 j')
      · exact absurd h (hka j)
      · exact absurd h (z'.2.2.1 j)
      · exact congrArg (fun j => Sum.inr (Sum.inl j)) (ha h)
      · exact absurd h (hab j j')
      · exact absurd h (hkb j)
      · exact absurd h (z'.2.2.2 j)
      · exact absurd h.symm (hab j' j)
      · exact congrArg (fun j => Sum.inr (Sum.inr j)) (hb h)
    · intro t
      by_cases h0 : t = k₀
      · exact ⟨Sum.inl (Sum.inl ()), h0.symm⟩
      · by_cases h1 : ∃ j, a j = t
        · obtain ⟨j, hj⟩ := h1
          exact ⟨Sum.inr (Sum.inl j), hj⟩
        · by_cases h2 : ∃ j, b j = t
          · obtain ⟨j, hj⟩ := h2
            exact ⟨Sum.inr (Sum.inr j), hj⟩
          · exact ⟨Sum.inl (Sum.inr ⟨t, h0, fun j hj => h1 ⟨j, hj⟩, fun j hj => h2 ⟨j, hj⟩⟩),
              rfl⟩
  let S₁ : Splitting X ((Unit ⊕ Z) ⊕ (J ⊕ J)) := S.reindex (Equiv.ofBijective f hf).symm
  have hZ : ∀ z : Z, Limits.IsZero (S.obj z.1) := fun z => hzero z.1 z.2.1 z.2.2.1 z.2.2.2
  let S₂ : Splitting ((HomologicalComplex.single C (ComplexShape.up ℤ) (S.deg k₀)).obj
      (S.obj k₀)) (Unit ⊕ Z) :=
    (Splitting.single (S.obj k₀) (S.deg k₀)).sumZero (fun z : Z => S.obj z.1)
      (fun z => S.deg z.1) hZ
  -- the inverse of the block `A → B`: diagonal
  let Ψ' : ∀ (j j' : J), S.obj (b j) ⟶ S.obj (a j') :=
    fun j j' => if h : j = j' then Ψ j ≫ eqToHom (by rw [h]) else 0
  have hΨ'_self : ∀ j, Ψ' j j = Ψ j := by
    intro j
    simp only [Ψ', dif_pos, eqToHom_refl, Category.comp_id]
  have hΨ'_ne : ∀ j j', j ≠ j' → Ψ' j j' = 0 := by
    intro j j' h
    simp only [Ψ', dif_neg h]
  have hΦΨ : ∀ j j', ∑ j'', S.mat (a j) (b j'') ≫ Ψ' j'' j' = S.delta (a j) (a j') := by
    intro j j'
    rw [Finset.sum_eq_single j']
    · rw [hΨ'_self]
      by_cases h : j = j'
      · subst h
        exact (h₁ j).trans (S.delta_self _).symm
      · rw [hoff j j' h, Limits.zero_comp]
        exact (S.delta_of_ne fun h' => h (ha h')).symm
    · intro j'' _ h
      rw [hΨ'_ne j'' j' h, Limits.comp_zero]
    · intro h
      exact absurd (Finset.mem_univ j') h
  have hΨΦ : ∀ j j', ∑ j'', Ψ' j j'' ≫ S.mat (a j'') (b j') = S.delta (b j) (b j') := by
    intro j j'
    rw [Finset.sum_eq_single j]
    · rw [hΨ'_self]
      by_cases h : j = j'
      · subst h
        exact (h₂ j).trans (S.delta_self _).symm
      · rw [hoff j j' h, Limits.comp_zero]
        exact (S.delta_of_ne fun h' => h (hb h')).symm
    · intro j'' _ h
      rw [hΨ'_ne j j'' (Ne.symm h), Limits.zero_comp]
    · intro h
      exact absurd (Finset.mem_univ j) h
  -- the reduced matrix vanishes, by degrees
  have hk₀ : S.mat k₀ k₀ - ∑ j, ∑ j', S.mat k₀ (b j) ≫ Ψ' j j' ≫ S.mat (a j') k₀ = 0 := by
    rw [S.mat_eq_zero (by omega), zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases h : j = j'
    · subst h
      by_cases hd : S.deg (b j) = S.deg k₀ + 1
      · rw [S.mat_eq_zero (t := a j) (t' := k₀) (by have := hdeg j; omega), Limits.comp_zero,
          Limits.comp_zero]
      · rw [S.mat_eq_zero hd, Limits.zero_comp]
    · rw [hΨ'_ne j j' h, Limits.zero_comp, Limits.comp_zero]
  refine S₁.nonempty_iso_quotient_of_cancel S₂
    (fun k => match k with
      | Sum.inl _ => Iso.refl _
      | Sum.inr _ => Iso.refl _)
    (fun k => match k with
      | Sum.inl _ => rfl
      | Sum.inr _ => rfl) Ψ' hΦΨ hΨΦ (fun k k' => ?_)
  cases k with
  | inl u =>
    cases k' with
    | inl u' =>
      refine Eq.trans ?_ hk₀.symm
      rw [S₂.mat_eq_zero (t := Sum.inl u) (t' := Sum.inl u')
        (show S.deg k₀ ≠ S.deg k₀ + 1 by omega), Limits.zero_comp, Limits.comp_zero]
      rfl
    | inr z' => exact (hZ z').eq_of_tgt _ _
  | inr z => exact (hZ z).eq_of_src _ _

end Splitting

end MatrixFactorization
