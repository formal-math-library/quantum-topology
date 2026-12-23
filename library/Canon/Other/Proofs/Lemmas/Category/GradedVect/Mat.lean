import Canon.Other.Proofs.Category.GradedVect
import Canon.Other.Proofs.Lemmas.Category.Mat.Linear
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple

/-!
# Formal direct sums in a split category as graded spaces

If a family `s` indexed by `L` splits a linear category `A`, the formal direct sums of objects of
`A` are equivalent to finite-dimensional `L`-graded spaces: a basis vector of degree `x` stands for
a summand `s x`.
-/

open CategoryTheory Limits

noncomputable section

namespace Canon

universe w v u

variable {k : Type w} [Field k] {L : Type} {A : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] (s : L → A)

attribute [local instance] Mat_.linear

open scoped Classical in
/-- The entry of the matrix of summands that a scalar between two degrees stands for. -/
def lineEntry (x y : L) (c : k) : s x ⟶ s y :=
  if h : x = y then c • eqToHom (congrArg s h) else 0

/-- Between different degrees the entry vanishes. -/
theorem lineEntry_of_ne {x y : L} (h : x ≠ y) (c : k) : lineEntry s x y c = 0 :=
  dif_neg h

open scoped Classical in
/-- Entries compose by multiplying scalars. -/
theorem lineEntry_comp (x y z : L) (a b : k) :
    lineEntry s x y a ≫ lineEntry s y z b =
      if x = y ∧ y = z then lineEntry s x z (a * b) else 0 := by
  by_cases h : x = y
  · subst h
    by_cases h' : x = z
    · subst h'
      simp [lineEntry, smul_smul, mul_comm]
    · simp [lineEntry, h']
  · simp [lineEntry, h]

/-- The formal direct sum of members of a family given by a based graded space. -/
def gradedLines : GradedVect k L ⥤ Mat_ A where
  obj X := ⟨X.Index, fun i => s (X.degree i)⟩
  map {X Y} f := fun i j => lineEntry s (X.degree i) (Y.degree j) (GradedVect.matrix f i j)
  map_id X := by
    classical
    refine Mat_.hom_ext _ _ fun i j => ?_
    by_cases h : i = j
    · subst h
      rw [Mat_.id_apply_self]
      simp [lineEntry, GradedVect.matrix_id_apply]
    · rw [Mat_.id_apply_of_ne _ _ _ h]
      simp [lineEntry, GradedVect.matrix_id_apply, h]
  map_comp {X Y Z} f g := by
    classical
    refine Mat_.hom_ext _ _ fun i j => ?_
    refine Eq.trans ?_ (Mat_.comp_apply _ _ i j).symm
    simp only [lineEntry_comp]
    by_cases h : X.degree i = Z.degree j
    · rw [GradedVect.matrix_comp, Matrix.mul_apply]
      simp only [lineEntry, dif_pos h, Finset.sum_smul]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h1 : X.degree i = Y.degree z
      · rw [if_pos ⟨h1, h1.symm.trans h⟩]
      · rw [GradedVect.matrix_eq_zero f h1, zero_mul, zero_smul, if_neg fun e => h1 e.1]
    · rw [lineEntry_of_ne s h]
      exact (Finset.sum_eq_zero fun z _ => if_neg fun e => h (e.1.trans e.2)).symm

instance : (gradedLines s (k := k)).Additive where
  map_add {X Y f g} := Mat_.hom_ext _ _ fun i j => by
    show lineEntry s _ _ _ = lineEntry s _ _ _ + lineEntry s _ _ _
    by_cases h : X.degree i = Y.degree j
    · simp [lineEntry, h]
      exact add_smul _ _ _
    · simp [lineEntry, h]

instance : (gradedLines s (k := k)).Linear k where
  map_smul {X Y} f c := Mat_.hom_ext _ _ fun i j => by
    show lineEntry s _ _ _ = c • lineEntry s _ _ _
    by_cases h : X.degree i = Y.degree j
    · simp [lineEntry, h, smul_smul]
      rfl
    · simp [lineEntry, h]

variable {s}

/-- Every object splits into members with orthonormal projections and inclusions. -/
theorem IsSplittingFamily.exists_orthonormal_total (hs : IsSplittingFamily k s) (Z : A) :
    ∃ (n : ℕ) (idx : Fin n → L) (p : ∀ a, Z ⟶ s (idx a)) (q : ∀ a, s (idx a) ⟶ Z),
      ∑ a, p a ≫ q a = 𝟙 Z ∧
      ∀ a b, q a ≫ p b = if h : a = b then eqToHom (congrArg (s ∘ idx) h) else 0 := by
  obtain ⟨n, idx, b, ⟨hb⟩, hpt⟩ := hs.exists_fin_bicone Z
  subst hpt
  exact ⟨n, idx, b.π, b.ι, IsBilimit.total hb, fun a c => by convert b.ι_π a c using 2⟩

/-- A split category's formal direct sums are the graded spaces on the members of the family. -/
theorem gradedLines_isEquivalence (hs : IsSplittingFamily k s) :
    (gradedLines s (k := k)).IsEquivalence := by
  classical
  have : (gradedLines s (k := k)).Faithful :=
    { map_injective := fun {X Y} f g hfg => GradedVect.hom_ext fun i j => by
        by_cases h : X.degree i = Y.degree j
        · have := congrFun (congrFun hfg i) j
          change lineEntry s _ _ _ = lineEntry s _ _ _ at this
          simp only [lineEntry, dif_pos h] at this
          have := congrArg (fun z => z ≫ eqToHom (congrArg s h).symm) this
          simp only [Linear.smul_comp, eqToHom_trans, eqToHom_refl] at this
          exact smul_left_injective k (hs.id_ne_zero _) this
        · rw [GradedVect.matrix_eq_zero f h, GradedVect.matrix_eq_zero g h] }
  have : (gradedLines s (k := k)).Full :=
    { map_surjective := fun {X Y} F => by
        choose c hc using fun (i : X.Index) (j : Y.Index) (h : X.degree i = Y.degree j) =>
          hs.exists_smul (X.degree i) (F i j ≫ eqToHom (congrArg s h).symm)
        refine ⟨GradedVect.homMk (fun i j => if h : X.degree i = Y.degree j then c i j h else 0)
          (fun i j h => dif_neg h), Mat_.hom_ext _ _ fun i j => ?_⟩
        show lineEntry s _ _ _ = F i j
        by_cases h : X.degree i = Y.degree j
        · simp only [lineEntry, dif_pos h]
          change (if h : X.degree i = Y.degree j then c i j h else 0) • _ = _
          rw [dif_pos h]
          have := congrArg (fun z => z ≫ eqToHom (congrArg s h)) (hc i j h)
          simp only [Linear.smul_comp, Category.id_comp] at this
          exact this.symm.trans ((Category.assoc _ _ _).trans
            ((congrArg (F i j ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)))
        · rw [lineEntry_of_ne s h]
          exact (hs.eq_zero _ _ h (F i j)).symm }
  have : (gradedLines s (k := k)).EssSurj :=
    { mem_essImage := fun M => by
        choose n idx p q hpq hdual using fun i : M.ι => hs.exists_orthonormal_total (M.X i)
        let X : GradedVect k L := ⟨Σ i, Fin (n i), fun a => idx a.1 a.2⟩
        suffices h : Nonempty
            (({ ι := Σ i, Fin (n i), X := fun a => s (idx a.1 a.2) } : Mat_ A) ≅ M) from ⟨X, h⟩
        let N : Mat_ A := { ι := Σ i, Fin (n i), X := fun a => s (idx a.1 a.2) }
        let F : N ⟶ M := fun a i =>
          if h : a.1 = i then q a.1 a.2 ≫ eqToHom (congrArg M.X h) else 0
        let G : M ⟶ N := fun i a =>
          if h : i = a.1 then eqToHom (congrArg M.X h) ≫ p a.1 a.2 else 0
        have hF : ∀ a i, F a i =
            if h : a.1 = i then q a.1 a.2 ≫ eqToHom (congrArg M.X h) else 0 := fun _ _ => rfl
        have hG : ∀ i a, G i a =
            if h : i = a.1 then eqToHom (congrArg M.X h) ≫ p a.1 a.2 else 0 := fun _ _ => rfl
        refine ⟨⟨F, G, Mat_.hom_ext _ _ fun a b => ?_, Mat_.hom_ext _ _ fun i j => ?_⟩⟩
        · rw [Mat_.comp_apply,
            Finset.sum_eq_single a.1 (fun z _ hz => by simp [hF, Ne.symm hz]) (by simp)]
          obtain ⟨i, a⟩ := a
          obtain ⟨j, b⟩ := b
          by_cases h : i = j
          · subst h
            by_cases hab : a = b
            · subst hab
              rw [Mat_.id_apply_self]
              simp [hF, hG, hdual]
            · rw [Mat_.id_apply_of_ne _ _ _ (by simpa using hab)]
              simp [hF, hG, hdual, hab]
          · rw [Mat_.id_apply_of_ne _ _ _ (by simp [h])]
            simp [hG, h]
        · rw [Mat_.comp_apply, Fintype.sum_sigma,
            Finset.sum_eq_single i (fun z _ hz => by simp [hG, Ne.symm hz]) (by simp)]
          by_cases h : i = j
          · subst h
            rw [Mat_.id_apply_self, ← hpq i]
            simp [hF, hG]
          · rw [Mat_.id_apply_of_ne _ _ _ h]
            simp [hF, h] }
  exact {}

end Canon

end
