/-
Sequences of intervals in the category of chains of a category of oriented families.
-/
import Canon.ChainFactorization.CalabiYau.AssociatedCategory
import Canon.Lemmas.ChainFactorization.DerivedExtension.Induced
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedMonoidal

/-!
# Sequences of intervals as objects of the category of chains

## Main definitions

* `StatementNotions.OpenModuli.Universal.sequence`: a sequence of intervals as an object.
* `StatementNotions.OpenModuli.Universal.perm`: the strips of a permutation of intervals.
* `StatementNotions.OpenModuli.Universal.beside`: a morphism beside the strips of further intervals.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}

section Strips

variable {X X' Y Y' Z : ChainCategory S K d}

/-- The strips of an identification of boundaries. -/
def strips (e : BoundaryIso X.boundary.1 Y.boundary.1) : X ⟶ Y := S.stripChain K d e

theorem strips_comp (e : BoundaryIso X.boundary.1 Y.boundary.1)
    (f : BoundaryIso Y.boundary.1 Z.boundary.1) : strips e ≫ strips f = strips (e.trans f) :=
  S.comp_stripChain_stripChain e f

theorem tensorHom_strips (e : BoundaryIso X.boundary.1 X'.boundary.1)
    (f : BoundaryIso Y.boundary.1 Y'.boundary.1) : tensorHom (strips e) (strips f) =
      strips (X := tensorObj X Y) (Y := tensorObj X' Y') (e.union f) :=
  S.union_stripChain e f

theorem strips_mem (e : BoundaryIso X.boundary.1 Y.boundary.1) : strips e ∈ homDeg X Y 0 :=
  S.stripChain_mem e

theorem d_strips (e : BoundaryIso X.boundary.1 Y.boundary.1) :
    ChainDGCategory.d X Y (strips e) = 0 :=
  S.boundary_stripChain e

theorem tensorHom_id_comp (f : Y ⟶ Y') (g : Y' ⟶ Z) :
    tensorHom (𝟙 X) f ≫ tensorHom (𝟙 X) g = tensorHom (𝟙 X) (f ≫ g) := by
  rw [Splitting.tensorHom_comp_zero _ _ (id_mem X), Category.id_comp]

end Strips

section Sequences

variable {a a' b b' c c' e : List (L × L)}

/-- A sequence of intervals as an object. -/
def sequence (a : List (L × L)) : ChainCategory S K d := ⟨⟨openBoundary a, rfl⟩⟩

/-- The strips of a permutation of intervals. -/
def perm (σ : IntervalPerm a b) : (sequence a : ChainCategory S K d) ⟶ sequence b :=
  strips σ.boundaryIso

theorem perm_refl : perm (IntervalPerm.refl a) = 𝟙 (sequence a : ChainCategory S K d) := rfl

theorem perm_mem (σ : IntervalPerm a b) :
    (perm σ : (sequence a : ChainCategory S K d) ⟶ _) ∈ homDeg (sequence a) (sequence b) 0 :=
  strips_mem _

theorem perm_comp (σ : IntervalPerm a b) (τ : IntervalPerm b c) :
    (perm σ : (sequence a : ChainCategory S K d) ⟶ _) ≫ perm τ = perm (σ.trans τ) :=
  strips_comp (X := sequence a) (Y := sequence b) (Z := sequence c) σ.boundaryIso τ.boundaryIso

theorem perm_comp_assoc (σ : IntervalPerm a b) (τ : IntervalPerm b c) {X : ChainCategory S K d}
    (f : sequence c ⟶ X) : perm σ ≫ perm τ ≫ f = perm (σ.trans τ) ≫ f := by
  rw [← Category.assoc, perm_comp]

theorem perm_ofEq_symm_comp (h : a = b) {X : ChainCategory S K d} (f : sequence a ⟶ X) :
    perm (IntervalPerm.ofEq h) ≫ perm (IntervalPerm.ofEq h.symm) ≫ f = f := by
  subst h
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- The identification of a union of sequences with their concatenation. -/
def join (a b : List (L × L)) :
    tensorObj (sequence a : ChainCategory S K d) (sequence b) ⟶ sequence (a ++ b) :=
  strips (X := tensorObj (sequence a) (sequence b)) (appendIso a b)

/-- The identification of a concatenation with the union. -/
def unjoin (a b : List (L × L)) :
    (sequence (a ++ b) : ChainCategory S K d) ⟶ tensorObj (sequence a) (sequence b) :=
  strips (Y := tensorObj (sequence a) (sequence b)) (appendIso a b).symm

theorem join_unjoin : join a b ≫ unjoin a b =
    𝟙 (tensorObj (sequence a) (sequence b) : ChainCategory S K d) :=
  (strips_comp (X := tensorObj (sequence a) (sequence b)) (Y := sequence (a ++ b))
    (Z := tensorObj (sequence a) (sequence b)) _ _).trans
      (congrArg _ (BoundaryIso.self_trans_symm _))

theorem unjoin_join : unjoin a b ≫ join a b = 𝟙 (sequence (a ++ b) : ChainCategory S K d) :=
  (strips_comp (X := sequence (a ++ b)) (Y := tensorObj (sequence a) (sequence b))
    (Z := sequence (a ++ b)) _ _).trans (congrArg _ (BoundaryIso.symm_trans_self _))

theorem eq_of_comp_join {X : ChainCategory S K d} {f g : X ⟶ tensorObj (sequence a) (sequence b)}
    (h : f ≫ join a b = g ≫ join a b) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← join_unjoin, ← Category.assoc, h,
    Category.assoc]

/-- A morphism beside the strips of the intervals `c`. -/
def beside (c : List (L × L)) (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    (sequence (c ++ a) : ChainCategory S K d) ⟶ sequence (c ++ b) :=
  unjoin c a ≫ tensorHom (𝟙 (sequence c)) f ≫ join c b

theorem beside_comp (f : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (g : sequence b ⟶ sequence e) : beside c (f ≫ g) = beside c f ≫ beside c g := by
  rw [beside, beside, beside, ← tensorHom_id_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (join c b), join_unjoin, Category.id_comp]

theorem beside_id : beside c (𝟙 (sequence a : ChainCategory S K d)) = 𝟙 _ := by
  rw [beside, tensorHom_id, Category.id_comp, unjoin_join]

theorem beside_zero : beside c (0 : (sequence a : ChainCategory S K d) ⟶ sequence b) = 0 := by
  simp [beside]

theorem beside_add (f g : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    beside c (f + g) = beside c f + beside c g := by
  simp [beside]

theorem beside_smul (r : K) (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    beside c (r • f) = r • beside c f := by
  simp [beside]

theorem beside_units_smul (r : ℤˣ) (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    beside c (r • f) = r • beside c f := by
  rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul K, beside_smul,
    Int.cast_smul_eq_zsmul]

/-- Concatenation commutes with permutations of the two sequences. -/
theorem tensorHom_perm_join (σ : IntervalPerm a a') (τ : IntervalPerm b b') :
    tensorHom (perm σ : (sequence a : ChainCategory S K d) ⟶ _) (perm τ) ≫ join a' b' =
      join a b ≫ perm (σ.append τ) := by
  refine (congrArg (· ≫ join a' b') (tensorHom_strips (X := sequence a) (X' := sequence a')
    (Y := sequence b) (Y' := sequence b') σ.boundaryIso τ.boundaryIso)).trans ?_
  refine (strips_comp (X := tensorObj (sequence a) (sequence b))
    (Y := tensorObj (sequence a') (sequence b')) (Z := sequence (a' ++ b')) _ _).trans ?_
  refine Eq.trans ?_ (strips_comp (X := tensorObj (sequence a) (sequence b))
    (Y := sequence (a ++ b)) (Z := sequence (a' ++ b')) _ _).symm
  refine congrArg _ (TheoryCalabiYau.boundaryIso_ext rfl fun o => ?_)
  refine Eq.trans ?_ (IntervalPerm.pos_append σ τ _).symm
  exact BoundaryIso.union_intervals_val σ.boundaryIso τ.boundaryIso o

theorem beside_perm (σ : IntervalPerm a b) :
    beside c (perm σ : (sequence a : ChainCategory S K d) ⟶ _) =
      perm ((IntervalPerm.refl c).append σ) := by
  rw [beside, ← perm_refl, tensorHom_perm_join, ← Category.assoc, unjoin_join, Category.id_comp]

theorem perm_beside (σ : IntervalPerm c c') (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    beside c f ≫ perm (σ.append (IntervalPerm.refl b)) =
      perm (σ.append (IntervalPerm.refl a)) ≫ beside c' f := by
  have h : ∀ b : List (L × L), unjoin c b ≫ tensorHom (perm σ) (𝟙 (sequence b)) =
      (perm (σ.append (IntervalPerm.refl b)) : (sequence (c ++ b) : ChainCategory S K d) ⟶ _) ≫
        unjoin c' b := fun b => by
    rw [← Category.comp_id (tensorHom _ _), ← join_unjoin, ← Category.assoc _ (join c' b),
      ← perm_refl, tensorHom_perm_join, ← Category.assoc, ← Category.assoc, unjoin_join,
      Category.id_comp]
  rw [beside, beside, ← Category.assoc (perm _), ← h, Category.assoc, Category.assoc,
    Category.assoc, ← tensorHom_perm_join, ← Category.assoc (tensorHom _ _),
    ← Category.assoc (tensorHom _ _),
    Splitting.tensorHom_comp_zero _ _ (id_mem _), perm_refl,
    Splitting.tensorHom_comp_zero _ _ (perm_mem σ)]
  simp

/-- Concatenation is associative. -/
theorem join_assoc (c c' a : List (L × L)) :
    tensorHom (join c c') (𝟙 (sequence a : ChainCategory S K d)) ≫ join (c ++ c') a ≫
        perm (IntervalPerm.ofEq (List.append_assoc c c' a)) =
      (associator (sequence c) (sequence c') (sequence a)).hom ≫
        tensorHom (𝟙 (sequence c : ChainCategory S K d)) (join c' a) ≫ join c (c' ++ a) := by
  let s (b : List (L × L)) : ChainCategory S K d := sequence b
  refine (congrArg₂ (· ≫ ·) (tensorHom_strips (X := tensorObj (s c) (s c')) (X' := s (c ++ c'))
    (Y := s a) (Y' := s a) (appendIso c c') (BoundaryIso.refl _)) (strips_comp
      (X := tensorObj (s (c ++ c')) (s a)) (Y := s ((c ++ c') ++ a)) (Z := s (c ++ (c' ++ a)))
      (appendIso _ _) (IntervalPerm.ofEq _).boundaryIso)).trans ?_
  refine (strips_comp (X := tensorObj (tensorObj (s c) (s c')) (s a))
    (Y := tensorObj (s (c ++ c')) (s a)) (Z := s (c ++ (c' ++ a))) _ _).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (tensorHom_strips (X := s c) (X' := s c)
    (Y := tensorObj (s c') (s a)) (Y' := s (c' ++ a)) (BoundaryIso.refl _)
      (appendIso c' a))).trans (strips_comp (X := tensorObj (s c) (tensorObj (s c') (s a)))
      (Y := tensorObj (s c) (s (c' ++ a))) (Z := s (c ++ (c' ++ a))) _ _))).symm
  refine Eq.trans ?_ (strips_comp (X := tensorObj (tensorObj (s c) (s c')) (s a))
    (Y := tensorObj (s c) (tensorObj (s c') (s a))) (Z := s (c ++ (c' ++ a)))
      (BoundaryIso.assoc _ _ _) _).symm
  refine congrArg _ (TheoryCalabiYau.boundaryIso_ext rfl fun o => ?_)
  refine (BoundaryIso.union_intervals_val (appendIso c c') (BoundaryIso.refl _) o).trans
    (Eq.trans ?_ (BoundaryIso.union_intervals_val (BoundaryIso.refl (openBoundary c))
      (appendIso c' a)
      ((BoundaryIso.assoc (openBoundary c) (openBoundary c') (openBoundary a)).intervals o)).symm)
  have h : (openBoundary (c ++ c')).numOpen =
      (openBoundary c).numOpen + (openBoundary c').numOpen := List.length_append
  have ho : o.val < ((openBoundary c).numOpen + (openBoundary c').numOpen) +
    (openBoundary a).numOpen := o.isLt
  show (if o.val < (openBoundary c).numOpen + (openBoundary c').numOpen then o.val
      else (openBoundary (c ++ c')).numOpen +
        (o.val - ((openBoundary c).numOpen + (openBoundary c').numOpen))) =
    if o.val < (openBoundary c).numOpen then o.val
      else (openBoundary c).numOpen + (o.val - (openBoundary c).numOpen)
  split_ifs <;> omega

theorem join_mem : join a b ∈ homDeg (tensorObj (sequence a : ChainCategory S K d) (sequence b))
    (sequence (a ++ b)) 0 :=
  strips_mem (X := tensorObj (sequence a) (sequence b)) (Y := sequence (a ++ b)) _

theorem unjoin_mem : unjoin a b ∈ homDeg (sequence (a ++ b) : ChainCategory S K d)
    (tensorObj (sequence a) (sequence b)) 0 :=
  strips_mem (X := sequence (a ++ b)) (Y := tensorObj (sequence a) (sequence b)) _

theorem join_beside (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    join c a ≫ beside c f = tensorHom (𝟙 (sequence c)) f ≫ join c b := by
  rw [beside, ← Category.assoc, join_unjoin, Category.id_comp]

theorem beside_beside (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    beside c (beside c' f) = perm (IntervalPerm.ofEq (List.append_assoc c c' a).symm) ≫
      beside (c ++ c') f ≫ perm (IntervalPerm.ofEq (List.append_assoc c c' b)) := by
  let P (a : List (L × L)) := tensorHom (join c c') (𝟙 (sequence a : ChainCategory S K d)) ≫
    join (c ++ c') a ≫ perm (IntervalPerm.ofEq (List.append_assoc c c' a))
  have hP : (perm (IntervalPerm.ofEq (List.append_assoc c c' a).symm) ≫ unjoin (c ++ c') a ≫
      tensorHom (unjoin c c') (𝟙 (sequence a : ChainCategory S K d))) ≫ P a = 𝟙 _ := by
    have h : tensorHom (unjoin c c') (𝟙 (sequence a : ChainCategory S K d)) ≫ tensorHom (join c c')
        (𝟙 (sequence a)) = 𝟙 _ := by
      rw [Splitting.tensorHom_comp_zero _ _ unjoin_mem, unjoin_join, Category.comp_id, tensorHom_id]
    simp only [P, Category.assoc]
    rw [← Category.assoc (tensorHom _ _) (tensorHom _ _), h, Category.id_comp,
      ← Category.assoc (unjoin _ _), unjoin_join, Category.id_comp, perm_comp]
    exact (congrArg perm (IntervalPerm.ext_pos fun _ => rfl)).trans perm_refl
  have key : P a ≫ beside c (beside c' f) = P a ≫
      perm (IntervalPerm.ofEq (List.append_assoc c c' a).symm) ≫ beside (c ++ c') f ≫
        perm (IntervalPerm.ofEq (List.append_assoc c c' b)) := by
    have hQ : ∀ g : (sequence (c' ++ a) : ChainCategory S K d) ⟶ sequence (c' ++ b),
        (tensorHom (𝟙 (sequence c)) (join c' a) ≫ join c (c' ++ a)) ≫ beside c g =
          tensorHom (𝟙 (sequence c)) (join c' a ≫ g) ≫ join c (c' ++ b) := fun g => by
      rw [Category.assoc, join_beside, ← Category.assoc, tensorHom_id_comp]
    have hf : tensorHom (join c c') (𝟙 (sequence a)) ≫ tensorHom (𝟙 (sequence (c ++ c'))) f =
        tensorHom (𝟙 (tensorObj (sequence c) (sequence c'))) f ≫
          tensorHom (join c c') (𝟙 (sequence b : ChainCategory S K d)) := by
      rw [Splitting.tensorHom_comp_zero _ _ join_mem, Splitting.tensorHom_comp_zero _ _ (id_mem _)]
      simp
    have hr : P a ≫ perm (IntervalPerm.ofEq (List.append_assoc c c' a).symm) ≫
        beside (c ++ c') f ≫ perm (IntervalPerm.ofEq (List.append_assoc c c' b)) =
          tensorHom (𝟙 (tensorObj (sequence c) (sequence c'))) f ≫ P b := by
      simp only [P, Category.assoc]
      rw [perm_ofEq_symm_comp, ← Category.assoc (join _ _), join_beside, Category.assoc,
        ← Category.assoc (tensorHom _ _), hf, Category.assoc]
    rw [hr, show P a = _ from join_assoc c c' a, show P b = _ from join_assoc c c' b,
      Category.assoc, hQ, join_beside, ← tensorHom_id_comp, ← tensorHom_id, Category.assoc]
    have hn := associator_naturality (𝟙 (sequence c : ChainCategory S K d)) (𝟙 (sequence c')) f
    rw [← Category.assoc, ← hn, Category.assoc]
  rw [← Category.id_comp (beside c _), ← hP, Category.assoc, key, ← Category.assoc, hP,
    Category.id_comp]

end Sequences

end StatementNotions.OpenModuli.Universal

end
