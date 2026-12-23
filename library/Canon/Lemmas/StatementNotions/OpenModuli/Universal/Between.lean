/-
Morphisms between further intervals.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Sequences

/-!
# Morphisms between strips

Morphisms between sequences of intervals may be placed between the strips of further intervals.
Equal sequences are identified by strips; the rules below move these identifications through
composites, so that an equation between composites of morphisms implies the same equation beside
further intervals.

## Main definitions

* `StatementNotions.OpenModuli.Universal.same`: the strips of two equal sequences.
* `StatementNotions.OpenModuli.Universal.between`: a morphism between the strips of intervals.

## Main results

* `StatementNotions.OpenModuli.Universal.beside_between`: placing in between, then beside.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}
  {a a' b b' c c' e : List (L × L)}

/-- The strips of two equal sequences. -/
def same (h : a = b) : (sequence a : ChainCategory S K d) ⟶ sequence b :=
  perm (IntervalPerm.ofEq h)

theorem same_rfl (h : a = a) : same h = 𝟙 (sequence a : ChainCategory S K d) := rfl

theorem same_same (h : a = b) (h' : b = c) :
    (same h : (sequence a : ChainCategory S K d) ⟶ _) ≫ same h' = same (h.trans h') := by
  subst h h'
  exact Category.id_comp _

theorem same_same_assoc (h : a = b) (h' : b = c) {X : ChainCategory S K d} (f : sequence c ⟶ X) :
    same h ≫ same h' ≫ f = same (h.trans h') ≫ f := by
  rw [← Category.assoc, same_same]

theorem beside_same (h : a = b) : beside c (same h : (sequence a : ChainCategory S K d) ⟶ _) =
    same (congrArg (c ++ ·) h) := by
  subst h
  exact beside_id

theorem beside_congr (h : c = c') (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    beside c f = same (congrArg (· ++ a) h) ≫ beside c' f ≫ same (congrArg (· ++ b) h.symm) := by
  subst h
  simp only [same_rfl, Category.id_comp, Category.comp_id]

theorem beside_beside_eq_same (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    beside c (beside c' f) = same (List.append_assoc c c' a).symm ≫ beside (c ++ c') f ≫
      same (List.append_assoc c c' b) :=
  beside_beside f

/-- A morphism between the strips of the intervals `c` and `e`. -/
def between (c : List (L × L)) (f : (sequence a : ChainCategory S K d) ⟶ sequence b)
    (e : List (L × L)) : (sequence ((c ++ a) ++ e) : ChainCategory S K d) ⟶
      sequence ((c ++ b) ++ e) :=
  perm (IntervalPerm.swapLast c a e) ≫ beside (c ++ e) f ≫ perm (IntervalPerm.swapLast c e b)

theorem beside_between (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    beside c' (between c f e) = same (by simp only [List.append_assoc]) ≫
      between (c' ++ c) f e ≫ same (by simp only [List.append_assoc]) := by
  rw [between, between, beside_comp, beside_comp, beside_perm, beside_perm, beside_beside,
    beside_congr (List.append_assoc c' c e).symm]
  simp only [same, Category.assoc, perm_comp, perm_comp_assoc]
  congr 1
  · refine congrArg _ (IntervalPerm.ext_pos fun i => ?_)
    have := i.2
    simp only [List.length_append] at this
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
      IntervalPerm.pos_refl, IntervalPerm.pos_swapLast]
    grind
  · congr 1
    refine congrArg _ (IntervalPerm.ext_pos fun i => ?_)
    have := i.2
    simp only [List.length_append] at this
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
      IntervalPerm.pos_refl, IntervalPerm.pos_swapLast]
    grind

/-- Exchanging two sequences after concatenation is concatenation after exchanging. -/
theorem join_swap (a b : List (L × L)) :
    (join a b : tensorObj (sequence a : ChainCategory S K d) (sequence b) ⟶ _) ≫
        perm (IntervalPerm.swap a b) =
      (braiding (sequence a) (sequence b)).hom ≫ join b a := by
  let s (b : List (L × L)) : ChainCategory S K d := sequence b
  refine (strips_comp (X := tensorObj (s a) (s b)) (Y := s (a ++ b)) (Z := s (b ++ a))
    (appendIso a b) (IntervalPerm.swap a b).boundaryIso).trans (Eq.trans ?_
      (strips_comp (X := tensorObj (s a) (s b)) (Y := tensorObj (s b) (s a)) (Z := s (b ++ a))
        (BoundaryIso.swap (openBoundary a) (openBoundary b)) (appendIso b a)).symm)
  refine congrArg _ (TheoryCalabiYau.boundaryIso_ext rfl fun o => ?_)
  refine (IntervalPerm.pos_swap a b _).trans ?_
  exact (BoundaryIso.swap_intervals_val (α := openBoundary a) (β := openBoundary b) o).symm

theorem between_eq_swap (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    between c f e = perm (IntervalPerm.swap (c ++ a) e) ≫ beside e (beside c f) ≫
      perm (IntervalPerm.swap e (c ++ b)) := by
  have h : beside (e ++ c) f = perm ((IntervalPerm.swap e c).append (IntervalPerm.refl a)) ≫
      beside (c ++ e) f ≫ perm ((IntervalPerm.swap c e).append (IntervalPerm.refl b)) := by
    rw [← Category.assoc, ← perm_beside, Category.assoc, perm_comp]
    refine (Category.comp_id _).symm.trans (congrArg _ ?_)
    rw [← perm_refl]
    refine congrArg _ (IntervalPerm.ext_pos fun i => ?_)
    have := i.2
    simp only [List.length_append] at this
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_append, IntervalPerm.pos_refl,
      IntervalPerm.pos_swap]
    grind
  rw [between, beside_beside, h]
  simp only [Category.assoc, perm_comp, perm_comp_assoc]
  congr 1
  · refine congrArg _ (IntervalPerm.ext_pos fun i => ?_)
    have := i.2
    simp only [List.length_append] at this
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
      IntervalPerm.pos_refl, IntervalPerm.pos_swapLast, IntervalPerm.pos_swap]
    grind
  · congr 1
    refine congrArg _ (IntervalPerm.ext_pos fun i => ?_)
    have := i.2
    simp only [List.length_append] at this
    simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
      IntervalPerm.pos_refl, IntervalPerm.pos_swapLast, IntervalPerm.pos_swap]
    grind

theorem beside_mem {p : ℤ} {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    (hf : f ∈ homDeg _ _ p) : beside c f ∈ homDeg _ _ p := by
  have h := comp_mem unjoin_mem (comp_mem (tensorHom_mem (id_mem (sequence c)) hf) join_mem)
  rw [beside]
  simpa using h

theorem d_beside (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    ChainDGCategory.d _ _ (beside c f) = beside c (ChainDGCategory.d _ _ f) := by
  have hj : ChainDGCategory.d _ _ (join c b : _ ⟶ (sequence (c ++ b) : ChainCategory S K d)) = 0 :=
    d_strips (X := tensorObj (sequence c) (sequence b)) (Y := sequence (c ++ b)) _
  have hu : ChainDGCategory.d _ _ (unjoin c a : (sequence (c ++ a) : ChainCategory S K d) ⟶ _) =
      0 := d_strips (X := sequence (c ++ a)) (Y := tensorObj (sequence c) (sequence a)) _
  have hi : ChainDGCategory.d _ _ (𝟙 (sequence c : ChainCategory S K d)) = 0 :=
    (closed (ChainCategory S K d)).id_mem _
  rw [beside, ← Category.assoc, d_comp _ join_mem, hj, Limits.comp_zero, zero_add,
    Int.negOnePow_zero, one_smul]
  induction f using DirectSum.Decomposition.inductionOn
      (homDeg (sequence a : ChainCategory S K d) (sequence b)) with
  | zero => simp [beside]
  | homogeneous f =>
    rw [d_comp _ (tensorHom_mem (id_mem (sequence c)) f.2), hu, Limits.zero_comp, smul_zero,
      add_zero, d_tensorHom _ (id_mem _), hi, map_zero, LinearMap.zero_apply, zero_add,
      Int.negOnePow_zero, one_smul, Category.assoc, beside]
  | add f g hf hg =>
    simp only [map_add, Preadditive.comp_add, Preadditive.add_comp, hf, hg, beside]

theorem join_between {p : ℤ} {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    (hf : f ∈ homDeg _ _ p) : join (c ++ a) e ≫ between c f e =
      tensorHom (beside c f) (𝟙 (sequence e)) ≫ join (c ++ b) e := by
  have h := braiding_naturality (beside_mem (c := c) hf) (id_mem (sequence e : ChainCategory S K d))
  rw [mul_zero, Int.negOnePow_zero, one_smul] at h
  rw [between_eq_swap, ← Category.assoc, join_swap, Category.assoc, ← Category.assoc (join e _),
    join_beside, Category.assoc, join_swap, ← Category.assoc, ← Category.assoc, ← h, Category.assoc,
    Category.assoc, ← Category.assoc (braiding _ _).hom, symmetry, Category.id_comp]

theorem eq_of_join {X : ChainCategory S K d} {f g : (sequence (a ++ b) : ChainCategory S K d) ⟶ X}
    (h : join a b ≫ f = join a b ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← unjoin_join, Category.assoc, Category.assoc, h]

/-- Morphisms on disjoint intervals commute by the Koszul rule. -/
theorem between_beside {p q : ℤ} {f : (sequence a : ChainCategory S K d) ⟶ sequence b}
    {g : (sequence a' : ChainCategory S K d) ⟶ sequence b'} (hf : f ∈ homDeg _ _ p)
    (hg : g ∈ homDeg _ _ q) : between c f a' ≫ beside (c ++ b) g =
      (p * q).negOnePow • (beside (c ++ a) g ≫ between c f b') := by
  refine eq_of_join ?_
  rw [← Category.assoc, join_between hf, Category.assoc, join_beside, ← Category.assoc,
    tensorHom_comp _ _ (beside_mem hf) hg, Category.comp_id, Category.id_comp]
  simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  rw [← Category.assoc (join _ _), join_beside, Category.assoc, join_between hf, ← Category.assoc,
    tensorHom_comp _ _ (id_mem _) (id_mem _), Category.comp_id, Category.id_comp, mul_zero,
    Int.negOnePow_zero, one_smul]

end StatementNotions.OpenModuli.Universal

end
