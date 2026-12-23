/-
Renumbered bases and coordinates in determinant lines.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Coordinates
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Swap

/-!
# Renumbered bases

Renumbering the members of a basis multiplies the coordinates of the elements of a determinant line
by the sign of the permutation.

## Main statements

* `RefinedNotions.DetGluing.sign_columns`: the sign of the exchange of the middle two of four blocks.
* `RefinedNotions.DetGluing.apply_reindex`, `RefinedNotions.DetGluing.apply_prod_reindex`: coordinates at
  renumbered bases.
-/

open Equiv Module StatementNotions.OpenModuli

universe u v

namespace RefinedNotions.DetGluing

/-- The numbering of two rows of two blocks each that begins with the first blocks of both. -/
def columns (a b c d : ℕ) : Fin (a + b) ⊕ Fin (c + d) ≃ Fin (a + c + (b + d)) :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    ((sumSumSumComm _ _ _ _).trans ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans
      finSumFinEquiv))

theorem columns_symm_castAdd {a b c d : ℕ} (i : Fin a ⊕ Fin c) :
    (columns a b c d).symm ((finSumFinEquiv i).castAdd (b + d)) =
      i.map (Fin.castAdd b) (Fin.castAdd d) :=
  (Equiv.symm_apply_eq _).2 (by cases i <;> simp [columns])

theorem columns_symm_natAdd {a b c d : ℕ} (i : Fin b ⊕ Fin d) :
    (columns a b c d).symm ((finSumFinEquiv i).natAdd (a + c)) =
      i.map (Fin.natAdd a) (Fin.natAdd c) :=
  (Equiv.symm_apply_eq _).2 (by cases i <;> simp [columns])

theorem sign_columns (a b c d : ℕ) (h : a + c + (b + d) = a + b + (c + d)) :
    Perm.sign (finSumFinEquiv.symm.trans ((columns a b c d).trans (finCongr h))) =
      (-1) ^ (b * c) := by
  let e : Fin a ⊕ (Fin (b + c) ⊕ Fin d) ≃ Fin (a + b + (c + d)) :=
    (Equiv.sumCongr (.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by omega)))
  let σ := Perm.sumCongr (1 : Perm (Fin a))
    (Perm.sumCongr ((swapSum b c).trans (finCongr (add_comm c b))) (1 : Perm (Fin d)))
  have key : finSumFinEquiv.symm.trans ((columns a b c d).trans (finCongr h)) = e.permCongr σ := by
    have aux {j k} (hk : finSumFinEquiv j = e k) (hj : finCongr h (columns a b c d j) = e (σ k)) :
        finSumFinEquiv.symm.trans ((columns a b c d).trans (finCongr h)) (finSumFinEquiv j) =
          e.permCongr σ (finSumFinEquiv j) := by
      rw [Equiv.trans_apply, Equiv.symm_apply_apply, hk, Equiv.permCongr_apply,
        Equiv.symm_apply_apply]
      exact hj
    refine Equiv.ext fun i => ?_
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · exact aux (k := .inl i) (Fin.ext (by simp [e])) (Fin.ext (by simp [e, σ, columns]))
    · exact aux (k := .inr (.inl (i.castAdd c))) (Fin.ext (by simp [e]))
        (Fin.ext (by simp [e, σ, columns, swapSum, add_assoc, add_comm c]))
    · exact aux (k := .inr (.inl (i.natAdd b))) (Fin.ext (by simp [e, add_assoc]))
        (Fin.ext (by simp [e, σ, columns, swapSum]))
    · exact aux (k := .inr (.inr i)) (Fin.ext (by simp [e, add_assoc]))
        (Fin.ext (by simp [e, σ, columns, add_assoc, add_left_comm]))
  rw [key, Perm.sign_permCongr, Perm.sign_sumCongr, Perm.sign_sumCongr, map_one, map_one, one_mul,
    mul_one, sign_swapSum]

variable {V V' W : Type u} [AddCommGroup V] [AddCommGroup V'] [AddCommGroup W]

/-- Renumbering a basis multiplies the determinant by the sign of the permutation. -/
theorem unit_det_reindex {ι : Type*} {m n : ℕ} (x : Basis ι ℤ V) (e : ι ≃ Fin m) (e' : ι ≃ Fin n)
    (h : n = m) : ((x.reindex e).isUnit_det ((x.reindex e').reindex (finCongr h))).unit =
      Perm.sign (e.symm.trans (e'.trans (finCongr h))) := by
  subst h
  have : (x.reindex e').reindex (finCongr rfl) = (x.reindex e).reindex (e.symm.trans e') :=
    Basis.eq_of_apply_eq fun i => by simp
  refine Units.ext ?_
  rw [IsUnit.unit_spec, this, Basis.coe_reindex, AlternatingMap.map_perm, Basis.det_self,
    Perm.sign_symm, finCongr_refl, Equiv.trans_refl, Units.smul_def, smul_eq_mul, mul_one]

variable {K : Type v} [CommRing K] {d : ℤ}

theorem unit_smul_apply (a : ℤˣ) (s : linePower K d V W) {m n : ℕ} (x : Basis (Fin m) ℤ V)
    (y : Basis (Fin n) ℤ W) : (a • s).1 _ _ x y = a • s.1 _ _ x y := rfl

theorem apply_finCongr_left (s : linePower K d V W) {m m' n : ℕ} (h : m = m')
    (x : Basis (Fin m) ℤ V) (y : Basis (Fin n) ℤ W) :
    s.1 _ _ (x.reindex (finCongr h)) y = s.1 _ _ x y := by
  subst h
  simp

theorem apply_finCongr_right (s : linePower K d V W) {m n n' : ℕ} (h : n = n')
    (x : Basis (Fin m) ℤ V) (y : Basis (Fin n) ℤ W) :
    s.1 _ _ x (y.reindex (finCongr h)) = s.1 _ _ x y := by
  subst h
  simp

/-- Renumbering the bases multiplies coordinates by the signs of the permutations. -/
theorem apply_reindex (s : linePower K d V W) {ι κ : Type*} {m m' n n' : ℕ} (x : Basis ι ℤ V)
    (y : Basis κ ℤ W) (e : ι ≃ Fin m) (e' : ι ≃ Fin m') (k : κ ≃ Fin n) (k' : κ ≃ Fin n')
    (h : m' = m) (h' : n' = n) : s.1 _ _ (x.reindex e') (y.reindex k') =
      (Perm.sign (e.symm.trans (e'.trans (finCongr h))) *
        Perm.sign (k.symm.trans (k'.trans (finCongr h')))) ^ d •
          s.1 _ _ (x.reindex e) (y.reindex k) := by
  rw [← unit_det_reindex x e e' h, ← unit_det_reindex y k k' h', ← s.2, apply_finCongr_left,
    apply_finCongr_right]

/-- Renumbering bases of two summands multiplies coordinates by the signs of the permutations. -/
theorem apply_prod_reindex (s : linePower K d (V × V') W) {ι κ : Type*} {l m m' n n' : ℕ}
    (x : Basis ι ℤ V) (y : Basis κ ℤ V') (z : Basis (Fin l) ℤ W) (e : ι ≃ Fin m) (e' : ι ≃ Fin m')
    (k : κ ≃ Fin n) (k' : κ ≃ Fin n') (h : m' = m) (h' : n' = n) :
    s.1 _ _ (((x.reindex e').prod (y.reindex k')).reindex finSumFinEquiv) z =
      (Perm.sign (e.symm.trans (e'.trans (finCongr h))) *
        Perm.sign (k.symm.trans (k'.trans (finCongr h')))) ^ d •
          s.1 _ _ (((x.reindex e).prod (y.reindex k)).reindex finSumFinEquiv) z := by
  rw [← unit_det_reindex x e e' h, ← unit_det_reindex y k k' h', ← unit_det_prod,
    ← mul_one (IsUnit.unit _), ← unit_det_self z, ← s.2]
  subst h h'
  simp

end RefinedNotions.DetGluing
