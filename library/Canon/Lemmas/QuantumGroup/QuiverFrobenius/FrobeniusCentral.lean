/-
The images of the coordinate functions are central.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusMatrix
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.CentreTransport
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.PowerInvariant
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgePowers

/-!
# The Frobenius matrices are central

The `ℓ`-th powers of the entries of an arrow commute with that arrow and are fixed by the block
homomorphisms, so they commute with all other arrows.  The same holds for a loop, given the two
properties `IsLoopCentral` of the matrix over the reflection algebra.

* `QuantumGroup.QuiverFrobenius.IsLoopCentral`: the properties asked of loops.
* `QuantumGroup.QuiverFrobenius.commute_quiverGen_pow`: the `ℓ`-th powers of a single edge in
  `D_q(Mat(Q, d))`.
* `QuantumGroup.QuiverFrobenius.frobMatrix_mem_center`: centrality in `D_q(Mat(Q, d))°`.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

variable (q Q d) in
/-- The images of `C` at the loops commute with their loop and are fixed by the block
homomorphisms. -/
structure IsLoopCentral (C : ∀ N, Matrix (Fin N) (Fin N) (ReflectionAlgebra q N)) : Prop where
  commute_left : ∀ e (h : Q.s e = Q.t e) i j a b,
    Commute (loopHomLeft q Q d e h (C _ i j)) (loopLeft q Q d e h a b) ∧
      Commute (loopHomLeft q Q d e h (C _ i j)) (loopRight q Q d e h a b)
  commute_right : ∀ e (h : Q.s e = Q.t e) i j a b,
    Commute (loopHomRight q Q d e h (C _ i j)) (loopLeft q Q d e h a b) ∧
      Commute (loopHomRight q Q d e h (C _ i j)) (loopRight q Q d e h a b)
  lambda_left : ∀ e (h : Q.s e = Q.t e) i j v σ,
    lambdaHom q Q d v σ (loopHomLeft q Q d e h (C _ i j)) =
      Matrix.scalarAlgHom (Fin (d v)) k (loopHomLeft q Q d e h (C _ i j))
  lambda_right : ∀ e (h : Q.s e = Q.t e) i j v σ,
    lambdaHom q Q d v σ (loopHomRight q Q d e h (C _ i j)) =
      Matrix.scalarAlgHom (Fin (d v)) k (loopHomRight q Q d e h (C _ i j))

variable {ℓ : ℕ} (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)

include hℓ h1 hq

/-- The `ℓ`-th power of an entry of an arrow between different vertices commutes with the entries
of that arrow, in any algebra with the relations. -/
theorem commute_pow_sameArrow {B : Type*} [Ring B] [Algebra k B] {G : Q.MatrixFamily d B}
    (hG : IsQuiverFamily q G) {x y : Q.I₁ ⊕ Q.I₁} (hne : Q.s (Sum.elim id id x) ≠
      Q.t (Sum.elim id id x)) (hxy : Sum.elim id id x = Sum.elim id id y) (i j a b) :
    Commute (G x i j ^ ℓ) (G y a b) := by
  rcases x with e | e <;> rcases y with f | f <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at hxy
      <;> subst hxy
  · exact (hG.edge e hne).pow_x_commute_x hℓ h1 hq i a j b
  · exact (hG.edge e hne).pow_x_commute_d hℓ h1 hq i b j a
  · exact (hG.edge e hne).pow_d_commute_x hℓ h1 hq i j a b
  · exact (hG.edge e hne).pow_d_commute_d hℓ h1 hq i a j b

set_option backward.isDefEq.respectTransparency false in
/-- For a single edge the `ℓ`-th powers of the generators are central in `D_q(Mat(Q, d))`. -/
theorem commute_quiverGen_pow [Subsingleton Q.I₁] (x : Q.I₁ ⊕ Q.I₁) (hne : ∀ e, Q.s e ≠ Q.t e)
    (i j) : QuantumQuiverAlgebra.gen q Q d x i j ^ ℓ ∈
      Subalgebra.center k (QuantumQuiverAlgebra q Q d) := by
  rw [Subalgebra.mem_center_iff]
  intro a
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  induction f using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | grade1 z =>
    exact (commute_pow_sameArrow hℓ h1 hq (isQuiverFamily_gen (q := q) (Q := Q) (d := d))
      (hne _) (Subsingleton.elim _ _) i j z.2.1 z.2.2).symm.eq
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

variable {C : ∀ N, Matrix (Fin N) (Fin N) (ReflectionAlgebra q N)}

/-- An image of a coordinate function commutes with the generators of the other arrows. -/
theorem commute_frobMatrix_gen (hC : IsLoopCentral q Q d C) (x y : Q.I₁ ⊕ Q.I₁) (i j a b) :
    Commute (frobMatrix q Q d ℓ C x i j) (LocalizedQuantumQuiverAlgebra.gen q Q d y a b) := by
  by_cases hxy : Sum.elim id id x = Sum.elim id id y
  · by_cases hne : Q.s (Sum.elim id id x) = Q.t (Sum.elim id id x)
    · rcases x with e | e <;> rcases y with f | f <;>
        simp only [Sum.elim_inl, Sum.elim_inr, id] at hxy hne <;> subst hxy <;>
        simp only [frobMatrix, dif_pos hne]
      · exact (hC.commute_left e hne i _ a (Fin.cast (congrArg d hne.symm) b)).1
      · exact (hC.commute_left e hne i _ (Fin.cast (congrArg d hne.symm) a) b).2
      · exact (hC.commute_right e hne _ j a (Fin.cast (congrArg d hne.symm) b)).1
      · exact (hC.commute_right e hne _ j (Fin.cast (congrArg d hne.symm) a) b).2
    · have key := commute_pow_sameArrow hℓ h1 hq
        (isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).toIsQuiverFamily hne hxy i j a b
      rcases x with e | e <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at hne <;>
        simp only [frobMatrix, dif_neg hne, Matrix.of_apply]
      · exact key.smul_left _
      · exact key
  set p : Q.I₁ → Prop := fun e => e = Sum.elim id id x
  have hfix : ∀ v σ, lambdaHom q Q d v σ (frobMatrix q Q d ℓ C x i j) =
      Matrix.scalarAlgHom (Fin (d v)) k (frobMatrix q Q d ℓ C x i j) := fun v σ => by
    rcases x with e | e <;> simp only [frobMatrix] <;> split_ifs with h
    · exact hC.lambda_left e h i _ v σ
    · simp only [Matrix.of_apply, map_smul, lambdaHom_gen_pow hq hℓ h1 v σ (.inl e) h i j]
    · exact hC.lambda_right e h _ j v σ
    · exact lambdaHom_gen_pow hq hℓ h1 v σ (.inr e) (Ne.symm h) i j
  have hside : (∀ e, p e → Sum.elim id id y < e) ∨ ∀ e, p e → e < Sum.elim id id y := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact .inr fun e he => he ▸ h
    · exact .inl fun e he => he ▸ h
  obtain ⟨z, hz⟩ : ∃ z, subquiverMap q Q d p z = frobMatrix q Q d ℓ C x i j := by
    rcases x with e | e
    · exact ⟨_, map_frobMatrix ℓ C (p := p) (.inl ⟨e, rfl⟩) i j⟩
    · exact ⟨_, map_frobMatrix ℓ C (p := p) (.inr ⟨e, rfl⟩) i j⟩
  have key := commute_gen_of_lambdaHom_eq y hside z (by rw [hz]; exact hfix) a b
  rwa [hz] at key

/-- **The images of the coordinate functions are central.** -/
theorem frobMatrix_mem_center (hC : IsLoopCentral q Q d C) (x : Q.I₁ ⊕ Q.I₁) (i j) :
    frobMatrix q Q d ℓ C x i j ∈ Subalgebra.center k (LocalizedQuantumQuiverAlgebra q Q d) := by
  rw [Subalgebra.mem_center_iff]
  intro a
  exact (commute_apply_of_gen (AlgHom.id k _) (fun y a b => commute_frobMatrix_gen hℓ h1 hq hC x y
    i j a b) a).symm.eq

end QuantumGroup.QuiverFrobenius

end
