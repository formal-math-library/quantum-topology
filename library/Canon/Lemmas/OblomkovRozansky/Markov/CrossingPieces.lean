/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.PieceLevels
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingRow
import Canon.Lemmas.OblomkovRozansky.Markov.ProjectionHomology

/-!
# The pieces of a level of a first crossing on the row space

When the factor beside the monomials of a crossing is filtered by factorisations pulled back from
rank one lower, twisted by characters of the torus, a level on the row space is filtered by their
products with the lines of the monomials.  If all of these but one have no homology in the weights
next to a given one, the homology of the level is that of the one left, with the weight shifted by
its character.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.IsRowPieces`: the hypotheses on the factor.

## Main results

* `OblomkovRozansky.Markov.IsCrossingRow.nonempty_homology_piece`: one piece is left.
* `OblomkovRozansky.Markov.IsCrossingRow.subsingleton_homology_of_pieces`: none is.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

-- subsets of equations are compared through their order, as in `IsKoszulColumns`
attribute [local instance 1100] LinearOrder.toDecidableEq

variable {m b : ℕ}

/-- A factor of a level on the row space is filtered by the pullbacks of the `P j`, each twisted
by a character `χ j` of the torus and a power `a j` of the parity, their operators conjugated by
the power `r` of the parity. -/
structure IsRowPieces {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ (EquivGroup Unit (m + 2) 1) M) (σ : Module.End ℂ M)
    (d : (rowSpace m).Field M M)
    (P : Fin b → MixedFactorization (restrictedSpace (m + 1)) fun _ => 0)
    (Ψ : M ≃ₗ[ℂ] (∀ j, (P j).carrier)) (χ : Fin b → ScaledTorus (m + 2) 1 → ℂˣ)
    (a : Fin b → ℕ) (r : ℕ) : Prop where
  rep_lower : ∀ h j j' x, j' < j → Ψ (ρ h (Ψ.symm (Pi.single j x))) j' = 0
  rep_torus : ∀ s j x, Ψ (ρ (torusIncl Unit (m + 2) 1 s) (Ψ.symm (Pi.single j x))) =
    Pi.single j ((χ j s : ℂ) • (rowPullback (P j)).rep (torusIncl Unit (m + 2) 1 s) x)
  rep_root : ∀ q t j x, Ψ (ρ (rootSubgroup q t) (Ψ.symm (Pi.single j x))) j =
    (rowPullback (P j)).rep (rootSubgroup q t) x
  sign : ∀ j x, Ψ (σ (Ψ.symm (Pi.single j x))) =
    Pi.single j ((-1 : ℂ) ^ a j • (P j).sign x)
  diff : ∀ T z j x, Ψ (d T z (Ψ.symm (Pi.single j x))) =
    Pi.single j (((P j).sign ^ r) ((rowPullback (P j)).diff T z (((P j).sign ^ r) x)))

namespace IsCrossingRow

variable {i : Fin (m + 1 + 1 - 1)} {v : ℕ}
  {X : MixedFactorization (configurationSpace (m + 2) 2) (potential (m + 2))}
  {e : Module.Basis (Finset (Root (m + 2) 2)) ℂ X.carrier}
  {M : Type} [AddCommGroup M] [Module ℂ M]
  {Q : MixedFactorization (rowSpace m) (0 : RowPoint m → ℂ)}
  {P : Fin b → MixedFactorization (restrictedSpace (m + 1)) fun _ => 0}

/-- The number of a product of a line and a piece. -/
def pieceLevel (p : RowMonomial i v × Fin b) : ℕ :=
  b * monomialHeight i (lineMonomial p.1) + p.2

theorem pieceLevel_injective : Function.Injective (pieceLevel (i := i) (v := v) (b := b)) := by
  rintro ⟨S, j⟩ ⟨S', j'⟩ h
  have hb : 0 < b := j.pos
  have hd := congrArg (· / b) h
  have hm := congrArg (· % b) h
  simp only [pieceLevel, Nat.mul_add_div hb, Nat.div_eq_of_lt j.2, Nat.div_eq_of_lt j'.2,
    add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j'.2] at hd hm
  exact Prod.ext (monomialHeight_lineMonomial_injective hd) (Fin.ext hm)

theorem pieceLevel_lt {S S' : RowMonomial i v} {j j' : Fin b}
    (h : pieceLevel (S', j') < pieceLevel (S, j)) :
    monomialHeight i (lineMonomial S') ≤ monomialHeight i (lineMonomial S) ∧
      (S = S' → j' < j) := by
  refine ⟨?_, fun e => by subst e; exact Fin.lt_def.2 (by simpa [pieceLevel] using h)⟩
  by_contra hne
  simp only [pieceLevel] at h
  have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (Nat.lt_of_not_le hne))
  have := j.2
  rw [Nat.mul_succ] at *
  omega

variable (Φ : Q.carrier ≃ₗ[ℂ] (RowMonomial i v → M)) (Ψ : M ≃ₗ[ℂ] (∀ j, (P j).carrier))

/-- The component of a product of a line and a piece. -/
def piecePart (p : RowMonomial i v × Fin b) : Q.carrier →ₗ[ℂ] (P p.2).carrier :=
  LinearMap.proj p.2 ∘ₗ Ψ.toLinearMap ∘ₗ LinearMap.proj p.1 ∘ₗ Φ.toLinearMap

/-- An element in one product of a line and a piece. -/
def pieceIncl (p : RowMonomial i v × Fin b) : (P p.2).carrier →ₗ[ℂ] Q.carrier :=
  Φ.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun _ : RowMonomial i v => M) p.1 ∘ₗ
    Ψ.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun j => (P j).carrier) p.2

theorem piecePart_incl (p : RowMonomial i v × Fin b) (x : (P p.2).carrier) :
    piecePart Φ Ψ p (pieceIncl Φ Ψ p x) = x := by
  simp [piecePart, pieceIncl]

theorem piecePart_incl_ne {p p' : RowMonomial i v × Fin b} (h : p' ≠ p) (x : (P p.2).carrier) :
    piecePart Φ Ψ p' (pieceIncl Φ Ψ p x) = 0 := by
  obtain ⟨S, j⟩ := p
  obtain ⟨S', j'⟩ := p'
  by_cases hS : S' = S
  · subst hS
    simp [piecePart, pieceIncl, Pi.single_eq_of_ne (fun e : j' = j => h (by rw [e]))]
  · simp [piecePart, pieceIncl, Pi.single_eq_of_ne hS]

theorem sum_incl_part (w : Q.carrier) : ∑ p, pieceIncl Φ Ψ p (piecePart Φ Ψ p w) = w := by
  apply Φ.injective
  funext S
  apply Ψ.injective
  funext j
  rw [map_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
  refine (Finset.sum_eq_single (S, j) (fun p _ hp => ?_) fun h =>
    absurd (Finset.mem_univ _) h).trans ?_
  · exact piecePart_incl_ne Φ Ψ hp.symm _
  · exact piecePart_incl Φ Ψ (S, j) _

variable {Φ Ψ} {ρ : Representation ℂ (EquivGroup Unit (m + 2) 1) M} {σ : Module.End ℂ M}
  {d : (rowSpace m).Field M M} {p₀ : ℕ} (hQ : IsCrossingRow e Q Φ ρ σ d p₀)
  {χ : Fin b → ScaledTorus (m + 2) 1 → ℂˣ} {a : Fin b → ℕ} {r : ℕ}
  (hM : IsRowPieces ρ σ d P Ψ χ a r)
  {χ₀ : StrongGroup (GL (Fin (m + 2)) ℂ) (m + 2) 2 → ℂˣ} {q₀ : ℕ}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ q₀ (crossingRoots i) e)
  (hX : X.LeftTrivial)

include hQ in
theorem piecePart_rep (h : EquivGroup Unit (m + 2) 1) (p p' : RowMonomial i v × Fin b)
    (x : (P p.2).carrier) :
    piecePart Φ Ψ p' (Q.rep h (pieceIncl Φ Ψ p x)) =
      e.coord (lineMonomial p'.1) (X.rep (closureHom (m + 2) h) (e (lineMonomial p.1))) •
        Ψ (ρ h (Ψ.symm (Pi.single p.2 x))) p'.2 := by
  show Ψ (Φ (Q.rep h (Φ.symm (Pi.single p.1 _))) p'.1) p'.2 = _
  rw [hQ.rep, map_smul, Pi.smul_apply]
  rfl

include hQ in
theorem piecePart_diff (T : Finset (Root (m + 2) 1)) (z : RowPoint m)
    (p p' : RowMonomial i v × Fin b) (x : (P p.2).carrier) :
    piecePart Φ Ψ p' (Q.diff T z (pieceIncl Φ Ψ p x)) =
      (if p.1 = p'.1 then Ψ (d T z (Ψ.symm (Pi.single p.2 x))) p'.2 else 0) +
        sliceEntry e T (liftPoint (rowThin z) 0) (lineMonomial p.1) (lineMonomial p'.1) •
          Ψ ((σ ^ (1 + T.card)) (Ψ.symm (Pi.single p.2 x))) p'.2 := by
  show Ψ (Φ (Q.diff T z (Φ.symm (Pi.single p.1 _))) p'.1) p'.2 = _
  rw [hQ.diff, map_add, map_smul, Pi.add_apply, Pi.smul_apply, apply_ite Ψ, map_zero]
  split_ifs <;> rfl

include hQ hM in
theorem piecePart_sign (p p' : RowMonomial i v × Fin b) (x : (P p.2).carrier) (h : p' ≠ p) :
    piecePart Φ Ψ p' (Q.sign (pieceIncl Φ Ψ p x)) = 0 := by
  show Ψ (Φ (Q.sign (Φ.symm (Pi.single p.1 _))) p'.1) p'.2 = _
  rw [hQ.sign]
  split_ifs with e
  · rw [map_smul, Pi.smul_apply]
    show _ • Ψ (σ (Ψ.symm (Pi.single p.2 x))) p'.2 = 0
    rw [hM.sign, Pi.single_eq_of_ne fun e' => h (Prod.ext e.symm e'), smul_zero]
  · simp

include hQ hM in
theorem piecePart_sign_self (p : RowMonomial i v × Fin b) (x : (P p.2).carrier) :
    piecePart Φ Ψ p (Q.sign (pieceIncl Φ Ψ p x)) =
      (-1 : ℂ) ^ (p₀ + (m + 1 + v) + a p.2) • (P p.2).sign x := by
  show Ψ (Φ (Q.sign (Φ.symm (Pi.single p.1 _))) p.1) p.2 = _
  rw [hQ.sign, if_pos rfl, map_smul, Pi.smul_apply, card_lineMonomial]
  show _ • Ψ (σ (Ψ.symm (Pi.single p.2 x))) p.2 = _
  rw [hM.sign, Pi.single_eq_same, smul_smul, ← pow_add]

include hS in
/-- The torus keeps the lines. -/
theorem coord_torus (s : StrongGroup Unit (m + 2) 1) (A A' : Finset (Root (m + 2) 2)) :
    e.coord A' (X.rep (closureHom (m + 2) (strongIncl Unit (m + 2) 1 s)) (e A)) =
      if A = A' then ((χ₀ (closureStrong (m + 2) s) *
        ∏ q ∈ A, crossingRowWeight i q (closureStrong (m + 2) s) : ℂˣ) : ℂ) else 0 := by
  rw [closureHom_strongIncl, hS.rep, map_smul, e.coord_apply, e.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

variable (χ χ₀) in
/-- The character of a product of a line and a piece. -/
abbrev pieceCharacter (p : RowMonomial i v × Fin b) (s : ScaledTorus (m + 2) 1) : ℂˣ :=
  χ₀ (closureStrong (m + 2) ((1 : Unit), s)) *
    (∏ q ∈ lineMonomial p.1, crossingRowWeight i q (closureStrong (m + 2) ((1 : Unit), s))) *
      χ p.2 s

include hQ hM hS hX

/-- **The products of lines and pieces are numbered pieces of the level.** -/
theorem isPieceFamily :
    IsPieceFamily Q (W := fun p : RowMonomial i v × Fin b => (P p.2).carrier)
      (pieceIncl Φ Ψ) (piecePart Φ Ψ) pieceLevel where
  part_inc := piecePart_incl Φ Ψ
  part_inc_ne p p' x h := piecePart_incl_ne Φ Ψ h x
  sum_inc_part := sum_incl_part Φ Ψ
  lev_injective := pieceLevel_injective
  part_strong s p p' x hne := by
    rw [hQ.piecePart_rep, coord_torus hS]
    by_cases hl : p.1 = p'.1
    · have hne' : p'.2 ≠ p.2 := fun e => hne (Prod.ext hl.symm e)
      obtain ⟨⟨⟩, s⟩ := s
      show _ • Ψ (ρ (torusIncl Unit (m + 2) 1 s) (Ψ.symm (Pi.single p.2 x))) p'.2 = 0
      rw [hM.rep_torus, Pi.single_eq_of_ne hne', smul_zero]
    · rw [if_neg, zero_smul]
      exact fun e => hl (monomialHeight_lineMonomial_injective (congrArg (monomialHeight i) e))
  part_sign p p' x h := piecePart_sign hQ hM p p' x h
  part_rep h p p' x hlt := by
    rw [hQ.piecePart_rep]
    obtain ⟨hle, hj⟩ := pieceLevel_lt hlt
    by_cases hc : e.coord (lineMonomial p'.1)
        (X.rep (closureHom (m + 2) h) (e (lineMonomial p.1))) = 0
    · rw [hc, zero_smul]
    · have := monomialHeight_le_of_coord_rep_ne_zero hS hc
      rw [hM.rep_lower h p.2 p'.2 x
        (hj (monomialHeight_lineMonomial_injective (le_antisymm this hle))), smul_zero]
  part_diff T z p p' x hlt := by
    obtain ⟨hle, hj⟩ := pieceLevel_lt hlt
    rw [hQ.piecePart_diff, sliceEntry_eq_zero_of_height_le hS hX T _ hle, zero_smul, add_zero]
    split_ifs with e
    · rw [hM.diff, Pi.single_eq_of_ne (hj e).ne]
    · rfl

/-- **A level is a piece with its character and parity.** -/
theorem nonempty_homology_levelObj (p : RowMonomial i v × Fin b)
    (τ : ScaledTorus (m + 2) 1 →* ℂˣ) (hτ : ∀ s, τ s = pieceCharacter χ χ₀ p s)
    (c : ScaledTorus (m + 2) 1 × ℤˣ →* ℂˣ) :
    Nonempty ((((hQ.isPieceFamily hM hS hX).isTriangularLevels.levelObj (pieceLevel p)).cechModule
        (rowCover m)).Homology Finset.univ c ≃ₗ[ℂ]
      ((rowPullback (P p.2)).cechModule (rowCover m)).Homology Finset.univ
        (c * (twistCharacter τ (p₀ + (m + 1 + v) + a p.2))⁻¹)) := by
  have hpow : ∀ k h y, (rowPullback (P p.2)).rep h (((P p.2).sign ^ k) y) =
      ((P p.2).sign ^ k) ((rowPullback (P p.2)).rep h y) := fun k h y => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      exact ((rowPullback (P p.2)).sign_rep h _).symm
  let f : (P p.2).carrier ≃ₗ[ℂ] (rowPullback (P p.2)).carrier :=
    { toFun := fun x => ((P p.2).sign ^ r) x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun c x => map_smul _ c x
      invFun := fun x => ((P p.2).sign ^ r) x
      left_inv := pow_pow_self (P p.2).sign_sign r
      right_inv := pow_pow_self (P p.2).sign_sign r }
  obtain ⟨ν, hrep, hsign, htotal⟩ := (hQ.isPieceFamily hM hS hX).exists_levelEquiv p
    (Y := rowPullback (P p.2)) f (fun s => τ s) (p₀ + (m + 1 + v) + a p.2)
    (fun s x => by
      show ((P p.2).sign ^ r) (piecePart Φ Ψ p (Q.rep _ (pieceIncl Φ Ψ p x))) =
        (τ s : ℂ) • (rowPullback (P p.2)).rep _ (((P p.2).sign ^ r) x)
      rw [hQ.piecePart_rep, hM.rep_torus, Pi.single_eq_same, map_smul, map_smul, ← hpow,
        smul_smul, hτ, Units.val_mul]
      exact congrArg (fun c : ℂ => (c * (χ p.2 s : ℂ)) • _)
        ((coord_torus hS ((1 : Unit), s) _ _).trans (if_pos rfl)))
    (fun q t x => by
      show ((P p.2).sign ^ r) (piecePart Φ Ψ p (Q.rep _ (pieceIncl Φ Ψ p x))) =
        (rowPullback (P p.2)).rep _ (((P p.2).sign ^ r) x)
      rw [hQ.piecePart_rep, hM.rep_root,
        coord_closureHom_rootSubgroup_of_height_eq hS hX q t rfl, if_pos rfl, one_smul, hpow])
    (fun x => by
      show ((P p.2).sign ^ r) (piecePart Φ Ψ p (Q.sign (pieceIncl Φ Ψ p x))) =
        (-1 : ℂ) ^ _ • (P p.2).sign (((P p.2).sign ^ r) x)
      rw [piecePart_sign_self hQ hM, map_smul, ← Module.End.mul_apply, ← pow_succ, pow_succ',
        Module.End.mul_apply])
    (fun T z x => by
      show ((P p.2).sign ^ r) (piecePart Φ Ψ p (Q.diff T z (pieceIncl Φ Ψ p x))) =
        (rowPullback (P p.2)).diff T z (((P p.2).sign ^ r) x)
      rw [hQ.piecePart_diff, sliceEntry_eq_zero_of_height_le hS hX T _ le_rfl, zero_smul,
        add_zero, if_pos rfl, hM.diff, Pi.single_eq_same, pow_pow_self (P p.2).sign_sign])
  obtain ⟨g⟩ := nonempty_homology_of_torusCharacter (P := P p.2) _ ν τ hrep _ hsign htotal
    (c * (twistCharacter τ (p₀ + (m + 1 + v) + a p.2))⁻¹)
  rw [show c * (twistCharacter τ (p₀ + (m + 1 + v) + a p.2))⁻¹ *
      twistCharacter τ (p₀ + (m + 1 + v) + a p.2) = c from
    MonoidHom.ext fun x => by simp] at g
  exact ⟨g.symm⟩

variable (τ : RowMonomial i v × Fin b → ScaledTorus (m + 2) 1 →* ℂˣ)
  (hτ : ∀ p s, τ p s = pieceCharacter χ χ₀ p s)
  (c : ScaledTorus (m + 2) 1 × ℤˣ →* ℂˣ)
include hτ

/-- A piece without homology next to a weight has an acyclic level there. -/
theorem subsingleton_homology_level {k : ℕ}
    (hdead : ∀ p, pieceLevel p = k → ∀ j : ℤ,
      Subsingleton (((rowPullback (P p.2)).cechModule (rowCover m)).Homology Finset.univ
        (c * degreeCharacter (m + 2) 1 (-1) ^ j *
          (twistCharacter (τ p) (p₀ + (m + 1 + v) + a p.2))⁻¹))) (j : ℤ) :
    Subsingleton ((((hQ.isPieceFamily hM hS hX).isTriangularLevels.levelObj k).cechModule
      (rowCover m)).Homology Finset.univ (c * degreeCharacter (m + 2) 1 (-1) ^ j)) := by
  by_cases hk : ∃ p : RowMonomial i v × Fin b, pieceLevel p = k
  · obtain ⟨p, rfl⟩ := hk
    obtain ⟨g⟩ := nonempty_homology_levelObj hQ hM hS hX p (τ p) (hτ p)
      (c * degreeCharacter (m + 2) 1 (-1) ^ j)
    have := hdead p rfl j
    exact g.toEquiv.subsingleton
  · have := (hQ.isPieceFamily hM hS hX).subsingleton_levelObj (k := k) fun p e => hk ⟨p, e⟩
    exact EquivariantFactorization.subsingleton_cechHomology _ _ _

/-- **One piece is left**: the homology of the level is that of the piece, the weight shifted by
its character. -/
theorem nonempty_homology_piece (p₁ : RowMonomial i v × Fin b)
    (hdead : ∀ p ≠ p₁, ∀ j : ℤ,
      Subsingleton (((rowPullback (P p.2)).cechModule (rowCover m)).Homology Finset.univ
        (c * degreeCharacter (m + 2) 1 (-1) ^ j *
          (twistCharacter (τ p) (p₀ + (m + 1 + v) + a p.2))⁻¹))) :
    Nonempty ((Q.cechModule (rowCover m)).Homology Finset.univ c ≃ₗ[ℂ]
      ((rowPullback (P p₁.2)).cechModule (rowCover m)).Homology Finset.univ
        (c * (twistCharacter (τ p₁) (p₀ + (m + 1 + v) + a p₁.2))⁻¹)) := by
  obtain ⟨g⟩ := (hQ.isPieceFamily hM hS hX).isTriangularLevels.nonempty_homology (rowCover m)
    (k₀ := pieceLevel p₁) c fun k _ hk => subsingleton_homology_level hQ hM hS hX τ hτ c
      fun p hp => hdead p fun e => hk (by rw [← hp, e])
  obtain ⟨g'⟩ := nonempty_homology_levelObj hQ hM hS hX p₁ (τ p₁) (hτ p₁) c
  exact ⟨g.trans g'⟩

/-- **No piece is left**: the level has no homology in the weight. -/
theorem subsingleton_homology_of_pieces
    (hdead : ∀ p, ∀ j : ℤ,
      Subsingleton (((rowPullback (P p.2)).cechModule (rowCover m)).Homology Finset.univ
        (c * degreeCharacter (m + 2) 1 (-1) ^ j *
          (twistCharacter (τ p) (p₀ + (m + 1 + v) + a p.2))⁻¹))) :
    Subsingleton ((Q.cechModule (rowCover m)).Homology Finset.univ c) := by
  have hF := hQ.isPieceFamily hM hS hX
  obtain ⟨g⟩ := hF.isTriangularLevels.nonempty_homology (rowCover m)
    (k₀ := Finset.univ.sup (pieceLevel (i := i) (v := v) (b := b)) + 1) c fun k _ _ =>
      subsingleton_homology_level hQ hM hS hX τ hτ c fun p _ => hdead p
  have := hF.subsingleton_levelObj
    (k := Finset.univ.sup (pieceLevel (i := i) (v := v) (b := b)) + 1)
    fun p e => by
      have := Finset.le_sup (f := pieceLevel (i := i) (v := v) (b := b)) (Finset.mem_univ p)
      omega
  have := EquivariantFactorization.subsingleton_cechHomology
    (hF.isTriangularLevels.levelObj
      (Finset.univ.sup (pieceLevel (i := i) (v := v) (b := b)) + 1)) (rowCover m) c
  exact g.toEquiv.subsingleton

end IsCrossingRow

end OblomkovRozansky.Markov
