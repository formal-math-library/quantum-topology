/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CochainDegreePowers
import Canon.Lemmas.OblomkovRozansky.GeneratorStagesCrossing
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingSection
import Canon.Lemmas.OblomkovRozansky.Markov.PieceWeights
import Canon.Lemmas.OblomkovRozansky.Markov.SectionPieces
import Canon.Lemmas.StatementNotions.OblomkovRozansky.Markov.Assembly

/-!
# The first crossing projects

Against the exterior twists of the first crossing of rank `m + 2` a word of rank `m + 1` has the
homology of its levels on the row space, and a level that of its pieces.  All pieces but one are
acyclic there in the weights of the degrees, and the one left is the closure of the word.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.projects_of_rows`: the projection from the levels on the row space.
* `OblomkovRozansky.Markov.projects_of_isNegativeCrossing`,
  `OblomkovRozansky.Markov.projects_of_isPositiveCrossing`: the two crossings.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky.Markov

-- subsets of equations are compared through their order, as in `IsKoszulColumns`
attribute [local instance 1100] LinearOrder.toDecidableEq

variable {m : ℕ} {i : Fin (m + 1 + 1 - 1)}
  {D : MixedFactorization (configurationSpace (m + 1 + 1) 2) (potential (m + 1 + 1))}

section Rows

variable {χ₀ : StrongGroup (GL (Fin (m + 1 + 1)) ℂ) (m + 1 + 1) 2 → ℂˣ} {p₀ : ℕ}
  {e : Module.Basis (Finset (Root (m + 1 + 1) 2)) ℂ D.carrier}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ p₀ (crossingRoots i) e)
  (hi : i.val = 0) (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1)

include hS hi hχ₀ in
/-- The projection from any factorisations with the homology of the levels. -/
theorem projects_of_rows {dk : ℕ} {dq dt : ℤ} {dε : ZMod 2}
    (R : MixedFactorization (configurationSpace (m + 1) 2) (potential (m + 1)) → ℕ → ℕ →
      MixedFactorization (rowSpace m) (0 : RowPoint m → ℂ))
    (hrow : ∀ X k v q t ε,
      Nonempty (((crossingLevelObj X k hS hi hχ₀ v).cechModule (triangularCover (m + 1))).Homology
          Finset.univ (cochainDegree (m + 1 + 1) 2 q t ε) ≃ₗ[ℂ]
        ((R X k v).cechModule (rowCover m)).Homology Finset.univ
          (cochainDegree (m + 2) 1 q t ε)))
    (v₀ : ℕ) (hdead : ∀ X k v, (v ≠ v₀ ∨ k < dk) → ∀ q t ε, Subsingleton
      (((R X k v).cechModule (rowCover m)).Homology Finset.univ (cochainDegree (m + 2) 1 q t ε)))
    (hlive : ∀ X k q t (ε : ZMod 2),
      Nonempty (((R X (k + dk) v₀).cechModule (rowCover m)).Homology Finset.univ
          (cochainDegree (m + 2) 1 (q + dq) (t + dt) (ε + dε + ((m + 1 : ℕ) : ZMod 2))) ≃ₗ[ℂ]
        ((invariantComplex (restrictToClosureObj X)).tensorExteriorDual k).Hypercohomology
          q t ε)) :
    Projects D dk dq dt dε := by
  intro X q t ε
  have key : ∀ k q t ε, Nonempty (((blockTrace X (exteriorTwist k D)).cechModule
        (strandsCover (m + 1))).Homology Finset.univ (cochainDegree (m + 1 + 1) 2 q t ε) ≃ₗ[ℂ]
      ((R X k v₀).cechModule (rowCover m)).Homology Finset.univ
        (cochainDegree (m + 2) 1 q t ε)) := fun k q t ε => by
    obtain ⟨a⟩ := nonempty_homology_crossingLevel X k hS hi hχ₀ (strandsCover (m + 1))
      (v₀ := v₀) (cochainDegree (m + 1 + 1) 2 q t ε) fun v _ hv j => by
        rw [cochainDegree_mul_degreeCharacter_zpow]
        obtain ⟨b⟩ := hrow X k v q (t - j) (ε + j)
        have := hdead X k v (Or.inl hv) q (t - j) (ε + j)
        exact b.toEquiv.subsingleton
    obtain ⟨b⟩ := hrow X k v₀ q t ε
    exact ⟨a.trans b⟩
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · obtain ⟨a⟩ := key (k + dk) (q + dq) (t + dt) (ε + dε + ((m + 1 : ℕ) : ZMod 2))
    obtain ⟨b⟩ := hlive X k q t ε
    exact ⟨a.trans b⟩
  · obtain ⟨a⟩ := key k q t (ε + ((m + 1 : ℕ) : ZMod 2))
    have := hdead X k v₀ (Or.inr hk) q t (ε + ((m + 1 : ℕ) : ZMod 2))
    exact a.toEquiv.subsingleton

/-- A level on the row space. -/
abbrev levelRow (X : MixedFactorization (configurationSpace (m + 1) 2) (potential (m + 1)))
    (k v : ℕ) : MixedFactorization (rowSpace m) (0 : RowPoint m → ℂ) :=
  IsCrossingSlice.rowLevel hi (isCrossingSlice_crossingLevel X k hS hi hχ₀ v) hS
    (leftTrivial hS hχ₀)

end Rows

/-! ### A level and its pieces -/

section Pieces

variable {v b : ℕ} {p₀ : ℕ} {e : Module.Basis (Finset (Root (m + 1 + 1) 2)) ℂ D.carrier}
  {χ₀ : StrongGroup (GL (Fin (m + 2)) ℂ) (m + 2) 2 →* ℂˣ}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) (fun s => χ₀ s) p₀ (crossingRoots i) e)
  (hi : i.val = 0) (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1)
  {X : MixedFactorization (configurationSpace (m + 1) 2) (potential (m + 1))} {k : ℕ}
  {P : Fin b → MixedFactorization (restrictedSpace (m + 1)) fun _ => 0}
  (hP : ∀ j, ∃ l, P j = closurePiece X l)
  {Ψ : TraceCoefficient X k ≃ₗ[ℂ] ∀ j, (P j).carrier}
  {χ : Fin b → ScaledTorus (m + 2) 1 → ℂˣ} {κ : Fin b → ScaledTorus (m + 2) 1 →* ℂˣ}
  (hκ : ∀ j s, κ j s = χ j s)
  (hM : IsRowPieces (sectionRep X k) (sectionSign X k)
    (fun T z => (sectionSign X k ^ (m + 1)) ∘ₗ sectionField X k T (rowThin z) ∘ₗ
      (sectionSign X k ^ (m + 1)))
    P Ψ χ (fun _ => lowerCount (m + 1)) (m + 1))
  (q t : ℤ) (ε : ZMod 2)

include hS hi hP hκ hM in
/-- A level of which every piece lies strictly between the two classes has no homology. -/
theorem subsingleton_rowLevel
    (hex : ∀ (S : RowMonomial i v) (j : Fin b), ∃ p : ℤ,
      (∀ u, pieceTorus i χ₀ (lineMonomial S) (κ j) (entryTorus m u) = u ^ p) ∧
        -(m + 2 : ℤ) < p ∧ p < 0) :
    Subsingleton (((levelRow hS hi hχ₀ X k v).cechModule (rowCover m)).Homology Finset.univ
      (cochainDegree (m + 2) 1 q t ε)) :=
  (IsCrossingSlice.isCrossingRow_rowLevel hi (isCrossingSlice_crossingLevel X k hS hi hχ₀ v) hS
      (leftTrivial hS hχ₀) fun h => LinearMap.ext fun x => sectionSign_rep X k h x)
    |>.subsingleton_homology_of_pieces hM hS (leftTrivial hS hχ₀)
      (fun p => pieceTorus i χ₀ (lineMonomial p.1) (κ p.2))
      (fun p s => (pieceTorus_apply i χ₀ _ _ s).trans (congrArg _ (hκ p.2 s)))
      _ fun p j => by
        obtain ⟨c, hc, hlo, hhi⟩ := hex p.1 p.2
        obtain ⟨l, hl⟩ := hP p.2
        rw [cochainDegree_mul_degreeCharacter_zpow, hl]
        exact subsingleton_homology_middlePiece X _ _ _ _ _ hc hlo hhi _

include hS hi hP hκ hM in
/-- A level of which one piece lies at a class has the homology of that piece. -/
theorem nonempty_rowLevel (S₁ : RowMonomial i v) (j₁ : Fin b) {l₁ : ℕ}
    {τ₁ : ScaledTorus (m + 2) 1 →* ℂˣ} {e₁ : ℕ} (hl₁ : P j₁ = closurePiece X l₁)
    (hτ₁ : pieceTorus i χ₀ (lineMonomial S₁) (κ j₁) = τ₁)
    (he₁ : (p₀ + (m + 1 + v) + lowerCount (m + 1)) % 2 = e₁ % 2)
    (hex : ∀ (S : RowMonomial i v) (j : Fin b), (S, j) ≠ (S₁, j₁) → ∃ p : ℤ,
      (∀ u, pieceTorus i χ₀ (lineMonomial S) (κ j) (entryTorus m u) = u ^ p) ∧
        -(m + 2 : ℤ) < p ∧ p < 0) :
    Nonempty (((levelRow hS hi hχ₀ X k v).cechModule (rowCover m)).Homology Finset.univ
          (cochainDegree (m + 2) 1 q t ε) ≃ₗ[ℂ]
      ((rowPullback (closurePiece X l₁)).cechModule (rowCover m)).Homology Finset.univ
        (cochainDegree (m + 2) 1 q t ε *
          (twistCharacter τ₁ e₁)⁻¹)) := by
  rw [← twistCharacter_congr τ₁ he₁, ← hl₁, ← hτ₁]
  exact (IsCrossingSlice.isCrossingRow_rowLevel hi
      (isCrossingSlice_crossingLevel X k hS hi hχ₀ v) hS
      (leftTrivial hS hχ₀) fun h => LinearMap.ext fun x => sectionSign_rep X k h x)
    |>.nonempty_homology_piece hM hS (leftTrivial hS hχ₀)
      (fun p => pieceTorus i χ₀ (lineMonomial p.1) (κ p.2))
      (fun p s => (pieceTorus_apply i χ₀ _ _ s).trans (congrArg _ (hκ p.2 s)))
      _ (S₁, j₁) fun p hp j => by
        obtain ⟨c, hc, hlo, hhi⟩ := hex p.1 p.2 hp
        obtain ⟨l, hl⟩ := hP p.2
        rw [cochainDegree_mul_degreeCharacter_zpow, hl]
        exact subsingleton_homology_middlePiece X _ _ _ _ _ hc hlo hhi _

end Pieces

section Crossings

variable (hi : i.val = 0)
  (X : MixedFactorization (configurationSpace (m + 1) 2) (potential (m + 1)))

theorem exists_sectionPiece_eq (k : ℕ) :
    ∀ j, ∃ l, sectionPiece X k j = closurePiece X l :=
  Fin.forall_fin_two.2 ⟨⟨k, rfl⟩, ⟨k + 1, rfl⟩⟩

variable (m) in
/-- The characters of the two pieces as homomorphisms. -/
abbrev pairTwist : Fin 2 → ScaledTorus (m + 2) 1 →* ℂˣ :=
  ![headTwist m * cornerTwist m, headTwist m]

theorem pairTwist_apply :
    ∀ j s, pairTwist m j s = sectionPieceCharacter m j s :=
  Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => (mul_one _).symm⟩

section Levels

variable {p₀ : ℕ} {e : Module.Basis (Finset (Root (m + 1 + 1) 2)) ℂ D.carrier}
  {χ₀ : StrongGroup (GL (Fin (m + 2)) ℂ) (m + 2) 2 →* ℂˣ}
  (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) (fun s => χ₀ s) p₀ (crossingRoots i) e)
  (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) {v : ℕ}
  (q t : ℤ) (ε : ZMod 2) {c : ℤ}
  (hexp : ∀ (S : RowMonomial i v) (u : ℂˣ),
    pieceTorus i χ₀ (lineMonomial S) (headTwist m) (entryTorus m u) = u ^ ((v : ℤ) - c) ∧
      pieceTorus i χ₀ (lineMonomial S) (headTwist m * cornerTwist m) (entryTorus m u) =
        u ^ ((v : ℤ) - (c + 1)))
include hi hS hexp

theorem subsingleton_levelRow_zero (hlo : RowMonomial i v → c < (v : ℤ) + (m + 2) ∧ (v : ℤ) < c) :
    Subsingleton (((levelRow hS hi hχ₀ X 0 v).cechModule (rowCover m)).Homology Finset.univ
      (cochainDegree (m + 2) 1 q t ε)) := by
  refine subsingleton_rowLevel hS hi hχ₀ (fun _ => ⟨0, rfl⟩) (κ := fun _ => headTwist m)
    (fun _ _ => rfl) (isRowPieces_sectionSplitZero X) q t ε fun S _ => ?_
  obtain ⟨hl, hh⟩ := hlo S
  exact ⟨(v : ℤ) - c, fun u => (hexp S u).1, by omega, by omega⟩

theorem subsingleton_levelRow_succ (k : ℕ)
    (hlo : RowMonomial i v → c + 1 < (v : ℤ) + (m + 2) ∧ (v : ℤ) < c) :
    Subsingleton (((levelRow hS hi hχ₀ X (k + 1) v).cechModule (rowCover m)).Homology Finset.univ
      (cochainDegree (m + 2) 1 q t ε)) := by
  refine subsingleton_rowLevel hS hi hχ₀ (exists_sectionPiece_eq X k) pairTwist_apply
    (isRowPieces_sectionSplit X k) q t ε fun S j => ?_
  obtain ⟨hl, hh⟩ := hlo S
  fin_cases j
  · exact ⟨(v : ℤ) - (c + 1), fun u => (hexp S u).2, by omega, by omega⟩
  · exact ⟨(v : ℤ) - c, fun u => (hexp S u).1, by omega, by omega⟩

end Levels

theorem lowerCount_parity_negative :
    (lowerCount (m + 2) + 1 + (m + 1 + 0) + lowerCount (m + 1)) % 2 = 1 % 2 := by
  rw [lowerCount_add_one (m + 1)]
  omega

theorem lowerCount_parity_positive :
    (lowerCount (m + 2) + 1 + (m + 1 + m) + lowerCount (m + 1)) % 2 = (m + 1) % 2 := by
  rw [lowerCount_add_one (m + 1)]
  omega

variable {e : Module.Basis (Finset (Root (m + 1 + 1) 2)) ℂ D.carrier}
  (k : ℕ) (q t : ℤ) (ε : ZMod 2)

theorem nonempty_levelRow_negative
    (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i)
      (fun s => crossingBottomCharacter (n := m + 2) i s) (lowerCount (m + 2) + 1)
      (crossingRoots i) e)
    (hχ₀ : ∀ g, crossingBottomCharacter (n := m + 2) i (g, 1, 1) = 1) :
    Nonempty (((levelRow hS hi hχ₀ X (k + 1) 0).cechModule (rowCover m)).Homology Finset.univ
        (cochainDegree (m + 2) 1 (q + (2 * m + 3)) (t + 0) (ε + 1 + ((m + 1 : ℕ) : ZMod 2))) ≃ₗ[ℂ]
      ((invariantComplex (restrictToClosureObj X)).tensorExteriorDual k).Hypercohomology
        q t ε) := by
  rw [add_zero t]
  obtain ⟨b⟩ := nonempty_homology_negativePiece X k q t ε
  obtain ⟨a⟩ := nonempty_rowLevel hS hi hχ₀ (exists_sectionPiece_eq X k) pairTwist_apply
    (isRowPieces_sectionSplit X k) (q + (2 * m + 3)) t
    (ε + 1 + ((m + 1 : ℕ) : ZMod 2)) ⟨∅, Finset.empty_subset _, rfl⟩ 0 (l₁ := k)
    (τ₁ := negativeTorus m) rfl (pieceTorus_negative _) lowerCount_parity_negative fun S j hne => by
      fin_cases j
      · refine absurd ?_ hne
        exact Prod.ext (Subtype.ext (Finset.card_eq_zero.1 S.2.2)) rfl
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨((0 : ℕ) : ℤ) - (m + 1), fun u => (pieceTorus_negative_entryTorus S u).1,
          by omega, by omega⟩
  exact ⟨a.trans b⟩

theorem nonempty_levelRow_positive
    (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i)
      (fun s => positiveBottomCharacter (n := m + 2) i s) (lowerCount (m + 2) + 1)
      (crossingRoots i) e)
    (hχ₀ : ∀ g, positiveBottomCharacter (n := m + 2) i (g, 1, 1) = 1) :
    Nonempty (((levelRow hS hi hχ₀ X (k + 0) m).cechModule (rowCover m)).Homology Finset.univ
        (cochainDegree (m + 2) 1 (q + (2 * m + 3)) (t + 1) (ε + 0 + ((m + 1 : ℕ) : ZMod 2))) ≃ₗ[ℂ]
      ((invariantComplex (restrictToClosureObj X)).tensorExteriorDual k).Hypercohomology
        q t ε) := by
  let S₁ : RowMonomial i m := ⟨vanU i, subset_rfl, card_vanU hi⟩
  rw [add_zero ε]
  obtain ⟨b⟩ := nonempty_homology_positivePiece X k q t ε
  rcases k with _ | k
  · obtain ⟨a⟩ := nonempty_rowLevel hS hi hχ₀ (fun _ => ⟨0, rfl⟩) (κ := fun _ => headTwist m)
      (fun _ _ => rfl) (isRowPieces_sectionSplitZero X) (q + (2 * m + 3)) (t + 1)
      (ε + ((m + 1 : ℕ) : ZMod 2)) S₁ 0 (l₁ := 0) (τ₁ := positiveTorus m) rfl
      (pieceTorus_positive hi S₁) lowerCount_parity_positive fun S j hne => absurd
        (Prod.ext (Subtype.ext (S.eq_vanU hi)) (Subsingleton.elim _ _)) hne
    exact ⟨a.trans b⟩
  · obtain ⟨a⟩ := nonempty_rowLevel hS hi hχ₀ (exists_sectionPiece_eq X k) pairTwist_apply
      (isRowPieces_sectionSplit X k) (q + (2 * m + 3)) (t + 1)
      (ε + ((m + 1 : ℕ) : ZMod 2)) S₁ 1 (l₁ := k + 1) (τ₁ := positiveTorus m) rfl
      (pieceTorus_positive hi S₁) lowerCount_parity_positive fun S j hne => by
        fin_cases j
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          exact ⟨(m : ℤ) - (m + 1), fun u => (pieceTorus_positive_entryTorus hi S u).2,
            by omega, by omega⟩
        · refine absurd ?_ hne
          exact Prod.ext (Subtype.ext (S.eq_vanU hi)) rfl
    exact ⟨a.trans b⟩

include hi

/-- **The first negative crossing projects.** -/
theorem projects_of_isNegativeCrossing (hD : IsNegativeCrossing (n := m + 1 + 1) i D) :
    Projects D 1 (2 * m + 3) 0 1 := by
  obtain ⟨e, hS'⟩ := hD.exists_isSplitBasis
  have hS : IsSplitBasis (crossingRow i) (crossingRowWeight i)
      (fun s => crossingBottomCharacter (n := m + 2) i s) (lowerCount (m + 2) + 1)
      (crossingRoots i) e := by
    rw [coe_crossingBottomCharacter]
    exact hS'
  have hχ₀ : ∀ g, crossingBottomCharacter (n := m + 2) i (g, 1, 1) = 1 := fun g => by
    rw [congrFun (coe_crossingBottomCharacter i) _]
    simp [crossingBottom, unitBottom]
  have hexp : ∀ {v} (S : RowMonomial i v) (u : ℂˣ),
      pieceTorus i (crossingBottomCharacter (n := m + 2) i) (lineMonomial S) (headTwist m)
          (entryTorus m u) = u ^ ((v : ℤ) - (m + 1)) ∧
        pieceTorus i (crossingBottomCharacter (n := m + 2) i) (lineMonomial S)
          (headTwist m * cornerTwist m) (entryTorus m u) = u ^ ((v : ℤ) - ((m + 1) + 1)) :=
      fun S u => by
    rw [add_assoc (m : ℤ) 1 1]
    exact pieceTorus_negative_entryTorus S u
  refine projects_of_rows hS hi hχ₀ (levelRow hS hi hχ₀)
    (fun X k v q t ε => nonempty_homology_crossingLevel_rowLevel X k hS hi hχ₀ v q t ε) 0
    (fun X k v hv q t ε => ?_)
    fun X k q t ε => nonempty_levelRow_negative hi X k q t ε hS hχ₀
  rcases k with _ | k
  · refine subsingleton_levelRow_zero hi X hS hχ₀ q t ε hexp fun S => ?_
    have := S.degree_le hi
    omega
  · refine subsingleton_levelRow_succ hi X hS hχ₀ q t ε hexp k fun S => ?_
    have := S.degree_le hi
    omega

/-- **The first positive crossing projects.** -/
theorem projects_of_isPositiveCrossing (hD : IsPositiveCrossing (n := m + 1 + 1) i D) :
    Projects D 0 (2 * m + 3) 1 0 := by
  obtain ⟨e, hS'⟩ := hD.exists_isSplitBasis
  have hS : IsSplitBasis (crossingRow i) (crossingRowWeight i)
      (fun s => positiveBottomCharacter (n := m + 2) i s) (lowerCount (m + 2) + 1)
      (crossingRoots i) e := by
    rw [coe_positiveBottomCharacter]
    exact hS'
  have hχ₀ : ∀ g, positiveBottomCharacter (n := m + 2) i (g, 1, 1) = 1 := fun g => by
    rw [congrFun coe_positiveBottomCharacter _]
    simp [positiveBottom, crossingBottom, unitBottom]
  refine projects_of_rows hS hi hχ₀ (levelRow hS hi hχ₀)
    (fun X k v q t ε => nonempty_homology_crossingLevel_rowLevel X k hS hi hχ₀ v q t ε) m
    (fun X k v hv q t ε => ?_)
    fun X k q t ε => nonempty_levelRow_positive hi X k q t ε hS hχ₀
  rcases k with _ | k
  · refine subsingleton_levelRow_zero hi X hS hχ₀ q t ε (c := (m : ℤ))
      (fun S u => pieceTorus_positive_entryTorus hi S u) fun S => ?_
    have := S.degree_le hi
    omega
  · refine subsingleton_levelRow_succ hi X hS hχ₀ q t ε (c := (m : ℤ))
      (fun S u => pieceTorus_positive_entryTorus hi S u) k fun S => ?_
    have := S.degree_le hi
    omega

end Crossings

end OblomkovRozansky.Markov

end
