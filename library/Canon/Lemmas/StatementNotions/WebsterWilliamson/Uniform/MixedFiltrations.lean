import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationUnique
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.PerverseMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeCones
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.RankOneWeights
import Canon.StatementNotions.WebsterWilliamson.FiltrationSystem

/-!
# Complexes with a weight filtration are mixed

If a complex has a weight filtration, then the eigenvalues of the Frobenius automorphisms on its
stalks are Weil numbers. So a sheaf of rank one with another eigenvalue has no weight filtration.

## Main results

* `WebsterWilliamson.Weil.WeightFiltration.isKilledBy`: the stalks.
* `WebsterWilliamson.Weil.exists_isWeilNumber_of_weightFiltration`: constant sheaves of rank one.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

/-- If a polynomial with roots in `A` kills the values of a homological functor at the graded pieces
of a finite filtration, then another one kills its value at the whole object. -/
theorem IsKilledBy.quotient {K : Type} [Field K] {A : Set K} {C : Type*} [Category* C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (H : C ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ))
    [H.IsHomological] (W : Triangulated.SpectralObject C EInt) {a b : ℤ}
    (ha : ∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt))))
    (hb : ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤)))
    (h : ∀ i, IsKilledBy A (H.obj (W.graded i))) :
    IsKilledBy A (H.obj (W.quotient (bot_le : ⊥ ≤ ⊤))) :=
  SpectralObject.prop_quotient W (P := (IsKilledBy A).inverseImage H) ha hb
    (fun _ hX ↦ IsKilledBy.of_isZero (H.map_isZero hX))
      (fun T hT h₁ h₃ ↦ IsKilledBy.of_exact (H.map_distinguished_exact T hT) h₁ h₃) bot_le
        fun l _ _ ↦ h l

end WebsterWilliamson

namespace WebsterWilliamson.Weil

open QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

theorem WeightFiltration.isKilledBy {K : RationalComplex (braidStack w k) F E}
    (W : WeightFiltration K) {P : GeometricPoint (braidStack w k) F} {r : ℕ}
    (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) (hr : r ≠ 0) (j : ℤ) :
    IsKilledBy {α | ∃ v, IsWeilNumber (Nat.card k ^ r) v α}
      ((largeCohomology f j).obj ((toLarge _ F E).obj K)) := by
  obtain ⟨⟨e⟩, ⟨a, b, ha, hb⟩, -, h⟩ := W.2
  let H := toLarge (braidStack w k) F E ⋙ largeCohomology f j
  have := flat_algebraicClosure (E := E)
  have : H.IsHomological := inferInstance
  refine ObjectProperty.prop_of_iso (IsKilledBy _) (H.mapIso e) (.quotient H W.1 ha hb fun l ↦ ?_)
  obtain ⟨p, hp, hp', h'⟩ := isKilledBy_of_hasWeightLE (h l).1 f hr j
  exact ⟨p, hp, fun α hα ↦ have ⟨v, _, hv⟩ := hp' α hα; ⟨v, hv⟩, h'⟩

variable {u : (IntegerRing E)ˣ}

/-- If a constant sheaf of rank one has a weight filtration, then the Frobenius automorphism acts by
a Weil number. -/
theorem exists_isWeilNumber_of_weightFiltration
    (W : WeightFiltration (rankOneSheaf (braidStack w k) F u)) :
    ∃ v, IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u) := by
  have h₀ : ¬ IsZero (rankOneSheaf (braidStack w k) F u) := fun h ↦ by
    have h' (d : ℤ) := (shiftFunctor _ d).map_isZero h
    exact absurd (eq_of_nonempty_rankOneSheaf_iso ⟨(h' 0).iso (h' 1)⟩).2 (by simp)
  have hP := mt (isZero_of_isZeroAt (braidStack.isAtlas_universalPoint w k)) h₀
  simp only [IsZeroAt, not_forall] at hP
  obtain ⟨P, r, f, hr, j, x, hx, hx'⟩ := hP
  obtain ⟨_, ⟨v, hα⟩, rfl, -⟩ :=
    (W.isKilledBy f hr j).exists_mem (eigenvalues_rankOneSheaf f j).2 hx' hx
  exact ⟨v, isWeilNumber_of_algebraMap_pow hr hα⟩

/-- A constant sheaf of rank one on the stack of a closed braid is perverse up to a shift. -/
theorem exists_isPerverse_rankOneSheaf :
    ∃ d : ℤ, IsPerverse ((rankOneSheaf (braidStack w k) F u)⟦d⟧) :=
  ⟨_, IsPerverse.prop_of_iso ((shiftFunctor _ _).mapIso ((ofLattice _ _ _).mapIso
    (ObjectProperty.isoMk _ (eqToIso (by simp [closureComplex])))))
      (isPerverse_stratumSheaf (S := ∅) u (stratumDim_eq _))⟩

end WebsterWilliamson.Weil
