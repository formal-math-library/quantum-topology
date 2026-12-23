import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosedWords
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingPivotImages

/-!
# The coloured homology is the `ℓ`-adic cohomology of the closed webs

For all colours, the coloured triply graded homology of a closable word is the homology of the
complex of the `ℓ`-adic cohomology of its closed webs. The Hochschild degree is the difference of
the weight and the degree of the cohomology.

## Main results

* `WebsterWilliamson.LevelWebs.nonempty_colouredHomology_equiv_weight`: for any twist.
* `WebsterWilliamson.LevelWebs.nonempty_colouredHomology_equiv_cohomology`
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology Soergel Soergel.Singular

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) (K : Type) [Field K] [CharZero K] [Algebra ℤ_[ℓ] K]

/-- Direct images for pivots are equal if they agree on all pivots. -/
theorem QuotientStack.FlagTheory.PivotImage.ext_push {k R : Type} [Field k] [CommRing R]
    {T : FlagTheory.{w} k R} {N : ℕ} {I J : T.PivotImage (N := N)}
    (h : ∀ {V : Web N} (p : V.Pivot) hp, I.push p hp = J.push p hp) : I = J := by
  cases I
  cases J
  congr
  exact funext fun V ↦ funext fun p ↦ funext fun hp ↦ h p hp

/-- The direct images for pivots in the parts of weight `p` of the cohomology in the degrees `p - l`
are those on the part of weight zero, where each degree has its own twist. -/
theorem QuotientStack.ChernClasses.pivotImage_eq {N : ℕ} (l : ℤ) :
    c.pivotImage K l (N := N) = c.weightPivotImage _ K _ 0 :=
  FlagTheory.PivotImage.ext_push fun p hp ↦ LinearMap.ext fun y ↦ Eq.symm <| by
    first
    | exact Subtype.ext ((c.coordinateImage _ _).coe_part_push hp rfl
        (p.isAffineBundle_elimination k).isSmooth rfl _ _ y)
    | exact WebsterWilliamson.LevelWebs.weightPivotImage_push (c := c) (K := K) (hp := hp)
        (hJ := rfl) (hψ := (p.isAffineBundle_elimination k).isSmooth) (h := rfl) (y := y)
    | rfl

set_option maxHeartbeats 8000000 in
-- The unification of the theories of the parts of one weight is slow.
/-- The coloured homology of a closable word is the homology of the parts of one weight of the
cohomology of its closed webs, where each degree has its own twist. -/
theorem LevelWebs.nonempty_colouredHomology_equiv_weight (h : endColours w μ = μ) (i j : ℤ)
    {l ε : ℕ} (hε : ε ≤ 1) {a b v : ℤ} (ha : a = l + ε) (hb : 2 * b + v = a) (hv : Even v) :
    Nonempty (colouredHomology K μ w h i j l ≃ₗ[K] (closed : LevelWebs μ w).homology
      (c.weightPivotImage b K hε v) (c.weightGrading b hε K v a) j i) := by
  obtain ⟨b₀, rfl⟩ : ∃ b₀, v = -2 * b₀ := hv.elim fun m hm ↦ ⟨-m, by omega⟩
  have H {N : ℕ} := respectsImages_koszulClasses (N := N) (K := K) (b := b) (b₀ := b₀) c
    (by omega) hε ha
  refine nonempty_colouredHomology_equiv (by exact c.one_mem_weightGrading rfl rfl rfl) H h
    (p₀ := a) (fun S p hp ↦ ?_) i j
  refine (Submodule.eq_bot_iff _).2 fun y hy ↦ eq_zero_of_weightComponent c hε fun m ↦
    (mem_weightGrading_iff c hε).1 hy m ?_
  omega

/-- **The coloured homology** of a closable word is the homology of the complex of the `ℓ`-adic
cohomology of its closed webs. -/
theorem LevelWebs.nonempty_colouredHomology_equiv_cohomology (h : endColours w μ = μ) (i j : ℤ)
    (l : ℕ) : Nonempty (colouredHomology K μ w h i j l ≃ₗ[K]
      (closed : LevelWebs μ w).homology (c.pivotImage K l) (c.cohomologyGrading K l) j i) :=
  c.pivotImage_eq K l ▸
    nonempty_colouredHomology_equiv_weight c K h i j _ (by omega) (by omega) .zero

end WebsterWilliamson
