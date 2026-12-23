import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ChartClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ProjectiveBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChartExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointChart

/-!
# The projective bundle formula

The classes on the lines in a vector bundle are the polynomials in the Chern class of the
tautological character, of degree less than the rank, with classes on the quotient stack as
coefficients.

## Main results

* `WebsterWilliamson.QuotientStack.isExtBasis_inverseImage`: a basis over the charts is a basis.
* `WebsterWilliamson.QuotientStack.VectorBundle.isExtBasis_projection`: the formula.
-/

universe w

open CategoryTheory Opposite Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S₀ S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {φ : Map S₀ S} (hφ : φ.IsSmooth) (c : ChernClasses.{w} k F ℓ)

/-- The inverse image of a power of a Chern class. -/
theorem ChernClasses.twistMap_pow {χ : Character S} {χ₀ : Character S₀} (hχ : χ.pullback φ = χ₀)
    {i : ℕ} {b b' : ℤ} (h : b + i = b') :
    twistMap hφ b b' (2 * i) (c.pow χ i h) = c.pow χ₀ i h := by
  have h₁ := c.extMap_comp_pow (χ := χ₀) hφ (constantIso F hφ ℓ b) hχ h (zero_add (2 * i))
    (Ext.mk₀ (𝟙 _))
  have h₂ : extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (constantIso F hφ ℓ b) (constantIso F hφ ℓ b) 0
      (Ext.mk₀ (𝟙 _)) = Ext.mk₀ (𝟙 _) := extMap_mk₀ ℤ_[ℓ] _ (by simp)
  rw [h₂, Ext.mk₀_id_comp, Ext.mk₀_id_comp] at h₁
  exact h₁

omit [NeZero (ℓ : k)] in
/-- **From charts to all sheaves**: a basis over the charts is a basis. -/
theorem isExtBasis_inverseImage {κ : Type*} [Fintype κ] {d : κ → ℕ}
    {M : κ → Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    {N : Sheaf (etaleTopology S₀ F) (ModuleCat.{0} ℤ_[ℓ])}
    {x : ∀ i, Ext ((inverseImage hφ ℤ_[ℓ]).obj (M i)) N (d i)} (h : ∀ (p : Chart S F) n,
      IsExtBasis (inverseImage hφ ℤ_[ℓ]) x (Sheaf.freeYoneda _ p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) n)
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    IsExtBasis (inverseImage hφ ℤ_[ℓ]) x X n :=
  (isExtBasis_iff _ _).2
    (bijective_extSum_inverseImage hφ x (fun p n ↦ (isExtBasis_iff _ _).1 (h p n)) X n)

variable [IsAlgClosed F]

namespace VectorBundle

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : VectorBundle S ι)

/-- The projective bundle formula over a chart. -/
theorem isExtBasis_chart (b : ℤ) (n : ℕ) (p : Chart S F) :
    IsExtBasis (inverseImage V.isSmooth_projection ℤ_[ℓ]) (fun i : Fin (Fintype.card ι) ↦
      c.inverseImagePow V.lineCharacter V.isSmooth_projection b i)
        (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) n := by
  obtain ⟨p₀, hp₀⟩ := exists_chartMap_ofPoint p
  have h := V.isExtBasis_inverseImageClass_chart p.isSmooth.ofPoint p₀
    (z := fun i : Fin (Fintype.card ι) ↦ c.pow V.lineCharacter i (sub_add_cancel b _))
    (fun i ↦ c.twistMap_pow (V.isSmooth_linesMap p.isSmooth.ofPoint) rfl _)
    ((V.pullback _).isExtBasis_of_value_eq_one c (fun _ _ _ _ ↦ map_one _) b n _)
  rwa [hp₀] at h

/-- **The projective bundle formula**: the powers of the Chern class of the tautological character
are a basis of the classes on the lines in a vector bundle. -/
theorem isExtBasis_projection (b : ℤ) (n : ℕ)
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    IsExtBasis (inverseImage V.isSmooth_projection ℤ_[ℓ]) (fun i : Fin (Fintype.card ι) ↦
      c.inverseImagePow V.lineCharacter V.isSmooth_projection b i) X n :=
  isExtBasis_inverseImage V.isSmooth_projection (fun p n ↦ V.isExtBasis_chart c b n p) X n

end VectorBundle

end WebsterWilliamson.QuotientStack
