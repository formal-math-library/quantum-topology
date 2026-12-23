import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.StatementNotions.GromovWitten.StableMapCurve
import Canon.Lemmas.StatementNotions.GromovWitten.TautologicalFamily
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The obstruction sheaf of a family of stable maps

For a family `f` of stable maps of positive degree to the line the first cohomology of `f^* O(-1)`
is locally free over the base.  Changes of the base carry these modules to each other, so that they
are a vector bundle on the moduli stack of stable maps.

## Main results

* `StatementNotions.GromovWitten.IsStableFamily.cohomology`: **local freeness** and the rank.
* `StatementNotions.GromovWitten.IsStableFamily.isIso_derivedBaseChangeMap`,
  `StatementNotions.GromovWitten.IsStableFamily.nonempty_baseChange_equiv`: **base change**.
-/

open CategoryTheory AlgebraicGeometry Limits GromovWitten TensorProduct

namespace StatementNotions.GromovWitten

/-- The projective line has a generic point. -/
theorem exists_isGenericPoint_projectiveLine :
    ∃ η : (projectiveLine ℂ).left, IsGenericPoint η Set.univ := by
  have := projectiveLine.isSmoothProjectiveCurve_hom ℂ
  have := this.connectedSpace
  have : IsIntegral (projectiveLine ℂ).left :=
    ClassicalLanglands.CurveBridge.isIntegral_of_connected (projectiveLine ℂ).hom
  exact ⟨genericPoint _, genericPoint_spec _⟩

/-- **A map of positive degree to the zero section has no other lift** to the threefold. -/
theorem IsStableMap.eq_zero {C : Scheme.{0}} {φ : C ⟶ (projectiveLine ℂ).left} {g d : ℕ}
    (h : IsStableMap φ g d) (hd : 0 < d) (v : Γ(pullbackTautologicalLine φ, ⊤)) : v = 0 := by
  obtain ⟨η, hη⟩ := exists_isGenericPoint_projectiveLine
  have := h.isProper
  have := h.isReduced
  have := h.connectedSpace
  exact eq_zero_of_section_pullbackTautologicalLine φ h.topologicalKrullDim_le hη
    (hd.trans_eq (h.degree η hη).symm) v

variable {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}} {π : C ⟶ Spec (CommRingCat.of A)}
  {f : C ⟶ (projectiveLine ℂ).left} {g d : ℕ}

/-- **The obstruction sheaf of a family of stable maps** of positive degree is locally free. -/
theorem IsStableFamily.cohomology [HasDerivedCategory.{1} C.Modules]
    [HasDerivedCategory.{1} (ModuleCat.{0} A)] (h : IsStableFamily π f g d) (hd : 0 < d) :
    (∀ z : Γ(pullbackTautologicalLine f, ⊤), z = 0) ∧
      Module.Finite A (Scheme.Modules.cohomologyModule π (pullbackTautologicalLine f) 1) ∧
      Module.Projective A (Scheme.Modules.cohomologyModule π (pullbackTautologicalLine f) 1) ∧
      ∀ p : PrimeSpectrum A, Module.rankAtStalk
        (Scheme.Modules.cohomologyModule π (pullbackTautologicalLine f) 1) p = g + d - 1 := by
  obtain ⟨η, hη⟩ := exists_isGenericPoint_projectiveLine
  have := h.finiteType
  have := h.isProper
  have := h.flat
  let : HasDerivedCategory.{1} (ModuleCat.{0} ℂ) := HasDerivedCategory.standard _
  refine cohomology_pullbackTautologicalLine_family π f h.comp_hom hη hd
    (fun p => (h.isStableMap p).isReduced) (fun p => (h.isStableMap p).connectedSpace)
    (fun p => (h.isStableMap p).topologicalKrullDim_le) (fun p => (h.isStableMap p).degree η hη)
    fun p => ?_
  let : HasDerivedCategory.{1} (familyFibre π p).Modules := HasDerivedCategory.standard _
  refine ⟨this, ?_⟩
  rw [← (h.isStableMap p).genus]
  exact finrank_cohomology_congr (fibre_map_comp_hom π f h.comp_hom p).symm (Iso.refl _)

/-- A family of stable maps of positive degree is one of curves on which `f^* O(-1)` has no
sections. -/
theorem IsStableFamily.hasCurveFibresWithoutSections (h : IsStableFamily π f g d) (hd : 0 < d) :
    Scheme.Modules.HasCurveFibresWithoutSections π (pullbackTautologicalLine f) := by
  obtain ⟨η, hη⟩ := exists_isGenericPoint_projectiveLine
  have := h.finiteType
  have := h.isProper
  exact GromovWitten.hasCurveFibresWithoutSections π f h.comp_hom hη
    (fun p => (h.isStableMap p).isReduced) (fun p => (h.isStableMap p).connectedSpace)
    (fun p => (h.isStableMap p).topologicalKrullDim_le)
    fun p => hd.trans_eq ((h.isStableMap p).degree η hη).symm

variable {B : Type} [CommRing B] [Algebra A B] {C' : Scheme.{0}} {q : C' ⟶ C}
  {π' : C' ⟶ Spec (CommRingCat.of B)}
  (hq : IsPullback q π' π (Spec.map (CommRingCat.ofHom (algebraMap A B))))
  [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} A)]
  [HasDerivedCategory.{1} C'.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} B)]

/-- **The cohomology of `f^* O(-1)` commutes with base change**, for families of stable maps. -/
theorem IsStableFamily.isIso_derivedBaseChangeMap (h : IsStableFamily π f g d) :
    IsIso (Scheme.Modules.derivedBaseChangeMap π π' q hq.w (pullbackTautologicalLine f)) := by
  have := h.isProper
  have := h.flat
  have : C.IsSeparated := Scheme.Modules.isSeparated_of_spec π
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace π
  have hM := isInvertible_pullbackTautologicalLine f
  have := hM.isQuasicoherent
  obtain ⟨c, U, haff, hU⟩ := C.exists_finite_affine_cover
  exact Scheme.Modules.isIso_baseChangeMap_of_isPullback π hq _ (hM.isFlatOverSpec π) hU haff

include hq in
/-- **The obstruction sheaf commutes with base change**, for families of stable maps of positive
degree. -/
theorem IsStableFamily.nonempty_baseChange_equiv (h : IsStableFamily π f g d) (hd : 0 < d) :
    Nonempty (B ⊗[A] Scheme.Modules.cohomologyModule π (pullbackTautologicalLine f) 1 ≃ₗ[B]
      Scheme.Modules.cohomologyModule π' (pullbackTautologicalLine (q ≫ f)) 1) := by
  have := h.finiteType
  have := h.isProper
  have := h.flat
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsNoetherianRing (CommRingCat.of A) := this
  obtain ⟨i⟩ := nonempty_pullback_tautologicalLine_iso q f
  obtain ⟨e⟩ := (h.hasCurveFibresWithoutSections hd).nonempty_baseChange_equiv
    (isInvertible_pullbackTautologicalLine f) _ hq
  rw [show (algebraMap A B).toAlgebra =
    ‹Algebra A B› from Algebra.algebra_ext _ _ fun _ => rfl] at e
  exact ⟨e.trans ((Scheme.Modules.cohomologyFunctor π' 1).mapIso i).toLinearEquiv⟩

end StatementNotions.GromovWitten
