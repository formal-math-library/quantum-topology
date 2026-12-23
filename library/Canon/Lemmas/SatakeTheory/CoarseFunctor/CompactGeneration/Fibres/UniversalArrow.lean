import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.FormsCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.ChainExtension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.UniversalArrow

/-!
# Universal arrows from finitely generated cohomology of forms

Let the maps from a bounded complex of finite projective modules to a module `T` be the forms on a
Lie–Rinehart ring with values in a flat connection, and let `T` be the value of an exact functor on
the free module over a ring `R`.  If the cohomology of these forms is finitely generated over `R`,
there is a universal arrow from the complex to a value of the functor.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.exists_universalArrow_of_finite_homology`
-/

universe u v w

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm ComplexShape DerivedCategory
open Limits
open MulOpposite (op)

namespace SatakeTheory.CoarseFunctor.Fibres

variable {R S : Type u} [Ring S]

/-- Spanning cocycles for the maps out of a chain complex are spanning cocycles for the maps out of
the cochain complex of integral degrees that it gives. -/
theorem exists_span_extend (X : ChainComplex (ModuleCat.{u} S) ℕ) {T : ModuleCat.{u} S}
    (t : R → (T ⟶ T))
    (h₀ : ∃ (m : ℕ) (z : Fin m → (X.X 0 ⟶ T)), (∀ j, X.d 1 0 ≫ z j = 0) ∧
      ∀ f : X.X 0 ⟶ T, X.d 1 0 ≫ f = 0 → ∃ r : Fin m → R, f = ∑ j, z j ≫ t (r j))
    (h : ∀ p, ∃ (m : ℕ) (z : Fin m → (X.X (p + 1) ⟶ T)), (∀ j, X.d (p + 2) (p + 1) ≫ z j = 0) ∧
      ∀ f : X.X (p + 1) ⟶ T, X.d (p + 2) (p + 1) ≫ f = 0 →
        ∃ (r : Fin m → R) (g : X.X p ⟶ T), f = ∑ j, z j ≫ t (r j) + X.d (p + 1) p ≫ g)
    (i : ℤ) : ∃ (m : ℕ) (z : Fin m → ((X.extend embeddingDownNat).X i ⟶ T)),
      (∀ j, (X.extend embeddingDownNat).d (i - 1) i ≫ z j = 0) ∧
      ∀ f : (X.extend embeddingDownNat).X i ⟶ T, (X.extend embeddingDownNat).d (i - 1) i ≫ f = 0 →
        ∃ (r : Fin m → R) (g : (X.extend embeddingDownNat).X (i + 1) ⟶ T),
          f = ∑ j, z j ≫ t (r j) + (X.extend embeddingDownNat).d i (i + 1) ≫ g := by
  rcases lt_or_ge 0 i with hi | hi
  · refine ⟨0, Fin.elim0, fun j => j.elim0, fun f _ => ⟨Fin.elim0, 0, ?_⟩⟩
    exact (CochainComplex.isZero_of_isStrictlyLE _ 0 i hi).eq_of_src _ _
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = -p := ⟨(-i).toNat, by omega⟩
  let e (q : ℕ) (j : ℤ) (hj : -(q : ℤ) = j) : (X.extend embeddingDownNat).X j ≅ X.X q :=
    X.extendXIso embeddingDownNat hj
  have hd (q q' : ℕ) (j j' : ℤ) (hj : -(q : ℤ) = j) (hj' : -(q' : ℤ) = j') :
      (X.extend embeddingDownNat).d j j' = (e q j hj).hom ≫ X.d q q' ≫ (e q' j' hj').inv :=
    X.extend_d_eq embeddingDownNat hj hj'
  have hp : -((p + 1 : ℕ) : ℤ) = -p - 1 := by omega
  have hz {f : (X.extend embeddingDownNat).X (-p) ⟶ T} :
      (X.extend embeddingDownNat).d (-p - 1) (-p) ≫ f = 0 ↔
        X.d (p + 1) p ≫ (e p _ rfl).inv ≫ f = 0 := by
    rw [hd _ _ _ _ hp rfl, Category.assoc, Category.assoc, Preadditive.IsIso.comp_left_eq_zero]
  cases p with
  | zero =>
    obtain ⟨m, z, hz', h⟩ := h₀
    refine ⟨m, fun j => (e 0 _ rfl).hom ≫ z j, fun j => hz.2 (by simpa using hz' j),
      fun f hf => ?_⟩
    obtain ⟨r, hr⟩ := h _ (hz.1 hf)
    refine ⟨r, 0, ?_⟩
    rw [comp_zero, add_zero, ← cancel_epi (e 0 _ rfl).inv, hr, Preadditive.comp_sum]
    simp
  | succ p =>
    obtain ⟨m, z, hz', h⟩ := h p
    refine ⟨m, fun j => (e (p + 1) _ rfl).hom ≫ z j, fun j => hz.2 (by simpa using hz' j),
      fun f hf => ?_⟩
    obtain ⟨r, g, hr⟩ := h _ (hz.1 hf)
    have hp' : -(p : ℤ) = -((p + 1 : ℕ) : ℤ) + 1 := by omega
    refine ⟨r, (e p _ hp').hom ≫ g, ?_⟩
    rw [← cancel_epi (e (p + 1) _ rfl).inv, hr, Preadditive.comp_add, Preadditive.comp_sum,
      hd _ _ _ _ rfl hp']
    simp

variable [Ring R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]
  [HasDerivedCategory.{u} (ModuleCat.{u} S)]
  (G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} S))
  [G.CommShift ℤ] [G.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G]
  {T : ModuleCat.{u} S} (t : R → (T ⟶ T)) (e : G.obj (freeObject R) ≅ (singleFunctor _ 0).obj T)
  (he : ∀ r : R, G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ e.hom =
    e.hom ≫ (singleFunctor _ 0).map (t r))
  {A : Type*} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N] [Module Rᵐᵒᵖ N] [SMulCommClass A Rᵐᵒᵖ N] [IsHorizontalSMul Rᵐᵒᵖ L N]

include he in
/-- **A universal arrow out of a bounded complex of finite projective modules** the maps from which
to the value of the functor on the free module are forms with finitely generated cohomology. -/
theorem exists_universalArrow_of_finite_homology [IsNoetherianRing Rᵐᵒᵖ] {n : ℕ}
    (hR : ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M],
      HasProjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ M) n)
    (X : ChainComplex (ModuleCat.{u} S) ℕ) [∀ p, Module.Finite S (X.X p)]
    [∀ p, Projective (X.X p)] {r : ℕ} (hr : ∀ p, r < p → IsZero (X.X p))
    (φ : ∀ p, (X.X p ⟶ T) ≃+ (L [⋀^Fin p]→ₗ[A] N))
    (hd : ∀ p f, φ (p + 1) (X.d (p + 1) p ≫ f) = diff p (φ p f))
    (ht : ∀ p f r, φ p (f ≫ t r) = op r • φ p f)
    (hN : ∀ p, Module.Finite Rᵐᵒᵖ ((formsComplex A Rᵐᵒᵖ L N).homology p)) :
    ∃ (M : DerivedCategory (ModuleCat.{u} R)) (η : Q.obj (X.extend embeddingDownNat) ⟶ G.obj M),
      G.IsUniversalArrowTo η ∧ ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
        [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
        P (freeObject R) → P M := by
  have := Spencer.isStrictlyGE_extend hr
  have hd' (p : ℕ) (f : X.X p ⟶ T) : X.d (p + 1) p ≫ f = 0 ↔ diff p (φ p f) = 0 := by
    rw [← hd, map_eq_zero_iff _ (φ (p + 1)).injective]
  refine Spencer.exists_universalArrow_of_span G t e he hR (a := -r) (b := 0)
    (X.extend embeddingDownNat) (exists_span_extend X t ?_ fun p => ?_)
  · have := hN 0
    obtain ⟨m, z, hz, h⟩ := exists_form_span_zero (A := A) (Λ := Rᵐᵒᵖ) (L := L) (N := N)
    refine ⟨m, fun j => (φ 0).symm (z j), fun j => (hd' 0 _).2 (by simp [hz]), fun f hf => ?_⟩
    obtain ⟨r, hr⟩ := h _ ((hd' 0 f).1 hf)
    exact ⟨fun j => (r j).unop, (φ 0).injective (by simp [hr, ht])⟩
  · have := hN (p + 1)
    obtain ⟨m, z, hz, h⟩ := exists_form_span (A := A) (Λ := Rᵐᵒᵖ) (L := L) (N := N) p
    refine ⟨m, fun j => (φ (p + 1)).symm (z j), fun j => (hd' _ _).2 (by simp [hz]), fun f hf => ?_⟩
    obtain ⟨r, η, hr⟩ := h _ ((hd' _ f).1 hf)
    exact ⟨fun j => (r j).unop, (φ p).symm η, (φ (p + 1)).injective (by simp [hr, ht, hd])⟩

end SatakeTheory.CoarseFunctor.Fibres
