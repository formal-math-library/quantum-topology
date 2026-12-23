/-
The hypothesis of the separation conjecture for homology spheres, written over the integers.
-/
import Canon.Manifold3.FiniteType
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# A reformulation of separation of homology spheres by finite type invariants

All finite type invariants over all commutative rings agree on two homology spheres exactly when
the difference of the two lies, with integer coefficients, in every term of index at least one
of each of the three filtrations.  This is a partial result: the conjecture itself asks that
these intersections separate homology spheres, which is not proved here.
-/

universe u

open Finsupp
open scoped Manifold

namespace ConjectureProofs.FiniteTypeSeparation

open Manifold3

/-- The change of coefficients from `ℤ` to a commutative ring. -/
noncomputable def castCoefficients (R : Type*) [CommRing R] :
    (HomologySphereClass →₀ ℤ) →ₗ[ℤ] (HomologySphereClass →₀ R) :=
  Finsupp.mapRange.linearMap (Int.castAddHom R).toIntLinearMap

@[simp]
theorem castCoefficients_single (R : Type*) [CommRing R] (c : HomologySphereClass) (a : ℤ) :
    castCoefficients R (single c a) = single c (a : R) := by
  simp [castCoefficients]

/-- An alternating sum indexed by finite sets, over any ring, is the image of the integral one. -/
theorem castCoefficients_sum {d : ℕ} (R : Type*) [CommRing R]
    (f : Finset (Fin d) → HomologySphereClass) :
    castCoefficients R (∑ s, (-1 : ℤ) ^ s.card • single (f s) 1) =
      ∑ s, (-1 : R) ^ s.card • single (f s) 1 := by
  simp [map_sum]

/-- A bracket over `R` is exactly the image of an integral bracket. -/
theorem isLinkBracket_iff_exists (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3}
    {d : ℕ} {L : Knot.Link (𝓡 3) M.carrier d} (T : Knot.Tube L) (x : HomologySphereClass →₀ R) :
    IsLinkBracket R T x ↔ ∃ y, IsLinkBracket ℤ T y ∧ castCoefficients R y = x := by
  constructor
  · rintro ⟨W, hW, hs, rfl⟩
    exact ⟨_, ⟨W, hW, hs, rfl⟩, castCoefficients_sum R _⟩
  · rintro ⟨y, ⟨W, hW, hs, rfl⟩, rfl⟩
    exact ⟨W, hW, hs, castCoefficients_sum R _⟩

/-- A Y-graph bracket over `R` is exactly the image of an integral one. -/
theorem isYBracket_iff_exists (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3}
    {d : ℕ} (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) (x : HomologySphereClass →₀ R) :
    IsYBracket R S κ x ↔ ∃ y, IsYBracket ℤ S κ y ∧ castCoefficients R y = x := by
  constructor
  · rintro ⟨U, W, hW, hU, hd, hs, rfl⟩
    exact ⟨_, ⟨U, W, hW, hU, hd, hs, rfl⟩, castCoefficients_sum R _⟩
  · rintro ⟨y, ⟨U, W, hW, hU, hd, hs, rfl⟩, rfl⟩
    exact ⟨U, W, hW, hU, hd, hs, castCoefficients_sum R _⟩

/-- The submodule `N` over `R` is spanned by the image of the integral submodule `N'`. -/
def IsExtended {R : Type*} [CommRing R] (N' : Submodule ℤ (HomologySphereClass →₀ ℤ))
    (N : Submodule R (HomologySphereClass →₀ R)) : Prop :=
  N = Submodule.span R (castCoefficients R '' (N' : Set (HomologySphereClass →₀ ℤ)))

/-- Spans of corresponding sets correspond. -/
theorem isExtended_span {R : Type*} [CommRing R] {G : Set (HomologySphereClass →₀ R)}
    {G' : Set (HomologySphereClass →₀ ℤ)} (hG : G = castCoefficients R '' G') :
    IsExtended (Submodule.span ℤ G') (Submodule.span R G) := by
  rw [IsExtended, ← Submodule.map_coe, Submodule.map_span, hG, Submodule.span_span_of_tower]

/-- The filtration by algebraically split links is extended from the integers. -/
theorem isExtended_asFiltration (R : Type*) [CommRing R] (d : ℕ) :
    IsExtended (asFiltration ℤ d) (asFiltration R d) := by
  refine isExtended_span (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨M, L, T, hM, hL, hT, hx⟩
    obtain ⟨y, hy, rfl⟩ := (isLinkBracket_iff_exists R T x).1 hx
    exact ⟨y, ⟨M, L, T, hM, hL, hT, hy⟩, rfl⟩
  · rintro ⟨y, ⟨M, L, T, hM, hL, hT, hy⟩, rfl⟩
    exact ⟨M, L, T, hM, hL, hT, (isLinkBracket_iff_exists R T _).2 ⟨y, hy, rfl⟩⟩

/-- The filtration by boundary links is extended from the integers. -/
theorem isExtended_boundaryFiltration (R : Type*) [CommRing R] (d : ℕ) :
    IsExtended (boundaryFiltration ℤ d) (boundaryFiltration R d) := by
  refine isExtended_span (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨M, L, T, hM, hL, hT, hx⟩
    obtain ⟨y, hy, rfl⟩ := (isLinkBracket_iff_exists R T x).1 hx
    exact ⟨y, ⟨M, L, T, hM, hL, hT, hy⟩, rfl⟩
  · rintro ⟨y, ⟨M, L, T, hM, hL, hT, hy⟩, rfl⟩
    exact ⟨M, L, T, hM, hL, hT, (isLinkBracket_iff_exists R T _).2 ⟨y, hy, rfl⟩⟩

/-- The filtration by Y-graphs is extended from the integers. -/
theorem isExtended_yFiltration (R : Type*) [CommRing R] (d : ℕ) :
    IsExtended (yFiltration ℤ d) (yFiltration R d) := by
  refine isExtended_span (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨M, S, κ, hM, hx⟩
    obtain ⟨y, hy, rfl⟩ := (isYBracket_iff_exists R S κ x).1 hx
    exact ⟨y, ⟨M, S, κ, hM, hy⟩, rfl⟩
  · rintro ⟨y, ⟨M, S, κ, hM, hy⟩, rfl⟩
    exact ⟨M, S, κ, hM, (isYBracket_iff_exists R S κ _).2 ⟨y, hy, rfl⟩⟩

/-- An integral element outside `N` is detected by a linear form over some commutative ring in a
given universe which kills the image of `N`. -/
theorem exists_detecting_form (N : Submodule ℤ (HomologySphereClass →₀ ℤ))
    (x : HomologySphereClass →₀ ℤ) (hx : x ∉ N) :
    ∃ (R : Type u) (_ : CommRing R) (v : (HomologySphereClass →₀ R) →ₗ[R] R),
      (∀ y ∈ N, v (castCoefficients R y) = 0) ∧ v (castCoefficients R x) ≠ 0 := by
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := N.mkQ x) (fun h => hx ((Submodule.Quotient.mk_eq_zero N).1 h))
  let g : (HomologySphereClass →₀ ℤ) →ₗ[ℤ] AddCircle (1 : ℚ) :=
    (χ : _ →+ AddCircle (1 : ℚ)).toIntLinearMap.comp N.mkQ
  let _ : Module ℤᵐᵒᵖ (AddCircle (1 : ℚ)) :=
    Module.compHom _ ((RingHom.id ℤ).fromOpposite mul_comm)
  have : IsCentralScalar ℤ (AddCircle (1 : ℚ)) := ⟨fun _ _ => rfl⟩
  let R := ULift.{u} (TrivSqZeroExt ℤ (AddCircle (1 : ℚ)))
  let e : HomologySphereClass → R := fun c => ⟨TrivSqZeroExt.inr (g (single c 1))⟩
  have key : ∀ y, (Finsupp.linearCombination R e) (castCoefficients R y) =
      ⟨TrivSqZeroExt.inr (g y)⟩ := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp; rfl
    | add a b ha hb =>
      simp only [map_add, ha, hb]
      exact ULift.ext _ _ (TrivSqZeroExt.inr_add ℤ _ _).symm
    | single c a =>
      rw [castCoefficients_single, linearCombination_single, ← smul_single_one c a, map_zsmul,
        smul_eq_mul, ← zsmul_eq_mul]
      refine ULift.ext _ _ ?_
      simp only [e]
      exact (TrivSqZeroExt.inr_smul _ a (g (single c 1))).symm
  refine ⟨R, inferInstance, Finsupp.linearCombination R e, fun y hy => ?_, ?_⟩
  · rw [key]
    have : g y = 0 := by simp [g, (Submodule.Quotient.mk_eq_zero N).2 hy]
    rw [this]
    rfl
  · rw [key]
    intro h
    exact hχ (TrivSqZeroExt.inr_injective (congrArg ULift.down h))

/-- All finite type invariants, over all commutative rings, agree on `c` and `c'` iff the
difference `c - c'` lies in all the integral filtration terms of index `d + 1`. -/
theorem forall_isFiniteType_eq_iff (c c' : HomologySphereClass) :
    (∀ (R : Type u) [CommRing R] (v : (HomologySphereClass →₀ R) →ₗ[R] R) (d : ℕ),
      IsFiniteTypeOfDegree (asFiltration R) d v ∨
        IsFiniteTypeOfDegree (boundaryFiltration R) d v ∨
        IsFiniteTypeOfDegree (yFiltration R) d v →
      v (single c 1) = v (single c' 1)) ↔
    ∀ d, single c 1 - single c' 1 ∈
      asFiltration ℤ (d + 1) ⊓ boundaryFiltration ℤ (d + 1) ⊓ yFiltration ℤ (d + 1) := by
  constructor
  · intro h d
    have aux : ∀ (N : Submodule ℤ (HomologySphereClass →₀ ℤ))
        (F : ∀ (R : Type u) [CommRing R], ℕ → Submodule R (HomologySphereClass →₀ R)),
        (∀ (R : Type u) [CommRing R], IsExtended N (F R (d + 1))) →
        (∀ (R : Type u) [CommRing R], F R = asFiltration R ∨ F R = boundaryFiltration R ∨
          F R = yFiltration R) →
        single c 1 - single c' 1 ∈ N := by
      intro N F hN hF
      by_contra hx
      obtain ⟨R, _, v, hv, hne⟩ := exists_detecting_form.{u} N _ hx
      refine hne ?_
      have hle : F R (d + 1) ≤ LinearMap.ker v := by
        rw [hN R]
        exact Submodule.span_le.2 (by rintro _ ⟨y, hy, rfl⟩; exact hv y hy)
      have := h R v d (by
        rcases hF R with e | e | e
        · exact Or.inl ⟨Or.inl rfl, e ▸ hle⟩
        · exact Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), e ▸ hle⟩)
        · exact Or.inr (Or.inr ⟨Or.inr (Or.inr rfl), e ▸ hle⟩))
      simp [map_sub, this]
    exact ⟨⟨aux _ (fun R _ => asFiltration R) (fun R _ => isExtended_asFiltration R _)
        (fun _ _ => Or.inl rfl),
      aux _ (fun R _ => boundaryFiltration R) (fun R _ => isExtended_boundaryFiltration R _)
        (fun _ _ => Or.inr (Or.inl rfl))⟩,
      aux _ (fun R _ => yFiltration R) (fun R _ => isExtended_yFiltration R _)
        (fun _ _ => Or.inr (Or.inr rfl))⟩
  · intro h R _ v d hv
    have aux : ∀ {N : Submodule ℤ (HomologySphereClass →₀ ℤ)}
        {N' : Submodule R (HomologySphereClass →₀ R)}, IsExtended N N' →
        single c 1 - single c' 1 ∈ N → N' ≤ LinearMap.ker v →
        v (single c 1) = v (single c' 1) := by
      intro N N' he hmem hle
      subst he
      have h2 := hle (Submodule.subset_span ⟨_, hmem, rfl⟩)
      simpa [map_sub, sub_eq_zero] using h2
    obtain ⟨⟨ha, hb⟩, hy⟩ := h d
    rcases hv with hv | hv | hv
    · exact aux (isExtended_asFiltration R _) ha hv.2
    · exact aux (isExtended_boundaryFiltration R _) hb hv.2
    · exact aux (isExtended_yFiltration R _) hy hv.2

end ConjectureProofs.FiniteTypeSeparation
