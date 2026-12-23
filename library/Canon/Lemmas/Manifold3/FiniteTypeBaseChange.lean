/-
Change of coefficients for the three filtrations of the free module on the set of integral
homology 3-spheres.
-/
import Canon.Manifold3.FiniteType
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Change of coefficients for the filtrations of the module on homology spheres

The alternating sums which span the three filtrations of the free module `Rℳ` on the set of
integral homology 3-spheres have integer coefficients.  So each term of a filtration of `Rℳ` is
spanned by the image of the corresponding term of the filtration of `ℤℳ`, and a linear form on
`Rℳ` vanishes on it exactly when it vanishes on that image.  In the other direction, every
additive map from `ℤℳ` to an abelian group is seen by a linear form with values in a commutative
ring, and every element outside a subgroup of `ℤℳ` is detected by such a form which kills the
subgroup.

## Main statements

* `Manifold3.asFiltration_eq_span_image_intCast`,
  `Manifold3.boundaryFiltration_eq_span_image_intCast`,
  `Manifold3.yFiltration_eq_span_image_intCast`: the terms over `R` are spanned by the images of
  the terms over `ℤ`.
* `Manifold3.le_ker_iff_forall_intCast`: a linear form kills a submodule spanned by the image of
  a subgroup of `ℤℳ` exactly when it kills that image.
* `Manifold3.exists_linearMap_intCast_eq_zero_iff`: an additive map from `ℤℳ` to an abelian
  group `B` has the same kernel as a linear form with values in the trivial square-zero
  extension of `ℤ` by `B`.
* `Manifold3.exists_linearMap_intCast_ne_zero_of_notMem`: an element of `ℤℳ` outside a subgroup
  is detected by a linear form, with values in a commutative ring of any universe, which kills
  the subgroup.
-/

universe u

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The change of coefficients from the free abelian group on the set of homology spheres to the
free `R`-module on it: the coefficients are sent to `R`. -/
def homologySphereIntCast (R : Type*) [CommRing R] :
    (HomologySphereClass →₀ ℤ) →+ (HomologySphereClass →₀ R) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom R)

section Cast

variable (R : Type*) [CommRing R]

/-- The change of coefficients sends a multiple of a homology sphere to the multiple with the
same coefficient. -/
theorem homologySphereIntCast_single (c : HomologySphereClass) (n : ℤ) :
    homologySphereIntCast R (Finsupp.single c n) = Finsupp.single c (n : R) := by
  simp [homologySphereIntCast]

/-- The change of coefficients sends an alternating sum of homology spheres to the alternating
sum of the same homology spheres. -/
theorem homologySphereIntCast_sum_neg_one_pow {d : ℕ}
    (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier) :
    homologySphereIntCast R (∑ s : Finset (Fin d),
        (-1 : ℤ) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1) =
      ∑ s : Finset (Fin d),
        (-1 : R) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1 := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.smul_single, Finsupp.smul_single, homologySphereIntCast_single]
  simp

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}

/-- The alternating sums of a framed link over `R` are the images of its alternating sums over
the integers. -/
theorem isLinkBracket_iff_exists_intCast {L : Knot.Link (𝓡 3) M.carrier d} (T : Knot.Tube L)
    (x : HomologySphereClass →₀ R) :
    IsLinkBracket R T x ↔ ∃ y, IsLinkBracket ℤ T y ∧ homologySphereIntCast R y = x := by
  constructor
  · rintro ⟨W, hW, hS, rfl⟩
    exact ⟨_, ⟨W, hW, hS, rfl⟩, homologySphereIntCast_sum_neg_one_pow R W hW⟩
  · rintro ⟨y, ⟨W, hW, hS, rfl⟩, rfl⟩
    exact ⟨W, hW, hS, homologySphereIntCast_sum_neg_one_pow R W hW⟩

/-- The alternating sums of a family of Y-graphs over `R` are the images of its alternating sums
over the integers. -/
theorem isYBracket_iff_exists_intCast
    (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) (x : HomologySphereClass →₀ R) :
    IsYBracket R S κ x ↔ ∃ y, IsYBracket ℤ S κ y ∧ homologySphereIntCast R y = x := by
  constructor
  · rintro ⟨U, W, hW, hS, hU, hT, rfl⟩
    exact ⟨_, ⟨U, W, hW, hS, hU, hT, rfl⟩, homologySphereIntCast_sum_neg_one_pow R W hW⟩
  · rintro ⟨y, ⟨U, W, hW, hS, hU, hT, rfl⟩, rfl⟩
    exact ⟨U, W, hW, hS, hU, hT, homologySphereIntCast_sum_neg_one_pow R W hW⟩

/-- The image of a subgroup of `ℤℳ` spans the same submodule of `Rℳ` as the image of a set of
generators of the subgroup. -/
theorem span_image_intCast_span (G : Set (HomologySphereClass →₀ ℤ)) :
    Submodule.span R (homologySphereIntCast R '' (Submodule.span ℤ G : Set _)) =
      Submodule.span R (homologySphereIntCast R '' G) := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨x, hx, rfl⟩
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span ⟨x, h, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [map_zsmul]
    exact zsmul_mem hx a

/-- The term of index `d` of the filtration of `Rℳ` by algebraically split links is spanned by
the image of the term of index `d` of the filtration of `ℤℳ`. -/
theorem asFiltration_eq_span_image_intCast (d : ℕ) :
    asFiltration R d =
      Submodule.span R (homologySphereIntCast R '' (asFiltration ℤ d : Set _)) := by
  rw [asFiltration, asFiltration, span_image_intCast_span]
  congr 1
  ext x
  constructor
  · rintro ⟨M, L, T, hM, hL, hT, hx⟩
    obtain ⟨y, hy, rfl⟩ := (isLinkBracket_iff_exists_intCast R T x).1 hx
    exact ⟨y, ⟨M, L, T, hM, hL, hT, hy⟩, rfl⟩
  · rintro ⟨y, ⟨M, L, T, hM, hL, hT, hy⟩, rfl⟩
    exact ⟨M, L, T, hM, hL, hT, (isLinkBracket_iff_exists_intCast R T _).2 ⟨y, hy, rfl⟩⟩

/-- The term of index `d` of the filtration of `Rℳ` by boundary links is spanned by the image
of the term of index `d` of the filtration of `ℤℳ`. -/
theorem boundaryFiltration_eq_span_image_intCast (d : ℕ) :
    boundaryFiltration R d =
      Submodule.span R (homologySphereIntCast R '' (boundaryFiltration ℤ d : Set _)) := by
  rw [boundaryFiltration, boundaryFiltration, span_image_intCast_span]
  congr 1
  ext x
  constructor
  · rintro ⟨M, L, T, hM, hL, hT, hx⟩
    obtain ⟨y, hy, rfl⟩ := (isLinkBracket_iff_exists_intCast R T x).1 hx
    exact ⟨y, ⟨M, L, T, hM, hL, hT, hy⟩, rfl⟩
  · rintro ⟨y, ⟨M, L, T, hM, hL, hT, hy⟩, rfl⟩
    exact ⟨M, L, T, hM, hL, hT, (isLinkBracket_iff_exists_intCast R T _).2 ⟨y, hy, rfl⟩⟩

/-- The term of index `d` of the filtration of `Rℳ` by Y-graphs is spanned by the image of the
term of index `d` of the filtration of `ℤℳ`. -/
theorem yFiltration_eq_span_image_intCast (d : ℕ) :
    yFiltration R d =
      Submodule.span R (homologySphereIntCast R '' (yFiltration ℤ d : Set _)) := by
  rw [yFiltration, yFiltration, span_image_intCast_span]
  congr 1
  ext x
  constructor
  · rintro ⟨M, S, κ, hM, hx⟩
    obtain ⟨y, hy, rfl⟩ := (isYBracket_iff_exists_intCast R S κ x).1 hx
    exact ⟨y, ⟨M, S, κ, hM, hy⟩, rfl⟩
  · rintro ⟨y, ⟨M, S, κ, hM, hy⟩, rfl⟩
    exact ⟨M, S, κ, hM, (isYBracket_iff_exists_intCast R S κ _).2 ⟨y, hy, rfl⟩⟩

variable {R}

/-- A linear form on `Rℳ` kills a submodule spanned by the image of a subgroup of `ℤℳ` exactly
when it kills the image of every element of the subgroup. -/
theorem le_ker_iff_forall_intCast {N : Submodule R (HomologySphereClass →₀ R)}
    {N₀ : Submodule ℤ (HomologySphereClass →₀ ℤ)}
    (h : N = Submodule.span R (homologySphereIntCast R '' (N₀ : Set _)))
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    N ≤ LinearMap.ker v ↔ ∀ y ∈ N₀, v (homologySphereIntCast R y) = 0 := by
  rw [h, Submodule.span_le]
  constructor
  · intro H y hy
    exact H ⟨y, hy, rfl⟩
  · rintro H _ ⟨y, hy, rfl⟩
    exact H y hy

end Cast

/-- An additive map `w` from `ℤℳ` to an abelian group `B` has the same kernel as a linear form
with values in a commutative ring: the ring is the trivial square-zero extension of `ℤ` by `B`,
and the form sends a homology sphere `c` to the value of `w` at `c`, an element of `B`. -/
theorem exists_linearMap_intCast_eq_zero_iff {B : Type u} [AddCommGroup B]
    (w : (HomologySphereClass →₀ ℤ) →+ B) :
    ∃ (R : Type u) (_ : CommRing R) (v : (HomologySphereClass →₀ R) →ₗ[R] R),
      ∀ y, v (homologySphereIntCast R y) = 0 ↔ w y = 0 := by
  let _ : Module ℤᵐᵒᵖ B := Module.compHom B ((RingHom.id ℤ).fromOpposite mul_comm)
  have _ : IsCentralScalar ℤ B := ⟨fun _ _ => rfl⟩
  let f : HomologySphereClass → TrivSqZeroExt ℤ B := fun c =>
    TrivSqZeroExt.inr (w (Finsupp.single c 1))
  refine ⟨TrivSqZeroExt ℤ B, inferInstance, Finsupp.linearCombination (TrivSqZeroExt ℤ B) f,
    fun y => ?_⟩
  have key : ∀ y : HomologySphereClass →₀ ℤ, Finsupp.linearCombination (TrivSqZeroExt ℤ B) f
      (homologySphereIntCast (TrivSqZeroExt ℤ B) y) = TrivSqZeroExt.inr (w y) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, TrivSqZeroExt.inr_add]
    | single c n =>
      rw [homologySphereIntCast_single, Finsupp.linearCombination_single,
        ← TrivSqZeroExt.inl_intCast, smul_eq_mul, TrivSqZeroExt.inl_mul_inr, ← map_zsmul,
        Finsupp.smul_single, smul_eq_mul, mul_one, Int.cast_id]
  rw [key]
  exact ⟨fun h => TrivSqZeroExt.inr_injective (h.trans (TrivSqZeroExt.inr_zero ℤ).symm),
    fun h => by rw [h, TrivSqZeroExt.inr_zero]⟩

/-- An element `x` of `ℤℳ` outside a subgroup `N` is detected by a linear form, with values in a
commutative ring of any universe, which kills the image of `N`: a character of the quotient
`ℤℳ / N` with values in `ℚ / ℤ` does not vanish at the class of `x`. -/
theorem exists_linearMap_intCast_ne_zero_of_notMem (N : Submodule ℤ (HomologySphereClass →₀ ℤ))
    {x : HomologySphereClass →₀ ℤ} (hx : x ∉ N) :
    ∃ (R : Type u) (_ : CommRing R) (v : (HomologySphereClass →₀ R) →ₗ[R] R),
      v (homologySphereIntCast R x) ≠ 0 ∧ ∀ y ∈ N, v (homologySphereIntCast R y) = 0 := by
  have hne : N.mkQ x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero N).1 h)
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  let χ' : ((HomologySphereClass →₀ ℤ) ⧸ N) →+ AddCircle (1 : ℚ) := χ
  let w : (HomologySphereClass →₀ ℤ) →+ ULift.{u} (AddCircle (1 : ℚ)) :=
    (AddEquiv.ulift.symm : AddCircle (1 : ℚ) ≃+ ULift.{u} (AddCircle (1 : ℚ))).toAddMonoidHom.comp
      (χ'.comp N.mkQ.toAddMonoidHom)
  obtain ⟨R, hR, v, hv⟩ := exists_linearMap_intCast_eq_zero_iff w
  refine ⟨R, hR, v, fun h => hχ ?_, fun y hy => (hv y).2 ?_⟩
  · have h1 : w x = 0 := (hv x).1 h
    exact congrArg ULift.down h1
  · have h1 : N.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero N).2 hy
    change (AddEquiv.ulift.symm : AddCircle (1 : ℚ) ≃+ ULift.{u} (AddCircle (1 : ℚ)))
      (χ' (N.mkQ y)) = 0
    rw [h1, map_zero, map_zero]

end Manifold3
