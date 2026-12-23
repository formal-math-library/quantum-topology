/-
Lemmas only: series of links in a connected manifold, with one framing variable.
-/
import Canon.Lemmas.Geometry.SkeinCount.SeriesCoeff

/-!
# One framing variable

A connected manifold has one framing variable `a`, so the relations between series of links follow
from those of the framed skein over `ℤ[a^±]((z))`.

* `SkeinsOnBranes.framing`: the powers of `a`, and `SkeinsOnBranes.framingUnit`.
* `SkeinsOnBranes.coeff_linearCombination`: the coefficients of a combination of links.
* `SkeinsOnBranes.linearCombination_mem_span_relators`: the relations of the framed skein.

This file contains lemmas and auxiliary definitions only.
-/

open Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M]

variable (M) in
/-- The coefficient ring `ℤ[a_j^±]((z))`. -/
abbrev Scalars : Type _ :=
  LaurentSeries (FramingRing M)

variable (M) in
/-- The variable `z`. -/
def genusVar : Scalars M :=
  HahnSeries.single (1 : ℤ) 1

section Coeff

variable [ChartedSpace HM M]

/-- The coefficient of `z^n` in a combination of links. -/
def coeffAt (n : ℤ) :
    (OrientedLinkClass IM M →₀ Scalars M) →+ (OrientedLinkClass IM M →₀ FramingRing M) :=
  Finsupp.mapRange.addMonoidHom
    { toFun := fun s => s.coeff n
      map_zero' := by simp
      map_add' := fun _ _ => by simp }

/-- A monomial of degree `n` has its element as coefficient there and none elsewhere. -/
theorem coeffAt_single (L : OrientedLinkClass IM M) (n m : ℤ) (p : FramingRing M) :
    coeffAt m (Finsupp.single L (HahnSeries.single n p)) =
      if m = n then Finsupp.single L p else 0 := by
  classical
  simp only [coeffAt, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
  split_ifs with h
  · simp [h]
  · simp [HahnSeries.coeff_single_of_ne h]

/-- The coefficients of the series that a combination of links is. -/
theorem coeff_linearCombination (x : OrientedLinkClass IM M →₀ Scalars M) (n : ℤ) :
    (Finsupp.linearCombination (Scalars M) SeriesSpace.link x).coeff n = coeffAt n x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; rfl
  | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]; rfl
  | single L s =>
    rw [Finsupp.linearCombination_single, SeriesSpace.coeff_smul_link]
    exact (Finsupp.mapRange_single (f := fun s : Scalars M => s.coeff n)
      (hf := HahnSeries.coeff_zero)).symm

end Coeff

section Connected

variable [ConnectedSpace M]

variable (M) in
/-- The power `a ^ k` of the framing variable of a connected manifold. -/
def framing (k : ℤ) : FramingRing M :=
  .single (.single ((Classical.arbitrary M : M) : ConnectedComponents M) k) 1

/-- The monomials of the vectors of exponents are the powers of `a`. -/
theorem single_single_eq_framing (j : ConnectedComponents M) (k w : ℤ) :
    (.single (.single j k) w : FramingRing M) = w • framing M k := by
  rw [framing, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, Subsingleton.elim j]

theorem framing_zero : framing M 0 = 1 := by
  rw [framing, Finsupp.single_zero]
  rfl

theorem framing_add (j k : ℤ) : framing M (j + k) = framing M j * framing M k := by
  rw [framing, framing, framing, AddMonoidAlgebra.single_mul_single, Finsupp.single_add, mul_one]

variable (M) in
/-- The framing variable `a`. -/
def framingVar : Scalars M :=
  HahnSeries.C (framing M 1)

variable (M) in
/-- The framing variable as a unit. -/
def framingUnit : (Scalars M)ˣ where
  val := framingVar M
  inv := HahnSeries.C (framing M (-1))
  val_inv := by
    rw [framingVar, ← map_mul, ← framing_add, add_neg_cancel, framing_zero, map_one]
  inv_val := by
    rw [framingVar, ← map_mul, ← framing_add, neg_add_cancel, framing_zero, map_one]

variable (M) in
/-- The value `(a - a⁻¹) / z` of the split unknot. -/
def unknotValue : Scalars M :=
  HahnSeries.single (-1 : ℤ) (framing M 1 - framing M (-1))

theorem framingPower_eq (m : M) (k : ℤ) : framingPower m k = HahnSeries.C (framing M k) := by
  rw [framingPower, single_single_eq_framing, one_smul, HahnSeries.C_apply]

/-- The relations of the framed skein are relations between series. -/
theorem linearCombination_mem_span_relators [ChartedSpace HM M] [IsManifold IM ∞ M]
    {o : Manifold.Orientation IM M} {x : OrientedLinkClass IM M →₀ Scalars M}
    (hx : x ∈ Submodule.span (Scalars M)
      (Homfly.framedRelators o (framingVar M) (genusVar M) (unknotValue M))) :
    Finsupp.linearCombination (Scalars M) SeriesSpace.link x ∈
      Submodule.span (Scalars M) (relators o) := by
  let Λ : (OrientedLinkClass IM M →₀ Scalars M) →ₗ[Scalars M] SeriesSpace IM M :=
    Finsupp.linearCombination (Scalars M) SeriesSpace.link
  have hΛ (L : OrientedLinkClass IM M) : Λ (Finsupp.single L 1) = SeriesSpace.link L :=
    (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  have hsub (x y : OrientedLinkClass IM M →₀ Scalars M) : Λ (x - y) = Λ x - Λ y := map_sub Λ x y
  have hsmul (s : Scalars M) (L : OrientedLinkClass IM M) :
      Λ (s • Finsupp.single L 1) = s • SeriesSpace.link L :=
    (map_smul Λ s _).trans (congrArg _ (hΛ L))
  have hz (f g : SeriesSpace IM M) (p : FramingRing M) (h : genusVar M • f -
      (HahnSeries.C p : Scalars M) • g ∈ Submodule.span (Scalars M) (relators o)) :
      f - (HahnSeries.single (-1) p : Scalars M) • g ∈ Submodule.span (Scalars M) (relators o) := by
    convert Submodule.smul_mem _ (HahnSeries.single (-1) 1 : Scalars M) h using 1
    rw [smul_sub, smul_smul, smul_smul, genusVar, HahnSeries.C_apply, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, one_mul, one_mul, neg_add_cancel, add_zero]
    exact congrArg (· - _) (one_smul (Scalars M) f).symm
  refine (Submodule.span_le (p := (Submodule.span (Scalars M) (relators o)).comap Λ)).2 ?_ hx
  rintro _ ((⟨n, m, bp, bm, bz, hp, hm, hz, h, rfl⟩ | ⟨n, b, k, c, hb, hc, h, rfl⟩) |
    ⟨n, b, φ, hb, hb', h, h', rfl⟩)
  · refine Submodule.subset_span (Or.inl (Or.inl ⟨n, m, bp, bm, bz, hp, hm, hz, h, ?_⟩))
    exact (hsub _ _).trans (congrArg₂ _ ((hsub _ _).trans (congrArg₂ _ (hΛ _) (hΛ _))) (hsmul _ _))
  · refine Submodule.subset_span (Or.inl (Or.inr ⟨n, b, k, c, hb, hc, h, ?_⟩))
    rw [framingPower_eq]
    exact (hsub _ _).trans (congrArg₂ _ (hΛ _) (hsmul _ _))
  · refine (congrArg (· ∈ _) ((hsub _ _).trans (congrArg₂ _ (hΛ _) (hsmul _ _)))).mpr
      (hz _ _ _ (Submodule.subset_span (Or.inr ⟨n, b, φ, hb, hb', h, h', ?_⟩)))
    rw [framingPower_eq, framingPower_eq, ← map_sub]
    rfl

end Connected

end SkeinsOnBranes

end
