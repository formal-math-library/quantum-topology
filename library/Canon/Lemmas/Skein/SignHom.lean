/-
The change of sign of the parameter of a skein module given by a sign of framed links.
-/
import Canon.Lemmas.Skein.AlgebraHomOfLinear
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.ModuleLift

/-!
# The change of sign of the parameter given by a sign of framed links

Let `s` assign a sign `±1` to every framed link of an oriented 3-manifold `M`, in such a way that
isotopic framed links have the same sign, the two smoothings of a crossing have the sign opposite
to that of the link with the crossing, and adding a trivial framed knot does not change the sign.
Then multiplying the class of every framed link by its sign is a linear map from the Kauffman
bracket skein module of `M` with parameter `A` to the one with parameter `-A`, since
`A [L₀] + A⁻¹ [L∞]` is `-((-A) [L₀] + (-A)⁻¹ [L∞])`.  Applying it twice is the identity.

For a thickened surface, if moreover the sign of a stack of two framed links is the product of
their signs and the empty link has sign `1`, the map is a homomorphism of algebras, an isomorphism
from the skein algebra at `A` to the skein algebra at `-A`.  This is the form of Barrett's
isomorphism, in which the sign comes from a spin structure.

## Main definitions and results

* `Skein.SkeinModule.signMap`, `Skein.SkeinModule.signMap_mk`,
  `Skein.SkeinModule.signMap_signMap`: the linear map `[L] ↦ s L • [L]`.
* `Skein.SkeinAlgebra.signHom`, `Skein.SkeinAlgebra.signHom_mk`,
  `Skein.SkeinAlgebra.signHom_signHom`: the homomorphism of algebras of a thickened surface.
* `Skein.SkeinAlgebra.signHom_curveClass`: its value on the class of a curve.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)
  (s : FramedLink I M → ℤˣ) (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → s L = s L')
  (hflip : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
    s L0 = -s Lp ∧ s Li = -s Lp)
  (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → s L' = s L)

/-- **The change of sign of the parameter given by a sign of framed links.**  Let `s` be a sign
of framed links which is invariant under isotopy, changes when a crossing is smoothed and does
not change when a trivial framed knot is added, and let `A' = -A`.  The linear map from the
Kauffman bracket skein module with parameter `A` to the one with parameter `A'` which multiplies
the class of every framed link `L` by `s L`. -/
def signMap (A' : Rˣ) (hA : A' = -A) : SkeinModule o R A →ₗ[R] SkeinModule o R A' :=
  lift o R A (fun L => ((s L : ℤ) : R) • mk o R A' L)
    (fun L L' h => by rw [hiso L L' h, mk_eq_of_isotopic o R A' h])
    (fun Lp L0 Li h => by
      subst hA
      obtain ⟨h0, hi⟩ := hflip Lp L0 Li h
      rw [h0, hi, mk_skeinTriple o R (-A) h]
      simp only [Units.val_neg, inv_neg, Int.cast_neg, neg_smul, smul_neg, smul_add, smul_smul]
      rw [mul_comm (A : R), mul_comm ((A⁻¹ : Rˣ) : R)])
    (fun L L' h => by
      subst hA
      rw [htriv L L' h, mk_trivialUnion o R (-A) h]
      simp only [Units.val_neg, inv_neg, neg_mul_neg, smul_neg, smul_smul]
      rw [mul_comm])

/-- The change of sign of the parameter multiplies the class of a framed link by its sign. -/
theorem signMap_mk (A' : Rˣ) (hA : A' = -A) (L : FramedLink I M) :
    signMap o R A s hiso hflip htriv A' hA (mk o R A L) = ((s L : ℤ) : R) • mk o R A' L :=
  lift_mk o R A _ _ _ _ L

/-- Changing the sign of the parameter twice is the identity, since the square of a sign is
`1`. -/
theorem signMap_signMap [T2Space M] (A' : Rˣ) (hA : A' = -A) (hA' : A = -A')
    (x : SkeinModule o R A) :
    signMap o R A' s hiso hflip htriv A hA' (signMap o R A s hiso hflip htriv A' hA x) = x := by
  induction x using SkeinModule.induction_on with
  | hmk L =>
    rw [signMap_mk, map_smul, signMap_mk, smul_smul, ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

end SkeinModule

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} (R : Type*) [CommRing R]
  (s : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → ℤˣ)
  (hiso : ∀ L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), L.IsotopicB L' → s L = s L')
  (hflip : ∀ Lp L0 Li : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
    IsSkeinTriple (thickenedOrientation o) Lp L0 Li → s L0 = -s Lp ∧ s Li = -s Lp)
  (htriv : ∀ L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
    IsTrivialUnion (thickenedOrientation o) L L' → s L' = s L)
  (hstack : ∀ L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), s (L₁.stack L₂) = s L₁ * s L₂)
  [T2Space F] (hempty : s ∅ = 1) (A A' : Rˣ) (hA : A' = -A)

/-- **The change of sign of the parameter of a skein algebra given by a sign of framed links.**
Let `s` be a sign of the framed links of the thickened surface `F × ℝ` which is invariant under
isotopy, changes when a crossing is smoothed, does not change when a trivial framed knot is
added, is multiplicative for stacking and is `1` on the empty link, and let `A' = -A`.  The
homomorphism of algebras from the skein algebra of `F` with parameter `A` to the one with
parameter `A'` which multiplies the class of every framed link `L` by `s L`. -/
def signHom : SkeinAlgebra o R A →ₐ[R] SkeinAlgebra o R A' :=
  algHomOfLinear (SkeinModule.signMap (thickenedOrientation o) R A s hiso hflip htriv A' hA)
    (by rw [SkeinModule.signMap_mk, hempty, Units.val_one, Int.cast_one, one_smul, one_def])
    (fun L₁ L₂ => by
      rw [SkeinModule.signMap_mk, SkeinModule.signMap_mk, SkeinModule.signMap_mk, hstack,
        smul_mul_smul_comm, mk_mul_mk, Units.val_mul, Int.cast_mul])

/-- The change of sign of the parameter multiplies the class of a framed link by its sign. -/
theorem signHom_mk (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    signHom R s hiso hflip htriv hstack hempty A A' hA
        (SkeinModule.mk (thickenedOrientation o) R A L) =
      ((s L : ℤ) : R) • SkeinModule.mk (thickenedOrientation o) R A' L :=
  SkeinModule.signMap_mk (thickenedOrientation o) R A s hiso hflip htriv A' hA L

/-- **The change of sign of the parameter is an isomorphism**: changing the sign twice is the
identity. -/
theorem signHom_signHom (hA' : A = -A') (x : SkeinAlgebra o R A) :
    signHom R s hiso hflip htriv hstack hempty A' A hA'
      (signHom R s hiso hflip htriv hstack hempty A A' hA x) = x :=
  SkeinModule.signMap_signMap (thickenedOrientation o) R A s hiso hflip htriv A' hA hA' x

/-- The change of sign of the parameter sends the class of a system of curves `C`, framed
vertically, to the class of the same curves times the sign of the vertical band over them. -/
theorem signHom_curveClass {C : Set F} {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1) :
    signHom R s hiso hflip htriv hstack hempty A A' hA (curveClass o R A C) =
      ((s K : ℤ) : R) • curveClass o R A' C := by
  rw [curveClass_eq_mk_of_coe_eq o R A hK, curveClass_eq_mk_of_coe_eq o R A' hK, signHom_mk]

end SkeinAlgebra

end Skein
