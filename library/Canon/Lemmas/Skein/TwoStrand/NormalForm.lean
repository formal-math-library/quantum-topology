/-
The normal form of the two-strand twist: the twisted pair is `A⁶` times the orbit picture.
-/
import Canon.Lemmas.Skein.TwoStrand.BraidMove
import Canon.Lemmas.Skein.TwoStrand.BraidTurn
import Canon.Lemmas.Skein.TwoStrand.BraidOrbit
import Canon.Lemmas.Skein.ModuleLift

/-!
# The normal form of the two-strand twist

Let a framed link `L` of an open subset `U` of `ℝ³` run through a chart of the standard ball as
the straight pair `Skein.TwoStrand.straightPair 1 (1/16) 3`: two parallel bands of half-width
`1/16` at distance `1` from the axis, lengthwise windows of bands of `L`.  Let `LT` be the link
in which the pair is twisted rigidly about the axis by the angles `Skein.TwoStrand.halfTurns`,
one full turn made in two half turns.  Then, in the Kauffman bracket skein module,

`[LT] = A⁶ [LO]`,

where `LO` is the link which carries the orbit picture `Skein.TwoStrand.orbitPair` in the chart:
two bands with horizontal cross-sections crossing twice.

The proof takes the two full turns of the framing out of the twisted pair, one band at a time,
by the one-strand lemma (`Skein.TwoStrand.mk_rigidPair_turn`), each at the cost of the factor
`-A³`; the intermediate links are obtained from `L` by strip moves
(`Skein.TwoStrand.exists_bands_rigidPair`).  What is left is the flat two-braid about the axis,
which is isotopic to the orbit picture (`Skein.TwoStrand.exists_bandIsotopic_orbitPair`).

The link `LO` exists by `Skein.TwoStrand.exists_framedLink_orbitPair`.

## Main results

* `Skein.SkeinModule.mk_axisTwist_halfTurns_eq_opens`: `[LT] = A⁶ [LO]`.
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open TwoStrand

namespace TwoStrand

/-- The angles `halfTurns` are multiples of a full turn outside the standard ball. -/
theorem exp_halfTurns_of_lt {y : ℝ} (hy : 3 < |y|) : exp (halfTurns y * I) = 1 := by
  have h : (9 : ℝ) / 8 ≤ |y| := by linarith
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_halfTurns_of_abs_ge h,
    sin_halfTurns_of_abs_ge h]
  simp

/-- The two windows of the straight pair, as a family. -/
theorem windows_straightPair {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {n : ℕ}
    {b : Fin n → ℝ × ℝ → U} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
    (hwin₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) = χ (strip 1 (1 / 16) (t, s)))
    (hwin₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) = χ (strip (-1) (1 / 16) (t, s))) :
    ∀ k : Fin 2, ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b (![i₁, i₂] k) (![t₁, t₂] k + ![c₁, c₂] k * t, ![e₁, e₂] k * s) :
        EuclideanSpace ℝ (Fin 3)) = χ (strip (sgn k) (1 / 16) (t, s)) := by
  intro k t ht s hs
  fin_cases k
  · exact hwin₁ t ht s hs
  · exact hwin₂ t ht s hs

end TwoStrand

/-- **The normal form of the two-strand twist.**  Let `χ` be a chart of the open subset `U` of
`ℝ³` on an open set containing the standard ball, and let the framed link `L` of `U` meet the
image of the standard ball in the straight pair `straightPair 1 (1/16) 3`, whose two strips are
lengthwise windows of bands of `L`.  Let the framed links `LT` and `LO` coincide with `L` outside
the image of the standard ball, and be inside, respectively, the straight pair twisted about the
axis by the angles `Skein.TwoStrand.halfTurns` (one full turn by the right-hand rule) and the
orbit picture `Skein.TwoStrand.orbitPair`.  Then `[LT] = A⁶ [LO]` in the Kauffman bracket skein
module. -/
theorem SkeinModule.mk_axisTwist_halfTurns_eq_opens
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (R : Type*) [CommRing R] (A : Rˣ)
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) (hball : standardBall ⊆ Z)
    {L LT LO : FramedLink (𝓡 3) U} {n : ℕ} {b : Fin n → ℝ × ℝ → U}
    (hb : IsBandFamily (𝓡 3) b) (hL : (L : Set U) = bandSet b)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0)
    (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) =
        χ (TwoStrand.strip 1 (1 / 16) (t, s)))
    (hwin₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
        χ (TwoStrand.strip (-1) (1 / 16) (t, s)))
    (hin : Subtype.val '' (L : Set U) ∩ χ '' standardBall = χ '' straightPair 1 (1 / 16) 3)
    (hinT : Subtype.val '' (LT : Set U) ∩ χ '' standardBall =
      χ '' (Surface.axisTwist halfTurns '' straightPair 1 (1 / 16) 3))
    (houtT : Subtype.val '' (LT : Set U) \ χ '' standardBall =
      Subtype.val '' (L : Set U) \ χ '' standardBall)
    (hinO : Subtype.val '' (LO : Set U) ∩ χ '' standardBall = χ '' orbitPair)
    (houtO : Subtype.val '' (LO : Set U) \ χ '' standardBall =
      Subtype.val '' (L : Set U) \ χ '' standardBall) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A LT =
      ((A ^ 6 : Rˣ) : R) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A LO := by
  have hc : ∀ k, ![c₁, c₂] k ≠ 0 := by
    intro k
    fin_cases k
    · exact hc₁
    · exact hc₂
  have he : ∀ k, |![e₁, e₂] k| = 1 := by
    intro k
    fin_cases k
    · exact he₁
    · exact he₂
  rw [hL] at hin houtT houtO
  have hwin := windows_straightPair hwin₁ hwin₂
  -- the angles of the three pairs about the axis
  set φ₀ : Fin 2 → ℝ → ℝ := fun _ _ => 0 with hφ₀
  set φ₁ : Fin 2 → ℝ → ℝ := ![halfTurns, fun _ => 0] with hφ₁
  set φ₂ : Fin 2 → ℝ → ℝ := fun _ => halfTurns with hφ₂
  -- the flat two-braid and the pair with the first band turned, as framed links with bands
  obtain ⟨b₀, hb₀, hwin₀, hin₀, hout₀⟩ := exists_bands_rigidPair U hZ hχ hχU hχdet hχi hball hb
    hwin hin (φ := φ₀) (fun _ => contDiff_const) (fun _ _ _ => by simp [hφ₀])
  obtain ⟨b₁, hb₁, hwin₁', hin₁, hout₁⟩ := exists_bands_rigidPair U hZ hχ hχU hχdet hχi hball hb
    hwin hin (φ := φ₁)
    (by
      intro k
      fin_cases k
      · exact contDiff_halfTurns
      · exact contDiff_const)
    (by
      intro k y hy
      fin_cases k
      · exact exp_halfTurns_of_lt hy
      · simp [hφ₁])
  set K₀ : FramedLink (𝓡 3) U := ⟨bandSet b₀, n, b₀, hb₀, rfl⟩ with hK₀
  set K₁ : FramedLink (𝓡 3) U := ⟨bandSet b₁, n, b₁, hb₁, rfl⟩ with hK₁
  -- the first band is turned
  have e₁ : SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K₁ =
      ((-(A ^ 3) : Rˣ) : R) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K₀ :=
    mk_rigidPair_turn U R A hZ hχ hχU hχdet hχi hball (K := K₀) (K' := K₁) hb₀ rfl
      (φ := φ₀) (φ' := φ₁) (k := 0) (fun _ => rfl) (fun _ => rfl)
      (by
        intro k' hk'
        fin_cases k'
        · exact absurd rfl hk'
        · rfl)
      (hc 0) (he 0) (hwin₀ 0) hin₀ hin₁ (hout₀.trans hout₁.symm)
  -- the second band is turned
  have hinT' : Subtype.val '' (LT : Set U) ∩ χ '' standardBall = χ '' pic (rigidPair φ₂) := by
    rw [hinT, axisTwist_image_straightPair]
  have e₂ : SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A LT =
      ((-(A ^ 3) : Rˣ) : R) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K₁ :=
    mk_rigidPair_turn U R A hZ hχ hχU hχdet hχi hball (K := K₁) (K' := LT) hb₁ rfl
      (φ := φ₁) (φ' := φ₂) (k := 1) (fun _ => rfl) (fun _ => rfl)
      (by
        intro k' hk'
        fin_cases k'
        · rfl
        · exact absurd rfl hk')
      (hc 1) (he 1) (hwin₁' 1) hin₁ hinT' (hout₁.trans houtT.symm)
  -- the flat two-braid is isotopic to the orbit picture
  obtain ⟨LO', -, -, -, hLO', -, hiso⟩ := exists_bandIsotopic_orbitPair U hZ hχ hχU hχdet hχi
    hball (L := K₀) hb₀ rfl hc he hwin₀ hin₀
  have hLO : LO' = LO := by
    apply FramedLink.ext
    apply Subtype.val_injective.image_injective
    rw [hLO', ← sdiff_union_inter (Subtype.val '' (LO : Set U)) (χ '' standardBall), hinO, houtO]
    exact congrArg (· ∪ χ '' orbitPair) hout₀
  rw [e₂, e₁, smul_smul, SkeinModule.mk_eq_of_isotopic _ R A hiso.isotopic, hLO]
  congr 1
  push_cast
  ring

end Skein
