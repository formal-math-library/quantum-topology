import Canon.Lemmas.Braid.SignedSkein
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidSkein

/-!
# The signs at the crossings of closed braids

At a crossing the sign of the smoothing against that of the two sides need not be computed: it
is enough that it depends only on the permutations around the crossing.  The normalisation of
exteriors of closed braids can then be corrected by signs to one coherent with every crossing,
provided that the trefoil does not have the value of the relation with `z²` replaced by `-z²`.

## Main definitions

* `SeibergWitten.TorsionSide.BraidCrossings`: exteriors normalised up to such signs.
* `SeibergWitten.TorsionSide.BraidCrossings.toBraidExteriors`: the corrected normalisation.
-/

open GroupRing Braid Braid.BraidGroup

noncomputable section

namespace SeibergWitten.TorsionSide

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}}

/-- The exteriors of closed braids, each with a sign and a centre which make the values of `J` a
Markov invariant and which are coherent at each crossing up to a sign on the smoothing, a
function of the permutations around the crossing. -/
structure BraidCrossings (J : Valuation 𝒯) where
  /-- The exterior of the closure. -/
  piece : (Σ n, BraidGroup n) → 𝒯.Piece
  /-- The class which is one on every meridian. -/
  cls : ∀ x, 𝒯.H (piece x) →+ ℤ
  isAdmissible : ∀ x, 𝒯.IsAdmissible (piece x) (cls x)
  /-- The sign of the normalisation. -/
  sign : (Σ n, BraidGroup n) → ℤˣ
  /-- The centre of the normalisation, as an exponent of `T = t^{1/2}`. -/
  centre : (Σ n, BraidGroup n) → ℤ
  /-- The sign of a smoothing against the sides of its crossing. -/
  smoothingSign : ∀ n, Equiv.Perm (Fin n) → Fin (n - 1) → Equiv.Perm (Fin n) → ℤˣ
  markov : ∀ x y, MarkovEquiv x y →
    HahnSeries.single (centre x) (sign x : ℤ) * doubledSeries (J.valueAlong (piece x) (cls x)) =
      HahnSeries.single (centre y) (sign y : ℤ) * doubledSeries (J.valueAlong (piece y) (cls y))
  /-- At each crossing the normalised values satisfy Conway's relation up to the sign of the
  smoothing. -/
  skein : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
    HahnSeries.single (centre ⟨n, α * σ i * γ⟩) (sign ⟨n, α * σ i * γ⟩ : ℤ) *
          doubledSeries (J.valueAlong (piece ⟨n, α * σ i * γ⟩) (cls ⟨n, α * σ i * γ⟩)) -
        HahnSeries.single (centre ⟨n, α * (σ i)⁻¹ * γ⟩) (sign ⟨n, α * (σ i)⁻¹ * γ⟩ : ℤ) *
          doubledSeries
            (J.valueAlong (piece ⟨n, α * (σ i)⁻¹ * γ⟩) (cls ⟨n, α * (σ i)⁻¹ * γ⟩)) =
      HahnSeries.single 0 (smoothingSign n (toPerm n α) i (toPerm n γ) : ℤ) *
          (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) *
        (HahnSeries.single (centre ⟨n, α * γ⟩) (sign ⟨n, α * γ⟩ : ℤ) *
          doubledSeries (J.valueAlong (piece ⟨n, α * γ⟩) (cls ⟨n, α * γ⟩)))

namespace BraidCrossings

variable {J : Valuation 𝒯} (B : BraidCrossings J)

/-- The normalised value at the exterior of a closed braid. -/
def normalized (x : Σ n, BraidGroup n) : LaurentSeries ℤ :=
  HahnSeries.single (B.centre x) (B.sign x : ℤ) *
    doubledSeries (J.valueAlong (B.piece x) (B.cls x))

/-- The normalised values as an invariant with a skein relation up to signs. -/
def signedSkein (hunknot : B.normalized ⟨1, 1⟩ ≠ 0) : SignedSkein (LaurentSeries ℤ) where
  value := B.normalized
  z := HahnSeries.single 1 1 - HahnSeries.single (-1) 1
  sign := B.smoothingSign
  markov := B.markov
  z_ne_zero h := by simpa using congrArg (fun s : LaurentSeries ℤ => s.coeff 1) h
  value_unknot_ne_zero := hunknot
  skein n α γ i := by
    rw [← HahnSeries.single_zero_intCast, Int.cast_id]
    exact B.skein n α γ i

variable (hunknot : B.normalized ⟨1, 1⟩ ≠ 0)
  (htrefoil : B.normalized ⟨2, σ (0 : Fin 1) ^ 3⟩ ≠
    (1 - (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) ^ 2) * B.normalized ⟨1, 1⟩)

include hunknot htrefoil in
private theorem exists_correction :
    ∃ η : (Σ n, BraidGroup n) → ℤˣ, (∀ x y, MarkovEquiv x y → η x = η y) ∧ η ⟨1, 1⟩ = 1 ∧
      ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
        η ⟨n, α * (σ i)⁻¹ * γ⟩ = η ⟨n, α * σ i * γ⟩ ∧
        B.smoothingSign n (toPerm n α) i (toPerm n γ) =
          η ⟨n, α * γ⟩ * η ⟨n, α * σ i * γ⟩ :=
  have : CharZero (LaurentSeries ℤ) := charZero_of_inj_zero fun m hm => by
    simpa [← HahnSeries.single_zero_natCast] using
      congrArg (fun s : LaurentSeries ℤ => s.coeff 0) hm
  (B.signedSkein hunknot).exists_normalisation htrefoil

/-- **The corrected normalisation is coherent at every crossing.** -/
def toBraidExteriors : BraidExteriors J where
  piece := B.piece
  cls := B.cls
  isAdmissible := B.isAdmissible
  sign x := (B.exists_correction hunknot htrefoil).choose x * B.sign x
  centre := B.centre
  markov x y h := by
    have hη := (B.exists_correction hunknot htrefoil).choose_spec.1 x y h
    have hC : ∀ (c : ℤ) (u s : ℤˣ), HahnSeries.single c ((u * s : ℤˣ) : ℤ) =
        HahnSeries.single 0 (u : ℤ) * HahnSeries.single c (s : ℤ) := fun c u s => by
      rw [HahnSeries.single_mul_single, zero_add, Units.val_mul]
    rw [hC, hC, hη, mul_assoc, B.markov x y h, mul_assoc]
  skein n α γ i := by
    have h := B.skein n α γ i
    obtain ⟨h₁, h₂⟩ := (B.exists_correction hunknot htrefoil).choose_spec.2.2 n α γ i
    set η := (B.exists_correction hunknot htrefoil).choose
    have hC : ∀ (c : ℤ) (u s : ℤˣ), HahnSeries.single c ((u * s : ℤˣ) : ℤ) =
        HahnSeries.single 0 (u : ℤ) * HahnSeries.single c (s : ℤ) := fun c u s => by
      rw [HahnSeries.single_mul_single, zero_add, Units.val_mul]
    have hκ : HahnSeries.single (0 : ℤ) (η ⟨n, α * σ i * γ⟩ : ℤ) *
        HahnSeries.single 0 (B.smoothingSign n (toPerm n α) i (toPerm n γ) : ℤ) =
        HahnSeries.single 0 (η ⟨n, α * γ⟩ : ℤ) := by
      rw [h₂, HahnSeries.single_mul_single, add_zero, ← Units.val_mul, mul_comm (η ⟨n, α * γ⟩),
        ← mul_assoc, Int.units_mul_self, one_mul]
    rw [hC, hC, hC, h₁]
    linear_combination HahnSeries.single (0 : ℤ) (η ⟨n, α * σ i * γ⟩ : ℤ) * h +
      (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ) *
        (HahnSeries.single (B.centre ⟨n, α * γ⟩) (B.sign ⟨n, α * γ⟩ : ℤ) *
          doubledSeries (J.valueAlong (B.piece ⟨n, α * γ⟩) (B.cls ⟨n, α * γ⟩))) * hκ

end BraidCrossings

end SeibergWitten.TorsionSide
