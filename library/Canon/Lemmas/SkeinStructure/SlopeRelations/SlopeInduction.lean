/-
The curves of classes (-1, k) as braids round an axis, by induction from brackets of determinant 1.
-/
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.SkeinStructure.SlopeRelations.CrossingRun
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.GroupWithZero.Action.Units

/-!
# Slope curves among braids round an axis

For each `n` let `G n` be a group receiving the braid group on `n + 1` strands, with an element
`X n` taking the inner strand once round the axis, and `f n` a trace with values in an algebra,
satisfying the skein relation at the generators and turning stacks into products.  The backward
turn `uₙ = (σ₁ ⋯ σₙ)⁻¹ X⁻¹` of `n + 1` strands is then the curve `Q n` of class `(-1, n+1)`, and
its bracket with the curve of class `(1, 1)` is `z` times the sum of the closed braids of the words
`crossingWord (n+2) i`.

## Main results

* `SkeinStructure.SlopeRelations.apply_sub_apply_shift`: one more strand is one skein step.
* `SkeinStructure.SlopeRelations.apply_backwardTurn_eq`, `apply_forwardTurn_eq`: `f n uₙ = Q n`, and
  the same for the forward turn `X σ₁ ⋯ σₙ` of class `(1, n+1)`.
* `SkeinStructure.SlopeRelations.bracket_eq_smul_sum_crossingWord`: the bracket.
-/

namespace SkeinStructure.SlopeRelations

open Braid Garside Finset Homfly.FramedAnnulus

section Step

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (z : R)
  {G : Type*} [Group G] (f : G → V)

/-- **One more strand.**  The backward turn of `n + 1` strands beside a still outer strand, less
the same turn outside a still inner strand, is `z` times the backward turn of `n + 2` strands. -/
theorem apply_sub_apply_shift (hf : ∀ g h, f (g * h) = f (h * g)) {s : ℕ → G} {n : ℕ}
    (hs : ArtinFamily s (n + 1)) {X : G}
    (hXs : ∀ i, 0 < i → i < n + 1 → X * s i = s i * X)
    (hskein : ∀ g h, f (g * s n * h) - f (g * (s n)⁻¹ * h) = z • f (g * h)) :
    f ((ascProd s n)⁻¹ * X⁻¹) -
        f ((ascProd (fun l => s (l + 1)) n)⁻¹ * (s 0 * X * s 0)⁻¹) =
      z • f ((ascProd s (n + 1))⁻¹ * X⁻¹) := by
  set δ := ascProd s (n + 1) with hδ
  have h1 : (ascProd s n)⁻¹ * X⁻¹ = s n * (δ⁻¹ * X⁻¹) := by
    rw [hδ, ascProd_succ]; group
  have h2 : f ((ascProd (fun l => s (l + 1)) n)⁻¹ * (s 0 * X * s 0)⁻¹) =
      f ((s 0)⁻¹ * (δ⁻¹ * X⁻¹)) := by
    rw [show (ascProd (fun l => s (l + 1)) n)⁻¹ * (s 0 * X * s 0)⁻¹ =
      (ascProd (fun l => s (l + 1)) n)⁻¹ * (s 0)⁻¹ * X⁻¹ * (s 0)⁻¹ by group, hf]
    congr 1
    rw [hδ, ascProd_succ']
    group
  have h3 : ∀ i ≤ n, f ((s i)⁻¹ * (δ⁻¹ * X⁻¹)) = f ((s 0)⁻¹ * (δ⁻¹ * X⁻¹)) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega)]
      have e1 : s (i + 1) * δ = δ * s i := hs.mul_ascProd (by omega) le_rfl
      have e2 : (s i)⁻¹ * δ⁻¹ = δ⁻¹ * (s (i + 1))⁻¹ := by
        rw [← mul_inv_rev, ← mul_inv_rev, e1]
      have e3 : (s (i + 1))⁻¹ * X⁻¹ = X⁻¹ * (s (i + 1))⁻¹ := by
        rw [← mul_inv_rev, ← mul_inv_rev, hXs _ (by omega) (by omega)]
      calc f ((s (i + 1))⁻¹ * (δ⁻¹ * X⁻¹)) = f (δ⁻¹ * X⁻¹ * (s (i + 1))⁻¹) := hf _ _
        _ = f (δ⁻¹ * ((s (i + 1))⁻¹ * X⁻¹)) := by rw [e3, mul_assoc]
        _ = f ((s i)⁻¹ * (δ⁻¹ * X⁻¹)) := by rw [← mul_assoc, ← e2, mul_assoc]
  have h4 := hskein 1 (δ⁻¹ * X⁻¹)
  simp only [one_mul] at h4
  rw [h1, h2, ← h3 n le_rfl, h4]

/-- **One more strand, forwards.**  The forward turn of `n + 1` strands outside a still
inner strand,
less the same turn inside a still outer strand, is `z` times the forward turn of `n + 2` strands. -/
theorem apply_shift_sub_apply (hf : ∀ g h, f (g * h) = f (h * g)) {s : ℕ → G} {n : ℕ}
    (hs : ArtinFamily s (n + 1)) {X : G}
    (hXs : ∀ i, 0 < i → i < n + 1 → X * s i = s i * X)
    (hskein : ∀ g h, f (g * s n * h) - f (g * (s n)⁻¹ * h) = z • f (g * h)) :
    f (s 0 * X * s 0 * ascProd (fun l => s (l + 1)) n) - f (X * ascProd s n) =
      z • f (X * ascProd s (n + 1)) := by
  set δ := ascProd s (n + 1) with hδ
  have h1 : X * ascProd s n = X * δ * (s n)⁻¹ := by
    rw [hδ, ascProd_succ]; group
  have h2 : f (s 0 * X * s 0 * ascProd (fun l => s (l + 1)) n) = f (X * δ * s 0) := by
    rw [show s 0 * X * s 0 * ascProd (fun l => s (l + 1)) n =
      s 0 * (X * (s 0 * ascProd (fun l => s (l + 1)) n)) by group, hf, hδ, ascProd_succ']
  have h3 : ∀ i ≤ n, f (X * δ * s i) = f (X * δ * s 0) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega)]
      calc f (X * δ * s (i + 1)) = f (s (i + 1) * X * δ) := by
            rw [hf]; simp only [mul_assoc]
        _ = f (X * (s (i + 1) * δ)) := by
            rw [← hXs _ (by omega) (by omega), mul_assoc]
        _ = f (X * δ * s i) := by rw [hs.mul_ascProd (by omega) le_rfl, mul_assoc]
  have h4 := hskein (X * δ) 1
  simp only [mul_one] at h4
  rw [h1, h2, ← h3 n le_rfl, h4]

end Step

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (z : R)
  {G : ℕ → Type*} [∀ n, Group (G n)] (ι : ∀ n, BraidGroup (n + 1) →* G n) (X : ∀ n, G n)
  (f : ∀ n, G n → A)

/-- The images of the Artin generators satisfy the braid relations. -/
theorem artinFamily_map {H : Type*} [Group H] {n : ℕ} (φ : BraidGroup (n + 1) →* H) :
    ArtinFamily (fun l => φ (BraidGroup.σNat (n + 1) l)) n where
  comm i j hij hj := by
    rw [← map_mul, ← map_mul, (artinFamily_σNat (n + 1)).comm i j hij (by omega)]
  braid i hi := by
    simp only [← map_mul, (artinFamily_σNat (n + 1)).braid i (by omega)]

/-- **The curve of class `(-1, n+1)`.**  If `[P₀, Q n] = z Q (n+1)` with `P₀` the still strand and
`Q 0` is the value of the single strand turning backwards, then `Q n` is the value of the backward
turn of `n + 1` strands. -/
theorem apply_backwardTurn_eq (hz : IsUnit z) (hf : ∀ n g h, f n (g * h) = f n (h * g))
    (hXs : ∀ n i, 0 < i → i < n → X n * ι n (BraidGroup.σNat (n + 1) i) =
      ι n (BraidGroup.σNat (n + 1) i) * X n)
    (hskein : ∀ n i, i < n → ∀ g h, f n (g * ι n (BraidGroup.σNat (n + 1) i) * h) -
      f n (g * (ι n (BraidGroup.σNat (n + 1) i))⁻¹ * h) = z • f n (g * h))
    (P₀ : A) (Q : ℕ → A) (hbase : f 0 (X 0)⁻¹ = Q 0)
    (hbr : ∀ n, P₀ * Q n - Q n * P₀ = z • Q (n + 1))
    (houter : ∀ n, f (n + 1) ((ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) l)) n)⁻¹ *
        (X (n + 1))⁻¹) =
      P₀ * f n ((ascProd (fun l => ι n (BraidGroup.σNat (n + 1) l)) n)⁻¹ * (X n)⁻¹))
    (hinner : ∀ n, f (n + 1) ((ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) (l + 1))) n)⁻¹ *
        (ι (n + 1) (BraidGroup.σNat (n + 2) 0) * X (n + 1) *
          ι (n + 1) (BraidGroup.σNat (n + 2) 0))⁻¹) =
      f n ((ascProd (fun l => ι n (BraidGroup.σNat (n + 1) l)) n)⁻¹ * (X n)⁻¹) * P₀)
    (n : ℕ) : f n ((ascProd (fun l => ι n (BraidGroup.σNat (n + 1) l)) n)⁻¹ * (X n)⁻¹) = Q n := by
  induction n with
  | zero => rw [ascProd_zero, inv_one, one_mul, hbase]
  | succ n ih =>
    have h := apply_sub_apply_shift z (f (n + 1)) (hf _) (artinFamily_map (ι (n + 1)))
      (hXs (n + 1)) (hskein (n + 1) n (by omega))
    rw [houter, hinner, ih, hbr] at h
    exact (hz.smul_left_cancel.1 h).symm

/-- **The curve of class `(1, n+1)`.**  If `[Q n, P₀] = z Q (n+1)` with `P₀` the still strand and
`Q 0` is the value of the single strand turning forwards, then `Q n` is the value of the forward
turn of `n + 1` strands. -/
theorem apply_forwardTurn_eq (hz : IsUnit z) (hf : ∀ n g h, f n (g * h) = f n (h * g))
    (hXs : ∀ n i, 0 < i → i < n → X n * ι n (BraidGroup.σNat (n + 1) i) =
      ι n (BraidGroup.σNat (n + 1) i) * X n)
    (hskein : ∀ n i, i < n → ∀ g h, f n (g * ι n (BraidGroup.σNat (n + 1) i) * h) -
      f n (g * (ι n (BraidGroup.σNat (n + 1) i))⁻¹ * h) = z • f n (g * h))
    (P₀ : A) (Q : ℕ → A) (hbase : f 0 (X 0) = Q 0)
    (hbr : ∀ n, Q n * P₀ - P₀ * Q n = z • Q (n + 1))
    (houter : ∀ n, f (n + 1) (ι (n + 1) (BraidGroup.σNat (n + 2) 0) * X (n + 1) *
        ι (n + 1) (BraidGroup.σNat (n + 2) 0) *
        ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) (l + 1))) n) =
      f n (X n * ascProd (fun l => ι n (BraidGroup.σNat (n + 1) l)) n) * P₀)
    (hinner : ∀ n, f (n + 1) (X (n + 1) *
        ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) l)) n) =
      P₀ * f n (X n * ascProd (fun l => ι n (BraidGroup.σNat (n + 1) l)) n))
    (n : ℕ) : f n (X n * ascProd (fun l => ι n (BraidGroup.σNat (n + 1) l)) n) = Q n := by
  induction n with
  | zero => rw [ascProd_zero, mul_one, hbase]
  | succ n ih =>
    have h := apply_shift_sub_apply z (f (n + 1)) (hf _) (artinFamily_map (ι (n + 1)))
      (hXs (n + 1)) (hskein (n + 1) n (by omega))
    rw [houter, hinner, ih, hbr] at h
    exact (hz.smul_left_cancel.1 h).symm

/-- **The bracket with the curve meeting it `n + 2` times.**  If `P₁` is the strand turning forwards
and `Q` the value of the backward turn of `n + 1` strands, `[P₁, Q]` is `z` times the sum over
`i < n + 2` of the values of the braids of `crossingWord (n+2) i`. -/
theorem bracket_eq_smul_sum_crossingWord (n : ℕ)
    (hf : ∀ g h, f (n + 1) (g * h) = f (n + 1) (h * g))
    (hX : X (n + 1) * ι (n + 1) (BraidGroup.σNat (n + 2) 0) * X (n + 1) *
        ι (n + 1) (BraidGroup.σNat (n + 2) 0) =
      ι (n + 1) (BraidGroup.σNat (n + 2) 0) * X (n + 1) *
        ι (n + 1) (BraidGroup.σNat (n + 2) 0) * X (n + 1))
    (hXs : ∀ i, 0 < i → i < n + 1 → X (n + 1) * ι (n + 1) (BraidGroup.σNat (n + 2) i) =
      ι (n + 1) (BraidGroup.σNat (n + 2) i) * X (n + 1))
    (hskein : ∀ i < n + 1, ∀ g h, f (n + 1) (g * ι (n + 1) (BraidGroup.σNat (n + 2) i) * h) -
      f (n + 1) (g * (ι (n + 1) (BraidGroup.σNat (n + 2) i))⁻¹ * h) = z • f (n + 1) (g * h))
    (P₁ Q : A)
    (houter : f (n + 1) (descProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) l)) (n + 1) *
        X (n + 1) * ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) l)) (n + 1) *
        ((ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) l)) n)⁻¹ * (X (n + 1))⁻¹)) =
      P₁ * Q)
    (hinner : f (n + 1) (X (n + 1) *
        ((ascProd (fun l => ι (n + 1) (BraidGroup.σNat (n + 2) (l + 1))) n)⁻¹ *
          (ι (n + 1) (BraidGroup.σNat (n + 2) 0) * X (n + 1) *
            ι (n + 1) (BraidGroup.σNat (n + 2) 0))⁻¹)) = Q * P₁) :
    P₁ * Q - Q * P₁ = z • ∑ i ∈ range (n + 2),
      f (n + 1) (ι (n + 1) (BraidGroup.mk (n + 2) (FreeGroup.mk (crossingWord (n + 2) i)))) := by
  rw [← houter, ← hinner,
    sub_eq_smul_sum_signedRun z (f (n + 1)) hf (artinFamily_map (ι (n + 1))) hX hXs hskein]
  simp only [ascProd_signed_eq_mk_crossingWord]

end SkeinStructure.SlopeRelations
