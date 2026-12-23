import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.BlockSlide
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Parallels of the innermost curve of a petal

In a petal model an operator that inserts an innermost strand in the petal over a hole gives,
through the Chebyshev polynomial `S m`, the insertion of `m` strands with their idempotent. So
the twist along that curve, a combination of these polynomials, inserts a twisted petal.

## Main results

* `Canon.StrandShift.PetalModel.slidesAt_inner`
* `Canon.StrandShift.PetalModel.aeval_S_apply`
-/

noncomputable section

namespace Canon.StrandShift

open Polynomial

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] {S : StrandShift δ R}
  {V : Type*} [AddCommGroup V] [Module K V] {j g : ℕ}

/-- A prefix left of the bundles keeps the slides. -/
theorem SlidesAt.comp_mulLeft {W : ℕ → R →ₗ[K] V} {q e : ℕ} (hW : S.SlidesAt W q e) {L : R}
    (hL : S.IsHom q q L) : S.SlidesAt (fun m => (W m).comp (LinearMap.mulLeft K L)) q e := by
  have hh : ∀ {c : ℕ} {x : R}, S.IsHom 0 (q + (c + 2) + c + e) x →
      S.IsHom 0 (q + (c + 2) + c + e) (L * x) := fun {c x} hx => by
    have h := hL.stable ((c + 2) + c + e)
    rw [show q + ((c + 2) + c + e) = q + (c + 2) + c + e by omega] at h
    exact h.mul hx
  refine ⟨fun c k x hk hx => ?_, fun c k x hk hx => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc]
    rw [hL.comm S.cup (j := k) (i := q + k) (k := q + k) rfl rfl, mul_assoc,
        hW.left c k _ hk (hh hx),
      ← mul_assoc, ← hL.comm S.cap (j := c + (c - k)) (i := q + c + (c - k)) (k := q + c + (c - k))
          (by omega) (by omega),
      mul_assoc]
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc]
    rw [hL.comm S.cup (j := c + 2 + k) (i := q + (c + 2) + k) (k := q + (c + 2) + k) (by omega)
        (by omega), mul_assoc,
      hW.right c k _ hk (hh hx), ← mul_assoc,
      ← hL.comm S.cap (j := c - k) (i := q + (c - k)) (k := q + (c - k)) rfl rfl, mul_assoc]

omit [Ring R] [Algebra K R] in
theorem rowOffset_add_two_mul_le (a : Fin g → ℕ) (i : Fin g) :
    rowOffset a i + 2 * a i ≤ rowOffset a g := by
  rw [rowOffset, rowOffset, add_comm,
    ← Finset.sum_insert (f := fun m => 2 * a m) (show i ∉ _ by simp)]
  exact Finset.sum_le_sum_of_subset fun m hm => by simp

omit [Ring R] [Algebra K R] in
theorem rowOffset_update_add (a : Fin g → ℕ) (i : Fin g) (m : ℕ) :
    rowOffset (Function.update a i (a i + m)) g = rowOffset a g + 2 * m := by
  have h := rowOffset_update_eq a i (a i + m) (m := g)
  simp only [i.isLt, if_true] at h
  omega

namespace PetalModel

variable (P : S.PetalModel j g V)

/-- The innermost bundles of the petal over a hole slide. -/
theorem slidesAt_inner (a : Fin g → ℕ) (i : Fin g) :
    S.SlidesAt (fun m => P.v (Function.update a i (a i + m))) (j + rowOffset a i + a i)
      (rowOffset a g - rowOffset a i - a i) := by
  have hle := rowOffset_add_two_mul_le a i
  refine ⟨fun c k x hk hx => ?_, fun c k x hk hx => ?_⟩
  · have h := P.slideLeft (Function.update a i (a i + (c + 2))) i (a i + c) (a i + k) x
      (by rw [Function.update_self]; omega) (by omega) (by
        rw [rowOffset_update_add]
        rwa [show j + (rowOffset a g + 2 * (c + 2)) - 2 =
          j + rowOffset a i + a i + (c + 2) + c + (rowOffset a g - rowOffset a i - a i) by omega])
    rw [Function.update_idem, rowOffset_update_self, ← add_assoc (j + rowOffset a i)] at h
    rw [h, show j + rowOffset a i + (a i + c) + (a i + c - (a i + k)) =
      j + rowOffset a i + a i + c + (c - k) by omega]
  · have h := P.slideRight (Function.update a i (a i + (c + 2))) i (a i + c) k x
      (by rw [Function.update_self]; omega) (by omega) (by
        rw [rowOffset_update_add]
        rwa [show j + (rowOffset a g + 2 * (c + 2)) - 2 =
          j + rowOffset a i + a i + (c + 2) + c + (rowOffset a g - rowOffset a i - a i) by omega])
    rw [Function.update_idem, rowOffset_update_self,
      show j + rowOffset a i + (a i + c + 2) + k = j + rowOffset a i + a i + (c + 2) + k by omega,
      show j + rowOffset a i + (a i + c - k) = j + rowOffset a i + a i + (c - k) by omega] at h
    exact h

variable {q : Kˣ} (hδ : δ = -qInt q 2) {r : ℕ} (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
include hδ hq

/-- Through `S m` an operator inserting an innermost strand inserts `m` of them with their
idempotent. -/
theorem aeval_S_apply (i : Fin g) {C : Module.End K V}
    (hC : ∀ a x, S.IsHom 0 (j + rowOffset a g) x →
      C (P.v a x) = P.v (Function.update a i (a i + 1))
        (S.sh (j + rowOffset a i + a i) S.cup * x))
    {a : Fin g → ℕ} {x : R} (hx : S.IsHom 0 (j + rowOffset a g) x) :
    ∀ {m : ℕ}, m < r → aeval C (Chebyshev.S K (m : ℕ)) (P.v a x) =
      P.v (Function.update a i (a i + m))
        (S.sh (j + rowOffset a i + a i) (S.projection q m * S.arcCup m) * x)
  | 0, _ => by simp
  | 1, _ => by simp [hC a x hx, arcCup_succ]
  | m + 2, h => by
    have ih₁ := aeval_S_apply i hC hx (m := m + 1) (by omega)
    have ih₀ := aeval_S_apply i hC hx (m := m) (by omega)
    have hle := rowOffset_add_two_mul_le a i
    set o := j + rowOffset a i + a i with ho
    set e := rowOffset a g - rowOffset a i - a i with he
    set Q := S.projection q with hQ
    have hW := P.slidesAt_inner a i
    have hX : ∀ l, S.IsHom 0 (2 * l) (Q l * S.arcCup l) := fun l => by
      have h' := (isHom_projection q S l).stable l
      rw [show l + l = 2 * l by omega] at h'
      exact h'.mul (S.isHom_arcCup l)
    have hx₁ : ∀ l, S.IsHom 0 (j + rowOffset a g + 2 * l)
        (S.sh o (Q l * S.arcCup l) * x) := fun l => by
      have h' := ((hX l).sh o).stable e
      rw [show o + 0 + e = j + rowOffset a g by omega,
        show o + 2 * l + e = j + rowOffset a g + 2 * l by omega] at h'
      exact h'.mul hx
    rw [Nat.cast_add, Nat.cast_ofNat, Chebyshev.S_add_two, map_sub, map_mul, aeval_X,
      LinearMap.sub_apply, Module.End.mul_apply, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by simp,
      ih₁, ih₀, hC _ _ (by rw [rowOffset_update_add, ← add_assoc]; exact hx₁ (m + 1))]
    simp only [Function.update_idem, Function.update_self, rowOffset_update_self, add_assoc (a i)]
    rw [show j + rowOffset a i + (a i + (m + 1)) = o + (m + 1) by omega]
    have hcup : S.sh (o + (m + 1)) S.cup * (S.sh o (Q (m + 1) * S.arcCup (m + 1)) * x) =
        S.sh o (Q (m + 1) * S.arcCup (m + 2)) * x := by
      rw [← mul_assoc, ← S.sh_sh (rfl : o + (m + 1) = _), ← map_mul, ← mul_assoc,
        ← S.projection_comm q S.cup le_rfl, mul_assoc, arcCup_succ (S := S) (m + 1)]
    rw [hcup]
    have hrec : Q (m + 1) = Q (m + 2) - (qInt q (m + 1 : ℕ) / qInt q (m + 2 : ℕ)) •
        (Q (m + 1) * S.sh m S.cup * (S.sh m S.cap * Q (m + 1))) :=
      eq_sub_of_add_eq (S.projection_succ' q (m + 1)).symm
    conv_lhs => arg 1; rw [hrec]
    rw [sub_mul, map_sub, sub_mul, map_sub, sub_sub, smul_mul_assoc, map_smul, smul_mul_assoc,
      map_smul]
    refine sub_eq_self.2 ?_
    -- the arc pair slides to the other bundle and closes one strand of the parallel
    have hz : S.sh m S.cap * Q (m + 1) * S.arcCup (m + 2) = Q (m + 1) * S.arcCup (m + 1) := by
      rw [arcCup_succ, mul_assoc, ← mul_assoc (Q (m + 1)), S.projection_comm q S.cup le_rfl,
        mul_assoc, ← mul_assoc (S.sh m S.cap), sh_cap_mul_sh_cup_succ, one_mul]
    have hturn : S.IsTurn m (m + 2) (Q (m + 1) * S.sh m S.cup) (S.cap * S.shift (Q (m + 1))) := by
      simpa using (IsTurn.cup (S := S) (le_refl m)).comp (isTurn_projection hδ hq
        (n := m + 1) (by omega)).stable
    have hclose : S.sh m (S.cap * S.shift (Q (m + 1))) * (Q (m + 1) * S.arcCup (m + 1)) =
        (-(qInt q (m + 2 : ℕ) / qInt q (m + 1 : ℕ))) • (Q m * S.arcCup m) := by
      have hP := S.projection_mul_self hδ hq (n := m + 1) (by omega)
      rw [map_mul, ← sh_succ, mul_assoc, S.projection_mul_arcCup hδ hq (by omega),
        ← mul_assoc (S.sh (m + 1) (Q (m + 1))), ← map_mul, hP,
        ← S.projection_mul_arcCup hδ hq (by omega), arcCup_succ, ← mul_assoc, ← mul_assoc,
        S.sh_cap_mul_projection_succ_mul_sh_cup hδ hq (by omega), smul_mul_assoc]
    have hoff := rowOffset_update_all a i (a i)
    rw [Function.update_eq_self] at hoff
    have hslide := (P.slide a i (hturn.pad (a i) 0) (S.sh o (Q (m + 1) * S.arcCup (m + 1)) * x)
      (by
        convert hx₁ (m + 1) using 1
        omega)).1
    rw [add_zero, add_zero, sh_zero, S.sh_sh (show j + rowOffset a i + a i = o from rfl),
      show j + rowOffset a i + (a i + m) = o + m by omega,
      ← S.sh_sh (rfl : o + m = _), ← mul_assoc, ← map_mul, ← mul_assoc (S.sh o (S.sh m _)),
      ← map_mul, hclose, map_smul, smul_mul_assoc, map_smul] at hslide
    rw [show Q (m + 1) * S.sh m S.cup * (S.sh m S.cap * Q (m + 1)) * S.arcCup (m + 2) =
      Q (m + 1) * S.sh m S.cup * (Q (m + 1) * S.arcCup (m + 1)) by
        rw [mul_assoc _ (S.sh m S.cap * _), hz], hslide, smul_smul]
    have h₁ := hq (m + 1) (by omega) (by omega)
    have h₂ := hq (m + 2) (by omega) (by omega)
    rw [show qInt q (m + 1 : ℕ) / qInt q (m + 2 : ℕ) *
      -(qInt q (m + 2 : ℕ) / qInt q (m + 1 : ℕ)) = -1 by field_simp, neg_one_smul, neg_add_cancel]

end PetalModel

end Canon.StrandShift

end
