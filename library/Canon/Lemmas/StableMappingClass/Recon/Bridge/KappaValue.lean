/-
The class of the base under the push-forward of a class of the fibration.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.TransferPush
import Canon.Lemmas.StableMappingClass.Recon.Transfer.Bar

/-!
# The push-forward on the base

A surface fibration lies over an extension of groups, the base with the cohomology of the
quotient, and maps to another fibration along which integration is push-forward.  When a class of
the target pulls back to a non-zero multiple of a class of the extension whose integral along the
fibre is not zero, its push-forward pulls back to a non-zero multiple of that integral.

## Main results

* `StableMappingClass.FibreTransfer.exists_classOf_eq_smul_fibreIntegral`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open groupCohomology (iCocycles π)

noncomputable section

namespace StableMappingClass.FibreTransfer

open Classifying

variable {k G H : Type u} [Field k] [Group G] [Group H] {p : H →* G} {E B E' B' : SSet.{u}}
  {q : E ⟶ B} {q' : E' ⟶ B'} {c : B ⟶ barSSet G} {c' : E ⟶ barSSet H} {g : E ⟶ E'} {f : B ⟶ B'}

/-- **The push-forward on the base**: `a` is a cochain of the target whose pull-back is `s` times
that of a class of the extension with integral `b ≠ 0`, and `w` is a push-forward of `a` in the
sense of all transfers; then `w` pulls back to a non-zero multiple of `b`. -/
theorem exists_classOf_eq_smul_fibreIntegral (hp : Function.Surjective p)
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k p.ker k) i))
    (e₂ : groupHomology (Rep.trivial k p.ker k) 2 ≃ₗ[k] k)
    (e : groupCohomology.cocycles (Rep.trivial k H k) 2)
    (he : ∃ z, fibreBoundary p 1 z = 0 ∧ chainEval (iCocycles (Rep.trivial k H k) 2 e) z ≠ 0)
    (hq : IsSurfaceFibration q
      (SSet.pullCochain c' (barCochain k 2 (iCocycles (Rep.trivial k H k) 2 e))))
    (hc : c' ≫ barMap p = q ≫ c) {n : ℕ} (hcB : Function.Injective (cohomologyMap k c n))
    (hB : Subsingleton (SSet.π₀ B)) {T : ∀ i, (Fin i → G) → FibreChain k G H (i + 2)} {r : k}
    (hv : IsFibreValue p (π _ 2 e) (T 0 ![]) r)
    (y : groupCohomology.cocycles (Rep.trivial k H k) (n + 2))
    {b : groupCohomology (Rep.trivial k G k) n} (hb : IsTransferIntegral p T (π _ (n + 2) y) b)
    (hb0 : b ≠ 0) {e' : E' _⦋2⦌ → k} (he' : SSet.coboundary e' = 0) (hg : g ≫ q' = q ≫ f)
    {a : E' _⦋n + 2⦌ → k} {w : Classifying.cocycles k B' n}
    (hw : ∀ r' T', IsTransfer q' e' r' f T' →
      integral (T' n) a - r' • SSet.pullCochain f w.1 ∈ coboundaries k B n)
    {s : k} (hs : s ≠ 0)
    (hya : SSet.pullCochain g a -
      s • SSet.pullCochain c' (barCochain k (n + 2) (iCocycles (Rep.trivial k H k) (n + 2) y)) ∈
        coboundaries k E (n + 2)) :
    ∃ t : k, t ≠ 0 ∧
      classOf (cocycleMap f n w) = t • cohomologyMap k c n (barClass G k n b) := by
  obtain ⟨S, hS⟩ := exists_isTransfer hq (𝟙 B) r
  obtain ⟨r', hr'⟩ := hS.exists_integral_sub_mem hB he' hg hw
  set y' := SSet.pullCochain c' (barCochain k (n + 2) (iCocycles (Rep.trivial k H k) (n + 2) y))
  have hy' : SSet.coboundary y' = 0 :=
    mem_cocycles.1 (cocycleMap c' (n + 2) (barCocycle (n + 2) y)).2
  have hint : integral (S n) y' ∈ Classifying.cocycles k B n := by
    refine mem_cocycles.2 ?_
    change SSet.coboundary (integral (S n) y') = 0
    rw [hS.coboundary_integral, hy', map_zero]
  have hne : cohomologyMap k c n (barClass G k n b) ≠ 0 := fun h0 =>
    hb0 ((bijective_barClass n).injective (hcB (by rw [h0, map_zero, map_zero])))
  have key : s • classOf ⟨_, hint⟩ = r' • classOf (cocycleMap f n w) := by
    refine (classOf_eq_iff (a := s • ⟨_, hint⟩) (b := r' • cocycleMap f n w)).2 ?_
    have h₁ := hS.integral_mem_coboundaries_of_mem hya
    rw [map_sub, map_smul] at h₁
    have h₂ := Submodule.sub_mem _ hr' h₁
    rwa [sub_sub_sub_cancel_left] at h₂
  rw [hS.classOf_integral_eq hp hvan e₂ e he hc hv y hb hint] at key
  have hr0 : r' ≠ 0 := fun h0 =>
    hne ((smul_eq_zero.1 (key.trans (by rw [h0, zero_smul]))).resolve_left hs)
  exact ⟨r'⁻¹ * s, mul_ne_zero (inv_ne_zero hr0) hs, by
    rw [mul_smul, key, inv_smul_smul₀ hr0]⟩

end StableMappingClass.FibreTransfer
