import Canon.QuantumGroup.IdempotentedBar

/-!
# The bar involution of the idempotented quantum group from its values on generators

## Main results

* `QuantumGroup.Udot.forall_eq_bar_iff`: the bar involution is the only antilinear map that respects
  products and fixes the idempotents and the generators.
-/

namespace QuantumGroup.Udot

open UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- **The bar involution by generators.**  The maps `ψ` of the weight spaces `1_mu U̇ 1_lam`,
antilinear for `q ↦ q⁻¹`, are the bar involution exactly if they respect products and fix the
idempotents `1_lam` and the generators `E_i 1_lam` and `F_i 1_lam`. -/
theorem forall_eq_bar_iff (ψ : ∀ lam mu : X, Hom C α h lam mu →ₛₗ[ratFuncBar] Hom C α h lam mu) :
    (∀ lam mu, ψ lam mu = bar C α h lam mu) ↔
      (∀ lam, ψ lam lam (one C α h (RatFunc ℚ) indeterminate lam) =
        one C α h (RatFunc ℚ) indeterminate lam) ∧
      (∀ lam mu nu (x : Hom C α h mu nu) (y : Hom C α h lam mu),
        ψ lam nu (comp C α h (RatFunc ℚ) indeterminate lam mu nu x y) =
          comp C α h (RatFunc ℚ) indeterminate lam mu nu (ψ mu nu x) (ψ lam mu y)) ∧
      ∀ lam mu (x : Hom C α h lam mu), (∃ (e : ℤˣ) (i : I), lam + (e : ℤ) • α i = mu ∧
        x.1 = mkFrom C α h (RatFunc ℚ) indeterminate lam (FreeAlgebra.ι _ (e, i))) →
          ψ lam mu x = x := by
  constructor
  · intro hψ
    simp only [hψ]
    refine ⟨fun lam => Subtype.ext ((barFrom_mkFrom C α h lam _).trans (congrArg _ (map_one _))),
      fun lam mu nu x y => Subtype.ext ?_, ?_⟩
    · obtain ⟨a, ha⟩ := mkFrom_surjective C α h (RatFunc ℚ) indeterminate mu x.1
      obtain ⟨b, hb⟩ := mkFrom_surjective C α h (RatFunc ℚ) indeterminate lam y.1
      change barFrom C α h lam (mulFrom C α h (RatFunc ℚ) indeterminate lam mu y.1 y.2 x.1) =
        mulFrom C α h (RatFunc ℚ) indeterminate lam mu (barFrom C α h lam y.1)
          (barFrom_mem C α h lam mu y.2) (barFrom C α h mu x.1)
      rw [← ha, barFrom_mkFrom, mulFrom_mkFrom, mulFrom_mkFrom, ← hb, smul_mkFrom, barFrom_mkFrom,
        barFrom_mkFrom, smul_mkFrom, map_mul]
    · rintro lam mu x ⟨e, i, -, hx⟩
      refine Subtype.ext ?_
      change barFrom C α h lam x.1 = x.1
      have := bar_word [(e, i)]
      rw [hx, barFrom_mkFrom]
      simpa only [word, List.map_singleton, List.prod_singleton] using
        congrArg (mkFrom C α h (RatFunc ℚ) indeterminate lam) this
  · rintro ⟨h₁, h₂, h₃⟩ lam mu
    have key : ∀ (v : List (ℤˣ × I)) (mu : X) (x : Hom C α h lam mu), lam + wt α v = mu →
        x.1 = mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) v) →
          ψ lam mu x = x := by
      intro v
      induction v with
      | nil =>
        intro mu x hmu hx
        obtain rfl : lam = mu := by simpa [wt] using hmu
        obtain rfl : x = one C α h (RatFunc ℚ) indeterminate lam := Subtype.ext hx
        exact h₁ lam
      | cons s v ih =>
        intro mu x hmu hx
        let y : Hom C α h lam (lam + wt α v) :=
          ⟨mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) v),
            Submodule.subset_span ⟨v, rfl, rfl⟩⟩
        have hs : lam + wt α v + wt α [s] = mu := by
          rw [← hmu, add_assoc, add_comm (wt α v), ← wt_append, List.singleton_append]
        let z : Hom C α h (lam + wt α v) mu :=
          ⟨mkFrom C α h (RatFunc ℚ) indeterminate _ (word (RatFunc ℚ) [s]),
            Submodule.subset_span ⟨[s], hs, rfl⟩⟩
        have hzy : x = comp C α h (RatFunc ℚ) indeterminate lam _ mu z y := by
          refine Subtype.ext (hx.trans ?_)
          change _ = word (RatFunc ℚ) [s] • mkFrom C α h (RatFunc ℚ) indeterminate lam
            (word (RatFunc ℚ) v)
          rw [smul_mkFrom, ← word_append, List.singleton_append]
        rw [hzy, h₂, ih _ y rfl rfl, h₃ _ _ z ⟨s.1, s.2, by simpa [wt] using hs, by
          simp [z, word]⟩]
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, hx⟩ := x
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      refine (key v mu _ hv rfl).trans (Subtype.ext ?_)
      exact ((barFrom_mkFrom C α h lam _).trans (congrArg _ (bar_word v))).symm
    | zero => exact (map_zero (ψ lam mu)).trans (map_zero (bar C α h lam mu)).symm
    | add x y hx hy ihx ihy =>
      exact (map_add (ψ lam mu) ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· + ·) ihx ihy).trans
        (map_add (bar C α h lam mu) ⟨x, hx⟩ ⟨y, hy⟩).symm)
    | smul c x hx ihx =>
      exact ((ψ lam mu).map_smulₛₗ c ⟨x, hx⟩).trans ((congrArg (ratFuncBar c • ·) ihx).trans
        ((bar C α h lam mu).map_smulₛₗ c ⟨x, hx⟩).symm)

end QuantumGroup.Udot
