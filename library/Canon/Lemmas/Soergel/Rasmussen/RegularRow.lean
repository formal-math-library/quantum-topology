/-
A regular last row of a Koszul complex: cycles of the quotient lift to cycles.
-/
import Canon.Lemmas.Soergel.KoszulQuotient

/-!
# A regular last row: cycles of the quotient lift to cycles

Let `V` carry `n + 1` commuting endomorphisms `θ i`, the rows of a Koszul complex, and let the
last one be injective, with cokernel `V₂`.  The first `n` rows act on `V₂`, and every cycle of
their Koszul complex on `V₂` is the image of a cycle of the Koszul complex of all `n + 1` rows
on `V`.

## Main statement

* `Soergel.exists_koszulDiff_eq_zero_of_injective_last`: the lifting of cycles.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ} {V V₂ : Type} [AddCommGroup V] [Module k V]
  [AddCommGroup V₂] [Module k V₂]

/-- **A regular last row.**  If the last of `n + 1` commuting rows `θ` on `V` is injective, with
cokernel `V₂` through `q`, then every cycle of the first `n` rows on `V₂` is the image of a cycle
of the `n + 1` rows on `V`.

A lift `ψ̃` of the cycle `ψ`, chosen set by set on the sets without the last index, has a
differential with values in the kernel of `q`, the range of the last row: it is the last row
applied to a family `ρ`.  The chain with the values `ψ̃` on the sets without the last index and
`-(-1) ^ |J| ρ J` on the sets with it is a cycle: on the sets without the last index by
construction, and on the sets with it because the last row is injective and commutes with the
others, and the differential of the first `n` rows squares to zero. -/
theorem exists_koszulDiff_eq_zero_of_injective_last (θ : Fin (n + 1) → V →ₗ[k] V)
    (θ₂ : Fin n → V₂ →ₗ[k] V₂) (hθ : ∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i) (q : V →ₗ[k] V₂)
    (hq : Function.Surjective q) (hqk : LinearMap.ker q = LinearMap.range (θ (Fin.last n)))
    (hinj : Function.Injective (θ (Fin.last n)))
    (hqθ : ∀ i v, q (θ i.castSucc v) = θ₂ i (q v))
    (ψ : Finset (Fin n) → V₂) (hψ : koszulDiff θ₂ ψ = 0) :
    ∃ φ : Finset (Fin (n + 1)) → V, koszulDiff θ φ = 0 ∧ (fun J => q (φ (up J))) = ψ := by
  set θ' : Fin n → V →ₗ[k] V := fun i => θ i.castSucc with hθ'
  have hθ'c : ∀ i j, θ' i ∘ₗ θ' j = θ' j ∘ₗ θ' i := fun i j => hθ _ _
  -- a lift of `ψ`, set by set
  choose ψt hψt using fun J => hq (ψ J)
  -- its differential has values in the range of the last row
  have hker : ∀ J, koszulDiff θ' ψt J ∈ LinearMap.range (θ (Fin.last n)) := by
    intro J
    rw [← hqk, LinearMap.mem_ker, ← BimoduleComplex.koszulDiff_comp θ' θ₂ q hqθ ψt J]
    have h1 : (fun J' => q (ψt J')) = ψ := funext hψt
    rw [h1, hψ]
    rfl
  choose ρ hρ using hker
  refine ⟨join ψt fun J => -(((-1 : ℤ) ^ J.card) • ρ J), funext_split (fun J => ?_) fun J => ?_,
    funext fun J => ?_⟩
  · rw [koszulDiff_up]
    simp only [join_up, join_upLast, map_neg, map_zsmul, hρ, Pi.zero_apply]
    rw [smul_neg, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul,
      add_neg_cancel]
  · rw [koszulDiff_upLast]
    simp only [join_upLast, Pi.zero_apply]
    apply hinj
    rw [map_zero, ← BimoduleComplex.koszulDiff_comp θ' θ' (θ (Fin.last n))
      (fun i x => (LinearMap.congr_fun (hθ (Fin.last n) i.castSucc) x))]
    have h2 : (fun J' => θ (Fin.last n) (-(((-1 : ℤ) ^ J'.card) • ρ J'))) =
        -fun J' => ((-1 : ℤ) ^ J'.card) • koszulDiff θ' ψt J' := by
      funext J'
      simp only [map_neg, map_zsmul, hρ, Pi.neg_apply]
    rw [h2, map_neg, Pi.neg_apply, koszulDiff_sign, koszulDiff_koszulDiff θ' hθ'c]
    simp
  · rw [join_up, hψt]

end Soergel
