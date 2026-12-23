import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Integrality spreads out from a local ring

## Main result

* `SatakeTheory.exists_isDomain_away`: a Noetherian ring whose local ring at a prime is a domain is a
  domain near that prime.
-/

namespace SatakeTheory

/-- **A Noetherian ring whose local ring at a prime is a domain is a domain near that prime.** -/
theorem exists_isDomain_away {B : Type*} [CommRing B] [IsNoetherianRing B] (p : Ideal B)
    [hp : p.IsPrime] [IsDomain (Localization.AtPrime p)] :
    ∃ g ∉ p, IsDomain (Localization.Away g) := by
  classical
  let f := algebraMap B (Localization.AtPrime p)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker f)
  have h : ∀ b, f b = 0 → ∃ t ∉ p, t * b = 0 := fun b hb =>
    let ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) b).1 hb
    ⟨t, t.2, ht⟩
  choose! t ht htb using h
  have hsf : ∀ b ∈ s, f b = 0 := fun b hb => hs.le (Submodule.subset_span hb)
  let g := ∏ b ∈ s, t b
  have hg : g ∉ p := fun h =>
    let ⟨b, hb, hbp⟩ := hp.prod_mem_iff.1 h
    ht b (hsf b hb) hbp
  have hgq : ∀ b ∈ RingHom.ker f, g * b = 0 := fun b hb => by
    rw [← hs] at hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      rw [show g = _ from (Finset.prod_erase_mul s t hb).symm, mul_assoc, htb b (hsf b hb),
        mul_zero]
    | zero => exact mul_zero _
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  have hunit : ∀ y : Submonoid.powers g, IsUnit (f y) := by
    rintro ⟨_, n, rfl⟩
    exact map_pow f g n ▸ (IsLocalization.map_units _ (⟨g, hg⟩ : p.primeCompl)).pow n
  refine ⟨g, hg, ((IsLocalization.lift_injective_iff (S := Localization.Away g) hunit).2
    fun x y => ?_).isDomain _⟩
  refine (IsLocalization.eq_iff_exists (Submonoid.powers g) _).trans
    ⟨fun ⟨c, hc⟩ => (hunit c).mul_left_cancel (by rw [← map_mul, hc, map_mul]), fun h =>
      ⟨⟨g, Submonoid.mem_powers g⟩, sub_eq_zero.1 ?_⟩⟩
  rw [← mul_sub]
  exact hgq _ (by rw [RingHom.mem_ker, map_sub, h, sub_self])

end SatakeTheory
