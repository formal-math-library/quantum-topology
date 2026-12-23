/-
Ranks of lattices of transition classes.
-/
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Prod

/-!
# Ranks

Two pieces of algebra over a Noetherian domain, used for abelian groups.  The first bounds the
rank of the quotient of the classes of a surface by those extending over either side of a
splitting.  The second deduces from a bound on the rank that an invariant with values in a
finitely generated group is determined up to torsion by a second invariant that is additive on
relations of the first.

## Main results

* `SeibergWitten.finite_quotient_sup_and_finrank_le`: the rank of the quotient.
* `SeibergWitten.sub_mem_torsion_of_eq`: equal up to torsion on each fibre.
-/

open Module Submodule

namespace SeibergWitten

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- **The rank of a quotient by two subgroups.**  If two subgroups each contain `g` independent
elements, the ambient group has rank at most `2 g` and their intersection has rank at most `r`,
then the quotient by both is finitely generated of rank at most `r`. -/
theorem finite_quotient_sup_and_finrank_le {H : Type*} [AddCommGroup H] [Module R H]
    [Module.Finite R H] {g r : ℕ} (hH : finrank R H ≤ 2 * g) {K₁ K₂ : Submodule R H}
    {v₁ v₂ : Fin g → H} {L₁ L₂ : H →ₗ[R] Fin g → R} (hv₁ : ∀ i, v₁ i ∈ K₁) (hv₂ : ∀ i, v₂ i ∈ K₂)
    (hL₁ : ∀ i, L₁ (v₁ i) = Pi.single i 1) (hL₂ : ∀ i, L₂ (v₂ i) = Pi.single i 1)
    (hr : finrank R ↥(K₁ ⊓ K₂) ≤ r) :
    Module.Finite R (H ⧸ (K₁ ⊔ K₂)) ∧ finrank R (H ⧸ (K₁ ⊔ K₂)) ≤ r := by
  have key : ∀ {K : Submodule R H} {v : Fin g → H} {L : H →ₗ[R] Fin g → R}, (∀ i, v i ∈ K) →
      (∀ i, L (v i) = Pi.single i 1) → g ≤ finrank R K := fun {K v L} hv hL => by
    let c : (Fin g → R) →ₗ[R] K := Fintype.linearCombination R fun i => ⟨v i, hv i⟩
    have hc : Function.LeftInverse (L.comp K.subtype) c := fun y => by
      rw [Fintype.linearCombination_apply, map_sum]
      simp only [map_smul, LinearMap.comp_apply, Submodule.subtype_apply, hL]
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    simpa using LinearMap.finrank_le_finrank_of_injective (f := c) hc.injective
  refine ⟨inferInstance, ?_⟩
  let T : K₁ × K₂ →ₗ[R] H := K₁.subtype.coprod K₂.subtype
  have hrange : LinearMap.range T = K₁ ⊔ K₂ := by simp [T, LinearMap.range_coprod]
  have hker : finrank R (LinearMap.ker T) ≤ r := by
    have hmem : ∀ p : LinearMap.ker T, (p.1.1 : H) ∈ K₁ ⊓ K₂ := fun p => by
      refine Submodule.mem_inf.2 ⟨p.1.1.2, ?_⟩
      have h : (p.1.1 : H) + p.1.2 = 0 := LinearMap.mem_ker.1 p.2
      rw [eq_neg_of_add_eq_zero_left h]
      exact K₂.neg_mem p.1.2.2
    let j : LinearMap.ker T →ₗ[R] ↥(K₁ ⊓ K₂) :=
      (K₁.subtype ∘ₗ LinearMap.fst R K₁ K₂ ∘ₗ (LinearMap.ker T).subtype).codRestrict _ hmem
    refine (LinearMap.finrank_le_finrank_of_injective (f := j) fun p q h => ?_).trans hr
    have h1 : (p.1.1 : H) = q.1.1 := congrArg (fun x : ↥(K₁ ⊓ K₂) => (x : H)) h
    have hp : (p.1.1 : H) + p.1.2 = 0 := LinearMap.mem_ker.1 p.2
    have hq : (q.1.1 : H) + q.1.2 = 0 := LinearMap.mem_ker.1 q.2
    exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext
      (add_left_cancel (hp.trans (hq.symm.trans (congrArg (· + _) h1.symm))))))
  have h1 := (LinearMap.ker T).finrank_quotient_add_finrank
  rw [T.quotKerEquivRange.finrank_eq, hrange] at h1
  have h3 : finrank R K₁ + finrank R K₂ ≤ finrank R (K₁ × K₂) := by
    let f := LinearMap.fst R K₁ K₂
    have h := (LinearMap.ker f).finrank_quotient_add_finrank
    rw [(f.quotKerEquivOfSurjective LinearMap.fst_surjective).finrank_eq] at h
    have := LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.inr R K₁ K₂).codRestrict (LinearMap.ker f) fun y => LinearMap.mem_ker.2 rfl)
      fun a b hab => congrArg (fun p : LinearMap.ker f => p.1.2) hab
    omega
  have h2 := (K₁ ⊔ K₂).finrank_quotient_add_finrank
  have := key hv₁ hL₁
  have := key hv₂ hL₂
  omega

/-- **Equal up to torsion on a fibre.**  Let `f` have values in a finitely generated group of
rank at most the rank of `G`, let `d` have values in a torsion free group and vanish on every
relation between values of `f`, and let every value of a homomorphism `ev` on `G` with torsion
kernel be one of `d`.  Then on a fibre of `d` the values of `f` differ by torsion. -/
theorem sub_mem_torsion_of_eq {X A V G : Type*} [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V] [AddCommGroup G] [Module R G]
    [Module.Finite R G] (hA : finrank R A ≤ finrank R G) (f : X → A) (d : X → V)
    (hrel : ∀ (J : Finset X) (k : X → R), ∑ x ∈ J, k x • f x = 0 → ∑ x ∈ J, k x • d x = 0)
    (ev : G →ₗ[R] V) (hev : ∀ z, ev z = 0 → ∃ n : R, n ≠ 0 ∧ n • z = 0)
    (hsurj : ∀ z, ∃ x, d x = ev z) {x x₀ : X} (hx : d x = d x₀) :
    f x - f x₀ ∈ Submodule.torsion R A := by
  let F : (X →₀ R) →ₗ[R] A := Finsupp.linearCombination R f
  let Δ : (X →₀ R) →ₗ[R] V := Finsupp.linearCombination R d
  have hle : LinearMap.ker F ≤ LinearMap.ker Δ := fun k hk => by
    rw [LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum] at hk ⊢
    exact hrel k.support k hk
  let Ψ : LinearMap.range F →ₗ[R] V :=
    ((LinearMap.ker F).liftQ Δ hle).comp F.quotKerEquivRange.symm.toLinearMap
  have hΨ : ∀ k, Ψ ⟨F k, LinearMap.mem_range_self F k⟩ = Δ k := fun k => by
    simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show F.quotKerEquivRange.symm ⟨F k, LinearMap.mem_range_self F k⟩ =
      (LinearMap.ker F).mkQ k from F.quotKerEquivRange_symm_apply_image k _, Submodule.mkQ_apply,
      Submodule.liftQ_apply]
  have hfF : ∀ x, f x ∈ LinearMap.range F := fun x =>
    ⟨Finsupp.single x 1, by simp [F]⟩
  have hΨf : ∀ x, Ψ ⟨f x, hfF x⟩ = d x := fun x => by
    refine (congrArg Ψ (Subtype.ext ?_)).trans ((hΨ (Finsupp.single x 1)).trans (by simp [Δ]))
    simp [F]
  -- ranks
  have hker : finrank R (LinearMap.ker ev) = 0 := by
    rw [Module.finrank_eq_zero_iff]
    intro z
    obtain ⟨n, hn, hz⟩ := hev z (LinearMap.mem_ker.1 z.2)
    exact ⟨n, hn, Subtype.ext hz⟩
  have hev' : finrank R (LinearMap.range ev) = finrank R G := by
    have h := (LinearMap.ker ev).finrank_quotient_add_finrank
    rw [ev.quotKerEquivRange.finrank_eq, hker] at h
    omega
  have hsub : LinearMap.range ev ≤ LinearMap.range Ψ := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := hsurj z
    exact ⟨_, (hΨf x).trans hx⟩
  have : Module.Finite R (LinearMap.range F) := inferInstance
  have hK : finrank R (LinearMap.ker Ψ) = 0 := by
    have h1 := (LinearMap.ker Ψ).finrank_quotient_add_finrank
    rw [Ψ.quotKerEquivRange.finrank_eq] at h1
    have h2 := Submodule.finrank_le (LinearMap.range F)
    have h3 : finrank R (LinearMap.range ev) ≤ finrank R (LinearMap.range Ψ) :=
      LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hsub)
    omega
  have hmem : (⟨f x, hfF x⟩ - ⟨f x₀, hfF x₀⟩ : LinearMap.range F) ∈ LinearMap.ker Ψ := by
    rw [LinearMap.mem_ker, map_sub, hΨf, hΨf, hx, sub_self]
  obtain ⟨n, hn⟩ := @Module.finrank_eq_zero_iff_isTorsion.1 hK ⟨_, hmem⟩
  exact (Submodule.mem_torsion_iff _).2
    ⟨n, congrArg (fun z : LinearMap.ker Ψ => ((z : LinearMap.range F) : A)) hn⟩

end SeibergWitten
