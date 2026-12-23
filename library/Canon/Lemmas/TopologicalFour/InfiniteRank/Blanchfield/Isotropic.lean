/-
Classes that extend over a piece with cyclic coefficient system.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Step
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Classes that extend over a piece with cyclic system

Let the coefficient system of `X` take values in an abelian subgroup `H` of `Γ`, let `p` be the
product of two self-conjugate primes of the algebra of `H` and let the linking number `c` of `ε`
on `S` be prime to both.  If `ε r` extends over `X`, then so does each coset coordinate of `r`,
with zero self-linking, so `p` divides every coordinate and `r` itself.

## Main results

* `TopologicalFour.InfiniteRank.exists_eq_mul_of_extension`: `r` is a multiple of `p`.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing MulOpposite MonoidAlgebra
open TopManifold TopManifold.IsEquivariantL2Signature

noncomputable section

namespace TopologicalFour.InfiniteRank

variable {X : Type} [TopologicalSpace X] {Γ H : Type} [Group Γ] [CommGroup H]
  {aH : singularCochain X H 1} {f : H →* Γ} {n : ℕ} {S : Set X}

/-- An element whose coset coordinates are multiples of `p` is a multiple of `p`. -/
theorem exists_eq_mul_of_forall_dvd (hf : Function.Injective f) {p : MonoidAlgebra ℂ H}
    (r : MonoidAlgebra ℂ Γ) (h : ∀ g : Γ, p ∣ comapDomain f hf (r * single g⁻¹ 1)) :
    ∃ y, r = mapDomain f p * y := by
  classical
  induction hn : r.coeff.support.card using Nat.strong_induction_on generalizing r with
  | _ N ih =>
    rcases r.coeff.support.eq_empty_or_nonempty with h0 | ⟨g, hg⟩
    · exact ⟨0, by rw [mul_zero]; exact coeff_injective (Finsupp.support_eq_empty.1 h0)⟩
    obtain ⟨q, hq⟩ := h g
    set r' := r - mapDomain f (comapDomain f hf (r * single g⁻¹ 1)) * single g 1 with hr'
    have hval : ∀ x, r'.coeff x =
        if x * g⁻¹ ∈ f.range then 0 else r.coeff x := fun x => by
      rw [hr', coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_mul_single_apply, mul_one,
        coeff_mapDomain]
      split_ifs with hx
      · obtain ⟨k, hk⟩ := hx
        rw [← hk, Finsupp.mapDomain_apply hf]
        simp [hk, inv_mul_cancel_right]
      · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => hx ⟨k, hk⟩, sub_zero]
    have hlt : r'.coeff.support.card < N := hn ▸ Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun x hx => by
        rw [Finsupp.mem_support_iff, hval] at hx
        rw [Finsupp.mem_support_iff]
        exact fun h' => hx (by simp [h'])).2 ⟨g, hg, by simp [hval]⟩)
    obtain ⟨y, hy⟩ := ih _ hlt r' (fun g' => by
      by_cases hg' : g' * g⁻¹ ∈ f.range
      · refine ⟨0, coeff_injective (Finsupp.ext fun k => ?_)⟩
        have : f k * g' * g⁻¹ ∈ f.range := by
          rw [mul_assoc]; exact mul_mem ⟨k, rfl⟩ hg'
        simp [hval, this]
      · obtain ⟨q', hq'⟩ := h g'
        refine ⟨q', Eq.trans (coeff_injective (Finsupp.ext fun k => ?_)) hq'⟩
        have : f k * g' * g⁻¹ ∉ f.range := fun hk => hg' (by
          rw [mul_assoc] at hk
          exact (f.range.mul_mem_cancel_left ⟨k, rfl⟩).1 hk)
        simp [hval, this]) rfl
    refine ⟨y + mapDomain f q * single g 1, ?_⟩
    rw [mul_add, ← hy, hr', hq, mapDomain_mul, mul_assoc]
    exact (sub_add_cancel _ _).symm

/-- The coordinate of a twisted cochain in the coset of `g`. -/
def cosetCoordinate (hf : Function.Injective f) (g : Γ)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) : singularCochain X (MonoidAlgebra ℂ H) n :=
  fun σ => comapDomain f hf (φ σ * single g⁻¹ 1)

/-- The coordinates of a twisted cocycle are cocycles. -/
theorem equivariantCoboundary_cosetCoordinate (hf : Function.Injective f) (g : Γ)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n)
    (hφ : equivariantCoboundary (fun σ => f (aH σ)) φ = 0) :
    equivariantCoboundary aH (cosetCoordinate hf g φ) = 0 := by
  funext σ
  have h := congrArg (fun x => comapDomain f hf (x * single g⁻¹ (1 : ℂ))) (congrFun hφ σ)
  simp only [equivariantCoboundary, Pi.zero_apply, zero_mul, comapDomain_zero, add_mul,
    mul_assoc, comapDomain_add, Finset.sum_mul, smul_mul_assoc] at h
  rw [Pi.zero_apply, ← h]
  simp only [equivariantCoboundary, cosetCoordinate]
  rw [show edgeValue (fun σ => f (aH σ)) 0 1 (Fin.zero_le _) σ =
      f (edgeValue aH 0 1 (Fin.zero_le _) σ) from rfl, ← mapDomain_single (f := f),
    comapDomain_mapDomain_mul hf]
  refine congrArg _ (Eq.symm ?_)
  let F : MonoidAlgebra ℂ Γ →+ MonoidAlgebra ℂ H :=
    AddMonoidHom.mk' (comapDomain f hf) (fun x y => comapDomain_add f hf x y)
  exact (map_sum F _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul F _ _)

/-- A self-conjugate prime that divides `r̄ c r` but not `c` divides `r`. -/
theorem dvd_of_prime_of_dvd_adjointElement_mul {q r c : MonoidAlgebra ℂ H} (hq : Prime q)
    (hq' : q ∣ adjointElement q) (hc : ¬ q ∣ c) (h : q ∣ adjointElement r * c * r) : q ∣ r := by
  rcases hq.dvd_or_dvd h with h | h
  · rcases hq.dvd_or_dvd h with h | h
    · obtain ⟨x, hx⟩ := h
      have := congrArg adjointElement hx
      rw [adjointElement_adjointElement, adjointElement_mul] at this
      exact this ▸ Dvd.dvd.mul_left hq' _
    · exact absurd h hc
  · exact h

variable {z : singularChain X 4}

/-- **A class that extends is a multiple of `p`**: if `ε r` extends over `X`, whose coefficient
system comes from the abelian `H`, and the linking number of `ε` is prime to the two self-conjugate
prime factors of `p`, then `r` is a multiple of `p`. -/
theorem exists_eq_mul_of_extension [NoZeroDivisors (MonoidAlgebra ℂ H)] (ha : IsGroupCocycle aH)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) {N : ℕ}
    (C : Fin N → singularCochain X (MonoidAlgebra ℂ H) 2)
    (hC : ∀ i, C i ∈ equivariantCocycles aH S) (B : Matrix (Fin N) (Fin N) (MonoidAlgebra ℂ H))
    (hAB : Matrix.of (fun i j => equivariantPairing aH z (C i) (C j)) * B = 1)
    (hBA : B * Matrix.of (fun i j => equivariantPairing aH z (C i) (C j)) = 1)
    (hdep : ∀ φ : Fin (N + 1) → singularCochain X (MonoidAlgebra ℂ H) 2,
      (∀ i, equivariantCoboundary aH (φ i) = 0) →
        ∃ r : Fin (N + 1) → MonoidAlgebra ℂ H, r ≠ 0 ∧
          ∃ w, equivariantCoboundary aH w = ∑ i, op (r i) • φ i)
    (hf : Function.Injective f) {q q' c : MonoidAlgebra ℂ H} (hq : Prime q) (hq' : Prime q')
    (hqq : ¬ q' ∣ q) (hqbar : q ∣ adjointElement q) (hqbar' : q' ∣ adjointElement q')
    (hp : adjointElement (q * q') = q * q') (hqc : ¬ q ∣ c) (hqc' : ¬ q' ∣ c)
    {ε : singularCochain X (MonoidAlgebra ℂ H) 2} {w : singularCochain X (MonoidAlgebra ℂ H) 1}
    (hw : equivariantCoboundary aH w - op (q * q' * (q * q')) • ε ∈ vanishingCochains S 2)
    (hc : cupValue aH 1 2 3 (singularChainBoundary X 4 z) w ε = c)
    {u : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hu : equivariantCoboundary (fun σ => f (aH σ)) u = 0) {r : MonoidAlgebra ℂ Γ}
    (huS : u - op r • (fun σ => mapDomain f (ε σ)) ∈ vanishingCochains S 2) :
    ∃ y, r = mapDomain f (q * q') * y := by
  have : IsDomain (MonoidAlgebra ℂ H) := NoZeroDivisors.to_isDomain _
  refine exists_eq_mul_of_forall_dvd hf r fun g => ?_
  set α := comapDomain f hf (r * single g⁻¹ 1)
  have huS' : cosetCoordinate hf g u - op α • ε ∈ vanishingCochains S 2 :=
    mem_relativeCochains_iff_forall.2 fun σ hσ => by
      have h := sub_eq_zero.1 (mem_relativeCochains_iff_forall.1 huS σ hσ)
      simp [cosetCoordinate, h, mul_assoc, comapDomain_mapDomain_mul hf, α, mul_comm (ε σ)]
  obtain ⟨u', hu', hd, -, s, hs, v, hv⟩ := exists_torsion_modification ha hz C hC B hAB hBA hdep
    (equivariantCoboundary_cosetCoordinate hf g u hu)
  have hu'S : u' - op α • ε ∈ vanishingCochains S 2 := by
    have := (relativeCochains ℤ X (MonoidAlgebra ℂ H) S 2).add_mem hd huS'
    rwa [sub_add_sub_cancel] at this
  have hI := map_cupValue_self ha hz
    (IsFractionRing.injective (MonoidAlgebra ℂ H) (FractionRing (MonoidAlgebra ℂ H)))
    (mul_ne_zero hq.ne_zero hq'.ne_zero) hp (mul_comm _ c) hw hc hu' hu'S hs hv
  have h : q * q' * (q * q') ∣ adjointElement α * c * α := by
    refine ⟨cupValue aH 2 2 4 z u' u',
      IsFractionRing.injective (MonoidAlgebra ℂ H) (FractionRing (MonoidAlgebra ℂ H)) ?_⟩
    simp only [map_mul] at hI ⊢
    rw [hI]
    have := (map_ne_zero_iff _ (IsFractionRing.injective (MonoidAlgebra ℂ H)
      (FractionRing (MonoidAlgebra ℂ H)))).2 hq.ne_zero
    have := (map_ne_zero_iff _ (IsFractionRing.injective (MonoidAlgebra ℂ H)
      (FractionRing (MonoidAlgebra ℂ H)))).2 hq'.ne_zero
    field_simp
  obtain ⟨x, hx⟩ := dvd_of_prime_of_dvd_adjointElement_mul hq hqbar hqc
    ((dvd_mul_right q q').mul_right _ |>.trans h)
  have hα : q' ∣ α := dvd_of_prime_of_dvd_adjointElement_mul hq' hqbar' hqc'
    ((dvd_mul_left q' q).mul_right _ |>.trans h)
  rw [hx] at hα ⊢
  exact mul_dvd_mul_left q ((hq'.dvd_or_dvd hα).resolve_left hqq)

end TopologicalFour.InfiniteRank

end
