/-
Pivotal elements `K_μ` of the restricted quantum group at special values of the parameter.
-/
import Canon.Lemmas.Tilting.PivotalElement
import Canon.Lemmas.QuantumGroup.RestrictedCharacter

/-!
# Central elements `K_μ` and the inverse of `K_{2ρ}`

The element `K_μ` of the restricted quantum group at `ζ` commutes with `E_i^(n)` and `F_i^(n)`
up to the powers of `ζ ^ ⟨μ, α_i⟩`, so it is central when all these units are `1`.  The pivotal
elements among the `K_μ` are therefore not unique at such parameters: if `K_ν` is one and
`ζ ^ ⟨μ, α_i⟩ = ζ ^ ⟨ν, α_i⟩` for every `i`, then `K_μ` is one.  For a Cartan datum of finite
type the inverse `K_{-2ρ}` of `K_{2ρ}` is a pivotal element when `ζ ^ (4 d_i) = 1` for every
`i`.

* `QuantumGroup.RestrictedUq.K_mul_comm_of_zpow_pairing_eq_one`: `K_μ` is central.
* `QuantumGroup.RestrictedUq.isPivotalElem_K_of_zpow_pairing_eq`: `K_μ` is a pivotal element.
* `QuantumGroup.RestrictedUq.isPivotalElem_K_neg_twoRho`: `K_{-2ρ}` is a pivotal element.
-/

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The element `K_μ` is central in the restricted quantum group at `ζ` when
`ζ ^ ⟨μ, α_i⟩ = 1` for every simple root `α_i`. -/
theorem K_mul_comm_of_zpow_pairing_eq_one (μ : Λ) (hμ : ∀ i, ζ ^ R.pairing i μ = 1)
    (x : RestrictedUq R B ζ) : K R B ζ μ * x = x * K R B ζ μ := by
  have hx : x ∈ Algebra.adjoin B (Set.range (fun p : I × ℕ => E R B ζ p.1 p.2) ∪
      Set.range (fun p : I × ℕ => F R B ζ p.1 p.2) ∪ Set.range (K R B ζ)) := by
    rw [adjoin_generators]
    exact Algebra.mem_top
  refine Algebra.adjoin_induction (p := fun x _ => K R B ζ μ * x = x * K R B ζ μ)
    ?_ ?_ ?_ ?_ hx
  · rintro x ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨ν, rfl⟩)
    · change K R B ζ μ * E R B ζ p.1 p.2 = E R B ζ p.1 p.2 * K R B ζ μ
      rw [K_mul_E, hμ, Units.val_one, one_pow, one_smul]
    · change K R B ζ μ * F R B ζ p.1 p.2 = F R B ζ p.1 p.2 * K R B ζ μ
      rw [K_mul_F, zpow_neg, hμ, inv_one, Units.val_one, one_pow, one_smul]
    · rw [K_mul_K, K_mul_K, add_comm]
  · intro r
    exact (Algebra.commutes r (K R B ζ μ)).symm
  · intro x y _ _ hx hy
    rw [mul_add, add_mul, hx, hy]
  · intro x y _ _ hx hy
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]

variable [Algebra ℚ B]

/-- If `⟨ν, α_i⟩ = (α_i, α_i) = 2 d_i` for every `i`, as for the sum `2ρ` of the positive roots,
and `ζ ^ ⟨μ, α_i⟩ = ζ ^ (2 d_i)` for every `i`, then `K_μ` is a pivotal element of the restricted
quantum group at `ζ`: it differs from the pivotal element `K_ν` by a central element. -/
theorem isPivotalElem_K_of_zpow_pairing_eq (ν μ : Λ)
    (hν : ∀ i, R.pairing i ν = 2 * (C.d i : ℤ))
    (hμ : ∀ i, ζ ^ R.pairing i μ = ζ ^ (2 * (C.d i : ℤ))) :
    Hopf.IsPivotalElem B (K R B ζ μ) where
  isGroupLikeElem := isGroupLikeElem_K R B ζ μ
  antipode_antipode x := by
    have hc := K_mul_comm_of_zpow_pairing_eq_one R B ζ (ν - μ) (fun i => by
      rw [map_sub, zpow_sub, hμ i, hν i, mul_inv_cancel]) x
    rw [antipode_antipode_eq_conj R B ζ ν hν x, antipode_K]
    have e1 : K R B ζ ν = K R B ζ μ * K R B ζ (ν - μ) := by
      rw [K_mul_K, add_sub_cancel]
    have e2 : K R B ζ (-ν) = K R B ζ (-(ν - μ)) * K R B ζ (-μ) := by
      rw [K_mul_K]
      congr 1
      abel
    rw [e1, e2, mul_assoc (K R B ζ μ), hc, mul_assoc (K R B ζ μ), mul_assoc x,
      ← mul_assoc (K R B ζ (ν - μ)), K_mul_K, add_neg_cancel, K_zero, one_mul, ← mul_assoc]

end RestrictedUq

namespace RestrictedUq

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- For a Cartan datum of finite type the inverse `K_{-2ρ}` of the pivotal element `K_{2ρ}` of
the restricted quantum group at `ζ` is a pivotal element as well when `ζ ^ (4 d_i) = 1` for
every `i`: then `K_{4ρ}` is central. -/
theorem isPivotalElem_K_neg_twoRho (hC : C.IsFiniteType)
    (hζ : ∀ i, ζ ^ (4 * (C.d i : ℤ)) = 1) :
    Hopf.IsPivotalElem k (K (RootDatum.rootLattice C) k ζ (-C.twoRho)) := by
  refine isPivotalElem_K_of_zpow_pairing_eq _ k ζ C.twoRho (-C.twoRho) (pairing_twoRho C hC)
    fun i => ?_
  rw [map_neg, pairing_twoRho C hC i, zpow_neg, inv_eq_iff_eq_inv, ← zpow_neg]
  have h4 : (4 : ℤ) * (C.d i : ℤ) = 2 * (C.d i : ℤ) + 2 * (C.d i : ℤ) := by ring
  have h := hζ i
  rw [h4, zpow_add] at h
  exact eq_inv_of_mul_eq_one_left h |>.trans (zpow_neg _ _).symm

end RestrictedUq

end QuantumGroup
