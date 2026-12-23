/-
Regular roots of large order of a point of the torus that an element of the Weyl group fixes.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.FundamentalWeights
import Canon.Lemmas.StatementNotions.CommutingPairs.RegularStabiliser
import Canon.Lemmas.StatementNotions.GenusOne.FixedFunctional
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Regular roots of a point of the torus

Let a reductive group and a root of unity `q` of order `ℓ` satisfy the standing assumption, and let
an element `w` of the Weyl group fix a point `c` of the torus.  In the coset of `w` by the
reflections in the roots with value `1` at `c` there is an element `v` that fixes a one-parameter
subgroup with `⟨α, f⟩ ≠ 0` for all these roots `α`, and for every large prime `p` it fixes a regular
point `c'` with `c' ^ p = c ^ ℓ` (`StatementNotions.GenusOne.exists_regular_root`).

A root that vanishes on all one-parameter subgroups that `v` fixes has at `c` a value different from
`1`, whose order divides that of `v`.  This order is prime to `ℓ`, so the value at `c ^ ℓ` is not
`1` either.  The other roots are moved away from `1` by a point of order `p`.
-/

open ChainFactorization QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum

namespace StatementNotions.GenusOne

/-- A function that an element of order `N` fixes is a multiple by any number prime to `N` of a
fixed function. -/
theorem exists_fixed_nsmul_eq {M D : Type*} [AddCommGroup M] [Module.Free ℤ M] [AddCommGroup D]
    {w : M ≃ₗ[ℤ] M} {N p : ℕ} (hN : w ^ N = 1) (hp : N.Coprime p)
    (hD : Function.Surjective fun z : D => p • z) {s : M →+ D} (hs : ∀ x, s (w x) = s x) :
    ∃ c : M →+ D, (∀ x, c (w x) = c x) ∧ p • c = s := by
  obtain ⟨c, hc⟩ := Module.projective_lifting_property (p • LinearMap.id : D →ₗ[ℤ] D)
    s.toIntLinearMap hD
  have hc (x : M) : p • c x = s x := LinearMap.congr_fun hc x
  have hw (k : ℕ) (x : M) : s ((w ^ k) x) = s x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, hs, ih]
  have hbez : (N : ℤ) * N.gcdA p + p * N.gcdB p = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hp.gcd_eq_one, Nat.cast_one]
  let a : M →+ D := AddMonoidHom.mk' (fun x => ∑ k ∈ Finset.range N, c ((w ^ k) x)) fun x y => by
    simp only [map_add, Finset.sum_add_distrib]
  have ha (x : M) : a (w x) = a x := by
    have h := (Finset.sum_range_succ' (fun j ↦ c ((w ^ j) x)) N).symm.trans
      (Finset.sum_range_succ _ N)
    rw [hN, pow_zero, add_left_inj] at h
    exact (Finset.sum_congr rfl fun k _ => by rw [pow_succ, LinearEquiv.mul_apply]).trans h
  refine ⟨N.gcdA p • a + N.gcdB p • s, fun x => ?_, AddMonoidHom.ext fun x => ?_⟩
  · simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, ha, hs]
  · have h : p • a x = N • s x := by
      change p • ∑ k ∈ Finset.range N, c ((w ^ k) x) = _
      rw [Finset.smul_sum, Finset.sum_congr rfl fun k _ => (hc _).trans (hw k x), Finset.sum_const,
        Finset.card_range]
    simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_add]
    rw [smul_comm, h, smul_comm p, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul,
      ← add_smul, mul_comm, mul_comm (N.gcdB p), hbez, one_smul]

/-- For a large prime `p` a root of unity of order `p` avoids finitely many equations. -/
theorem exists_pow_eq_one_forall_mul_zpow_ne_one {ι : Type*} [Finite ι] {f : ι → ℤ}
    (hf : ∀ i, f i ≠ 0) : ∃ B : ℕ, ∀ p, p.Prime → B < p → ∀ a : ι → ℂˣ,
      ∃ ζ : ℂˣ, ζ ^ p = 1 ∧ ∀ i, a i * ζ ^ f i ≠ 1 := by
  have := Fintype.ofFinite ι
  refine ⟨Fintype.card ι + ∑ i, (f i).natAbs, fun p hp hB a => ?_⟩
  have hζ := (Complex.isPrimitiveRoot_exp p hp.ne_zero).isUnit_unit hp.ne_zero
  set ζ := ((Complex.isPrimitiveRoot_exp p hp.ne_zero).isUnit hp.ne_zero).unit
  by_contra! h
  choose g hg using fun k : Fin p =>
    h (ζ ^ (k : ℕ)) (by rw [pow_right_comm, hζ.pow_eq_one, one_pow])
  obtain ⟨j, k, hjk, hgjk⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt g (by rw [Fintype.card_fin]; omega)
  have h1 : ζ ^ (((j : ℤ) - k) * f (g k)) = 1 := by
    have h2 := (hg j).trans (hg k).symm
    rw [hgjk, mul_right_inj] at h2
    rw [sub_mul, zpow_sub, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h2, mul_inv_cancel]
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd ((hζ.zpow_eq_one_iff_dvd _).1 h1) with h2 | h2
  · have := j.2
    have := k.2
    exact hjk (Fin.ext (by have := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; omega); omega))
  · have h3 := Finset.single_le_sum (f := fun i => (f i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (g k))
    have := Int.natAbs_dvd_natAbs.2 h2
    rw [Int.natAbs_natCast] at this
    have := Nat.le_of_dvd (Int.natAbs_pos.2 (hf _)) this
    omega

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {w : Λ ≃ₗ[ℤ] Λ}
  {c : Multiplicative Λ →* ℂˣ}

/-- The point of the torus with coordinate `τ` on a one-parameter subgroup. -/
def cocharacterPoint (f : Λ →+ ℤ) (τ : ℂˣ) : Multiplicative Λ →* ℂˣ :=
  (zpowersHom ℂˣ τ).comp (AddMonoidHom.toMultiplicative f)

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
theorem cocharacterPoint_ofAdd (f : Λ →+ ℤ) (τ : ℂˣ) (x : Λ) :
    cocharacterPoint f τ (.ofAdd x) = τ ^ f x := rfl

/-- Among the functions that an automorphism fixes there is one that vanishes on no root on which
another does not vanish. -/
theorem exists_fixed_function (G : ReductiveDatum I Λ) (v : Λ ≃ₗ[ℤ] Λ) :
    ∃ f : Λ →+ ℤ, (∀ x, f (v x) = f x) ∧ ∀ g : Λ →+ ℤ, (∀ x, g (v x) = g x) →
      ∀ β, f ((rootDatum G).root β) = 0 → g ((rootDatum G).root β) = 0 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  let V : AddSubgroup (Λ →+ ℤ) :=
    { carrier := {f | ∀ x, f (v x) = f x}
      zero_mem' := fun x => rfl
      add_mem' := fun hf hg x => congrArg₂ (· + ·) (hf x) (hg x)
      neg_mem' := fun hf x => congrArg Neg.neg (hf x) }
  obtain ⟨f, hf, hfT⟩ := exists_mem_forall_apply_ne_zero V
    (fun β : {β // ∃ f ∈ V, f ((rootDatum G).root β) ≠ 0} => (rootDatum G).root β) fun β => β.2
  exact ⟨f, hf, fun g hg β hβ => by_contra fun h => hfT ⟨β, g, hg, h⟩ hβ⟩

section Fixed

variable {v : Λ ≃ₗ[ℤ] Λ} {f : Λ →+ ℤ} (hf : ∀ x, f (v x) = f x)
  (hc : ∀ x, c (.ofAdd (v x)) = c (.ofAdd x))
  (hfc : ∀ β, f ((rootDatum G).root β) = 0 → c (.ofAdd ((rootDatum G).root β)) ≠ 1)

include hf hc hfc

/-- The order of an element of the Weyl group that fixes regular points divides a number prime to
the order of `q`. -/
theorem exists_pow_eq_one_of_fixed (hGq : SatisfiesRootOfUnityAssumption G q)
    (hv : v ∈ Subgroup.closure (Set.range (rootDatum G).reflection)) :
    ∃ N : ℕ, 0 < N ∧ N.Coprime (orderOf q) ∧ v ^ N = 1 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨N, hN0, hNℓ, hN⟩ := CommutingPairs.exists_coroot_eq_mul hGq
  obtain ⟨B, hB⟩ := exists_pow_eq_one_forall_mul_zpow_ne_one
    (f := fun β : {β // f ((rootDatum G).root β) ≠ 0} => f ((rootDatum G).root β)) fun β => β.2
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨τ, -, hτ⟩ := hB p hp hpB fun β => c (.ofAdd ((rootDatum G).root β))
  refine ⟨N, hN0, hNℓ, CommutingPairs.pow_eq_one_of_regular hN hv (y := c * cocharacterPoint f τ)
    (fun x => congrArg₂ (· * ·) (hc x) (congrArg (τ ^ ·) (hf x))) fun β => ?_⟩
  by_cases hβ : f ((rootDatum G).root β) = 0
  · rw [MonoidHom.mul_apply, cocharacterPoint_ofAdd, hβ, zpow_zero, mul_one]
    exact hfc β hβ
  · exact hτ ⟨β, hβ⟩

/-- An automorphism of finite order that fixes a point and regular points near it fixes regular
roots of this point. -/
theorem exists_fixed_regular_root {N : ℕ} (hN0 : 0 < N) (hvN : v ^ N = 1) :
    ∃ B : ℕ, ∀ p, p.Prime → B < p → ∃ c' : Multiplicative Λ →* ℂˣ,
      (∀ x, c' (.ofAdd (v x)) = c' (.ofAdd x)) ∧ (∀ x, c' x ^ p = c x) ∧
      ∀ β, c' (.ofAdd ((rootDatum G).root β)) ≠ 1 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨B, hB⟩ := exists_pow_eq_one_forall_mul_zpow_ne_one
    (f := fun β : {β // f ((rootDatum G).root β) ≠ 0} => f ((rootDatum G).root β)) fun β => β.2
  refine ⟨B + N, fun p hp hBp => ?_⟩
  have hNp : N.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2
    fun h => absurd (Nat.le_of_dvd hN0 h) (by omega)).symm
  obtain ⟨c₀, hc₀, hc₀p⟩ := exists_fixed_nsmul_eq (D := Additive ℂˣ) hvN hNp (fun z => by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul : ℂ) hp.pos
    have ha0 : a ≠ 0 := fun h => z.toMul.ne_zero (by rw [← ha, h, zero_pow hp.ne_zero])
    exact ⟨.ofMul (Units.mk0 a ha0), congrArg Additive.ofMul (Units.ext ha)⟩)
    (s := MonoidHom.toAdditiveRight c) fun x => congrArg Additive.ofMul (hc x)
  obtain ⟨ζ, hζp, hζ⟩ := hB p hp (by omega) fun β => (c₀ ((rootDatum G).root β)).toMul
  have hc₀p' (x : Λ) : (c₀ x).toMul ^ p = c (.ofAdd x) :=
    congrArg Additive.toMul (DFunLike.congr_fun hc₀p x)
  refine ⟨AddMonoidHom.toMultiplicativeLeft c₀ * cocharacterPoint f ζ,
    fun x => congrArg₂ (· * ·) (congrArg Additive.toMul (hc₀ x)) (congrArg (ζ ^ ·) (hf x)),
    fun x => ?_, fun β hβ => ?_⟩
  · refine (mul_pow _ _ _).trans ((congrArg₂ (· * ·) (hc₀p' x.toAdd) ?_).trans (mul_one _))
    change (ζ ^ f x.toAdd) ^ p = 1
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hζp, one_zpow]
  · by_cases h : f ((rootDatum G).root β) = 0
    · refine hfc β h ?_
      have h1 : (c₀ ((rootDatum G).root β)).toMul = 1 := by
        rw [MonoidHom.mul_apply, cocharacterPoint_ofAdd, h, zpow_zero, mul_one] at hβ
        exact hβ
      rw [← hc₀p', h1, one_pow]
    · exact hζ ⟨β, h⟩ hβ

end Fixed

/-- **Regular roots of a point of the torus.** An element `u w` of the coset of `w` by the
reflections in the roots with value `1` at `c` fixes a one-parameter subgroup that does not vanish
on these roots, and for every large prime `p` a regular point `c'` with `c' ^ p = c ^ ℓ`. -/
theorem exists_regular_root (hGq : SatisfiesRootOfUnityAssumption G q)
    (hw : w ∈ Subgroup.closure (Set.range (rootDatum G).reflection))
    (hc : ∀ x, c (.ofAdd (w x)) = c (.ofAdd x)) :
    ∃ u ∈ Subgroup.closure
        ((rootDatum G).reflection '' {β | c (.ofAdd ((rootDatum G).root β)) = 1}),
      (∃ f : Λ →+ ℤ, (∀ x, f (u (w x)) = f x) ∧
        ∀ β, c (.ofAdd ((rootDatum G).root β)) = 1 → f ((rootDatum G).root β) ≠ 0) ∧
      ∃ B : ℕ, ∀ p, p.Prime → B < p → ∃ c' : Multiplicative Λ →* ℂˣ,
        (∀ x, c' (.ofAdd (u (w x))) = c' (.ofAdd x)) ∧ (∀ x, c' x ^ p = c x ^ orderOf q) ∧
        ∀ β, c' (.ofAdd ((rootDatum G).root β)) ≠ 1 := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨u, hu, huS⟩ := exists_mul_forall_exists_fixed hw
    {β | c (.ofAdd ((rootDatum G).root β)) = 1}
  refine ⟨u, hu, ?_⟩
  have hcβ {β} (hβ : c (.ofAdd ((rootDatum G).root β)) = 1) (x : Λ) :
      c (.ofAdd ((rootDatum G).reflection β x)) = c (.ofAdd x) := by
    rw [RootPairing.reflection_apply, ofAdd_sub, ofAdd_zsmul, map_div, map_zpow, hβ, one_zpow,
      div_one]
  have hcu (x : Λ) : c (.ofAdd (u x)) = c (.ofAdd x) := by
    clear huS
    induction hu using Subgroup.closure_induction'' generalizing x with
    | mem u hu =>
      obtain ⟨β, hβ, rfl⟩ := hu
      exact hcβ hβ x
    | one => rfl
    | mul u v _ _ hu hv => exact (hu _).trans (hv x)
    | inv_mem u hu =>
      obtain ⟨β, hβ, rfl⟩ := hu
      exact hcβ hβ x
  have huw : u * w ∈ Subgroup.closure (Set.range (rootDatum G).reflection) :=
    mul_mem (Subgroup.closure_mono (Set.image_subset_range _ _) hu) hw
  set v := u * w
  have hcv (x : Λ) : c (.ofAdd (v x)) = c (.ofAdd x) := (hcu _).trans (hc x)
  obtain ⟨f, hf, hfV⟩ := exists_fixed_function G v
  have hS (β) (hβ : f ((rootDatum G).root β) = 0) : c (.ofAdd ((rootDatum G).root β)) ≠ 1 :=
    fun h => by
      obtain ⟨g, hg, hgβ⟩ := huS β h
      exact hgβ (hfV g hg β hβ)
  obtain ⟨N, hN0, hNℓ, hvN⟩ := exists_pow_eq_one_of_fixed hf hcv hS hGq huw
  -- so the value of the point at the other roots has an order prime to `ℓ`
  have hS' (β) (hβ : f ((rootDatum G).root β) = 0) :
      c (.ofAdd ((rootDatum G).root β)) ^ orderOf q ≠ 1 := by
    have h0 : ∑ k ∈ Finset.range N, (v ^ k) ((rootDatum G).root β) = 0 := by
      refine (Module.forall_dual_apply_eq_zero_iff ℤ _).1 fun g => ?_
      let g' : Λ →+ ℤ := AddMonoidHom.mk' (fun x => ∑ k ∈ Finset.range N, g ((v ^ k) x))
        fun x y => by simp only [map_add, Finset.sum_add_distrib]
      have hg' (x : Λ) : g' (v x) = g' x := by
        have h := (Finset.sum_range_succ' (fun j ↦ g ((v ^ j) x)) N).symm.trans
          (Finset.sum_range_succ _ N)
        rw [hvN, pow_zero, add_left_inj] at h
        exact (Finset.sum_congr rfl fun k _ => by rw [pow_succ]; rfl).trans h
      exact (map_sum g _ _).trans (hfV g' hg' β hβ)
    have h1 : c (.ofAdd ((rootDatum G).root β)) ^ N = 1 := by
      have h2 (k : ℕ) : c (.ofAdd ((v ^ k) ((rootDatum G).root β))) =
          c (.ofAdd ((rootDatum G).root β)) := by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, hcv, ih]
      have h3 := congrArg (fun x => c (.ofAdd x)) h0
      simpa [ofAdd_sum, map_prod, h2] using h3
    exact fun h => hS β hβ ((pow_one _).symm.trans (hNℓ.gcd_eq_one ▸ pow_gcd_eq_one.2 ⟨h1, h⟩))
  exact ⟨⟨f, hf, fun β hβ h => hS β h hβ⟩, exists_fixed_regular_root (c := c ^ orderOf q) hf
    (fun x => congrArg (· ^ orderOf q) (hcv x)) hS' hN0 hvN⟩

end StatementNotions.GenusOne
