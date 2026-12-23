/-
The value at 1 of a family of representations that is polynomial in a rank parameter.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Interval.Set.Infinite

/-!
# Limits of representations in the rank

A family of representations `Φ_n` on spaces `V_n`, projections `ι_n` of a space `M`, and scalars
`U_n` are given.  If on the generators `Φ_n(g)` is a Laurent polynomial in `U_n` whose value at
`U = 1` is an operator on `M`, then these operators give a representation of the algebra that the
generators generate, because a Laurent polynomial with infinitely many zeros is zero.

## Main definitions

* `SkeinStructure.Deformation.HasRankLimit Φ ι U a T`: `T` is the value at `U = 1` of `Φ_n(a)`.

## Main results

* `SkeinStructure.Deformation.HasRankLimit.unique_zero`: the limit of a vanishing element.
* `SkeinStructure.Deformation.exists_algHom_adjoin_of_rankLimit`: the representation.
-/

noncomputable section

namespace SkeinStructure.Deformation

variable {K A M : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module K M]
  {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]

/-- The operator `T` is the value at `U = 1` of the Laurent polynomial in `U_n` by which `Φ_n(a)`
acts on the projections of `M`. -/
def HasRankLimit (Φ : ∀ n, A →ₐ[K] Module.End K (V n)) (ι : ∀ n, M →ₗ[K] V n) (U : ℕ → Kˣ)
    (a : A) (T : Module.End K M) : Prop :=
  ∀ f : M, ∃ p : ℤ →₀ M,
    (∀ n, Φ n a (ι n f) = p.sum fun j m => ((U n ^ j : Kˣ) : K) • ι n m) ∧
      p.sum (fun _ m => m) = T f

variable {Φ : ∀ n, A →ₐ[K] Module.End K (V n)} {ι : ∀ n, M →ₗ[K] V n} {U : ℕ → Kˣ}

namespace HasRankLimit

variable {a b : A} {S T : Module.End K M}

/-- Scalars have themselves as limits. -/
theorem of_scalar (c : K) :
    HasRankLimit Φ ι U (algebraMap K A c) (algebraMap K (Module.End K M) c) :=
  fun f => ⟨Finsupp.single 0 (c • f), fun n => by
    simp [AlgHom.commutes, Finsupp.sum_single_index],
    by simp [Finsupp.sum_single_index]⟩

/-- Limits of sums. -/
theorem add (ha : HasRankLimit Φ ι U a S) (hb : HasRankLimit Φ ι U b T) :
    HasRankLimit Φ ι U (a + b) (S + T) := fun f => by
  obtain ⟨p, hp, hp'⟩ := ha f
  obtain ⟨p', hq, hq'⟩ := hb f
  refine ⟨p + p', fun n => ?_, ?_⟩
  · rw [map_add, LinearMap.add_apply, hp n, hq n,
      Finsupp.sum_add_index' (by simp) (by simp [smul_add])]
  · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hp', hq', LinearMap.add_apply]

/-- Limits of products. -/
theorem mul (ha : HasRankLimit Φ ι U a S) (hb : HasRankLimit Φ ι U b T) :
    HasRankLimit Φ ι U (a * b) (S * T) := fun f => by
  choose p hp hp' using ha
  obtain ⟨p', hq, hq'⟩ := hb f
  refine ⟨p'.sum fun j m => (p m).mapDomain (· + j), fun n => ?_, ?_⟩
  · rw [map_mul, Module.End.mul_apply, hq n, map_finsuppSum,
      Finsupp.sum_sum_index (by simp) (by simp [smul_add])]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [map_smul, hp (p' j) n, Finsupp.sum_mapDomain_index (by simp) (by simp [smul_add]),
      Finsupp.smul_sum]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [smul_smul, ← Units.val_mul, ← zpow_add, add_comm]
  · rw [Finsupp.sum_sum_index (fun _ => rfl) (fun _ _ _ => rfl), Module.End.mul_apply, ← hq',
      map_finsuppSum]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), hp']

/-- The limit of an element that acts by zero is zero, when the projections are jointly faithful
and the scalars take infinitely many values. -/
theorem unique_zero (hmono : ∀ n n', n ≤ n' → ∀ f, ι n' f = 0 → ι n f = 0)
    (hinj : ∀ f, (∀ n, ι n f = 0) → f = 0) (hU : Function.Injective U)
    (h : HasRankLimit Φ ι U a T) (ha : ∀ n, Φ n a = 0) : T = 0 := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨p, hp, hp'⟩ := h f
  rw [← hp', LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun j hj => hinj _ fun n => ?_
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i ∈ p.support, 0 ≤ i + (B : ℤ) :=
    ⟨p.support.sup Int.natAbs, fun i hi => by
      have := Finset.le_sup (f := Int.natAbs) hi
      omega⟩
  set Q : Polynomial K :=
    ∑ i ∈ p.support, Polynomial.C (φ (ι n (p i))) * Polynomial.X ^ (i + (B : ℤ)).toNat with hQ
  have hroot : ∀ n', n ≤ n' → Q.IsRoot (U n' : K) := fun n' hn => by
    have h0 : ι n' (p.sum fun i m => ((U n' ^ i : Kˣ) : K) • m) = 0 := by
      rw [map_finsuppSum]
      simpa only [map_smul, ha n', LinearMap.zero_apply] using (hp n').symm
    have h1 := congrArg φ (hmono n n' hn _ h0)
    simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul, map_zero] at h1
    have h2 := congrArg (((U n' ^ (B : ℤ) : Kˣ) : K) * ·) h1
    simp only [Finset.mul_sum, mul_zero] at h2
    simp only [Polynomial.IsRoot, hQ, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
      Int.toNat_of_nonneg (hB i hi), add_comm, mul_comm]
  have hQ0 : Q = 0 := Q.eq_zero_of_infinite_isRoot (Set.Infinite.mono
    (s := (fun n' => (U n' : K)) '' Set.Ici n) (Set.image_subset_iff.2 hroot)
    ((Set.Ici_infinite n).image fun x _ y _ e => hU (Units.ext e)))
  have hc := congrArg (fun P : Polynomial K => P.coeff (j + (B : ℤ)).toNat) hQ0
  simp only [hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
  rwa [Finset.sum_eq_single j (fun i hi hne => if_neg fun e => hne (by
    have := hB i hi
    have := hB j hj
    omega)) (fun h => absurd hj h), if_pos rfl] at hc

end HasRankLimit

/-- **The limit representation** of the algebra generated by elements with limits. -/
theorem exists_algHom_adjoin_of_rankLimit {G : Type*} (g : G → A) (op : G → Module.End K M)
    (hop : ∀ x, HasRankLimit Φ ι U (g x) (op x))
    (hmono : ∀ n n', n ≤ n' → ∀ f, ι n' f = 0 → ι n f = 0)
    (hinj : ∀ f, (∀ n, ι n f = 0) → f = 0) (hU : Function.Injective U) :
    ∃ ρ : Algebra.adjoin K (Set.range g) →ₐ[K] Module.End K M,
      ∀ x, ρ ⟨g x, Algebra.subset_adjoin (Set.mem_range_self x)⟩ = op x := by
  set π : FreeAlgebra K G →ₐ[K] A := FreeAlgebra.lift K g
  set τ : FreeAlgebra K G →ₐ[K] Module.End K M := FreeAlgebra.lift K op
  have hlim : ∀ w, HasRankLimit Φ ι U (π w) (τ w) := fun w => by
    induction w using FreeAlgebra.induction with
    | grade0 c => simpa using HasRankLimit.of_scalar (Φ := Φ) (ι := ι) (U := U) c
    | grade1 x => simpa [π, τ] using hop x
    | mul a b ha hb => simpa using ha.mul hb
    | add a b ha hb => simpa using ha.add hb
  have hrange : Algebra.adjoin K (Set.range g) = π.range :=
    Algebra.adjoin_range_eq_range_freeAlgebra_lift K G g
  have hker : ∀ w w', π w = π w' → τ w = τ w' := fun w w' e => sub_eq_zero.1 <| by
    rw [← map_sub]
    refine (hlim (w - w')).unique_zero hmono hinj hU fun n => ?_
    rw [map_sub, e, sub_self, map_zero]
  have hsurj : ∀ a : Algebra.adjoin K (Set.range g), ∃ w, π w = a := fun a => by
    have ha : (a : A) ∈ π.range := hrange.le a.2
    exact ha
  choose w hw using hsurj
  refine ⟨{
    toFun := fun a => τ (w a)
    map_one' := (hker _ 1 (by rw [hw, map_one, OneMemClass.coe_one])).trans (map_one τ)
    map_mul' := fun a b =>
      (hker _ (w a * w b) (by rw [hw, map_mul, hw, hw, MulMemClass.coe_mul])).trans (map_mul τ _ _)
    map_zero' := (hker _ 0 (by rw [hw, map_zero, ZeroMemClass.coe_zero])).trans (map_zero τ)
    map_add' := fun a b =>
      (hker _ (w a + w b) (by rw [hw, map_add, hw, hw, AddMemClass.coe_add])).trans (map_add τ _ _)
    commutes' := fun c => (hker _ (algebraMap K _ c) (by
      rw [hw, AlgHom.commutes, Subalgebra.coe_algebraMap])).trans (τ.commutes c) }, fun x => ?_⟩
  exact (hker _ (FreeAlgebra.ι K x) (by rw [hw]; exact (FreeAlgebra.lift_ι_apply g x).symm)).trans
    (FreeAlgebra.lift_ι_apply op x)

end SkeinStructure.Deformation

end
