import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.CasimirSeparation
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.PrefixTwist
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Depth
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Parameter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Specialise
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.TensorBaseChange

/-!
# The highest weight of the first factor of the sectors

Off the rational multiples of `π i` the exponentials of Casimir values separate weights whose
Casimir values differ. The singular vectors of the extension of `L ⊗ Z^{⊗j}` have weights `l + ν`
with `ν` among the weights of the family, and every highest weight above some bound is deep and
big for the extensions.

## Main results

* `Canon.injOn_exp_casimirValue`
* `Canon.WeightRepresentation.mem_of_singular_baseChange_ne_bot`
* `Canon.WeightRepresentation.exists_isDeep_isBig_baseChange`
-/

noncomputable section

open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I}

/-- Where the differences of the Casimir values separate the differences of weights, their
exponentials separate the weights. -/
theorem injOn_exp_casimirValue [Fintype I] {ℏ : ℂ} (hℏ : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r)
    {l : I → ℤ} {S : Finset (I → ℤ)}
    (hsep : ∀ μ ∈ S, ∀ μ' ∈ S, ∀ ν ∈ S, ∀ ν' ∈ S,
      D.casimirValue (l + μ) - D.casimirValue (l + μ') =
        D.casimirValue (l + ν) - D.casimirValue (l + ν') → μ - μ' = ν - ν') (a b : ℚ) :
    Set.InjOn (fun ν => Complex.exp (ℏ / 2 * ((D.casimirValue (l + ν) - a - b : ℚ) : ℂ))) S :=
  fun μ hμ μ' hμ' h => by
    have h' := FiniteType.KZ.exp_mul_ratCast_injective (ℏ := ℏ / 2)
      (fun r e => hℏ (2 * r) (by push_cast; linear_combination 2 * e)) h
    exact sub_eq_zero.1 ((hsep μ hμ μ' hμ' μ hμ μ hμ
      (by linear_combination h')).trans (sub_self μ))

namespace WeightRepresentation

variable {A : Type u} [CommRing A] {q : Aˣ} (T : Type u) [Field T] [Algebra A T]

/-- The weights of the tensor powers of an extension are weights of the family's. -/
theorem tensorPower_baseChange_weightSpace_eq_bot {Z : WeightRepresentation D.weightLattice q}
    {j : ℕ} {ν : I → ℤ} (h : (Z.tensorPower j).weightSpace ν = ⊥) :
    ((Z.baseChange T).tensorPower j).weightSpace ν = ⊥ :=
  eq_bot_iff.2 fun x hx => (Submodule.mem_bot T).2 (by
    have h' := (baseChangePower T Z j).inv.map_mem ν x hx
    have e := (Z.tensorPower j).mem_of_mem_baseChangeWeightSpace T (N := ⊥) LinearMap.id
      (fun v hv => by
        rw [h, Submodule.mem_bot] at hv
        simp [hv]) h'
    rw [LinearMap.id_apply, Submodule.mem_bot] at e
    have := LinearMap.congr_fun (congrArg Hom.toLinearMap (baseChangePower T Z j).inv_hom_id) x
    simp only [comp_toLinearMap, LinearMap.comp_apply, e, map_zero] at this
    exact this.symm)

/-- The weight, relative to that of the simple first factor, of a singular vector of the
extension is a weight of the family. -/
theorem mem_of_singular_baseChange_ne_bot (hD : D.IsFiniteType)
    {L : WeightRepresentation D.weightLattice (baseParameter T q)} {l : I → ℤ} {v : L.space}
    {φ : L.space →ₗ[T] T} (hL : IsHighest L l v φ) {Z : WeightRepresentation D.weightLattice q}
    {j : ℕ} {s : Finset (I → ℤ)} (hs : ∀ μ ∉ s, (Z.tensorPower j).weightSpace μ = ⊥)
    (hbig : IsBig ((Z.baseChange T).tensorPower j) l) {ν : I → ℤ}
    (hν : singular (L.tensor ((Z.baseChange T).tensorPower j)) (l + ν) ≠ ⊥) : ν ∈ s :=
  by_contra fun h => hν <| eq_bot_iff.2 fun x hx => (Submodule.mem_bot T).2 (by
    let e := hL.singularEquiv hD hbig ν
    have h0 : e ⟨x, hx⟩ = 0 := Subtype.ext ((Submodule.mem_bot T).1
      (tensorPower_baseChange_weightSpace_eq_bot T (hs ν h) ▸ (e ⟨x, hx⟩).2))
    exact congrArg Subtype.val (e.map_eq_zero_iff.1 h0))

/-- Above some bound a weight is deep for `n` extended factors, also after adding a weight of
fewer factors, and big for the extensions of `n` factors to two fields. -/
theorem exists_isDeep_isBig_baseChange (hD : D.IsFiniteType) (K : Type u) [Field K] [Algebra A K]
    (Z : WeightRepresentation D.weightLattice q) (n : ℕ) :
    ∃ N : ℤ, ∀ l : I → ℤ, (∀ i, N ≤ l i) →
      (Z.baseChange T).IsDeep (n + 1) l ∧
      (∀ j ≤ n, ∀ ν, ((Z.baseChange T).tensorPower j).weightSpace ν ≠ ⊥ →
        (Z.baseChange T).IsDeep (n + 1) (l + ν)) ∧
      (∀ j ≤ n, IsBig ((Z.baseChange T).tensorPower j) l) ∧
      IsBig ((Z.tensorPower n).baseChange T) l ∧ IsBig ((Z.tensorPower n).baseChange K) l := by
  obtain ⟨N₁, hN₁⟩ := exists_isDeep_shift hD (Z.baseChange T) (n + 1)
  obtain ⟨N₂, -, hN₂⟩ := exists_isBig hD ((Z.tensorPower n).baseChange T)
  obtain ⟨N₃, -, hN₃⟩ := exists_isBig hD ((Z.tensorPower n).baseChange K)
  refine ⟨max N₁ (max N₂ N₃), fun l hl => ?_⟩
  obtain ⟨h₁, h₂⟩ := hN₁ l fun i => (le_max_left _ _).trans (hl i)
  exact ⟨h₁, fun j hj => h₂ j (hj.trans n.le_succ),
    fun j hj => (h₁.step j (Nat.lt_succ_of_le hj)).isBig_fst,
    hN₂ l fun i => ((le_max_left _ _).trans (le_max_right _ _)).trans (hl i),
    hN₃ l fun i => ((le_max_right _ _).trans (le_max_right _ _)).trans (hl i)⟩

end WeightRepresentation

end Canon
