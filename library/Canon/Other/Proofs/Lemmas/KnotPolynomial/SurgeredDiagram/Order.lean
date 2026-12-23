import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderModule
import Canon.Other.Proofs.Lemmas.KnotPolynomial.RelationEquivalence

/-!
# Alexander modules through crossed homomorphisms

Let `φ` map a group onto the integers with the commutator subgroup as kernel, and `φ t = 1`. The
crossed homomorphisms that vanish at `t` are the linear maps out of the Alexander module at `t`,
so if they are given by their values on finitely many elements, subject to a square matrix, then
the module is presented by this matrix and its order is the determinant.

## Main definitions

* `Canon.IsAlexanderCrossedHom`

## Main results

* `Canon.fittingIdeal_alexanderModule_of_crossedHoms`
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon

variable {G : Type} [Group G]

/-- A crossed homomorphism to a module over the Laurent polynomials, on which an element of degree
`n` acts as `T ^ n`. -/
def IsAlexanderCrossedHom (φ : G →* Multiplicative ℤ) {Q : Type} [AddCommGroup Q]
    [Module ℤ[T;T⁻¹] Q] (F : G → Q) : Prop :=
  ∀ g h, F (g * h) = F g + (T (φ g).toAdd : ℤ[T;T⁻¹]) • F h

namespace IsAlexanderCrossedHom

variable {φ : G →* Multiplicative ℤ} {Q : Type} [AddCommGroup Q] [Module ℤ[T;T⁻¹] Q] {F F' : G → Q}

lemma apply_one (hF : IsAlexanderCrossedHom φ F) : F 1 = 0 := by
  simpa using hF 1 1

lemma sub (hF : IsAlexanderCrossedHom φ F) (hF' : IsAlexanderCrossedHom φ F') :
    IsAlexanderCrossedHom φ (F - F') := fun g h => by
  simp only [Pi.sub_apply, hF g h, hF' g h, smul_sub]
  abel

lemma map {Q' : Type} [AddCommGroup Q'] [Module ℤ[T;T⁻¹] Q'] (hF : IsAlexanderCrossedHom φ F)
    (L : Q →ₗ[ℤ[T;T⁻¹]] Q') : IsAlexanderCrossedHom φ (L ∘ F) := fun g h => by
  simp only [Function.comp_apply, hF g h, map_add, map_smul]

lemma apply_zpow (hF : IsAlexanderCrossedHom φ F) {t : G} (hFt : F t = 0) (n : ℤ) :
    F (t ^ n) = 0 := by
  induction n with
  | zero => rw [zpow_zero, hF.apply_one]
  | succ n ih => rw [zpow_add_one, hF, ih, hFt, smul_zero, add_zero]
  | pred n ih =>
    have h := hF (t ^ (-(n : ℤ) - 1)) t
    rwa [← zpow_add_one, sub_add_cancel, ih, hFt, smul_zero, add_zero, eq_comm] at h

lemma apply_conj (hF : IsAlexanderCrossedHom φ F) {t : G} (ht : φ t = Multiplicative.ofAdd 1)
    (hFt : F t = 0) (n : ℤ) (c : G) :
    F (t ^ n * c * (t ^ n)⁻¹) = (T n : ℤ[T;T⁻¹]) • F c := by
  rw [← zpow_neg, hF, hF.apply_zpow hFt, smul_zero, add_zero, hF, hF.apply_zpow hFt,
    zero_add, map_zpow, ht, ← ofAdd_zsmul, toAdd_ofAdd, smul_eq_mul, mul_one]

/-- On the Alexander module a crossed homomorphism that vanishes at `t` is linear. -/
lemma exists_linearMap (hF : IsAlexanderCrossedHom φ F) {t : G}
    (hker : φ.ker = commutator G) (ht : φ t = Multiplicative.ofAdd 1) (hFt : F t = 0) :
    ∃ Ψ : AlexanderModule t →ₗ[ℤ[T;T⁻¹]] Q, ∀ c, Ψ (AlexanderModule.mk t c) = F c := by
  have hdeg : ∀ c : commutator G, φ c = 1 := fun c =>
    MonoidHom.mem_ker.1 (show (c : G) ∈ φ.ker by rw [hker]; exact c.2)
  let g : commutator G →* Multiplicative Q :=
    { toFun := fun c => Multiplicative.ofAdd (F c)
      map_one' := congrArg Multiplicative.ofAdd hF.apply_one
      map_mul' := fun c d => congrArg Multiplicative.ofAdd (by
        rw [Subgroup.coe_mul, hF, hdeg c, toAdd_one, LaurentPolynomial.T_zero, one_smul]
        rfl) }
  let Ψ : AlexanderModule t →+ Q :=
    (MonoidHom.toAdditiveLeft (Abelianization.lift g) :
      Additive (Abelianization ↥(commutator _)) →+ Q)
  have hΨ : ∀ c, Ψ (AlexanderModule.mk t c) = F c := fun c => rfl
  refine ⟨{ Ψ with map_smul' := fun r => ?_ }, hΨ⟩
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    intro x
    show Ψ ((p + q) • x) = (p + q) • Ψ x
    rw [add_smul, map_add, add_smul]
    exact congrArg₂ (· + ·) (hp x) (hq x)
  | C_mul_T n a =>
    intro x
    obtain ⟨c, rfl⟩ := AlexanderModule.mk_surjective t x
    show Ψ ((LaurentPolynomial.C a * T n : ℤ[T;T⁻¹]) • AlexanderModule.mk t c) =
      (LaurentPolynomial.C a * T n : ℤ[T;T⁻¹]) • Ψ (AlexanderModule.mk t c)
    rw [mul_smul, mul_smul, eq_intCast LaurentPolynomial.C a, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul, map_zsmul, AlexanderModule.T_smul_mk, hΨ, hΨ]
    exact congrArg (a • ·) (hF.apply_conj ht hFt n (c : G))

end IsAlexanderCrossedHom

/-- The universal crossed homomorphism to the Alexander module: it vanishes at `t` and is the
class on the commutator subgroup. -/
lemma exists_universalCrossedHom {φ : G →* Multiplicative ℤ} (hker : φ.ker = commutator G) {t : G}
    (ht : φ t = Multiplicative.ofAdd 1) :
    ∃ F : G → AlexanderModule t, IsAlexanderCrossedHom φ F ∧ F t = 0 ∧
      ∀ c : commutator G, F c = AlexanderModule.mk t c := by
  have hdeg : ∀ n : ℤ, (φ (t ^ n)).toAdd = n := fun n => by
    rw [map_zpow, ht, ← ofAdd_zsmul, toAdd_ofAdd, smul_eq_mul, mul_one]
  have hmem : ∀ g : G, g * (t ^ (φ g).toAdd)⁻¹ ∈ commutator G := fun g => by
    rw [← hker, MonoidHom.mem_ker]
    exact Multiplicative.toAdd.injective (by simp [hdeg, -map_zpow])
  refine ⟨fun g => AlexanderModule.mk t ⟨_, hmem g⟩, fun g h => ?_, ?_, fun c => ?_⟩
  · dsimp only
    rw [AlexanderModule.T_smul_mk, ← AlexanderModule.mk_mul]
    refine congrArg (AlexanderModule.mk t) (Subtype.ext ?_)
    show g * h * (t ^ (φ (g * h)).toAdd)⁻¹ = g * (t ^ (φ g).toAdd)⁻¹ *
      (t ^ (φ g).toAdd * (h * (t ^ (φ h).toAdd)⁻¹) * (t ^ (φ g).toAdd)⁻¹)
    rw [map_mul, toAdd_mul, zpow_add]
    group
  · convert AlexanderModule.mk_one t
    rw [ht, toAdd_ofAdd, zpow_one, mul_inv_cancel]
    rfl
  · refine congrArg (AlexanderModule.mk t) (Subtype.ext ?_)
    show (c : G) * (t ^ (φ (c : G)).toAdd)⁻¹ = c
    rw [MonoidHom.mem_ker.1 (show (c : G) ∈ φ.ker by rw [hker]; exact c.2), toAdd_one, zpow_zero,
      inv_one, mul_one]

/-- If the crossed homomorphisms that vanish at `t` are given by their values on the `y j`, which
are any solutions of a square matrix of relations, then the Fitting ideal of the Alexander module
at `t` is generated by the determinant of the matrix. -/
theorem fittingIdeal_alexanderModule_of_crossedHoms {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : G →* Multiplicative ℤ) (hker : φ.ker = commutator G) {t : G}
    (ht : φ t = Multiplicative.ofAdd 1) (y : ι → G) (A : Matrix ι ι ℤ[T;T⁻¹])
    (hrel : ∀ (Q : Type) [AddCommGroup Q] [Module ℤ[T;T⁻¹] Q] (F : G → Q),
      IsAlexanderCrossedHom φ F → F t = 0 → ∀ i, ∑ j, A i j • F (y j) = 0)
    (hunique : ∀ (Q : Type) [AddCommGroup Q] [Module ℤ[T;T⁻¹] Q] (F : G → Q),
      IsAlexanderCrossedHom φ F → F t = 0 → (∀ j, F (y j) = 0) → F = 0)
    (hext : ∀ (Q : Type) [AddCommGroup Q] [Module ℤ[T;T⁻¹] Q] (X : ι → Q),
      (∀ i, ∑ j, A i j • X j = 0) →
        ∃ F : G → Q, IsAlexanderCrossedHom φ F ∧ F t = 0 ∧ ∀ j, F (y j) = X j) :
    fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t) = Ideal.span {A.det} := by
  obtain ⟨F₀, hF₀, hF₀t, hF₀c⟩ := exists_universalCrossedHom hker ht
  set x : ι → AlexanderModule t := fun j => F₀ (y j) with hx
  set S := Submodule.span ℤ[T;T⁻¹] (Set.range A) with hS
  let e : ι → (ι → ℤ[T;T⁻¹]) ⧸ S := fun j => S.mkQ (Pi.single j 1)
  have he : ∀ c : ι → ℤ[T;T⁻¹], ∑ j, c j • e j = S.mkQ c := fun c => by
    simp only [e, ← map_smul, ← map_sum]
    exact congrArg _ (pi_eq_sum_univ' c).symm
  obtain ⟨F, hF, hFt, hFy⟩ := hext _ e fun i => by
    rw [he]; exact (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨Ψ, hΨ⟩ := hF.exists_linearMap hker ht hFt
  let Φ : ((ι → ℤ[T;T⁻¹]) ⧸ S) →ₗ[ℤ[T;T⁻¹]] AlexanderModule t :=
    S.liftQ (Fintype.linearCombination ℤ[T;T⁻¹] x) (Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Fintype.linearCombination_apply]
      exact hrel _ F₀ hF₀ hF₀t i))
  have hΦe : ∀ j, Φ (e j) = x j := fun j => by
    simp [Φ, e, Fintype.linearCombination_apply_single]
  have hfull : ∀ g, Φ (F g) = F₀ g := fun g => by
    have h0 := hunique _ (Φ ∘ F - F₀) ((hF.map Φ).sub hF₀)
      (by simp [hFt, hF₀t]) fun j => by simp [hFy, hΦe, hx]
    simpa [sub_eq_zero] using congrFun h0 g
  have hΨx : ∀ j, Ψ (x j) = e j := fun j => by
    have hmem : y j * (t ^ (φ (y j)).toAdd)⁻¹ ∈ commutator G := by
      rw [← hker, MonoidHom.mem_ker]
      exact Multiplicative.toAdd.injective (by simp [map_mul, map_inv, ht, ← ofAdd_zsmul])
    have hc : x j = AlexanderModule.mk t ⟨_, hmem⟩ := by
      rw [← hF₀c ⟨_, hmem⟩]
      show F₀ (y j) = F₀ (y j * (t ^ (φ (y j)).toAdd)⁻¹)
      rw [← zpow_neg, hF₀, hF₀.apply_zpow hF₀t, smul_zero, add_zero]
    rw [hc, hΨ, ← hFy j]
    show F (y j * (t ^ (φ (y j)).toAdd)⁻¹) = F (y j)
    rw [← zpow_neg, hF, hF.apply_zpow hFt, smul_zero, add_zero]
  have hleft : ∀ z, Ψ (Φ z) = z := fun z => by
    obtain ⟨c, rfl⟩ := S.mkQ_surjective z
    simp only [← he c, map_sum, map_smul, hΦe, hΨx]
  have hright : ∀ z, Φ (Ψ z) = z := fun z => by
    obtain ⟨c, rfl⟩ := AlexanderModule.mk_surjective t z
    rw [hΨ, hfull, hF₀c]
  let eN := Fintype.equivFin ι
  have hspan : Submodule.span ℤ[T;T⁻¹] (Set.range (x ∘ eN.symm)) = ⊤ := eq_top_iff.2 fun z _ => by
    rw [eN.symm.surjective.range_comp]
    obtain ⟨c, hc⟩ := S.mkQ_surjective (Ψ z)
    refine (Submodule.mem_span_range_iff_exists_fun ℤ[T;T⁻¹]).2 ⟨c, ?_⟩
    have := congrArg Φ hc
    rw [hright, ← he, map_sum] at this
    simpa only [map_smul, hΦe] using this
  rw [fittingIdeal_eq_relationDetIdeal _ hspan, relationDetIdeal_comp,
    relationDetIdeal_eq_span_det A fun c => ?_]
  have h := ((Function.LeftInverse.injective hleft).eq_iff' (map_zero Φ) (a := ∑ i, c i • e i))
  rw [map_sum] at h
  simp only [map_smul, hΦe] at h
  exact h.trans (by rw [he]; exact Submodule.Quotient.mk_eq_zero S)

end Canon

end
