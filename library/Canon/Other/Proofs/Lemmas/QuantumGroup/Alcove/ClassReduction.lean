import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleAlcoveNegligible
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Existence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Tensor
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTensor

/-!
# Classes of Weyl modules modulo negligible modules

A function of the finite-dimensional modules of type one that is additive on short exact sequences
takes on a module with a Weyl filtration the sum of its values at the layers. The tilting module
of a weight has its highest weight among the layers and the others below. So, if the function
vanishes at negligible modules, its value at every Weyl module is a fixed combination of its
values at the Weyl modules of the fundamental alcove.

## Main results

* `Canon.LusztigSpecialisation.exists_layers`
* `Canon.LusztigSpecialisation.exists_alcoveCoefficients`
-/

noncomputable section

namespace Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ : kˣ}

variable (D ζ) in
/-- The Weyl module in finite type as an object. -/
def weylFinDimModule (hD : D.IsFiniteType) (n : I → ℕ) :
    FinDimModule k (LusztigSpecialisation D ζ) :=
  haveI := finite_weylModule_of_isFiniteType (k := k) (ζ := ζ) hD n
  FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ n)

omit [Fintype I] in
/-- The layers of a Weyl filtration: they carry all weights, their highest weights are weights of
the module, and the values of a function additive on short exact sequences add up over them. -/
theorem exists_layers (hD : D.IsFiniteType) {X : FinDimModule k (LusztigSpecialisation D ζ)}
    (hX : IsTypeOne D ζ X) (hW : HasWeylFiltration D ζ X) :
    ∃ L : List (I → ℕ),
      (∀ μ, weightSpace D ζ X μ ≠ ⊥ →
        ∃ ν ∈ L, weightSpace D ζ (WeylModule D ζ ν) μ ≠ ⊥) ∧
      (∀ ν ∈ L, weightSpace D ζ X (fun i => (ν i : ℤ)) ≠ ⊥) ∧
      ∀ {M : Type} [AddCommGroup M] (Φ : FinDimModule k (LusztigSpecialisation D ζ) → M),
        (∀ (A B C : FinDimModule k (LusztigSpecialisation D ζ))
          (f : A →ₗ[LusztigSpecialisation D ζ] B) (g : B →ₗ[LusztigSpecialisation D ζ] C),
          IsTypeOne D ζ B → Function.Injective f → Function.Surjective g →
            Function.Exact f g → Φ B = Φ A + Φ C) →
        Φ X = (L.map fun ν => Φ (weylFinDimModule D ζ hD ν)).sum := by
  revert hX
  refine induction_weylFiltration_of (finite_weylModule_of_isFiniteType hD)
    (P := fun X => IsTypeOne D ζ X → ∃ L : List (I → ℕ),
      (∀ μ, weightSpace D ζ X μ ≠ ⊥ →
        ∃ ν ∈ L, weightSpace D ζ (WeylModule D ζ ν) μ ≠ ⊥) ∧
      (∀ ν ∈ L, weightSpace D ζ X (fun i => (ν i : ℤ)) ≠ ⊥) ∧
      ∀ {M : Type} [AddCommGroup M] (Φ : FinDimModule k (LusztigSpecialisation D ζ) → M),
        (∀ (A B C : FinDimModule k (LusztigSpecialisation D ζ))
          (f : A →ₗ[LusztigSpecialisation D ζ] B) (g : B →ₗ[LusztigSpecialisation D ζ] C),
          IsTypeOne D ζ B → Function.Injective f → Function.Surjective g →
            Function.Exact f g → Φ B = Φ A + Φ C) →
        Φ X = (L.map fun ν => Φ (weylFinDimModule D ζ hD ν)).sum)
    (fun X _ hX => ⟨[], fun μ hμ => absurd (Subsingleton.elim _ _) hμ, by simp, ?_⟩)
    (fun A B C f g hf hg hfg hA hC hB => ?_) (fun n hn => ⟨[n], fun μ hμ => ⟨n, by simp, hμ⟩,
      ?_, fun Φ _ => by simp [weylFinDimModule]⟩) hW
  · intro M _ Φ hΦ
    have h := hΦ X X X LinearMap.id LinearMap.id hX Function.injective_id Function.surjective_id
      fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => Subsingleton.elim _ _⟩
    simpa using h
  · obtain ⟨L, hL₁, hL₂, hLΦ⟩ := hA ((hB.submodule (LinearMap.range f)).of_surjective
      (f := (LinearEquiv.ofInjective f hf).symm.toLinearMap)
      (LinearEquiv.ofInjective f hf).symm.surjective)
    obtain ⟨L', hL'₁, hL'₂, hL'Φ⟩ := hC (hB.of_surjective hg)
    refine ⟨L ++ L', fun μ hμ => ?_, fun ν hν => ?_, fun Φ hΦ => ?_⟩
    · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
      by_cases hgx : g x = 0
      · obtain ⟨y, rfl⟩ := (hfg x).1 hgx
        obtain ⟨ν, hν, h⟩ := hL₁ μ ((Submodule.ne_bot_iff _).2
          ⟨y, mem_weightSpace_of_map_mem hf hx, fun e => hx0 (by rw [e, map_zero])⟩)
        exact ⟨ν, List.mem_append_left _ hν, h⟩
      · obtain ⟨ν, hν, h⟩ := hL'₁ μ ((Submodule.ne_bot_iff _).2
          ⟨g x, map_mem_weightSpace g hx, hgx⟩)
        exact ⟨ν, List.mem_append_right _ hν, h⟩
    · rcases List.mem_append.1 hν with hν | hν
      · obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 (hL₂ ν hν)
        exact (Submodule.ne_bot_iff _).2 ⟨f y, map_mem_weightSpace f hy,
          fun e => hy0 (hf (e.trans (map_zero f).symm))⟩
      · obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 (hL'₂ ν hν)
        obtain ⟨x, hx, rfl⟩ := hB.exists_preimage g hg hy
        exact (Submodule.ne_bot_iff _).2 ⟨x, hx, fun e => hy0 (by rw [e, map_zero])⟩
    · rw [List.map_append, List.sum_append, ← hLΦ Φ hΦ, ← hL'Φ Φ hΦ]
      exact hΦ A B C f g hB hf hg hfg
  · intro ν hν
    obtain rfl : ν = n := by simpa using hν
    exact (isGreatestWeight_weylModule hD).2.1

variable [IsAlgClosed k]

/-- **Modulo negligible modules every Weyl module is a combination of those of the alcove.** One
family of coefficients expresses the value at every Weyl module of every function additive on
short exact sequences of modules of type one and zero at negligible ones by its values at the Weyl
modules of the fundamental alcove. -/
theorem exists_alcoveCoefficients (hD : D.IsNormalisedSimple) {ℓ : ℕ}
    (hℓ : orderOf (ζ ^ 2) = ℓ) (hcox : ¬ D.lacingNumber ∣ ℓ → D.coxeterNumber ≤ ℓ)
    (hdual : D.lacingNumber ∣ ℓ → D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}] :
    ∃ a : (I → ℕ) → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → k,
      ∀ Φ : FinDimModule k (LusztigSpecialisation D ζ) → k,
        (∀ (A B C : FinDimModule k (LusztigSpecialisation D ζ))
          (f : A →ₗ[LusztigSpecialisation D ζ] B) (g : B →ₗ[LusztigSpecialisation D ζ] C),
          IsTypeOne D ζ B → Function.Injective f → Function.Surjective g →
            Function.Exact f g → Φ B = Φ A + Φ C) →
        (∀ X : FinDimModule k (LusztigSpecialisation D ζ), IsTypeOne D ζ X →
          IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD.1.1) X →
            Φ X = 0) →
        ∀ w, Φ (weylFinDimModule D ζ hD.1.1 w) =
          ∑ n, a w n * Φ (weylFinDimModule D ζ hD.1.1 n.1) := by
  classical
  suffices h : ∀ w, ∃ c : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → k,
      ∀ Φ : FinDimModule k (LusztigSpecialisation D ζ) → k,
        (∀ (A B C : FinDimModule k (LusztigSpecialisation D ζ))
          (f : A →ₗ[LusztigSpecialisation D ζ] B) (g : B →ₗ[LusztigSpecialisation D ζ] C),
          IsTypeOne D ζ B → Function.Injective f → Function.Surjective g →
            Function.Exact f g → Φ B = Φ A + Φ C) →
        (∀ X : FinDimModule k (LusztigSpecialisation D ζ), IsTypeOne D ζ X →
          IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD.1.1) X →
            Φ X = 0) →
        Φ (weylFinDimModule D ζ hD.1.1 w) =
          ∑ n, c n * Φ (weylFinDimModule D ζ hD.1.1 n.1) by
    choose a ha using h
    exact ⟨a, fun Φ h₁ h₂ w => ha w Φ h₁ h₂⟩
  intro w
  induction hk : (D.weightPairing (fun i => (w i : ℤ)) D.twoRho).toNat using Nat.strong_induction_on
    generalizing w with
  | _ m ih =>
    subst hk
    by_cases hw : (fun i => (w i : ℤ)) ∈ D.fundamentalAlcove ℓ
    · exact ⟨Pi.single ⟨w, hw⟩ 1, fun Φ _ _ => by simp [Pi.single_apply]⟩
    obtain ⟨T, hT, hTw⟩ := exists_isHighestWeightTilting hD.1.1 (k := k) (ζ := ζ) w
    obtain ⟨L, hL₁, hL₂, hLΦ⟩ := exists_layers hD.1.1 hT hTw.1.1
    have hle : ∀ ν ∈ L, ∃ x : I →₀ ℤ, 0 ≤ x ∧
        (fun i => (w i : ℤ)) = (fun i => (ν i : ℤ)) + D.weightLattice.rootHom x :=
      fun ν hν => hTw.2.2.2.2 _ (hL₂ ν hν)
    have hwL : w ∈ L := by
      obtain ⟨ν, hν, h⟩ := hL₁ _ hTw.2.2.2.1
      obtain ⟨x, hx, hxe⟩ := (isGreatestWeight_weylModule (ζ := ζ) (n := ν) hD.1.1).2.2 _ h
      obtain ⟨y, hy, hye⟩ := hle ν hν
      by_cases hx0 : x = 0
      · obtain rfl : ν = w := funext fun i => by
          simpa [hx0] using congrFun hxe i
        exact hν
      · have h₁ := hD.1.1.weightPairing_twoRho_lt_add_rootHom (fun i => (w i : ℤ))
          (add_nonneg hx hy) fun e => hx0 ((add_eq_zero_iff_of_nonneg hx hy).1 e).1
        rw [map_add, ← add_assoc, ← hxe, ← hye] at h₁
        exact absurd h₁ (lt_irrefl _)
    have hlt : ∀ ν ∈ L, ν ≠ w → (D.weightPairing (fun i => (ν i : ℤ)) D.twoRho).toNat <
        (D.weightPairing (fun i => (w i : ℤ)) D.twoRho).toNat := fun ν hν hne => by
      obtain ⟨x, hx, hxe⟩ := hle ν hν
      have h₁ := hD.1.1.weightPairing_twoRho_lt_add_rootHom (fun i => (ν i : ℤ)) hx
        fun e => hne (funext fun i => by simpa [e] using (congrFun hxe i).symm)
      rw [← hxe] at h₁
      have h₀ : 0 ≤ D.weightPairing (fun i => (ν i : ℤ)) D.twoRho :=
        CartanDatum.weightPairing_twoRho_nonneg fun i => Int.natCast_nonneg _
      omega
    choose c hc using fun ν : {ν // ν ∈ L.toFinset.erase w} => ih _
      (hlt ν.1 (List.mem_toFinset.1 (Finset.mem_of_mem_erase ν.2)) (Finset.ne_of_mem_erase ν.2))
      ν.1 rfl
    refine ⟨fun n => -(L.count w : k)⁻¹ *
      ∑ ν : {ν // ν ∈ L.toFinset.erase w}, (L.count ν.1 : k) * c ν n, fun Φ h₁ h₂ => ?_⟩
    have h := hLΦ Φ h₁
    rw [h₂ T hT (isNegligibleModule_of_notMem_fundamentalAlcove hD hℓ hcox hdual hw hT hTw),
      Finset.sum_list_map_count, ← Finset.add_sum_erase _ _ (List.mem_toFinset.2 hwL)] at h
    have hne : (L.count w : k) ≠ 0 := Nat.cast_ne_zero.2 (List.count_pos_iff.2 hwL).ne'
    have hsum : ∑ ν ∈ L.toFinset.erase w, L.count ν • Φ (weylFinDimModule D ζ hD.1.1 ν) =
        ∑ n, (∑ ν : {ν // ν ∈ L.toFinset.erase w}, (L.count ν.1 : k) * c ν n) *
          Φ (weylFinDimModule D ζ hD.1.1 n.1) := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun ν _ => by
        rw [nsmul_eq_mul, hc ν Φ h₁ h₂, Finset.mul_sum]
    simp only [neg_mul, mul_assoc, Finset.sum_neg_distrib]
    rw [← Finset.mul_sum, ← hsum, eq_neg_iff_add_eq_zero]
    rw [nsmul_eq_mul] at h
    field_simp
    linear_combination -h

end Canon.LusztigSpecialisation

end
