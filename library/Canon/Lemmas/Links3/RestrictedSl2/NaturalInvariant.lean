/-
The invariant vector and the invariant form of the natural module of quantum `sl₂`.
-/
import Canon.Lemmas.Links3.RestrictedSl2.NaturalMatrix
import Canon.Lemmas.QuantumGroup.RestrictedAntipode
import Canon.Lemmas.QuantumGroup.RestrictedTensor

/-!
# Invariants of the natural module of quantum `sl₂`

Quantum `sl₂` with divided powers, at a unit `ζ` of a commutative `ℚ`-algebra `B`, acts on the
tensor square of its natural module.

* `Published3.RestrictedSl2.isRepHom_cupVector`: it fixes the vector
  `ζ⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁`, which so gives a homomorphism from the trivial module.
* `Published3.RestrictedSl2.isRepHom_capForm`: it leaves the form `v ⊗ w ↦ ζ v₀ w₁ - v₁ w₀`
  unchanged, which so is a homomorphism to the trivial module.
-/

noncomputable section

namespace Published3.RestrictedSl2

open QuantumGroup TensorProduct

variable {B : Type*} [CommRing B] {ζ : Bˣ}

/-- A linear map between modules of quantum `sl₂` with divided powers is a homomorphism as soon as
it commutes with the divided powers and with `K`. -/
theorem isRepHom_of_generators {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W]
    [Module B W]
    {ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ →ₐ[B] Module.End B V}
    {σ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ →ₐ[B] Module.End B W}
    {f : V →ₗ[B] W}
    (hE : ∀ r v, f (ρ (RestrictedUq.E _ B ζ 0 r) v) = σ (RestrictedUq.E _ B ζ 0 r) (f v))
    (hF : ∀ r v, f (ρ (RestrictedUq.F _ B ζ 0 r) v) = σ (RestrictedUq.F _ B ζ 0 r) (f v))
    (hK : ∀ v, f (ρ (RestrictedUq.K _ B ζ
      ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) v) =
        σ (RestrictedUq.K _ B ζ ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) (f v)) :
    Hopf.IsRepHom ρ σ f := by
  refine Hopf.isRepHom_of_adjoin_eq_top
    (RestrictedUq.adjoin_generators_of_unique (CartanDatum.typeA 1) B ζ) ?_
  rintro a ((⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | h)
  · obtain rfl := Subsingleton.elim i 0
    exact LinearMap.ext (hE r)
  · obtain rfl := Subsingleton.elim i 0
    exact LinearMap.ext (hF r)
  · rcases h with rfl | rfl
    · exact LinearMap.ext hK
    · refine LinearMap.ext fun v => ?_
      have h := congrArg (σ (RestrictedUq.K _ B ζ
        (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)))
        (hK (ρ (RestrictedUq.K _ B ζ (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) v))
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
        RestrictedUq.K_mul_K_neg, RestrictedUq.K_neg_mul_K, map_one, map_one,
        Module.End.one_apply, Module.End.one_apply] at h
      exact h.symm

variable (B ζ) in
/-- The generator `E` sends `(w₀, w₁)` to `(w₁, 0)`. -/
theorem naturalAction_E_one_apply (w : Fin 2 → B) :
    naturalAction B ζ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 1) w =
      Pi.single 0 (w 1) := by
  rw [naturalAction_apply, naturalMatrix_E]
  ext j
  fin_cases j <;> simp [WeightData.nat2E, Matrix.mulVec, dotProduct, Matrix.single]

/-- The endomorphisms of the natural module are the scalars. -/
theorem exists_eq_smul_id_of_isRepHom {f : (Fin 2 → B) →ₗ[B] (Fin 2 → B)}
    (hf : Hopf.IsRepHom (naturalAction B ζ) (naturalAction B ζ) f) :
    ∃ c : B, f = c • LinearMap.id := by
  have h0 := hf.apply (RestrictedUq.E _ B ζ 0 1) (Pi.single 0 1)
  have h1 := hf.apply (RestrictedUq.F _ B ζ 0 1) (Pi.single 0 1)
  rw [naturalAction_E_zero, if_neg one_ne_zero, map_zero, naturalAction_E_one_apply] at h0
  rw [naturalAction_F_zero, if_neg one_ne_zero, if_pos rfl] at h1
  have h2 : f (Pi.single 0 1) = f (Pi.single 0 1) 0 • Pi.single 0 1 := by
    have h3 := congrFun h0 0
    rw [Pi.zero_apply, Pi.single_eq_same] at h3
    ext j
    fin_cases j
    · simp
    · simp [← h3]
  refine ⟨f (Pi.single 0 1) 0, LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_⟩
  fin_cases i
  · exact h2
  · refine h1.trans ?_
    rw [h2, map_smul, naturalAction_F_zero, if_neg one_ne_zero, if_pos rfl]
    simp

variable [Algebra ℚ B]

variable (B ζ) in
/-- The vector `ζ⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁` of the tensor square of the natural module. -/
abbrev cupVector : (Fin 2 → B) ⊗[B] (Fin 2 → B) :=
  ((ζ⁻¹ : Bˣ) : B) • (Pi.single 1 1 ⊗ₜ[B] Pi.single 0 1) - Pi.single 0 1 ⊗ₜ[B] Pi.single 1 1

variable (ζ) in
/-- The divided powers `E^(r)`, `r > 0`, kill the vector `ζ⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁`. -/
theorem tensorRep_E_cupVector (r : ℕ) :
    Hopf.tensorRep (naturalAction B ζ) (naturalAction B ζ)
        (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 r) (cupVector B ζ) =
      if r = 0 then cupVector B ζ else 0 := by
  rw [map_sub, map_smul, RestrictedUq.tensorRep_E_tmul, RestrictedUq.tensorRep_E_tmul]
  simp only [naturalAction_E_zero, naturalAction_E_one]
  rcases r with _ | _ | r
  · simp
  · simp [Finset.sum_range_succ, naturalAction_K, smul_smul]
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, smul_zero, sub_zero, if_neg (by omega)]
    · intro s _
      by_cases h : s = 0
      · subst h
        simp
      · simp [h]
    · intro s hs
      by_cases h : r + 1 + 1 - s = 0
      · have h2 : s ≠ 0 := by omega
        have h3 : s ≠ 1 := by omega
        simp [h2, h3]
      · simp [h]

variable (ζ) in
/-- The divided powers `F^(r)`, `r > 0`, kill the vector `ζ⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁`. -/
theorem tensorRep_F_cupVector (r : ℕ) :
    Hopf.tensorRep (naturalAction B ζ) (naturalAction B ζ)
        (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 r) (cupVector B ζ) =
      if r = 0 then cupVector B ζ else 0 := by
  rw [map_sub, map_smul, RestrictedUq.tensorRep_F_tmul, RestrictedUq.tensorRep_F_tmul]
  simp only [naturalAction_K_pow, map_smul, naturalAction_F_zero, naturalAction_F_one]
  rcases r with _ | _ | r
  · simp
  · simp [Finset.sum_range_succ, smul_smul, ← smul_tmul']
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, smul_zero, sub_zero, if_neg (by omega)]
    · intro s hs
      by_cases h : r + 1 + 1 - s = 0
      · have h2 : s ≠ 0 := by omega
        have h3 : s ≠ 1 := by omega
        simp [h2, h3]
      · simp [h]
    · intro s _
      by_cases h : s = 0
      · subst h
        simp
      · simp [h]

variable (ζ) in
/-- The elements `K_μ` fix the vector `ζ⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁`. -/
theorem tensorRep_K_cupVector (μ : Fin 1 →₀ ℤ) :
    Hopf.tensorRep (naturalAction B ζ) (naturalAction B ζ)
        (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ μ) (cupVector B ζ) =
      cupVector B ζ := by
  have h := Hopf.tensorRep_of_isGroupLikeElem (naturalAction B ζ) (naturalAction B ζ)
    (RestrictedUq.isGroupLikeElem_K (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ μ)
  rw [h, map_sub, map_smul, map_tmul, map_tmul]
  simp only [naturalAction_K, smul_tmul_smul]
  simp

variable (B ζ) in
/-- The linear form `v ⊗ w ↦ ζ v₀ w₁ - v₁ w₀` on the tensor square of the natural module. -/
abbrev capForm : (Fin 2 → B) ⊗[B] (Fin 2 → B) →ₗ[B] B :=
  (ζ : B) • LinearMap.mul' B B ∘ₗ TensorProduct.map (LinearMap.proj 0) (LinearMap.proj 1) -
    LinearMap.mul' B B ∘ₗ TensorProduct.map (LinearMap.proj 1) (LinearMap.proj 0)

omit [Algebra ℚ B] in
variable (ζ) in
/-- The value of the form on a pure tensor. -/
theorem capForm_tmul (v w : Fin 2 → B) :
    capForm B ζ (v ⊗ₜ[B] w) = (ζ : B) * (v 0 * w 1) - v 1 * w 0 :=
  rfl

omit [Algebra ℚ B] in
/-- Linear maps on the tensor square of the natural module agree when they agree on the tensors of
basis vectors. -/
theorem tensorSquare_hom_ext {W : Type*} [AddCommGroup W] [Module B W]
    {f g : (Fin 2 → B) ⊗[B] (Fin 2 → B) →ₗ[B] W}
    (h : ∀ i j, f (Pi.single i 1 ⊗ₜ[B] Pi.single j 1) = g (Pi.single i 1 ⊗ₜ[B] Pi.single j 1)) :
    f = g :=
  TensorProduct.ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring
    (LinearMap.pi_ext' fun j => LinearMap.ext_ring (h i j)))

variable (ζ) in
/-- The form vanishes on the images of the divided powers `E^(r)`, `r > 0`. -/
theorem capForm_comp_tensorRep_E (r : ℕ) (hr : r ≠ 0) :
    capForm B ζ ∘ₗ (Hopf.tensorRep (naturalAction B ζ) (naturalAction B ζ)
        (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 r)) = 0 := by
  refine tensorSquare_hom_ext fun i j => ?_
  have h0 := naturalAction_E_zero B ζ 0
  have h1 := naturalAction_E_one B ζ 0
  rw [LinearMap.comp_apply, LinearMap.zero_apply, RestrictedUq.tensorRep_E_tmul, map_sum]
  simp only [map_smul, capForm_tmul]
  rcases r with _ | _ | _ | r
  · exact absurd rfl hr
  · fin_cases i <;> fin_cases j <;> simp [Finset.sum_range_succ, h0, h1, naturalAction_K]
  · fin_cases i <;> fin_cases j <;> simp [Finset.sum_range_succ, h0, h1, naturalAction_K]
  · refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : 2 ≤ s
    · have h2 : s ≠ 0 := by omega
      have h3 : s ≠ 1 := by omega
      fin_cases i <;> simp [h0, h1, h2, h3]
    · have h2 : r + 3 - s ≠ 0 := by omega
      have h3 : r + 3 - s ≠ 1 := by omega
      fin_cases j <;> simp [h0, h1, h2, h3]

variable (ζ) in
/-- The form vanishes on the images of the divided powers `F^(r)`, `r > 0`. -/
theorem capForm_comp_tensorRep_F (r : ℕ) (hr : r ≠ 0) :
    capForm B ζ ∘ₗ (Hopf.tensorRep (naturalAction B ζ) (naturalAction B ζ)
        (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 r)) = 0 := by
  refine tensorSquare_hom_ext fun i j => ?_
  have h0 := naturalAction_F_zero B ζ 0
  have h1 := naturalAction_F_one B ζ 0
  rw [LinearMap.comp_apply, LinearMap.zero_apply, RestrictedUq.tensorRep_F_tmul, map_sum]
  simp only [map_smul, capForm_tmul, naturalAction_K_pow]
  rcases r with _ | _ | _ | r
  · exact absurd rfl hr
  · fin_cases i <;> fin_cases j <;> simp [Finset.sum_range_succ, h0, h1]
  · fin_cases i <;> fin_cases j <;> simp [Finset.sum_range_succ, h0, h1]
  · refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : 2 ≤ s
    · have h2 : s ≠ 0 := by omega
      have h3 : s ≠ 1 := by omega
      fin_cases i <;> simp [h0, h1, h2, h3]
    · have h2 : r + 3 - s ≠ 0 := by omega
      have h3 : r + 3 - s ≠ 1 := by omega
      fin_cases j <;> simp [h0, h1, h2, h3]

variable (ζ) in
/-- The elements `K_μ` leave the form unchanged. -/
theorem capForm_comp_tensorRep_K (μ : Fin 1 →₀ ℤ) :
    capForm B ζ ∘ₗ (Hopf.tensorRep (naturalAction B ζ) (naturalAction B ζ)
        (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ μ)) = capForm B ζ := by
  refine tensorSquare_hom_ext fun i j => ?_
  have h := Hopf.tensorRep_of_isGroupLikeElem (naturalAction B ζ) (naturalAction B ζ)
    (RestrictedUq.isGroupLikeElem_K (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ μ)
  rw [LinearMap.comp_apply, h, map_tmul, naturalAction_K, naturalAction_K, smul_tmul_smul,
    map_smul, capForm_tmul]
  fin_cases i <;> fin_cases j <;> simp

variable (ζ) in
/-- The map `1 ↦ ζ⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁` from the trivial module to the tensor square of the natural
module is a homomorphism of modules. -/
theorem isRepHom_cupVector :
    Hopf.IsRepHom
      (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ))
      (Hopf.tensorRep (naturalAction B ζ) (naturalAction B ζ))
      (LinearMap.toSpanSingleton B _ (cupVector B ζ)) := by
  refine isRepHom_of_generators (fun r v => ?_) (fun r v => ?_) (fun v => ?_)
  · rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_smul,
      tensorRep_E_cupVector, Hopf.trivialRep_apply, RestrictedUq.counit_E]
    split_ifs <;> simp
  · rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_smul,
      tensorRep_F_cupVector, Hopf.trivialRep_apply, RestrictedUq.counit_F]
    split_ifs <;> simp
  · rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_smul,
      tensorRep_K_cupVector, Hopf.trivialRep_apply, RestrictedUq.counit_K, one_mul]

variable (ζ) in
/-- The form `v ⊗ w ↦ ζ v₀ w₁ - v₁ w₀` is a homomorphism of modules from the tensor square of the
natural module to the trivial module. -/
theorem isRepHom_capForm :
    Hopf.IsRepHom (Hopf.tensorRep (naturalAction B ζ) (naturalAction B ζ))
      (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ))
      (capForm B ζ) := by
  refine isRepHom_of_generators (fun r v => ?_) (fun r v => ?_) (fun v => ?_)
  · rw [Hopf.trivialRep_apply, RestrictedUq.counit_E]
    split_ifs with h
    · rw [h, RestrictedUq.E_zero_eq_one, map_one, one_mul, Module.End.one_apply]
    · rw [zero_mul]
      exact LinearMap.congr_fun (capForm_comp_tensorRep_E ζ r h) v
  · rw [Hopf.trivialRep_apply, RestrictedUq.counit_F]
    split_ifs with h
    · rw [h, RestrictedUq.F_zero_eq_one, map_one, one_mul, Module.End.one_apply]
    · rw [zero_mul]
      exact LinearMap.congr_fun (capForm_comp_tensorRep_F ζ r h) v
  · rw [Hopf.trivialRep_apply, RestrictedUq.counit_K, one_mul]
    exact LinearMap.congr_fun (capForm_comp_tensorRep_K ζ
      ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) v

end Published3.RestrictedSl2
