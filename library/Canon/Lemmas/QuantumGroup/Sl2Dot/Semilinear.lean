/-
Semilinear ring endomorphisms of `Uext` with prescribed values on the generators.
-/
import Canon.Lemmas.QuantumGroup.Sl2Dot.Basic

/-!
# Semilinear endomorphisms of `Uext`

A ring endomorphism `σ` of `ℚ(q)` and a choice of images of the generators that satisfy the
relations twisted by `σ` give a ring endomorphism of `QuantumGroup.Sl2Dot.Uext` which is
semilinear along `σ`.  This file builds it (`semilinearEnd`), computes it on the generators and on
divided powers, and shows that it preserves `U̇` and its integral form as soon as `σ q` is `q`
or `q⁻¹`, the idempotents are permuted and `E`, `F` are fixed or exchanged.  The bar involution is
the case `σ q = q⁻¹`, `E ↦ E`, `F ↦ F`, `K ↦ K⁻¹`, `1_n ↦ 1_n`; its composite with the Cartan
involution is the case `E ↦ F`, `F ↦ E`, `K ↦ K`, `1_n ↦ 1_{-n}` (`rels_inv_swap`).
-/

namespace QuantumGroup.Sl2Dot

open IdemSl2 (semilinearLift)

/-- The field endomorphism of `ℚ(q)` built from evaluation of polynomials at `q⁻¹` sends `q` to
`q⁻¹`. -/
theorem liftRingHom_eval₂_q_inv_q :
    RatFunc.liftRingHom (Polynomial.eval₂RingHom RatFunc.C q⁻¹)
      nonZeroDivisors_le_comap_eval₂_q_inv q = q⁻¹ := by
  have h : RatFunc.liftRingHom (Polynomial.eval₂RingHom RatFunc.C q⁻¹)
      nonZeroDivisors_le_comap_eval₂_q_inv RatFunc.X = q⁻¹ := by
    rw [RatFunc.liftRingHom_X]
    simp
  exact h

/-- The quotient map onto `Uext`, as an algebra map and as a ring map, has the same values. -/
theorem mkAlgHom_eq_mkRingHom (x : FreeAlgebra (RatFunc ℚ) Gen) :
    RingQuot.mkAlgHom (RatFunc ℚ) Rel x = RingQuot.mkRingHom Rel x :=
  RingHom.congr_fun (RingQuot.mkAlgHom_coe (RatFunc ℚ) Rel) x

/-- The generators of `Uext` satisfy the relations at `q⁻¹` once `E` and `F` are exchanged and
each idempotent `1_n` is replaced by `1_{-n}`, with `K` and `K⁻¹` kept. -/
theorem rels_inv_swap : IdemSl2.IdemRel q⁻¹ F E K Kinv (fun n => idem (-n)) where
  k_mul_k' := rels.k_mul_k'
  k'_mul_k := rels.k'_mul_k
  k_mul_e := by rw [rels.k_mul_f, inv_pow]
  k_mul_f := by rw [rels.k_mul_e, inv_pow, inv_inv]
  e_mul_f := by
    rw [← neg_sub (E * F), rels.e_mul_f, inv_inv, ← neg_sub q, inv_neg]
    exact (neg_smul (q - q⁻¹)⁻¹ (K - Kinv)).symm
  p_mul_p n m := by
    rw [rels.p_mul_p]
    simp only [neg_inj]
  k_mul_p n := by rw [rels.k_mul_p, inv_zpow, zpow_neg]
  p_mul_k n := by rw [rels.p_mul_k, inv_zpow, zpow_neg]
  e_mul_p n := by rw [rels.f_mul_p, neg_add']
  f_mul_p n := by rw [rels.e_mul_p, neg_sub', sub_neg_eq_add]

section semilinearEnd

variable (σ : RatFunc ℚ →+* RatFunc ℚ) (g : Gen → Uext)

/-- The semilinear lift of `g` along `σ` identifies related elements of the free algebra when
the images of the generators satisfy the relations at `v = σ q`; the bar involution is the case
`v = q⁻¹`. -/
theorem semilinearLift_rel {v : RatFunc ℚ} (hσ : σ q = v)
    (hg : IdemSl2.IdemRel v (g (Sum.inl 0)) (g (Sum.inl 1)) (g (Sum.inl 2)) (g (Sum.inl 3))
      (fun n => g (Sum.inr n))) :
    ∀ ⦃x y : FreeAlgebra (RatFunc ℚ) Gen⦄, Rel x y →
      semilinearLift σ g x = semilinearLift σ g y := by
  intro x y h
  refine IdemSl2.IdemRel.map_presRel (v := q) (e := genE) (f := genF) (k := genK)
    (k' := genKinv) (p := genIdem) σ (semilinearLift σ g) (IdemSl2.semilinearLift_smul σ g)
    ?_ x y h
  have h1 : (fun n => semilinearLift σ g (genIdem n)) = fun n => g (Sum.inr n) :=
    funext fun n => IdemSl2.semilinearLift_ι σ g (Sum.inr n)
  have hE : semilinearLift σ g genE = g (Sum.inl 0) := IdemSl2.semilinearLift_ι σ g _
  have hF : semilinearLift σ g genF = g (Sum.inl 1) := IdemSl2.semilinearLift_ι σ g _
  have hK : semilinearLift σ g genK = g (Sum.inl 2) := IdemSl2.semilinearLift_ι σ g _
  have hK' : semilinearLift σ g genKinv = g (Sum.inl 3) := IdemSl2.semilinearLift_ι σ g _
  rw [hσ, hE, hF, hK, hK', h1]
  exact hg

variable (hw : ∀ ⦃x y : FreeAlgebra (RatFunc ℚ) Gen⦄, Rel x y →
  semilinearLift σ g x = semilinearLift σ g y)

/-- The ring endomorphism of `Uext` that is semilinear along `σ` and sends each generator to its
image under `g`, given that the semilinear lift of `g` respects the relations. -/
noncomputable def semilinearEnd : Uext →+* Uext :=
  RingQuot.lift ⟨semilinearLift σ g, hw⟩

/-- `semilinearEnd` on the class of an element of the free algebra. -/
theorem semilinearEnd_mk (x : FreeAlgebra (RatFunc ℚ) Gen) :
    semilinearEnd σ g hw (RingQuot.mkAlgHom (RatFunc ℚ) Rel x) = semilinearLift σ g x := by
  rw [mkAlgHom_eq_mkRingHom, semilinearEnd, RingQuot.lift_mkRingHom_apply]

/-- `semilinearEnd` is semilinear along `σ`. -/
theorem semilinearEnd_smul (c : RatFunc ℚ) (x : Uext) :
    semilinearEnd σ g hw (c • x) = σ c • semilinearEnd σ g hw x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (RatFunc ℚ) Rel x
  rw [← map_smul, semilinearEnd_mk, semilinearEnd_mk, IdemSl2.semilinearLift_smul]

/-- `semilinearEnd` sends `E` to the chosen image. -/
theorem semilinearEnd_E : semilinearEnd σ g hw E = g (Sum.inl 0) := by
  rw [E, semilinearEnd_mk]
  exact IdemSl2.semilinearLift_ι σ g _

/-- `semilinearEnd` sends `F` to the chosen image. -/
theorem semilinearEnd_F : semilinearEnd σ g hw F = g (Sum.inl 1) := by
  rw [F, semilinearEnd_mk]
  exact IdemSl2.semilinearLift_ι σ g _

/-- `semilinearEnd` sends `K` to the chosen image. -/
theorem semilinearEnd_K : semilinearEnd σ g hw K = g (Sum.inl 2) := by
  rw [K, semilinearEnd_mk]
  exact IdemSl2.semilinearLift_ι σ g _

/-- `semilinearEnd` sends `K⁻¹` to the chosen image. -/
theorem semilinearEnd_Kinv : semilinearEnd σ g hw Kinv = g (Sum.inl 3) := by
  rw [Kinv, semilinearEnd_mk]
  exact IdemSl2.semilinearLift_ι σ g _

/-- `semilinearEnd` sends the idempotent `1_n` to the chosen image. -/
theorem semilinearEnd_idem (n : ℤ) : semilinearEnd σ g hw (idem n) = g (Sum.inr n) := by
  rw [idem, genIdem, semilinearEnd_mk, IdemSl2.semilinearLift_ι]

/-- When `σ` fixes the quantum factorial `[a]!`, `semilinearEnd` sends the divided power `x^(a)`
to the divided power of the image of `x`. -/
theorem semilinearEnd_divPow_of_map_qFact {a : ℕ} (hσ : σ (qFact q a) = qFact q a) (x : Uext) :
    semilinearEnd σ g hw (dividedPowerB qUnit x a) = dividedPowerB qUnit (semilinearEnd σ g hw x) a := by
  rw [divPow_eq, divPow_eq, semilinearEnd_smul, map_pow, map_inv₀, hσ]

/-- When `σ q = q⁻¹`, `semilinearEnd` sends the divided power `x^(a)` to the divided power of
the image of `x`: quantum factorials are invariant under `q ↦ q⁻¹`. -/
theorem semilinearEnd_divPow (hσ : σ q = q⁻¹) (x : Uext) (a : ℕ) :
    semilinearEnd σ g hw (dividedPowerB qUnit x a) = dividedPowerB qUnit (semilinearEnd σ g hw x) a :=
  semilinearEnd_divPow_of_map_qFact σ g hw (IdemSl2.map_qFact_of_inv σ hσ a) x

/-- `semilinearEnd` maps the ideal generated by the idempotents into itself when it sends every
idempotent to an idempotent. -/
theorem semilinearEnd_mem_idemIdeal (hidem : ∀ n : ℤ, ∃ m : ℤ, g (Sum.inr n) = idem m) {x : Uext}
    (hx : x ∈ idemIdeal) : semilinearEnd σ g hw x ∈ idemIdeal := by
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, v, n, rfl⟩ := hx
    obtain ⟨m, hm⟩ := hidem n
    refine NonUnitalAlgebra.subset_adjoin (RatFunc ℚ) ⟨semilinearEnd σ g hw u,
      semilinearEnd σ g hw v, m, ?_⟩
    rw [map_mul, map_mul, semilinearEnd_idem, hm]
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy
  | smul r x _ hx =>
    rw [semilinearEnd_smul]
    exact SMulMemClass.smul_mem _ hx

/-- If `semilinearEnd` fixes `E` and `F` or exchanges them, sends every idempotent to an
idempotent, and `σ q` is `q` or `q⁻¹`, then an element of `U̇` that is the image under
`semilinearEnd` of an element of the integral form lies in the integral form. -/
theorem mem_integralForm_of_incl_eq_semilinearEnd_of_or (hσ : σ q = q ∨ σ q = q⁻¹)
    (hEF : g (Sum.inl 0) = E ∧ g (Sum.inl 1) = F ∨ g (Sum.inl 0) = F ∧ g (Sum.inl 1) = E)
    (hidem : ∀ n : ℤ, ∃ m : ℤ, g (Sum.inr n) = idem m) {x : Udot}
    (hx : x ∈ integralForm) :
    ∀ y : Udot, Udot.incl y = semilinearEnd σ g hw (Udot.incl x) → y ∈ integralForm := by
  have hfact : ∀ a : ℕ, σ (qFact q a) = qFact q a := fun a => by
    rcases hσ with hσ | hσ
    · rw [IdemSl2.map_qFact, hσ]
    · exact IdemSl2.map_qFact_of_inv σ hσ a
  have hzpow : ∀ k : ℤ, ∃ k' : ℤ, σ (q ^ k) = q ^ k' := fun k => by
    rcases hσ with hσ | hσ
    · exact ⟨k, by rw [map_zpow₀, hσ]⟩
    · exact ⟨-k, by rw [map_zpow₀, hσ, inv_zpow, zpow_neg]⟩
  induction hx using NonUnitalSubring.closure_induction with
  | mem x hx =>
    intro y hy
    obtain ⟨k, a, n, hx | hx⟩ := hx
    · obtain ⟨m, hm⟩ := hidem n
      obtain ⟨k', hk'⟩ := hzpow k
      have h : Udot.incl y = q ^ k' • (dividedPowerB qUnit (g (Sum.inl 0)) a * idem m) := by
        rw [hy, hx, semilinearEnd_smul, map_mul,
          semilinearEnd_divPow_of_map_qFact σ g hw (hfact a), semilinearEnd_E,
          semilinearEnd_idem, hm, hk']
      rcases hEF with ⟨hE, -⟩ | ⟨hE, -⟩
      · exact NonUnitalSubring.subset_closure ⟨k', a, m, Or.inl (by rw [h, hE])⟩
      · exact NonUnitalSubring.subset_closure ⟨k', a, m, Or.inr (by rw [h, hE])⟩
    · obtain ⟨m, hm⟩ := hidem n
      obtain ⟨k', hk'⟩ := hzpow k
      have h : Udot.incl y = q ^ k' • (dividedPowerB qUnit (g (Sum.inl 1)) a * idem m) := by
        rw [hy, hx, semilinearEnd_smul, map_mul,
          semilinearEnd_divPow_of_map_qFact σ g hw (hfact a), semilinearEnd_F,
          semilinearEnd_idem, hm, hk']
      rcases hEF with ⟨-, hF⟩ | ⟨-, hF⟩
      · exact NonUnitalSubring.subset_closure ⟨k', a, m, Or.inr (by rw [h, hF])⟩
      · exact NonUnitalSubring.subset_closure ⟨k', a, m, Or.inl (by rw [h, hF])⟩
  | zero =>
    intro y hy
    rw [map_zero, map_zero] at hy
    rw [Udot.incl_injective (hy.trans (map_zero Udot.incl).symm)]
    exact zero_mem _
  | add x₁ x₂ _ _ h₁ h₂ =>
    intro y hy
    obtain ⟨y₁, hy₁⟩ := Udot.exists_incl_eq
      (semilinearEnd_mem_idemIdeal σ g hw hidem (Udot.incl_mem x₁))
    obtain ⟨y₂, hy₂⟩ := Udot.exists_incl_eq
      (semilinearEnd_mem_idemIdeal σ g hw hidem (Udot.incl_mem x₂))
    have h : y = y₁ + y₂ := by
      apply Udot.incl_injective
      rw [hy, map_add, map_add, map_add, hy₁, hy₂]
    rw [h]
    exact add_mem (h₁ y₁ hy₁) (h₂ y₂ hy₂)
  | neg x₁ _ h₁ =>
    intro y hy
    obtain ⟨y₁, hy₁⟩ := Udot.exists_incl_eq
      (semilinearEnd_mem_idemIdeal σ g hw hidem (Udot.incl_mem x₁))
    have h : y = -y₁ := by
      apply Udot.incl_injective
      rw [hy, map_neg, map_neg, map_neg, hy₁]
    rw [h]
    exact neg_mem (h₁ y₁ hy₁)
  | mul x₁ x₂ _ _ h₁ h₂ =>
    intro y hy
    obtain ⟨y₁, hy₁⟩ := Udot.exists_incl_eq
      (semilinearEnd_mem_idemIdeal σ g hw hidem (Udot.incl_mem x₁))
    obtain ⟨y₂, hy₂⟩ := Udot.exists_incl_eq
      (semilinearEnd_mem_idemIdeal σ g hw hidem (Udot.incl_mem x₂))
    have h : y = y₁ * y₂ := by
      apply Udot.incl_injective
      rw [hy, map_mul, map_mul, map_mul, hy₁, hy₂]
    rw [h]
    exact NonUnitalSubring.mul_mem _ (h₁ y₁ hy₁) (h₂ y₂ hy₂)

/-- If `semilinearEnd` fixes `E` and `F`, sends every idempotent to an idempotent, and
`σ q = q⁻¹`, then an element of `U̇` that is the image under `semilinearEnd` of an element of the
integral form lies in the integral form. -/
theorem mem_integralForm_of_incl_eq_semilinearEnd (hσ : σ q = q⁻¹) (hE : g (Sum.inl 0) = E)
    (hF : g (Sum.inl 1) = F) (hidem : ∀ n : ℤ, ∃ m : ℤ, g (Sum.inr n) = idem m) {x : Udot}
    (hx : x ∈ integralForm) :
    ∀ y : Udot, Udot.incl y = semilinearEnd σ g hw (Udot.incl x) → y ∈ integralForm :=
  mem_integralForm_of_incl_eq_semilinearEnd_of_or σ g hw (Or.inr hσ) (Or.inl ⟨hE, hF⟩) hidem hx

/-- If `semilinearEnd` exchanges `E` and `F`, sends every idempotent to an idempotent, and
`σ q = q⁻¹`, then an element of `U̇` that is the image under `semilinearEnd` of an element of the
integral form lies in the integral form. -/
theorem mem_integralForm_of_incl_eq_semilinearEnd_swap (hσ : σ q = q⁻¹) (hE : g (Sum.inl 0) = F)
    (hF : g (Sum.inl 1) = E) (hidem : ∀ n : ℤ, ∃ m : ℤ, g (Sum.inr n) = idem m) {x : Udot}
    (hx : x ∈ integralForm) :
    ∀ y : Udot, Udot.incl y = semilinearEnd σ g hw (Udot.incl x) → y ∈ integralForm :=
  mem_integralForm_of_incl_eq_semilinearEnd_of_or σ g hw (Or.inr hσ) (Or.inr ⟨hE, hF⟩) hidem hx

end semilinearEnd

end QuantumGroup.Sl2Dot
