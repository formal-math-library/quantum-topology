import Canon.Other.Proofs.KnotPolynomial.MultivariableAlexander
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GroupHomology
import Canon.Other.Proofs.Lemmas.KnotPolynomial.PresentedOrder

/-!
# Shapiro's lemma for monomial coefficients

For a homomorphism `φ` of a group onto a lattice, the first homology with coefficients in the
Laurent polynomials of the lattice is the abelianised kernel, conjugation by `u` being
multiplication by the monomial of `-φ u`.

## Main results

* `Canon.exists_kernelAbelianizationEquiv_H1`
-/

noncomputable section

open groupHomology AddMonoidAlgebra

namespace Canon

/-- The abelianised kernel of a map onto a lattice is the first homology with coefficients in the
Laurent polynomials of the lattice; conjugation goes to multiplication by a monomial. -/
theorem exists_kernelAbelianizationEquiv_H1 {π ι : Type} [Group π]
    (φ : π →* Multiplicative (ι → ℤ)) (hφ : Function.Surjective φ) :
    ∃ f : Additive (Abelianization φ.ker) ≃+ H1 (Rep.of (exponentRepresentation φ)),
      ∀ (u : π) (c c' : φ.ker), (c' : π) = u * c * u⁻¹ →
        f (Additive.ofMul (Abelianization.of c')) =
          (single (-(φ u).toAdd) (1 : ℤ) : AddMonoidAlgebra ℤ (ι → ℤ)) •
            f (Additive.ofMul (Abelianization.of c)) := by
  classical
  let Λ := AddMonoidAlgebra ℤ (ι → ℤ)
  set C := Rep.of (exponentRepresentation φ)
  let w : π →* Λ := (AddMonoidAlgebra.of ℤ (ι → ℤ)).comp (invMonoidHom.comp φ)
  have hw : ∀ g, w g = single (-(φ g).toAdd) (1 : ℤ) := fun g => rfl
  have hρ : ∀ g (v : Λ), C.ρ g⁻¹ v = w g * v := exponentRepresentation_inv_apply φ
  let Q := (π →₀ C) ⧸ boundaries₁ C
  let q : π → Q := fun g => (boundaries₁ C).mkQ (Finsupp.single g (1 : Λ))
  have hsingle : ∀ g (v : Λ), (boundaries₁ C).mkQ (Finsupp.single g v) = v • q g := fun g v => by
    rw [← map_smul, Finsupp.smul_single]
    exact congrArg (fun a : Λ => (boundaries₁ C).mkQ (Finsupp.single g a)) (mul_one v).symm
  have hq : ∀ g h, q (g * h) = q g + w g • q h := fun g h => by
    rw [← hsingle h (w g), ← map_add, add_comm]
    refine (Submodule.Quotient.eq _).2 ?_
    have := single_mul_sub_mem_boundaries₁ C g h (1 : Λ)
    rwa [hρ, mul_one, sub_sub] at this
  have hq1 : q 1 = 0 := by
    have := hq 1 1
    rwa [map_one, one_smul, one_mul, left_eq_add] at this
  have hinv : ∀ g, w g • q g⁻¹ = -q g := fun g =>
    eq_neg_of_add_eq_zero_right (by rw [← hq, mul_inv_cancel, hq1])
  have hwK : ∀ a : φ.ker, w a = 1 := fun a => by
    rw [hw, MonoidHom.mem_ker.1 a.2, toAdd_one, neg_zero]
    rfl
  -- the kernel into the homology
  have hcyc : ∀ a : φ.ker, Finsupp.single (a : π) (1 : Λ) ∈ cycles₁ C := fun a => by
    rw [cycles₁, LinearMap.mem_ker]
    erw [d₁₀_single]
    rw [hρ, hwK, one_mul]
    exact sub_self _
  let F₀ : φ.ker → H1 C := fun a => H1π C ⟨_, hcyc a⟩
  have hF₀ : ∀ {a : φ.ker} {x : cycles₁ C}, q a = (boundaries₁ C).mkQ x.1 → F₀ a = H1π C x :=
    fun {a x} h => (H1π_eq_iff _ x).2 ((Submodule.Quotient.eq _).1 h)
  have hFmul : ∀ a b : φ.ker, F₀ (a * b) = F₀ a + F₀ b := fun a b => by
    rw [← map_add]
    refine hF₀ ?_
    rw [Subgroup.coe_mul, hq, hwK, one_smul]
    exact (map_add _ _ _).symm
  let γ : φ.ker →* Multiplicative (H1 C) :=
    MonoidHom.mk' (fun a => Multiplicative.ofAdd (F₀ a))
      fun a b => congrArg Multiplicative.ofAdd (hFmul a b)
  let F : Additive (Abelianization φ.ker) →+ H1 C :=
    MonoidHom.toAdditiveLeft (Abelianization.lift γ)
  have hF : ∀ a, F (Additive.ofMul (Abelianization.of a)) = F₀ a := fun a => rfl
  -- rewriting a chain through a section
  let s : (ι → ℤ) → π := fun p =>
    if p = 0 then 1 else Function.surjInv hφ (Multiplicative.ofAdd p)
  have hs : ∀ p, (φ (s p)).toAdd = p := fun p => by
    by_cases hp : p = 0
    · simp [s, hp]
    · simp only [s, if_neg hp, Function.surjInv_eq hφ, toAdd_ofAdd]
  have hmem : ∀ (g : π) (p : ι → ℤ), s p * g * (s (p + (φ g).toAdd))⁻¹ ∈ φ.ker := fun g p => by
    rw [MonoidHom.mem_ker]
    refine Multiplicative.toAdd.injective ?_
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, hs, toAdd_one]
    abel
  let κ : π → (ι → ℤ) → Additive (Abelianization φ.ker) := fun g p =>
    Additive.ofMul (Abelianization.of ⟨_, hmem g p⟩)
  have hκ : ∀ g h p, κ (g * h) p = κ g p + κ h (p + (φ g).toAdd) := fun g h p => by
    simp only [κ, ← ofMul_mul, ← map_mul]
    congr 2
    ext
    simp only [Subgroup.coe_mul, map_mul, toAdd_mul, ← add_assoc]
    group
  let δ : π → Λ →+ Additive (Abelianization φ.ker) := fun g =>
    (Finsupp.liftAddHom fun v => (zmultiplesHom _) (κ g (-v))).comp
      coeffAddEquiv.toAddMonoidHom
  have hδ : ∀ g v m, δ g (single v m) = m • κ g (-v) := fun g v m =>
    Finsupp.sum_single_index (zero_zsmul _)
  have hδmul : ∀ g h a, δ (g * h) a = δ h (w g * a) + δ g a := fun g h a => by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, map_add, map_add, hx, hy]; abel
    | single v m =>
      rw [hδ, hw, single_mul_single, one_mul, hδ, hδ, hκ, smul_add, add_comm (m • κ g _)]
      congr 3
      abel
  let Ψ : (π →₀ C) →+ Additive (Abelianization φ.ker) :=
    Finsupp.liftAddHom fun g => (δ g : C →+ _)
  have hΨ : ∀ g (a : Λ), Ψ (Finsupp.single g a) = δ g a := fun g a =>
    Finsupp.liftAddHom_apply_single _ g a
  have hΨb : ∀ x ∈ boundaries₁ C, Ψ x = 0 := by
    rintro _ ⟨y, rfl⟩
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single p a =>
      erw [d₂₁_single]
      rw [map_add, map_sub, hρ]
      erw [hΨ, hΨ, hΨ]
      rw [hδmul]
      abel
  have hΨK : ∀ a : φ.ker, Ψ (Finsupp.single (a : π) (1 : Λ)) =
      Additive.ofMul (Abelianization.of a) := fun a => by
    rw [hΨ, show (1 : Λ) = single 0 1 from rfl, hδ, one_smul]
    simp only [κ, neg_zero, zero_add, MonoidHom.mem_ker.1 a.2, toAdd_one, s, if_pos, one_mul,
      inv_one, mul_one]
  let R : Λ →+ Q := (Finsupp.liftAddHom fun v => (zmultiplesHom _) (q (s (-v)))).comp
    coeffAddEquiv.toAddMonoidHom
  have hR : ∀ v m, R (single v m) = m • q (s (-v)) := fun v m =>
    Finsupp.sum_single_index (zero_zsmul _)
  have hκq : ∀ g p, ∀ a : φ.ker, (a : π) = s p * g * (s (p + (φ g).toAdd))⁻¹ →
      q a = q (s p) + w (s p) • q g - q (s (p + (φ g).toAdd)) := fun g p a ha => by
    have hw' : w (s p * g) = w (s (p + (φ g).toAdd)) := by
      rw [hw, hw, map_mul, toAdd_mul, hs, hs]
    rw [ha, hq, hq, hw', hinv, ← sub_eq_add_neg]
  have hinvert : ∀ x : π →₀ C, ∀ a : φ.ker, Additive.ofMul (Abelianization.of a) = Ψ x →
      q a = (boundaries₁ C).mkQ x - R ((d₁₀ C).hom x) := by
    -- both sides are additive in the class
    let qK : φ.ker →* Multiplicative Q := MonoidHom.mk' (fun a => Multiplicative.ofAdd (q a))
      fun a b => (congrArg Multiplicative.ofAdd
        (by rw [Subgroup.coe_mul, hq, hwK, one_smul] : q (a * b : φ.ker) = q a + q b)).trans
          (ofAdd_add _ _)
    let G : Additive (Abelianization φ.ker) →+ Q :=
      MonoidHom.toAdditiveLeft (Abelianization.lift qK)
    suffices ∀ x, G (Ψ x) = (boundaries₁ C).mkQ x - R ((d₁₀ C).hom x) from fun x a ha => by
      rw [← this x, ← ha]
      rfl
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
    | single g a =>
      erw [hΨ, hsingle, d₁₀_single]
      rw [hρ]
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy, mul_add, add_sub_add_comm, map_add, add_smul]
        abel
      | single v m =>
        have hwv : (single v m : Λ) = (m : Λ) * w (s (-v)) := by
          rw [hw, hs, neg_neg, ← zsmul_eq_mul, smul_single, smul_eq_mul, mul_one]
        rw [hδ, map_zsmul, map_sub, hw, single_mul_single, one_mul, hR, hR,
          show G (κ g (-v)) = q (⟨_, hmem g (-v)⟩ : φ.ker) from rfl, hκq g (-v) _ rfl, hwv,
          mul_smul,
          Int.cast_smul_eq_zsmul, smul_sub, smul_add, neg_add, neg_neg, add_comm (φ g).toAdd]
        abel
  refine ⟨AddEquiv.ofBijective F ⟨(injective_iff_map_eq_zero F).2 fun y hy => ?_, fun z => ?_⟩,
    fun u c c' h => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a, Additive.ofMul (Abelianization.of a) = y := QuotientGroup.mk_surjective y
    rw [← hΨK a]
    exact hΨb _ ((H1π_eq_zero_iff _).1 hy)
  · induction z using H1_induction_on with
    | h x =>
      obtain ⟨a, ha⟩ : ∃ a, Additive.ofMul (Abelianization.of a) = Ψ x.1 :=
        QuotientGroup.mk_surjective _
      refine ⟨_, (hF a).trans (hF₀ ?_)⟩
      rw [hinvert x.1 a ha, show (d₁₀ C).hom x.1 = 0 from x.2, map_zero, sub_zero]
  · show F₀ c' = w u • F₀ c
    rw [← map_smul]
    refine hF₀ ?_
    rw [h, hq, hq, map_mul, hwK, mul_one, hinv, add_comm (q u), add_assoc, add_neg_cancel,
      add_zero]
    exact (map_smul _ _ _).symm

end Canon

end
