/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ModuleCone

/-!
# A module that retracts onto a free factorisation

Let `q : N → Ω ⊗ P` be a map of semilinear modules with an equivariant section on generators, and
let an odd semilinear operator `ι` preserve the kernel of `q` and have invertible anticommutator
with the differential there. Then the section corrects to an equivariant chain map `u` with
`q u = 1`, and `u q` is equivariantly homotopic to the identity by a homotopy killed by `q`. So
the cone of `q` has an equivariant contraction, and is acyclic from every free factorisation.

## Main results

* `OblomkovRozansky.isTotallyAcyclicFrom_of_contraction`.
* `OblomkovRozansky.isTotallyAcyclicFrom_retraction`.
-/

noncomputable section

namespace OblomkovRozansky

open MatrixFactorization MatrixFactorization.Perturbation TensorProduct

variable {K : Type*} [Field K] {Ω : Type*} [Ring Ω] [Algebra K Ω] {S : Type*} [Monoid S]
  {W P N : Type*} [AddCommGroup W] [Module K W] [AddCommGroup P] [Module K P] [AddCommGroup N]
  [Module K N] [Module Ω N] [IsScalarTower K Ω N] {σ : Ω →ₐ[K] Ω} {d : Ω →ₗ[K] Ω} {F : Ω}
  {χ : S →* Kˣ} {ρ : S →* Module.End K W} {ρN : S →* Module.End K N}
  {DX : Module.End K (Ω ⊗[K] W)} {D : Module.End K N}

/-- The cycles of a contractible module are boundaries. -/
theorem isExactFrom_of_contraction {τ τ' : Ω →ₐ[K] Ω} (hτ : σ.comp τ' = τ) (c : K)
    {H : Module.End K N} (hH : ∀ (ω : Ω) x, H (ω • x) = σ ω • H x)
    (hHρ : IntertwinesUpTo ρN ρN χ⁻¹ H) (hDH : ∀ x, D (H x) + H (D x) = x) :
    IsExactFrom χ ρ DX τ τ' c ρN D := by
  intro θ h hh hc
  refine ⟨H ∘ₗ h, inv_mul_cancel_left χ θ ▸ IntertwinesUpTo.comp hHρ hh, LinearMap.ext fun w => ?_⟩
  have he : ∀ z, extend τ (H ∘ₗ h) z = H (extend τ' h z) := fun z => by
    induction z with
    | zero => simp
    | tmul ω v => simp [hH, ← hτ]
    | add x y hx hy => simp [hx, hy]
  have hz := LinearMap.congr_fun hc w
  rw [homDifferential_apply, LinearMap.zero_apply, neg_smul, add_neg_eq_zero] at hz
  rw [homDifferential_apply, he, ← map_smul, ← hz, LinearMap.comp_apply, hDH]

/-- A contractible module is acyclic in every degree. -/
theorem isTotallyAcyclicFrom_of_contraction (hσσ : ∀ ω, σ (σ ω) = ω) {H : Module.End K N}
    (hH : ∀ (ω : Ω) x, H (ω • x) = σ ω • H x) (hHρ : IntertwinesUpTo ρN ρN χ⁻¹ H)
    (hDH : ∀ x, D (H x) + H (D x) = x) : IsTotallyAcyclicFrom σ χ ρ DX ρN D :=
  ⟨isExactFrom_of_contraction (AlgHom.comp_id σ) 1 hH hHρ hDH,
    isExactFrom_of_contraction (AlgHom.ext hσσ : σ.comp σ = AlgHom.id K Ω) (-1) hH hHρ hDH⟩

variable {a : S →* Module.End K Ω} {ρP : S →* Module.End K P} {DP : Module.End K (Ω ⊗[K] P)}

/-- **A retraction with contractible kernel.** If `ι` contracts the kernel of the retraction `q`,
the cone of `q` is acyclic in every degree from every free factorisation. -/
theorem isTotallyAcyclicFrom_retraction (hN : IsSemilinearFactor σ d F D)
    (hP : IsSemilinearFactor σ d F DP) (hσσ : ∀ ω, σ (σ ω) = ω)
    (hσd : ∀ ω, σ (d ω) = -d (σ ω)) (hσF : σ F = F) (ha1 : ∀ s, a s 1 = 1)
    (hsmul : ∀ s ω x, ρN s (ω • x) = a s ω • ρN s x) (hD : IntertwinesUpTo ρN ρN χ D)
    (hDP : IntertwinesUpTo (tensorAction a ρP) (tensorAction a ρP) χ DP)
    {q : N →ₗ[K] Ω ⊗[K] P} (hqlin : ∀ (ω : Ω) x, q (ω • x) = ω • q x)
    (hqD : ∀ x, q (D x) = DP (q x)) (hqρ : IntertwinesUpTo ρN (tensorAction a ρP) 1 q)
    {v : P →ₗ[K] N} (hqv : ∀ p, q (v p) = 1 ⊗ₜ p) (hvρ : IntertwinesUpTo ρP ρN 1 v)
    {ι : Module.End K N} (hι : ∀ (ω : Ω) x, ι (ω • x) = σ ω • ι x)
    (hιρ : IntertwinesUpTo ρN ρN χ⁻¹ ι) (hιq : ∀ x, q x = 0 → q (ι x) = 0)
    (hbij : Set.BijOn (fun x => D (ι x) + ι (D x)) {x | q x = 0} {x | q x = 0}) :
    IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ (tensorAction a ρP) ρN)
      (moduleConeOperator σ DP D q) := by
  set Λ : Module.End K N := D * ι + ι * D with hΛ
  have hΛa : ∀ x, Λ x = D (ι x) + ι (D x) := fun x => rfl
  have hΛω : ∀ (ω : Ω) x, Λ (ω • x) = ω • Λ x := fun ω x => by
    simp only [hΛa, hι, hN.map_smul, hσσ, hσd, map_add, smul_add, neg_smul]
    abel
  have hΛD : ∀ x, Λ (D x) = D (Λ x) := fun x => by
    simp only [hΛa, map_add, hN.sq, hι, hσF]
    abel
  have hΛρ : ∀ s x, ρN s (Λ x) = Λ (ρN s x) := fun s x => by
    simp only [hΛa, map_add, hD s, hιρ s, map_smul, MonoidHom.inv_apply, smul_smul]
    simp
  -- the projection to the kernel along the section
  have hqe : ∀ {w : P →ₗ[K] N}, (∀ p, q (w p) = 1 ⊗ₜ p) → ∀ y,
      q (extend (AlgHom.id K Ω) w y) = y := fun {w} hw y => by
    induction y with
    | zero => simp
    | tmul ω p => simp [hqlin, hw, smul_tmul', smul_eq_mul]
    | add x y hx hy => simp [hx, hy]
  set E : Module.End K N := LinearMap.id - extend (AlgHom.id K Ω) v ∘ₗ q with hE
  have hqE : ∀ x, q (E x) = 0 := fun x => by simp [hE, hqe hqv]
  have hE0 : ∀ x, q x = 0 → E x = x := fun x hx => by simp [hE, hx]
  let Λ' : Module.End K (LinearMap.ker q) := Λ.restrict fun x hx => hbij.mapsTo hx
  have hΛ' : Function.Bijective Λ' :=
    ⟨fun x y h => Subtype.ext (hbij.injOn x.2 y.2 (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, e⟩ := hbij.surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩
  obtain ⟨J, hqJ, hΛJ⟩ : ∃ J : Module.End K N, (∀ x, q (J x) = 0) ∧ ∀ x, Λ (J x) = E x := by
    let e := LinearEquiv.ofBijective Λ' hΛ'
    let p := E.codRestrict (LinearMap.ker q) fun x => LinearMap.mem_ker.2 (hqE x)
    exact ⟨(LinearMap.ker q).subtype ∘ₗ e.symm.toLinearMap ∘ₗ p, fun x => (e.symm (p x)).2,
      fun x => congrArg Subtype.val (e.apply_symm_apply (p x))⟩
  have hJ : ∀ {x y}, q x = 0 → Λ x = E y → J y = x := fun {x y} hx h =>
    hbij.injOn (hqJ y) hx ((hΛJ y).trans h.symm)
  have hJΛ : ∀ x, q x = 0 → J (Λ x) = x := fun x hx => hJ hx (hE0 _ (hbij.mapsTo hx)).symm
  have hJω : ∀ (ω : Ω) x, J (ω • x) = ω • J x := fun ω x => hJ (by rw [hqlin, hqJ, smul_zero])
    (by simp [hΛω, hΛJ, hE, smul_sub, hqlin, extend_smul])
  have hJρ : IntertwinesUpTo ρN ρN 1 J := fun s x => by
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    refine (hJ ?_ ?_).symm
    · simpa [hqJ] using (hqρ s (J x)).symm
    · rw [← hΛρ, hΛJ]
      have h2 := hqρ s x
      simp only [MonoidHom.one_apply, Units.val_one, one_smul] at h2
      have h1 := intertwinesUpTo_extend (a := a) hsmul (τ := AlgHom.id K Ω) (fun _ _ => rfl) hvρ s
        (q x)
      simp only [MonoidHom.one_apply, Units.val_one, one_smul] at h1
      simp [hE, h1, h2]
  have hJD : ∀ x, q x = 0 → J (D x) = D (J x) := fun x hx =>
    hJ (by rw [hqD, hqJ, map_zero])
      (by rw [hΛD, hΛJ, hE0 x hx, hE0 _ (by rw [hqD, hx, map_zero])])
  -- the corrected section
  set k := homDifferential D DP (AlgHom.id K Ω) (-1) v with hk
  have hka : ∀ p, k p = D (v p) - extend (AlgHom.id K Ω) v (DP (1 ⊗ₜ p)) := fun p => by
    rw [hk, homDifferential_apply, neg_smul, one_smul, sub_eq_add_neg]
  have hqk : ∀ p, q (k p) = 0 := fun p => by rw [hka, map_sub, hqD, hqv, hqe hqv, sub_self]
  have hDk : ∀ p, D (k p) = -extend σ k (DP (1 ⊗ₜ p)) := fun p => by
    have h := LinearMap.congr_fun (homDifferential_odd_even hN hP v) p
    rw [← hk, homDifferential_apply, one_smul, LinearMap.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left h
  set u : P →ₗ[K] N := v - J ∘ₗ ι ∘ₗ k with hu
  have hqu : ∀ p, q (u p) = 1 ⊗ₜ p := fun p => by simp [hu, hqv, hqJ]
  have hJιk : ∀ z, extend (AlgHom.id K Ω) (J ∘ₗ ι ∘ₗ k) z = J (ι (extend σ k z)) := fun z => by
    induction z with
    | zero => simp
    | tmul ω p => simp [hι, hσσ, hJω]
    | add x y hx hy => simp [hx, hy]
  have hchain : homDifferential D DP (AlgHom.id K Ω) (-1) u = 0 := LinearMap.ext fun p => by
    have h1 : D (J (ι (k p))) = k p - J (ι (D (k p))) := by
      rw [eq_sub_iff_add_eq, ← hJD _ (hιq _ (hqk p)), ← map_add]
      exact hJΛ _ (hqk p)
    rw [LinearMap.zero_apply, homDifferential_apply, neg_smul, one_smul, hu, extend_sub,
      LinearMap.sub_apply, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
      LinearMap.comp_apply, h1, hDk, map_neg, map_neg, hka, hJιk]
    abel
  have huρ : IntertwinesUpTo ρP ρN 1 u := by
    have hkρ : IntertwinesUpTo ρP ρN χ k := fun s p => by
      have h1 := IntertwinesUpTo.comp hD hvρ s p
      have h2 := IntertwinesUpTo.comp
        (intertwinesUpTo_extend (a := a) hsmul (τ := AlgHom.id K Ω) (fun _ _ => rfl) hvρ)
        (IntertwinesUpTo.comp hDP (intertwinesUpTo_mk ha1)) s p
      simp only [MonoidHom.mul_apply, MonoidHom.one_apply, mul_one, one_mul, LinearMap.comp_apply,
        TensorProduct.mk_apply] at h1 h2 ⊢
      simp only [hka, map_sub, h1, h2, smul_sub]
    intro s p
    have h := IntertwinesUpTo.comp hJρ (IntertwinesUpTo.comp hιρ hkρ) s p
    have h' := hvρ s p
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, inv_mul_cancel, mul_one,
      MonoidHom.one_apply, Units.val_one, one_smul, LinearMap.comp_apply] at h h' ⊢
    simp [hu, h, h']
  -- the homotopy from `u q` to the identity and the contraction of the cone
  set E' : Module.End K N := LinearMap.id - extend (AlgHom.id K Ω) u ∘ₗ q with hE'
  have hqE' : ∀ x, q (E' x) = 0 := fun x => by simp [hE', hqe hqu]
  set hom : Module.End K N := J ∘ₗ ι ∘ₗ E' with hhom
  have hhomω : ∀ (ω : Ω) x, hom (ω • x) = σ ω • hom x := fun ω x => by
    simp [hhom, hE', smul_sub, hqlin, extend_smul, hι, hJω]
  have hu' := intertwinesUpTo_extend (a := a) hsmul (τ := AlgHom.id K Ω) (fun _ _ => rfl) huρ
  have hhomρ : IntertwinesUpTo ρN ρN χ⁻¹ hom := fun s x => by
    have h3 := IntertwinesUpTo.comp hJρ hιρ s (E' x)
    have h1 := hu' s (q x)
    have h2 := hqρ s x
    simp only [MonoidHom.mul_apply, MonoidHom.one_apply, one_mul, Units.val_one, one_smul,
      LinearMap.comp_apply] at h1 h2 h3
    simp only [hhom, LinearMap.comp_apply, h3]
    simp [hE', h1, h2]
  have hhomD : ∀ x, D (hom x) + hom (D x) = x - extend (AlgHom.id K Ω) u (q x) := fun x => by
    have hE'D : E' (D x) = D (E' x) := by
      simp only [hE', LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, hqD,
        extend_comm hN hP hchain]
    show D (J (ι (E' x))) + J (ι (E' (D x))) = E' x
    rw [hE'D, ← hJD _ (hιq _ (hqE' x)), ← map_add]
    exact hJΛ _ (hqE' x)
  let H : Module.End K ((Ω ⊗[K] P) × Twisted σ N) :=
    (0 : (Ω ⊗[K] P) × Twisted σ N →ₗ[K] Ω ⊗[K] P).prod ((toTwisted σ N).toLinearMap ∘ₗ
      (extend (AlgHom.id K Ω) u ∘ₗ LinearMap.fst K _ _ -
        hom ∘ₗ (toTwisted σ N).symm.toLinearMap ∘ₗ LinearMap.snd K _ _))
  have hHa : ∀ (y : Ω ⊗[K] P) (x : N), H (y, toTwisted σ N x) =
      (0, toTwisted σ N (extend (AlgHom.id K Ω) u y - hom x)) := fun y x => by simp [H]
  refine isTotallyAcyclicFrom_of_contraction hσσ (H := H) (fun ω x => ?_) (fun s x => ?_)
    fun x => ?_
  · obtain ⟨y, x⟩ := x
    obtain ⟨x, rfl⟩ := (toTwisted σ N).surjective x
    rw [Prod.smul_mk, smul_toTwisted, hHa, hHa, Prod.smul_mk, smul_zero, smul_toTwisted]
    simp [extend_smul, hhomω, hσσ, smul_sub]
  · obtain ⟨y, x⟩ := x
    obtain ⟨x, rfl⟩ := (toTwisted σ N).surjective x
    have h1 := hu' s y
    simp only [MonoidHom.one_apply, Units.val_one, one_smul] at h1
    simp only [hHa, moduleConeAction_apply, LinearEquiv.symm_apply_apply, ← map_smul, hhomρ s x,
      map_sub, h1, Prod.smul_mk, map_zero, smul_zero, smul_sub, MonoidHom.inv_apply]
  · obtain ⟨y, x⟩ := x
    obtain ⟨x, rfl⟩ := (toTwisted σ N).surjective x
    simp only [hHa, moduleConeOperator_apply, LinearEquiv.symm_apply_apply, ← map_neg,
        Prod.mk_add_mk]
    refine Prod.ext ?_ ?_
    · simp [hhom, hqJ, hqe hqu]
    · dsimp only
      rw [← map_add]
      refine congrArg _ ?_
      simp only [map_sub, map_add, map_neg, extend_comm hN hP hchain]
      linear_combination (norm := module) hhomD x

end OblomkovRozansky
