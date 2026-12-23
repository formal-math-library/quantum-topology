import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Logarithm

/-!
# Forms on a factor of a product of Lie rings

A map of flat connections on a product of Lie rings over a field, which the Lie rings kill, is a
quasi-isomorphism on forms if it is one on forms on the second factor.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.isFlatConnection_restrictRight`: the restriction to the second
  factor.
* `SatakeTheory.CoarseFunctor.Fibres.quasiIso_formsMap_of_restrictRight`: quasi-isomorphisms.
-/

universe u v v' w

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm

noncomputable section

namespace SatakeTheory.CoarseFunctor.Fibres

/-- Exactness of the complex of forms passes along isomorphisms of flat connections. -/
theorem acyclic_forms_of_linearEquiv {A : Type*} [CommRing A] {L : Type*} [LieRing L] [Module A L]
    [LieRingModule L A] [LieRinehartRing A L] {N N' : Type w} [AddCommGroup N] [Module A N]
    [LieRingModule L N] [IsFlatConnection A L N] [AddCommGroup N'] [Module A N']
    [LieRingModule L N'] [IsFlatConnection A L N'] (e : N ≃ₗ[A] N')
    (he : ∀ (x : L) n, e ⁅x, n⁆ = ⁅x, e n⁆) (h : (formsComplex A ℤ L N).Acyclic) :
    (formsComplex A ℤ L N').Acyclic := by
  obtain ⟨h₀, h₁⟩ := acyclic_forms_iff.1 h
  have he' (x : L) (n : N') : (e.symm : N' →ₗ[A] N) ⁅x, n⁆ = ⁅x, (e.symm : N' →ₗ[A] N) n⁆ :=
    e.injective (by simp [he])
  have hd (p : ℕ) {θ : L [⋀^Fin p]→ₗ[A] N'} (hθ : diff p θ = 0) :
      diff p ((e.symm : N' →ₗ[A] N).compAlternatingMap θ) = 0 := by
    rw [Point.diff_compAlternatingMap he', hθ]
    exact AlternatingMap.ext fun _ => map_zero e.symm
  refine acyclic_forms_iff.2 ⟨fun θ hθ => ?_, fun p θ hθ => ?_⟩
  · exact AlternatingMap.ext fun v => e.symm.injective
      ((DFunLike.congr_fun (h₀ _ (hd 0 hθ)) v).trans (map_zero e.symm).symm)
  · obtain ⟨η, hη⟩ := h₁ p _ (hd (p + 1) hθ)
    refine ⟨(e : N →ₗ[A] N').compAlternatingMap η, ?_⟩
    rw [Point.diff_compAlternatingMap (g := (e : N →ₗ[A] N')) he, hη]
    exact AlternatingMap.ext fun v => e.apply_symm_apply (θ v)

section Restrict

variable {k : Type u} [Field k] {G : Type v} {H : Type v'} [LieRing G] [LieRing H]
  [Module k G] [Module k H] [LieRingModule (G × H) k] [LieRinehartRing k (G × H)]
  (hk : ∀ (x : G × H) (a : k), ⁅x, a⁆ = 0)

include hk

/-- If a product of Lie rings acts trivially on a field, the second factor is a Lie–Rinehart
ring. -/
theorem lieRinehartRing_restrictRight :
    letI := restrictRightModule G H k
    LieRinehartRing k H :=
  letI := restrictRightModule G H k
  have hk' (y : H) (a : k) : ⁅y, a⁆ = 0 := hk _ a
  { lie_smul_eq_mul' := fun a b y => by rw [hk', hk', mul_zero]
    leibniz_mul_right' := fun y a b => by rw [hk', hk', hk', smul_zero, zero_mul, add_zero]
    leibniz_smul_right' := fun y z a => by
      have h := congrArg Prod.snd
        (LieRinehartRing.leibniz_smul_right' ((0, y) : G × H) ((0, z) : G × H) a)
      rw [hk] at h
      rw [hk']
      simpa using h }

/-- A flat connection on a product of Lie rings, restricted to the second factor. -/
theorem isFlatConnection_restrictRight (N : Type*) [AddCommGroup N] [Module k N]
    [LieRingModule (G × H) N] [IsFlatConnection k (G × H) N] :
    letI := restrictRightModule G H k
    letI := lieRinehartRing_restrictRight hk
    letI := restrictRightModule G H N
    IsFlatConnection k H N :=
  letI := restrictRightModule G H k
  letI := lieRinehartRing_restrictRight hk
  letI := restrictRightModule G H N
  { smul_lie := fun a y n => by
      have h := IsFlatConnection.smul_lie a ((0, y) : G × H) n
      rwa [Prod.smul_mk, smul_zero] at h
    lie_smul := fun y a n => IsFlatConnection.lie_smul ((0, y) : G × H) a n }

end Restrict

section Product

variable {k : Type u} [Field k] [CharZero k] {G : Type v} {H : Type v'} [LieRing G] [LieRing H]
  [Module k G] [Module k H] [LieRingModule (G × H) k] [LieRinehartRing k (G × H)]
  [LieRingModule H k] [LieRinehartRing k H] [Module.Finite k (G × H)] [Module.Finite k H]
  {N N' N₁ N₁' : Type w} [AddCommGroup N] [Module k N] [LieRingModule (G × H) N]
  [IsFlatConnection k (G × H) N] [AddCommGroup N'] [Module k N'] [LieRingModule (G × H) N']
  [IsFlatConnection k (G × H) N'] [AddCommGroup N₁] [Module k N₁] [LieRingModule H N₁]
  [IsFlatConnection k H N₁] [AddCommGroup N₁'] [Module k N₁'] [LieRingModule H N₁']
  [IsFlatConnection k H N₁']

/-- **Quasi-isomorphisms on forms on the second factor** of a product of Lie rings are
quasi-isomorphisms on forms on the product. -/
theorem quasiIso_formsMap_of_restrictRight (hk : ∀ (x : G × H) (a : k), ⁅x, a⁆ = 0)
    (hk' : ∀ (y : H) (a : k), ⁅y, a⁆ = 0) {f : N →ₗ[k] N'} (hf : IsHorizontal ℤ (G × H) f)
    {f₁ : N₁ →ₗ[k] N₁'} (hf₁ : IsHorizontal ℤ H f₁) (hinj : Function.Injective f₁)
    (e : N₁ ≃ₗ[k] N) (e' : N₁' ≃ₗ[k] N') (he' : ∀ (y : H) n, e' ⁅y, n⁆ = ⁅((0, y) : G × H), e' n⁆)
    (hee' : ∀ n, f (e n) = e' (f₁ n)) (h : QuasiIso (formsMap hf₁)) : QuasiIso (formsMap hf) := by
  have hr : (LinearMap.range f₁).map (e' : N₁' →ₗ[k] N') = LinearMap.range f := by
    ext n
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨e n, hee' n⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨e.symm n, rfl⟩, by rw [LinearEquiv.coe_coe, ← hee', e.apply_symm_apply]⟩
  let g : HorizontalCokernel hf₁ ≃ₗ[k] HorizontalCokernel hf :=
    Submodule.Quotient.equiv (LinearMap.range f₁) (LinearMap.range f) e' hr
  let _ : LieRingModule H (HorizontalCokernel hf) := restrictRightModule G H _
  have : IsFlatConnection k H (HorizontalCokernel hf) :=
    { smul_lie := fun a y n => by
        have h := IsFlatConnection.smul_lie a ((0, y) : G × H) n
        rwa [Prod.smul_mk, smul_zero] at h
      lie_smul := fun y a n => by
        rw [hk', ← hk (0, y) a]
        exact IsFlatConnection.lie_smul ((0, y) : G × H) a n }
  have hg (y : H) (n : HorizontalCokernel hf₁) : g ⁅y, n⁆ = ⁅y, g n⁆ := by
    obtain ⟨n, rfl⟩ := HorizontalCokernel.mk_surjective _ n
    exact congrArg (HorizontalCokernel.mk hf) (he' y n)
  have hac := acyclic_forms_iff.1 (acyclic_forms_of_linearEquiv g hg
    ((shortExact_forms hf₁ (HorizontalCokernel.isHorizontal_mk hf₁)
      (HorizontalCokernel.exact_mk hf₁) hinj (HorizontalCokernel.mk_surjective hf₁)).acyclic_X₃ h))
  refine quasiIso_formsMap hf (fun n n' hn => ?_) (acyclic_forms_iff.2
    (Spencer.exact_prod (fun _ _ => rfl) hk' hac.2 hac.1))
  obtain ⟨n, rfl⟩ := e.surjective n
  obtain ⟨n', rfl⟩ := e.surjective n'
  rw [hee', hee'] at hn
  exact congrArg e (hinj (e'.injective hn))

end Product

end SatakeTheory.CoarseFunctor.Fibres
