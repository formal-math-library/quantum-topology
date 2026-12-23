import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RatioUnits

/-!
# Units between squares of products

## Main results

* `MainEquivalence.existsUnique_square_eq_smul`
-/

universe u

open scoped TensorProduct

namespace MainEquivalence

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M M' N N' : Type u}
  [AddCommGroup M] [Module R M] [Module.Invertible R M] [AddCommGroup M'] [Module R M']
  [Module.Invertible R M'] [AddCommGroup N] [Module R N] [Module.Invertible R N] [AddCommGroup N']
  [Module R N'] [Module.Invertible R N'] {E E' D D' : Type u} [AddCommGroup E] [Module S E]
  [AddCommGroup E'] [Module S E'] [AddCommGroup D] [Module S D] [AddCommGroup D'] [Module S D']
  [Module.Invertible S D']

/-- **One unit compares the squares of products.**  Let `D` and `D'` be the squares of the lines `E`
and `E'`, and let `m` be products of `E` with maps of lines, with values in `E'`. -/
theorem existsUnique_square_eq_smul {q : E ⊗[S] E →ₗ[S] D} (hq : Function.Bijective q)
    {q' : E' ⊗[S] E' →ₗ[S] D'} (hq' : Function.Surjective q') {χ : (M →ₗ[R] M') →ₛₗ[σ] D}
    (hχ : Submodule.span S (Set.range χ) = ⊤) {m : (N →ₗ[R] N') →ₛₗ[σ] E →ₗ[S] E'}
    (hm : Submodule.span S {z | ∃ r x, m r x = z} = ⊤)
    {ψ : (M ⊗[R] (N ⊗[R] N) →ₗ[R] M' ⊗[R] (N' ⊗[R] N')) →ₛₗ[σ] D'}
    (hψ : Submodule.span S (Set.range ψ) = ⊤) :
    ∃! v : Sˣ, ∀ c r r' t, q t = χ c → q' (TensorProduct.map (m r) (m r') t) =
      (v : S) • ψ (TensorProduct.map c (TensorProduct.map r r')) := by
  have : Module.Invertible R (M →ₗ[R] M') := LanglandsSpectral.invertible_linearMap
  have : Module.Invertible R (N →ₗ[R] N') := LanglandsSpectral.invertible_linearMap
  let e := LinearEquiv.ofBijective q hq
  let φ' : (M →ₗ[R] M') ⊗[R] ((N →ₗ[R] N') ⊗[R] (N →ₗ[R] N')) →ₛₗ[σ] D' :=
    TensorProduct.lift (LinearMap.mk₂'ₛₗ σ σ
      (fun c w => q' (TensorProduct.map₂ m m w (e.symm (χ c)))) (by simp) (by simp) (by simp)
        (by simp))
  let h := (TensorProduct.congr (.refl R (M →ₗ[R] M')) (homTensorHomEquiv R N N N' N')).trans
    (homTensorHomEquiv R M (N ⊗[R] N) M' (N' ⊗[R] N'))
  have hφ' (c r r' t) (ht : q t = χ c) :
      φ' (c ⊗ₜ (r ⊗ₜ r')) = q' (TensorProduct.map (m r) (m r') t) := by
    have : e.symm (χ c) = t := (e.symm_apply_eq).2 ht.symm
    simp [φ', this]
  have h₁ : Submodule.span S (Set.range (ψ.comp h.toLinearMap)) = ⊤ := by
    rw [LinearMap.coe_comp, LinearEquiv.coe_coe, h.surjective.range_comp, hψ]
  have h₂ : Submodule.span S (Set.range φ') = ⊤ := by
    have h₃ (r r' t) : q' (TensorProduct.map (m r) (m r') t) ∈ Submodule.span S (Set.range φ') := by
      have h₄ : Submodule.span S (Set.range χ) ≤ (Submodule.span S (Set.range φ')).comap
          (q' ∘ₗ TensorProduct.map (m r) (m r') ∘ₗ e.symm.toLinearMap) :=
        Submodule.span_le.2 (by
          rintro _ ⟨c, rfl⟩
          exact Submodule.subset_span ⟨c ⊗ₜ (r ⊗ₜ r'), hφ' c r r' _ (e.apply_symm_apply _)⟩)
      have h₅ := h₄ (hχ ▸ Submodule.mem_top (x := e t))
      rwa [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        e.symm_apply_apply] at h₅
    have h₄ (y y') : q' (y ⊗ₜ y') ∈ Submodule.span S (Set.range φ') := by
      induction hm ▸ Submodule.mem_top (x := y) using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => simpa [TensorProduct.add_tmul] using add_mem ha hb
      | smul s a _ ha => simpa [← TensorProduct.smul_tmul'] using Submodule.smul_mem _ s ha
      | mem a h =>
        obtain ⟨r, x, rfl⟩ := h
        induction hm ▸ Submodule.mem_top (x := y') using Submodule.span_induction with
        | zero => simp
        | add a b _ _ ha hb => simpa [TensorProduct.tmul_add] using add_mem ha hb
        | smul s a _ ha => simpa using Submodule.smul_mem _ s ha
        | mem a h =>
          obtain ⟨r', x', rfl⟩ := h
          exact h₃ r r' (x ⊗ₜ x')
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨z, rfl⟩ := hq' z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa using add_mem (hx trivial) (hy trivial)
    | tmul y y' => exact h₄ y y'
  refine (existsUnique_congr fun v => ?_).1
    (SatakeTheory.CoarseFunctor.existsUnique_unit_smul_eq h₁ h₂)
  constructor
  · intro hv c r r' t ht
    rw [← hφ' c r r' t ht, hv]
    simp [h, Units.smul_def]
  · intro hv x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul c w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
      | tmul r r' =>
        rw [hφ' c r r' (e.symm (χ c)) (e.apply_symm_apply _), hv c r r' _ (e.apply_symm_apply _)]
        simp [h, Units.smul_def]

end MainEquivalence
