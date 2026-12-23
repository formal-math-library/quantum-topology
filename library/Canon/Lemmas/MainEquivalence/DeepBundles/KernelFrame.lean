import Canon.Lemmas.MainEquivalence.DeepBundles.CokernelFrame

/-!
# Frames of a kernel near a point

Let `d` be a surjective linear map between modules with a finite projective kernel. The relations of
`d` have coordinates near every point: together with `d` they determine the elements of the source.
Such coordinates may be extended to other rings.

## Main results

* `Module.exists_forall_nonempty_linearEquiv`: a finite projective module is free near a point.
* `LinearMap.exists_forall_bijective_prod`: coordinates for the relations near a point.
* `LinearMap.bijective_prod_baseChange`: coordinates after an extension of scalars.
-/

noncomputable section

open TensorProduct

/-- A finite projective module has a basis near every point with values in a field. -/
theorem Module.exists_forall_nonempty_linearEquiv {R M : Type*} (κ : Type*) [CommRing R] [Field κ]
    [Algebra R κ] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ g : R, algebraMap R κ g ≠ 0 ∧ ∃ m : ℕ, ∀ {R' : Type*} [CommRing R'] [Algebra R R'],
      IsUnit (algebraMap R R' g) → Nonempty (R' ⊗[R] M ≃ₗ[R'] (Fin m → R')) := by
  obtain ⟨v, hv, hs, hl⟩ := Submodule.exists_fun_fin_finrank_span_eq κ
    (Set.range fun x : M ↦ (1 : κ) ⊗ₜ[R] x)
  choose x hx using hv
  have hv (z) : (Fintype.linearCombination R x).baseChange κ z =
      Fintype.linearCombination κ v (TensorProduct.piScalarRight R κ κ _ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul s y => simp [Fintype.linearCombination_apply, ← hx, TensorProduct.tmul_sum,
        TensorProduct.smul_tmul']
  have hv' : Function.Bijective (Fintype.linearCombination κ v) := by
    refine ⟨hl.fintypeLinearCombination_injective, LinearMap.range_eq_top.1 ?_⟩
    rw [Fintype.range_linearCombination, hs, ← Set.image_univ]
    exact (Submodule.baseChange_span κ Set.univ).symm.trans (by
      rw [Submodule.span_univ, Submodule.baseChange_top])
  obtain ⟨g, hg, h, h'⟩ := LinearMap.exists_forall_smul_ker (κ := κ)
    (f := Fintype.linearCombination R x)
    ((funext hv : _ = _ ∘ _) ▸ hv'.comp (TensorProduct.piScalarRight R κ κ _).bijective)
  exact ⟨g, hg, _, fun hu ↦ ⟨(LinearEquiv.ofBijective _
    (LinearMap.bijective_baseChange_of_isUnit h h' hu)).symm ≪≫ₗ
      TensorProduct.piScalarRight R _ _ _⟩⟩

namespace LinearMap

variable {R R' M N K M' N' K' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K] [AddCommGroup M']
  [Module R' M'] [AddCommGroup N'] [Module R' N'] [AddCommGroup K'] [Module R' K']
  {d : M →ₗ[R] N} {d' : M' →ₗ[R'] N'}

/-- Semilinear maps from an extension of scalars are determined by the values at the images. -/
theorem ext_of_extension (e : R' ⊗[R] M ≃ₗ[R'] M') {S L : Type*} [CommRing S] {g : R' →+* S}
    [AddCommGroup L] [Module S L] {κ κ' : M' →ₛₗ[g] L}
    (h : ∀ x, κ (e (1 ⊗ₜ x)) = κ' (e (1 ⊗ₜ x))) : κ = κ' := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := e.surjective x
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smulₛₗ, map_smulₛₗ, h]

/-- Coordinates for the relations of a linear map after an extension of scalars. -/
theorem bijective_prod_baseChange {κ : M →ₗ[R] K} (hκ : Function.Bijective (d.prod κ)) :
    Function.Bijective ((d.baseChange R').prod (κ.baseChange R')) := by
  let E := (LinearEquiv.ofBijective _ hκ).baseChange R R' _ _ ≪≫ₗ
    TensorProduct.prodRight R R' R' _ _
  convert E.bijective using 1
  refine funext fun z ↦ ?_
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x => simp [E]

/-- Coordinates for the relations of a linear map may be carried along isomorphisms with an
extension of scalars. -/
theorem bijective_prod_comp_symm {κ : R' ⊗[R] M →ₗ[R'] K'}
    (hκ : Function.Bijective ((d.baseChange R').prod κ)) (e : R' ⊗[R] M ≃ₗ[R'] M')
    (e' : R' ⊗[R] N ≃ₗ[R'] N') (h : ∀ x, d' (e (1 ⊗ₜ x)) = e' (1 ⊗ₜ d x)) :
    Function.Bijective (d'.prod (κ ∘ₗ e.symm.toLinearMap)) := by
  have h' : d' = e'.toLinearMap ∘ₗ d.baseChange R' ∘ₗ e.symm.toLinearMap :=
    ext_of_extension e fun x ↦ by simp [h]
  refine (Function.Bijective.of_comp_iff _ e.bijective).1 ?_
  convert (e'.prodCongr (.refl R' K')).bijective.comp hκ using 1
  exact funext fun z ↦ by simp [h']

/-- The relations of a surjective map have coordinates near every point. -/
theorem exists_forall_bijective_prod (κ : Type*) [Field κ] [Algebra R κ] [Module.Projective R N]
    (hd : Function.Surjective d) [Module.Finite R d.ker] [Module.Projective R d.ker] :
    ∃ g : R, algebraMap R κ g ≠ 0 ∧ ∃ m : ℕ, ∀ {R' : Type*} [CommRing R'] [Algebra R R'],
      IsUnit (algebraMap R R' g) →
        ∃ κ : R' ⊗[R] M →ₗ[R'] (Fin m → R'), Function.Bijective ((d.baseChange R').prod κ) := by
  obtain ⟨g, hg, m, hm⟩ := Module.exists_forall_nonempty_linearEquiv (R := R) (M := d.ker) κ
  obtain ⟨σ, hσ⟩ := d.exists_rightInverse_of_surjective (range_eq_top.2 hd)
  have hκ := LinearMap.congr_fun
    (ClassicalLanglands.DetCohomology.Lattice.kerProjection_subtype hσ)
  refine ⟨g, hg, m, fun hu ↦ ?_⟩
  obtain ⟨ε⟩ := hm hu
  refine ⟨ε.toLinearMap ∘ₗ (ClassicalLanglands.DetCohomology.Lattice.kerProjection hσ).baseChange _,
    ?_⟩
  exact ((LinearEquiv.refl _ _).prodCongr ε).bijective.comp (bijective_prod_baseChange
    (equivProdOfSurjectiveOfIsCompl _ _ (range_eq_top.2 hd) (range_eq_of_proj hκ)
      (isCompl_of_proj hκ)).bijective)

end LinearMap

/-- Extensions of scalars of pairs with coefficients. -/
theorem TensorProduct.exists_prodEquiv {R R' M N M' N' : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M']
    [Module R' M'] [AddCommGroup N'] [Module R' N'] (e : R' ⊗[R] M ≃ₗ[R'] M')
    (e' : R' ⊗[R] N ≃ₗ[R'] N') (a : ℕ) :
    ∃ E : R' ⊗[R] ((M × N) × (Fin a → R)) ≃ₗ[R'] (M' × N') × (Fin a → R'), ∀ x y z,
      E (1 ⊗ₜ ((x, y), z)) = ((e (1 ⊗ₜ x), e' (1 ⊗ₜ y)), algebraMap R R' ∘ z) := by
  refine ⟨prodRight R R' R' _ _ ≪≫ₗ (prodRight R R' R' _ _ ≪≫ₗ e.prodCongr e').prodCongr
    (piScalarRight R R' R' (Fin a)), fun x y z ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, prodRight_tmul, LinearEquiv.prodCongr_apply,
    piScalarRight_apply, piScalarRightHom_tmul]
  exact Prod.ext rfl (funext fun j ↦ (Algebra.algebraMap_eq_smul_one _).symm)
