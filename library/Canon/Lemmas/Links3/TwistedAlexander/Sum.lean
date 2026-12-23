/-
Twisted Alexander modules of groups under maps of the coefficients.
-/
import Canon.Lemmas.GroupHomology.DirectSum
import Canon.Published3.TwistedAlexander.Group

/-!
# Twisted Alexander modules under maps of the coefficients

Let a group `G` act on modules `V` and `W` over a commutative ring `R`, and let `φ : G → ℤ` be a
homomorphism.

* A linear map `V → W` that commutes with the actions induces a morphism from `V[t^{±1}]` to
  `W[t^{±1}]` (`Published3.TwistedAlexander.coefficientMap`) and a linear map of twisted Alexander
  modules (`Published3.TwistedAlexander.moduleMap`).
* The twisted Alexander module of `V × W` is the product of those of `V` and `W`, through the maps
  that the two projections induce (`bijective_moduleMap_fst_prod_snd`).
-/

open CategoryTheory TwistedAlexanderB
open scoped LaurentPolynomial

noncomputable section

namespace Published3.TwistedAlexander

variable {G R V W : Type} [Group G] [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] (φ : G →* Multiplicative ℤ)

section Map

variable {ρ : Representation R G V} {σ : Representation R G W} (f : V →ₗ[R] W)
  (hf : ∀ g, f ∘ₗ ρ g = σ g ∘ₗ f)

/-- The morphism from `V[t^{±1}]` to `W[t^{±1}]` that is induced by a linear map `V → W` that
commutes with the actions of `G`. -/
def coefficientMap : Rep.of (coefficientRep φ ρ) ⟶ Rep.of (coefficientRep φ σ) :=
  Rep.ofHom ⟨f.baseChange R[T;T⁻¹], fun g => by
    change f.baseChange R[T;T⁻¹] ∘ₗ
        ((LaurentPolynomial.T (φ g).toAdd : R[T;T⁻¹]) • (ρ g).baseChange R[T;T⁻¹]) =
      ((LaurentPolynomial.T (φ g).toAdd : R[T;T⁻¹]) • (σ g).baseChange R[T;T⁻¹]) ∘ₗ
        f.baseChange R[T;T⁻¹]
    rw [LinearMap.comp_smul, LinearMap.smul_comp, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, hf g]⟩

/-- The linear map of twisted Alexander modules that is induced by a linear map `V → W` that
commutes with the actions of `G`. -/
def moduleMap (i : ℕ) : groupAlexanderModule φ ρ i →ₗ[R[T;T⁻¹]] groupAlexanderModule φ σ i :=
  (groupHomology.map (B := Rep.of (coefficientRep φ σ)) (MonoidHom.id G)
    (coefficientMap φ f hf) i).hom

end Map

section Functoriality

variable {U : Type} [AddCommGroup U] [Module R U] {ρ : Representation R G V}
  {σ : Representation R G W} {τ : Representation R G U} (i : ℕ)

/-- The map that the identity induces is the identity. -/
theorem moduleMap_id (x : groupAlexanderModule φ ρ i) :
    moduleMap φ (ρ := ρ) (σ := ρ) LinearMap.id (fun _ => rfl) i x = x := by
  have h : coefficientMap φ (ρ := ρ) (σ := ρ) LinearMap.id (fun _ => rfl) = 𝟙 _ :=
    Rep.hom_ext (Representation.IntertwiningMap.ext LinearMap.baseChange_id)
  rw [moduleMap, h]
  exact ConcreteCategory.congr_hom (groupHomology.map_id (A := Rep.of (coefficientRep φ ρ)) i) x

/-- The map that the zero map induces is zero. -/
theorem moduleMap_zero (x : groupAlexanderModule φ ρ i) :
    moduleMap φ (ρ := ρ) (σ := σ) 0 (fun g => (LinearMap.comp_zero (σ g)).symm) i x = 0 := by
  have h : coefficientMap φ (ρ := ρ) (σ := σ) 0 (fun g => (LinearMap.comp_zero (σ g)).symm) = 0 :=
    Rep.hom_ext (Representation.IntertwiningMap.ext LinearMap.baseChange_zero)
  rw [moduleMap, h]
  exact ConcreteCategory.congr_hom (groupHomology.map_id_zero (Rep.of (coefficientRep φ ρ))
    (Rep.of (coefficientRep φ σ)) i) x

/-- The maps of twisted Alexander modules compose. -/
theorem moduleMap_moduleMap (f : V →ₗ[R] W) (hf : ∀ g, f ∘ₗ ρ g = σ g ∘ₗ f) (f' : W →ₗ[R] U)
    (hf' : ∀ g, f' ∘ₗ σ g = τ g ∘ₗ f') (hff' : ∀ g, (f' ∘ₗ f) ∘ₗ ρ g = τ g ∘ₗ f' ∘ₗ f)
    (x : groupAlexanderModule φ ρ i) :
    moduleMap φ f' hf' i (moduleMap φ f hf i x) = moduleMap φ (f' ∘ₗ f) hff' i x := by
  have h : coefficientMap φ f hf ≫ coefficientMap φ f' hf' = coefficientMap φ (f' ∘ₗ f) hff' :=
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.baseChange_comp _ _).symm)
  rw [moduleMap, moduleMap, moduleMap, ← h]
  exact groupHomology.map_id_comp_apply _ _ i x

end Functoriality

variable (ρ : Representation R G V) (σ : Representation R G W)

/-- The twisted Alexander module of `V × W` is the product of those of `V` and `W`. -/
theorem bijective_moduleMap_fst_prod_snd (i : ℕ) : Function.Bijective
    ((moduleMap φ (ρ := ρ.prod σ) (σ := ρ) (LinearMap.fst R V W) (fun _ => rfl) i).prod
      (moduleMap φ (ρ := ρ.prod σ) (σ := σ) (LinearMap.snd R V W) (fun _ => rfl) i)) := by
  let i₁ : Rep.of (coefficientRep φ ρ) ⟶ Rep.of (coefficientRep φ (ρ.prod σ)) :=
    coefficientMap φ (LinearMap.inl R V W) fun g => by ext <;> simp
  let i₂ : Rep.of (coefficientRep φ σ) ⟶ Rep.of (coefficientRep φ (ρ.prod σ)) :=
    coefficientMap φ (LinearMap.inr R V W) fun g => by ext <;> simp
  let p₁ : Rep.of (coefficientRep φ (ρ.prod σ)) ⟶ Rep.of (coefficientRep φ ρ) :=
    coefficientMap φ (LinearMap.fst R V W) fun _ => rfl
  let p₂ : Rep.of (coefficientRep φ (ρ.prod σ)) ⟶ Rep.of (coefficientRep φ σ) :=
    coefficientMap φ (LinearMap.snd R V W) fun _ => rfl
  refine (groupHomology.prodEquiv i₁ i₂ p₁ p₂ ?_ ?_ ?_ ?_ ?_ i).bijective
  all_goals refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  · refine (LinearMap.baseChange_comp _ _).symm.trans ?_
    rw [LinearMap.fst_comp_inl]
    exact LinearMap.baseChange_id
  · refine (LinearMap.baseChange_comp _ _).symm.trans ?_
    rw [LinearMap.snd_comp_inr]
    exact LinearMap.baseChange_id
  · refine (LinearMap.baseChange_comp _ _).symm.trans ?_
    rw [LinearMap.snd_comp_inl]
    exact LinearMap.baseChange_zero
  · refine (LinearMap.baseChange_comp _ _).symm.trans ?_
    rw [LinearMap.fst_comp_inr]
    exact LinearMap.baseChange_zero
  · change (LinearMap.inl R V W).baseChange R[T;T⁻¹] ∘ₗ (LinearMap.fst R V W).baseChange R[T;T⁻¹] +
      (LinearMap.inr R V W).baseChange R[T;T⁻¹] ∘ₗ (LinearMap.snd R V W).baseChange R[T;T⁻¹] =
        LinearMap.id
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_add,
      ← LinearMap.baseChange_id]
    congr 1
    ext <;> simp

end Published3.TwistedAlexander

end
