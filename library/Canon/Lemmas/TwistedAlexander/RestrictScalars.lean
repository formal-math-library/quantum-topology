import Canon.Lemmas.TwistedAlexander.Rational

/-!
# Group homology and the ring of scalars of the coefficients

The homology groups of a group `Γ` with coefficients in a module `A` over a ring depend, as
abelian groups, only on the action of `Γ` on the abelian group `A`: the inhomogeneous chains are
the finitely supported functions with values in `A`, with the same differentials whatever the
ring.  This file proves it for a module over the Laurent polynomials, read over the integers.

## Main statements

* `CategoryTheory.ShortComplex.moduleCatHomologyMapₛₗ_bijective`: a semilinear map of short
  complexes of modules that is onto on the left, bijective in the middle and injective on the
  right is bijective on homology.
* `groupHomology.mapₛₗ_bijective`: a bijective semilinear map of representations that commutes
  with the actions is bijective on group homology.
* `TwistedAlexanderB.nonempty_groupHomology_addEquiv_restrictScalars`: the homology of a
  representation over `ℤ[t^{±1}]` and of the same action read over `ℤ` are isomorphic groups.
-/

open CategoryTheory

universe v u u'

namespace CategoryTheory.ShortComplex

variable {k : Type u} {k' : Type u'} [Ring k] [Ring k'] {ι : k →+* k'}
  (S : ShortComplex (ModuleCat.{v} k)) (S' : ShortComplex (ModuleCat.{v} k'))
  (φ₁ : S.X₁ →ₛₗ[ι] S'.X₁) (φ₂ : S.X₂ →ₛₗ[ι] S'.X₂) (φ₃ : S.X₃ →ₛₗ[ι] S'.X₃)
  (h₁₂ : ∀ x, φ₂ (S.f.hom x) = S'.f.hom (φ₁ x)) (h₂₃ : ∀ x, φ₃ (S.g.hom x) = S'.g.hom (φ₂ x))

/-- If the left map of a semilinear map of short complexes is onto and the middle map is
injective, then the map on homology is injective. -/
theorem moduleCatHomologyMapₛₗ_injective (hs₁ : Function.Surjective φ₁)
    (hi₂ : Function.Injective φ₂) :
    Function.Injective (moduleCatHomologyMapₛₗ S S' φ₁ φ₂ φ₃ h₁₂ h₂₃) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (S.moduleCatHomologyLinearEquiv x)
  have hx' : x = S.moduleCatHomologyLinearEquiv.symm (Submodule.Quotient.mk z) := by
    rw [hz, LinearEquiv.symm_apply_apply]
  rw [hx', moduleCatHomologyMapₛₗ_symm_mk, LinearEquiv.map_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨y', hy'⟩ := hx
  have hy'' : S'.f.hom y' = φ₂ z.1 := congrArg Subtype.val hy'
  obtain ⟨y, rfl⟩ := hs₁ y'
  rw [hx', LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  refine ⟨y, Subtype.ext (hi₂ ?_)⟩
  change φ₂ (S.f.hom y) = φ₂ z.1
  rw [h₁₂, hy'']

/-- If the middle map of a semilinear map of short complexes is onto and the right map is
injective, then the map on homology is onto. -/
theorem moduleCatHomologyMapₛₗ_surjective (hs₂ : Function.Surjective φ₂)
    (hi₃ : Function.Injective φ₃) :
    Function.Surjective (moduleCatHomologyMapₛₗ S S' φ₁ φ₂ φ₃ h₁₂ h₂₃) := by
  intro y
  obtain ⟨z', hz'⟩ := Submodule.Quotient.mk_surjective _ (S'.moduleCatHomologyLinearEquiv y)
  obtain ⟨x₂, hx₂⟩ := hs₂ z'.1
  have hcyc : x₂ ∈ LinearMap.ker S.g.hom := by
    rw [LinearMap.mem_ker]
    apply hi₃
    rw [h₂₃, hx₂, LinearMap.mem_ker.mp z'.2, map_zero]
  refine ⟨S.moduleCatHomologyLinearEquiv.symm (Submodule.Quotient.mk ⟨x₂, hcyc⟩), ?_⟩
  have h4 : moduleCatCyclesMapₛₗ S S' φ₂ φ₃ h₂₃ ⟨x₂, hcyc⟩ = z' := Subtype.ext hx₂
  rw [moduleCatHomologyMapₛₗ_symm_mk, h4, hz', LinearEquiv.symm_apply_apply]

/-- A semilinear map of short complexes of modules that is onto on the left, bijective in the
middle and injective on the right is bijective on homology. -/
theorem moduleCatHomologyMapₛₗ_bijective (hs₁ : Function.Surjective φ₁)
    (hb₂ : Function.Bijective φ₂) (hi₃ : Function.Injective φ₃) :
    Function.Bijective (moduleCatHomologyMapₛₗ S S' φ₁ φ₂ φ₃ h₁₂ h₂₃) :=
  ⟨moduleCatHomologyMapₛₗ_injective S S' φ₁ φ₂ φ₃ h₁₂ h₂₃ hs₁ hb₂.1,
    moduleCatHomologyMapₛₗ_surjective S S' φ₁ φ₂ φ₃ h₁₂ h₂₃ hb₂.2 hi₃⟩

end CategoryTheory.ShortComplex

namespace groupHomology

open Finsupp Rep

variable {G : Type u} [Group G] {k k' : Type u} [CommRing k] [CommRing k'] {ι : k →+* k'}
  (A : Rep k G) (A' : Rep k' G) (f : A →ₛₗ[ι] A')
  (hf : ∀ (g : G) (a : A), f (A.ρ g a) = A'.ρ g (f a))

/-- A bijective semilinear map of representations of a group over two rings that commutes with
the actions induces a bijection on group homology. -/
theorem mapₛₗ_bijective (hb : Function.Bijective f) (n : ℕ) :
    Function.Bijective (mapₛₗ A A' f hf n) :=
  ShortComplex.moduleCatHomologyMapₛₗ_bijective _ _ _ _ _ _ _
    (mapRange_surjective f f.map_zero hb.2) (mapRange_bijective f f.map_zero hb)
    (mapRange_injective f f.map_zero hb.1)

end groupHomology

open scoped LaurentPolynomial

namespace TwistedAlexanderB

/-- **Group homology does not see the ring of scalars.**  For a representation `ρ` of a group
`Γ` on a module `A` over `ℤ[t^{±1}]` and the representation `ρ'` over `ℤ` with the same action
on the abelian group `A`, the homology groups of `Γ` with coefficients in `ρ` and in `ρ'` are
isomorphic as abelian groups. -/
theorem nonempty_groupHomology_addEquiv_restrictScalars {Γ : Type} [Group Γ] {A : Type}
    [AddCommGroup A] [Module ℤ[T;T⁻¹] A] (ρ : Representation ℤ[T;T⁻¹] Γ A)
    (ρ' : Representation ℤ Γ A) (h : ∀ g a, ρ' g a = ρ g a) (i : ℕ) :
    Nonempty (groupHomology (Rep.of ρ) i ≃+ groupHomology (Rep.of ρ') i) := by
  let f : Rep.of ρ' →ₛₗ[algebraMap ℤ ℤ[T;T⁻¹]] Rep.of ρ :=
    { toFun := fun a => a
      map_add' := fun _ _ => rfl
      map_smul' := fun n a => (algebraMap_smul ℤ[T;T⁻¹] n a).symm }
  exact ⟨(AddEquiv.ofBijective (groupHomology.mapₛₗ (Rep.of ρ') (Rep.of ρ) f h i)
    (groupHomology.mapₛₗ_bijective (Rep.of ρ') (Rep.of ρ) f h
      ⟨fun _ _ e => e, fun a => ⟨a, rfl⟩⟩ i)).symm⟩

end TwistedAlexanderB
