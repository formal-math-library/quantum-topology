import Canon.Lemmas.Algebra.Module.DivisibleInjective
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.InjectiveFunctions
import Canon.Lemmas.SatakeTheory.MainEquivalence.TorsionMaps

/-!
# The quotient of an injective module by its torsion

Let `E` be an injective module over the differential operators of a smooth algebra, and let `F` be
its quotient by the elements killed by a power of an ideal `I`.  There are no maps in the derived
category from complexes with `I`-torsion cohomology to `F` in any degree: `F` has a filtration such
that on each subquotient one of the generators of `I` is invertible.

## Main result

* `SatakeTheory.MainEquivalence.hom_eq_zero_of_torsion`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals Limits
open SatakeTheory.CoarseFunctor.Spencer

/-- Maps to the middle term of a short exact sequence in one degree. -/
theorem DerivedCategory.eq_zero_of_shortExact {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {S : ShortComplex C} (hS : S.ShortExact) {N : DerivedCategory C} {n : ℤ}
    (h₁ : ∀ u : N ⟶ (singleFunctor C n).obj S.X₁, u = 0)
    (h₃ : ∀ u : N ⟶ (singleFunctor C n).obj S.X₃, u = 0)
    (u : N ⟶ (singleFunctor C n).obj S.X₂) : u = 0 := by
  obtain ⟨v, hv⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ (triangleOfSES_distinguished
    (hS.map_of_exact (HomologicalComplex.single C (ComplexShape.up ℤ) n))) u (h₃ _)
  exact hv.trans ((congrArg (· ≫ _) (h₁ v)).trans zero_comp)

/-- Let `Q` consist of the elements of `P` that are killed by a power of `f`, and let the elements
of `P` be divisible by `f` up to `Q`.  Then `f` is invertible on the image of `P` modulo `Q`. -/
theorem Submodule.bijective_smul_map {D A E F : Type*} [Ring D] [Semiring A] (φ : A →+* D)
    [AddCommGroup E] [Module D E] [AddCommGroup F] [Module D F] {f : A} {P Q : Submodule D E}
    (hQ : ∀ x, x ∈ Q ↔ x ∈ P ∧ ∃ q : ℕ, φ (f ^ q) • x = 0)
    (hP : ∀ x ∈ P, ∃ y ∈ P, φ f • y - x ∈ Q) {π : E →ₗ[D] F} (hπ : LinearMap.ker π = Q)
    {T : Submodule D F} (hT : T = P.map π) : Function.Bijective fun x : T => φ f • x := by
  subst hT hπ
  refine ⟨fun x y h => ?_, fun ⟨_, t, ht, hx⟩ => ?_⟩
  · obtain ⟨t, ht, hxy⟩ := (x - y).2
    have h₁ : φ f • (x - y) = 0 := (smul_sub _ _ _).trans (sub_eq_zero.2 h)
    obtain ⟨-, q, hq⟩ := (hQ (φ f • t)).1 (by
      rw [LinearMap.mem_ker, map_smul, hxy]
      exact congrArg Subtype.val h₁)
    refine sub_eq_zero.1 (Subtype.ext (hxy.symm.trans ((hQ t).2 ⟨ht, q + 1, ?_⟩)))
    rwa [pow_succ, map_mul, mul_smul]
  · obtain ⟨y, hy, h⟩ := hP t ht
    exact ⟨⟨π y, Submodule.mem_map_of_mem hy⟩, Subtype.ext ((π.map_smul _ _).symm.trans
      ((sub_eq_zero.1 ((map_sub π _ _).symm.trans h)).trans hx))⟩

namespace SatakeTheory.MainEquivalence

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]

section Divisible

attribute [local instance] functionsModule

/-- The elements of a module over the operators that are killed by powers of given functions. -/
def torsionPart (S : Finset A) (E : ModuleCat.{u} (differentialOperators k A)) :
    Submodule (differentialOperators k A) E where
  carrier := {x | ∀ f ∈ S, ∃ q : ℕ, (mulOperator (f ^ q) : differentialOperators k A) • x = 0}
  zero_mem' f _ := ⟨0, smul_zero _⟩
  add_mem' {x y} hx hy f hf := by
    obtain ⟨q, hq⟩ := hx f hf
    obtain ⟨r, hr⟩ := hy f hf
    refine ⟨q + r, ?_⟩
    rw [smul_add, pow_add, map_mul, mul_smul, mul_smul, hr, smul_zero, add_zero, ← mul_smul,
      ← map_mul, mul_comm, map_mul, mul_smul, hq, smul_zero]
  smul_mem' P x hx f hf := by
    have : IsLocalizedModule (Submonoid.powers f)
        (TensorProduct.mk A (Localization.Away f) E 1) :=
      (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) _ _).2
        (TensorProduct.isBaseChange A E _)
    have : Algebra.FormallyEtale A (Localization.Away f) := .of_isLocalization (Submonoid.powers f)
    have h (y : E) : toInverseImage (Localization.Away f) E y = 0 ↔
        ∃ q : ℕ, (mulOperator (f ^ q) : differentialOperators k A) • y = 0 :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers f)
        (TensorProduct.mk A (Localization.Away f) E 1)).trans
          ⟨fun ⟨⟨_, q, hq⟩, h⟩ => ⟨q, by subst hq; exact h⟩, fun ⟨q, h⟩ => ⟨⟨_, q, rfl⟩, h⟩⟩
    exact (h _).1 ((toInverseImage_smul E P x).trans ((congrArg _ ((h x).2 (hx f hf))).trans
      (smul_zero _)))

/-- Injective modules over the operators are divisible, up to torsion elements. -/
theorem exists_mulOperator_smul_eq {E : ModuleCat.{u} (differentialOperators k A)} [Injective E]
    (f : A) (x : E) : ∃ y : E,
      (∀ a : A, (mulOperator a : differentialOperators k A) • x = 0 →
        (mulOperator a : differentialOperators k A) • y = 0) ∧
      ∃ c : ℕ, (mulOperator (f ^ c) : differentialOperators k A) •
        ((mulOperator f : differentialOperators k A) • y - x) = 0 := by
  have := injective_functions E
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨y, hy, c, hc⟩ := Module.Injective.exists_smul_eq
    (I := LinearMap.ker (LinearMap.toSpanSingleton A E x)) (fun b hb => hb) f
  exact ⟨y, hy, c, (smul_sub _ _ _).trans (sub_eq_zero.2 hc)⟩

omit [CharZero k] in
/-- The elements killed by a power of an ideal are those killed by powers of its generators. -/
theorem mem_torsionPart {S : Finset A} {E : ModuleCat.{u} (differentialOperators k A)} {x : E} :
    x ∈ torsionPart S E ↔ ∃ q : ℕ, ∀ a ∈ Ideal.span (S : Set A) ^ q,
      (mulOperator a : differentialOperators k A) • x = 0 :=
  ⟨fun h => Ideal.exists_pow_le_of_le_radical_of_fg
    (J := LinearMap.ker (LinearMap.toSpanSingleton A E x)) (Ideal.span_le.2 h) ⟨S, rfl⟩,
      fun ⟨q, hq⟩ _ ha => ⟨q, hq _ (Ideal.pow_mem_pow (Ideal.subset_span ha) q)⟩⟩

end Divisible

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {N : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}

/-- The quotient of an injective module by the elements killed by powers of finitely many functions
receives no maps from complexes whose cohomology is killed by powers of the functions. -/
private theorem hom_eq_zero_of_finset (S : Finset A)
    (hN : ∀ a ∈ S, ∀ (i : ℤ) (x : (DerivedCategory.homologyFunctor
        (ModuleCat.{u} (differentialOperators k A)) i).obj N),
      ∃ q : ℕ, (mulOperator (a ^ q) : differentialOperators k A) • x = 0)
    {E F : ModuleCat.{u} (differentialOperators k A)} [Injective E] (n : ℤ)
    (π : E →ₗ[differentialOperators k A] F) (hπ : Function.Surjective π)
    (hπ' : LinearMap.ker π = torsionPart S E)
    (u : N ⟶ (DerivedCategory.singleFunctor _ n).obj F) : u = 0 := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have h (z : E) : π z = 0 :=
      LinearMap.mem_ker.1 (hπ'.ge fun f hf => (Finset.notMem_empty f hf).elim)
    have : Subsingleton F := ⟨hπ.forall₂.2 fun x y => (h x).trans (h y).symm⟩
    exact ((DerivedCategory.singleFunctor _ n).map_isZero
      (ModuleCat.isZero_of_subsingleton F)).eq_of_tgt _ _
  | insert f S hf ih =>
    let T := (torsionPart S E).map π
    have hQ (x : E) : x ∈ torsionPart (insert f S) E ↔ x ∈ torsionPart S E ∧
        ∃ q : ℕ, (mulOperator (f ^ q) : differentialOperators k A) • x = 0 :=
      (Finset.forall_mem_insert _ _ _).trans and_comm
    have hP (x) (hx : x ∈ torsionPart S E) : ∃ y ∈ torsionPart S E,
        (mulOperator f : differentialOperators k A) • y - x ∈ torsionPart (insert f S) E := by
      obtain ⟨y, hy, hc⟩ := exists_mulOperator_smul_eq f x
      have hy' : y ∈ torsionPart S E := fun g hg => (hx g hg).imp fun q => hy _
      exact ⟨y, hy', (hQ _).2 ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hy') hx, hc⟩⟩
    refine DerivedCategory.eq_zero_of_shortExact
      (LinearMap.shortExact_shortComplexKer T.mkQ_surjective)
      (hom_eq_zero_of_bijective f (hN f (by simp))
        (Submodule.bijective_smul_map mulOperator.toRingHom hQ hP hπ' T.ker_mkQ) n)
      (ih (fun a ha => hN a (by simp [ha])) (T.mkQ ∘ₗ π) (T.mkQ_surjective.comp hπ) ?_) u
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_map_eq, hπ', sup_eq_left]
    exact fun x hx g hg => hx g (by simp [hg])

/-- **The quotient of an injective module by the torsion of an ideal** receives no maps from
complexes with torsion cohomology. -/
theorem hom_eq_zero_of_torsion (I : Ideal A)
    (hN : ∀ (i : ℤ) (x : (DerivedCategory.homologyFunctor
        (ModuleCat.{u} (differentialOperators k A)) i).obj N),
      ∃ q : ℕ, ∀ a ∈ I ^ q, (mulOperator a : differentialOperators k A) • x = 0)
    {E F : ModuleCat.{u} (differentialOperators k A)} [Injective E] (π : E ⟶ F) [Epi π]
    (hπ : ∀ x : E, π x = 0 ↔
      ∃ q : ℕ, ∀ a ∈ I ^ q, (mulOperator a : differentialOperators k A) • x = 0)
    (n : ℤ) (u : N ⟶ (DerivedCategory.singleFunctor _ n).obj F) : u = 0 := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨S, rfl⟩ := IsNoetherian.noetherian I
  exact hom_eq_zero_of_finset S (fun a ha i x => (hN i x).imp fun q hq =>
    hq _ (Ideal.pow_mem_pow (Ideal.subset_span ha) q)) n π.hom
      ((ModuleCat.epi_iff_surjective π).1 ‹_›)
        (Submodule.ext fun x => (hπ x).trans mem_torsionPart.symm) u

end SatakeTheory.MainEquivalence

end
