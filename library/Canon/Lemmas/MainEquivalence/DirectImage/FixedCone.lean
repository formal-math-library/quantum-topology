import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectGeneration
import Canon.Lemmas.RingTheory.RegularLocal.GlobalDimension
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular

/-!
# Cones of endomorphisms with finitely many fixed elements

Let `U` generate a triangulated category that is linear over a regular ring `R`, with `R` as ring of
endomorphisms, as the structure sheaf of a smooth affine scheme. Let `ψ` be an endomorphism of an
object `E` with maps from `U` in degree zero alone. If the maps that `ψ` kills are a finite module
and span the others modulo the image of `ψ`, then the cone of `ψ` is built from `U`.

## Main results

* `Algebra.exists_hasProjectiveDimensionLT`: finite modules over smooth algebras.
* `CategoryTheory.PerfectGeneration.prop_of_fixed`: the theorem on cones.
* `CategoryTheory.Pretriangulated.distinguished_of_conj`: conjugate endomorphisms have one cone.
-/

open CategoryTheory Category Limits Pretriangulated

universe v u u'

/-- **Finite modules over smooth algebras** have finite projective dimension. -/
theorem Algebra.exists_hasProjectiveDimensionLT (k : Type u) {R : Type u} [Field k] [CharZero k]
    [CommRing R] [Algebra k R] [Algebra.Smooth k R] [Small.{v} R] (M : ModuleCat.{v} R)
    [Module.Finite R M] : ∃ d, HasProjectiveDimensionLT M d := by
  have := Algebra.FiniteType.isNoetherianRing k R
  have := (Algebra.smooth_iff_isRegularRing k R).1 inferInstance
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType k R)
  have hdim : ringKrullDim R ≤ m := by
    refine (ringKrullDim_le_of_surjective f.toRingHom hf).trans (le_of_eq ?_)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_fin, zero_add]
  have : Small.{u} M := Module.Finite.small.{u} R M
  have := Module.Finite.equiv (Shrink.linearEquiv.{u} R M).symm
  have := IsRegularRing.hasProjectiveDimensionLE_of_ringKrullDim_le hdim
    (ModuleCat.of R (Shrink.{u} M))
  exact ⟨m + 1, ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{u, v}
    (M := ModuleCat.of R (Shrink.{u} M)) (Shrink.linearEquiv R M) m⟩

/-- **Conjugate endomorphisms** have one cone. -/
theorem CategoryTheory.Pretriangulated.distinguished_of_conj {C : Type*} [Category* C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {A B N : C} (i : A ≅ B) {f : A ⟶ A} {g : B ⟶ B} (h : f ≫ i.hom = i.hom ≫ g)
    {p : A ⟶ N} {d : N ⟶ A⟦(1 : ℤ)⟧} (hN : Triangle.mk f p d ∈ distTriang C) :
    Triangle.mk g (i.inv ≫ p) (d ≫ i.hom⟦(1 : ℤ)⟧' ) ∈ distTriang C := by
  refine isomorphic_distinguished _ hN _
    (Triangle.isoMk _ _ i.symm i.symm (Iso.refl N) ?_ (comp_id _) ?_)
  · exact i.eq_inv_comp.2 ((assoc _ _ _).symm.trans ((congrArg (· ≫ i.inv) h.symm).trans
      ((assoc _ _ _).trans ((congrArg (f ≫ ·) i.hom_inv_id).trans (comp_id f)))))
  · refine (assoc _ _ _).trans ((congrArg (d ≫ ·) ?_).trans ((comp_id d).trans (id_comp d).symm))
    exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ i.hom_inv_id).trans
      (CategoryTheory.Functor.map_id _ _))

namespace CategoryTheory.PerfectGeneration

variable {C : Type u'} [Category.{v} C] [Preadditive C] {R : Type u} [CommRing R] [Linear R C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {U E N : C} {ψ : E ⟶ E} {p : E ⟶ N} {d : N ⟶ E⟦(1 : ℤ)⟧}
  (hT : Triangle.mk ψ p d ∈ distTriang C) (hE : ∀ m : ℤ, m ≠ 0 → ∀ f : U ⟶ E⟦m⟧, f = 0)

include hT hE

/-- Maps to the cone of an endomorphism have degree zero or minus one. -/
theorem cone_hom_eq_zero {m : ℤ} (h₀ : m ≠ 0) (h₁ : m ≠ -1) (f : U ⟶ N⟦m⟧) : f = 0 := by
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ (Triangle.shift_distinguished _ hT m) f
    ((cancel_mono ((shiftFunctorAdd' C m 1 (m + 1) rfl).symm.app E).hom).1
      ((hE (m + 1) (by lia) _).trans zero_comp.symm))
  exact hg.trans ((congrArg (· ≫ _) (hE m h₀ g)).trans zero_comp)

/-- In degree minus one these are the maps that the endomorphism kills. -/
theorem finite_cone_hom_neg [IsNoetherianRing R]
    (hψ : Module.Finite R (LinearMap.ker (Linear.rightComp R U ψ))) :
    Module.Finite R (U ⟶ N⟦(-1 : ℤ)⟧) := by
  let T := (Triangle.mk ψ p d).invRotate
  have hT' : T ∈ distTriang C := inv_rot_of_distTriang _ hT
  let φ : (U ⟶ N⟦(-1 : ℤ)⟧) →ₗ[R] (U ⟶ E) := Linear.rightComp R U T.mor₁
  have hφ (f) : φ f ∈ LinearMap.ker (Linear.rightComp R U ψ) := (assoc f T.mor₁ T.mor₂).trans
    ((congrArg (f ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT')).trans comp_zero)
  refine Module.Finite.of_injective (φ.codRestrict _ hφ) fun f g h => sub_eq_zero.1 ?_
  have h' : (f - g) ≫ T.mor₁ = 0 :=
    (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 (congrArg Subtype.val h))
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT') (f - g) h'
  exact hy.trans ((congrArg (· ≫ _) (hE (-1) (by lia) y)).trans zero_comp)

/-- In degree zero they are the maps modulo the image of the endomorphism. -/
theorem finite_cone_hom (hψ : Module.Finite R (LinearMap.ker (Linear.rightComp R U ψ)))
    (h : ∀ y : U ⟶ E, ∃ z z', z ≫ ψ = 0 ∧ y = z + z' ≫ ψ) : Module.Finite R (U ⟶ N) := by
  let φ : LinearMap.ker (Linear.rightComp R U ψ) →ₗ[R] (U ⟶ N) :=
    (Linear.rightComp R U p).comp (Submodule.subtype _)
  refine Module.Finite.of_surjective φ fun f => ?_
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ hT f (hE 1 one_ne_zero _)
  obtain ⟨z, z', hz, rfl⟩ := h y
  refine ⟨⟨z, hz⟩, Eq.trans ?_ hy.symm⟩
  have h₀ : ψ ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
  change z ≫ p = (z + z' ≫ ψ) ≫ p
  rw [Preadditive.add_comp, assoc, h₀, comp_zero, add_zero]

variable [IsNoetherianRing R] [Small.{v} R] (P : ObjectProperty C) [P.IsTriangulated]
  [P.IsStableUnderRetracts]

/-- **Cones of endomorphisms with finitely many fixed elements** are built from the generator. -/
theorem prop_of_fixed (hend : Function.Bijective fun r : R => r • 𝟙 U)
    (hU : ∀ m : ℤ, m ≠ 0 → ∀ f : U ⟶ U⟦m⟧, f = 0)
    (hgen : ∀ X : C, (∀ (m : ℤ) (f : U ⟶ X⟦m⟧), f = 0) → IsZero X) (hP : P U)
    (hpd : ∀ M : ModuleCat.{v} R, Module.Finite R M → ∃ d, HasProjectiveDimensionLT M d)
    (hψ : Module.Finite R (LinearMap.ker (Linear.rightComp R U ψ)))
    (h : ∀ y : U ⟶ E, ∃ z z', z ≫ ψ = 0 ∧ y = z + z' ≫ ψ) : P N := by
  refine prop_of_bounded_of_finite P hend hU hgen hP hpd (-1) 0 N (fun m => ?_)
    fun m hm => cone_hom_eq_zero hT hE (by lia) (by lia)
  obtain rfl | h₀ := eq_or_ne m 0
  · have := finite_cone_hom hT hE hψ h
    exact Module.Finite.equiv (shiftZeroHomEquiv U N).symm
  obtain rfl | h₁ := eq_or_ne m (-1)
  · exact finite_cone_hom_neg hT hE hψ
  have : Subsingleton (U ⟶ N⟦m⟧) :=
    ⟨fun f g => (cone_hom_eq_zero hT hE h₀ h₁ f).trans (cone_hom_eq_zero hT hE h₀ h₁ g).symm⟩
  infer_instance

end CategoryTheory.PerfectGeneration
