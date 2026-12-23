/-
Automorphisms of an affine algebraic group that keep the Lie algebra of a torus.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.AdjointExponential
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylAction
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights
import Canon.Lemmas.LinearAlgebra.TensorFunctionals
import Canon.Lemmas.Comodule.Tannaka.FunctorReconstruction

/-!
# Automorphisms keeping a torus

Conjugation by a point is an automorphism of the bialgebra of functions whose differential is the
adjoint action. An endomorphism of a group whose differential maps the Lie algebra of a closed
torus into itself maps the torus into itself, by the description of the ideal of the torus through
its Lie algebra; it is then given on the torus by a map of the character lattice.

## Main results

* `HopfAlgebra.pointConjugationEquiv`: conjugation by a point, with
  `HopfAlgebra.map_pointConjugationEquiv`.
* `HopfAlgebra.exists_mapDomain_of_map_mem`: the map of characters.
* `HopfAlgebra.exists_addEquiv_of_map_eq`: it is bijective for automorphisms.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra WithConv

universe u v w

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Conjugation

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- The value of a linear form at a conjugate function is the conjugate form. -/
theorem apply_pointConjugation (g : H →ₐ[k] k) (φ : WithConv (H →ₗ[k] k)) (f : H) :
    φ.ofConv (pointConjugation g f) =
      (toConv g.toLinearMap * φ * toConv (pointInv g).toLinearMap).ofConv f := by
  rw [pointConjugation, AlgHom.comp_apply, apply_leftShift_linear,
    show rightShift (pointInv g) f =
      formTranslate k H (toConv (pointInv g).toLinearMap) f from rfl, apply_formTranslate]

/-- Conjugation by a point as a map of bialgebras. -/
def pointConjugationHom (g : H →ₐ[k] k) : H →ₐc[k] H :=
  BialgHom.ofAlgHom (pointConjugation g)
    (AlgHom.ext fun f => by
      change counit (R := k) (pointConjugation g f) = counit f
      exact counit_pointConjugation g f)
    (AlgHom.ext fun f => by
      refine Module.eq_of_forall_mul'_map_eq fun φ ψ => ?_
      change LinearMap.mul' k k (TensorProduct.map φ ψ
          (TensorProduct.map (pointConjugation g).toLinearMap (pointConjugation g).toLinearMap
            (comul f))) =
        LinearMap.mul' k k (TensorProduct.map φ ψ (comul (pointConjugation g f)))
      have hform : ∀ χ : H →ₗ[k] k, toConv (χ ∘ₗ (pointConjugation g).toLinearMap) =
          toConv g.toLinearMap * toConv χ * toConv (pointInv g).toLinearMap := fun χ =>
        ofConv_injective (LinearMap.ext fun x => apply_pointConjugation g (toConv χ) x)
      rw [← LinearMap.comp_apply (f := TensorProduct.map φ ψ), ← TensorProduct.map_comp]
      have h1 := LinearMap.convMul_apply (toConv (φ ∘ₗ (pointConjugation g).toLinearMap))
        (toConv (ψ ∘ₗ (pointConjugation g).toLinearMap)) f
      have h2 := LinearMap.convMul_apply (toConv φ) (toConv ψ) (pointConjugation g f)
      rw [← h1, ← h2]
      change _ = (toConv φ * toConv ψ).ofConv (pointConjugation g f)
      rw [apply_pointConjugation]
      change (toConv (φ ∘ₗ (pointConjugation g).toLinearMap) *
        toConv (ψ ∘ₗ (pointConjugation g).toLinearMap)).ofConv f = _
      rw [hform, hform]
      simp only [mul_assoc]
      rw [← mul_assoc (toConv (pointInv g).toLinearMap), toConv_pointInv_mul_toLinearMap, one_mul])

/-- Conjugation by the inverse point undoes conjugation. -/
theorem pointConjugation_pointInv (g : H →ₐ[k] k) (f : H) :
    pointConjugation g (pointConjugation (pointInv g) f) = f := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun χ => ?_)
  rw [map_sub, sub_eq_zero, ← ofConv_toConv χ, apply_pointConjugation, apply_pointConjugation]
  have hinv : pointInv (pointInv g) = g :=
    congrArg ofConv ((congrArg Inv.inv (toConv_pointInv g)).trans (inv_inv (toConv g)))
  rw [hinv]
  simp only [mul_assoc]
  rw [toConv_pointInv_mul_toLinearMap, mul_one, ← mul_assoc, toConv_pointInv_mul_toLinearMap,
    one_mul]

/-- Conjugation by a point as an automorphism of the bialgebra of functions. -/
def pointConjugationEquiv (g : H →ₐ[k] k) : H ≃ₐc[k] H :=
  BialgEquiv.ofBialgHom (pointConjugationHom g) (pointConjugationHom (pointInv g))
    (BialgHom.ext fun f => pointConjugation_pointInv g f)
    (BialgHom.ext fun f => by
      have h := pointConjugation_pointInv (pointInv g) f
      rwa [show pointInv (pointInv g) = g from congrArg ofConv
        ((congrArg Inv.inv (toConv_pointInv g)).trans (inv_inv (toConv g)))] at h)

/-- Conjugations compose as the points multiply. -/
theorem pointConjugationEquiv_trans (g h : H →ₐ[k] k) :
    (pointConjugationEquiv g).trans (pointConjugationEquiv h) =
      pointConjugationEquiv (toConv g * toConv h).ofConv := by
  refine DFunLike.ext _ _ fun x => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1
    fun χ => ?_)
  rw [map_sub, sub_eq_zero]
  change χ (pointConjugation h (pointConjugation g x)) = χ (pointConjugation _ x)
  rw [← ofConv_toConv χ, apply_pointConjugation, apply_pointConjugation, apply_pointConjugation]
  have hinv : toConv (pointInv (toConv g * toConv h).ofConv) =
      toConv (pointInv h) * toConv (pointInv g) := by
    rw [toConv_pointInv, toConv_pointInv, toConv_pointInv, toConv_ofConv, mul_inv_rev]
  rw [← toConv_toLinearMap_mul g h, show pointInv (toConv g * toConv h).ofConv =
    (toConv (pointInv h) * toConv (pointInv g)).ofConv from congrArg ofConv hinv,
    ← toConv_toLinearMap_mul]
  simp only [mul_assoc]

/-- The differential of a conjugation is the adjoint action. -/
theorem map_pointConjugationEquiv (g : H →ₐ[k] k) (ξ : PointDerivation k H) :
    PointDerivation.map (pointConjugationEquiv g : H →ₐc[k] H) ξ =
      lieAdjointRepresentation k H (toConv g) ξ :=
  PointDerivation.ext fun f => by
    rw [lieAdjointRepresentation_apply, ofConv_toConv, PointDerivation.adjoint_apply]
    rfl

variable {H' H'' : Type v} [CommRing H'] [HopfAlgebra k H'] [CommRing H''] [HopfAlgebra k H'']

/-- The differential of a composite. -/
theorem map_comp (a : H' →ₐc[k] H'') (b : H →ₐc[k] H') (ξ : PointDerivation k H'') :
    PointDerivation.map (a.comp b) ξ = PointDerivation.map b (PointDerivation.map a ξ) :=
  PointDerivation.ext fun _ => rfl

/-- The differential of an automorphism is bijective. -/
theorem map_injective (a : H ≃ₐc[k] H') :
    Function.Injective (PointDerivation.map (a : H →ₐc[k] H')) := fun ξ η h =>
  PointDerivation.ext fun f => by
    obtain ⟨x, rfl⟩ := a.toEquiv.surjective f
    exact congrArg (fun ζ => PointDerivation.toForm k H ζ x) h

end Conjugation

section Torus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type v} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type w} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}

omit [Algebra.FiniteType k H] in
/-- An endomorphism whose differential keeps the Lie algebra of a closed torus acts on the torus
through a map of the characters. -/
theorem exists_mapDomain_of_map_mem (hφ : Function.Surjective φ) (a : H →ₐc[k] H)
    (ha : ∀ l : X →+ k, PointDerivation.map a (torusLie φ l) ∈ LinearMap.range (torusLieHom φ)) :
    ∃ f : X →+ X, ∀ x, φ (a x) = AddMonoidAlgebra.mapDomainBialgHom k f (φ x) := by
  set t := LinearMap.range (PointDerivation.map φ).toLinearMap with ht
  have hle : t.map (PointDerivation.map a).toLinearMap ≤ t := by
    rw [Submodule.map_le_iff_le_comap, ht, ← range_torusLieHom]
    rintro _ ⟨l, rfl⟩
    exact Submodule.mem_comap.2 (ha l)
  have hker : ∀ x, φ x = 0 → φ (a x) = 0 := fun x hx => by
    have hx' : x ∈ generatedIdeal t := by
      rw [ht, ← ker_eq_generatedIdeal_range_map]
      exact hx
    have h := (mem_generatedIdeal_map a t x).1 (generatedIdeal_anti hle hx')
    rw [ht, ← ker_eq_generatedIdeal_range_map] at h
    exact h
  let ψ : AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k X :=
    AlgHom.liftOfSurjective (φ : H →ₐ[k] AddMonoidAlgebra k X) hφ
      ((φ : H →ₐ[k] AddMonoidAlgebra k X).comp (a : H →ₐ[k] H)) hker
  have hψ : ∀ x, ψ (φ x) = φ (a x) := fun x =>
    AlgHom.liftOfSurjective_apply _ hφ _ hker x
  have hgl : ∀ χ : X, ∃ y : X, ψ (AddMonoidAlgebra.single χ 1) = AddMonoidAlgebra.single y 1 := by
    intro χ
    obtain ⟨x, hx⟩ := hφ (AddMonoidAlgebra.single χ 1)
    suffices IsGroupLikeElem k (φ (a x)) by
      obtain ⟨y, hy⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1 this
      exact ⟨y, by rw [← hx, hψ]; exact hy.symm⟩
    have hΔ : comul (R := k) (φ (a x)) =
        TensorProduct.map ψ.toLinearMap ψ.toLinearMap (comul (R := k) (φ x)) := by
      have h1 : ∀ t : H ⊗[k] H, TensorProduct.map φ.toCoalgHom.toLinearMap
            φ.toCoalgHom.toLinearMap (TensorProduct.map a.toCoalgHom.toLinearMap
              a.toCoalgHom.toLinearMap t) =
          TensorProduct.map ψ.toLinearMap ψ.toLinearMap (TensorProduct.map
            φ.toCoalgHom.toLinearMap φ.toCoalgHom.toLinearMap t) := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | tmul p q =>
          simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
          exact congrArg₂ (· ⊗ₜ[k] ·) (hψ p).symm (hψ q).symm
      rw [← CoalgHomClass.map_comp_comul_apply φ x, ← CoalgHomClass.map_comp_comul_apply φ (a x),
        ← CoalgHomClass.map_comp_comul_apply a x]
      exact h1 _
    refine ⟨?_, ?_⟩
    · rw [CoalgHomClass.counit_comp_apply φ, CoalgHomClass.counit_comp_apply a,
        ← CoalgHomClass.counit_comp_apply φ, hx, AddMonoidAlgebra.counit_single]
      simp
    · rw [hΔ, hx, AddMonoidAlgebra.comul_single, ← hψ, hx]
      simp
  choose f hf using hgl
  let F : X →+ X := AddMonoidHom.mk' f fun χ χ' => by
    refine AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k)) ?_
    change AddMonoidAlgebra.single (f (χ + χ')) (1 : k) = AddMonoidAlgebra.single (f χ + f χ') 1
    rw [← hf, show AddMonoidAlgebra.single (χ + χ') (1 : k) =
      AddMonoidAlgebra.single χ 1 * AddMonoidAlgebra.single χ' 1 by
        rw [AddMonoidAlgebra.single_mul_single, one_mul], map_mul, hf, hf,
      AddMonoidAlgebra.single_mul_single, one_mul]
  refine ⟨F, fun x => ?_⟩
  rw [← hψ]
  induction φ x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single χ c =>
    rw [AddMonoidAlgebra.mapDomainBialgHom_single,
      show AddMonoidAlgebra.single χ c = c • AddMonoidAlgebra.single χ (1 : k) by simp, map_smul,
      hf]
    simp [F]

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X]
  [Module.Finite ℤ X] in
/-- The differential of an endomorphism given on a torus by a map of characters. -/
theorem map_torusLie_of_mapDomain {a : H →ₐc[k] H} {f : X →+ X}
    (hf : ∀ x, φ (a x) = AddMonoidAlgebra.mapDomainBialgHom k f (φ x)) (l : X →+ k) :
    PointDerivation.map a (torusLie φ l) = torusLie φ (l.comp f) :=
  PointDerivation.ext fun x => by
    rw [PointDerivation.toForm_map, toForm_torusLie, toForm_torusLie, hf]
    induction φ x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single χ c => simp [characterForm_single]

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Finite ℤ X] in
/-- The differential determines the map of characters. -/
theorem eq_of_forall_torusLie_eq (hφ : Function.Surjective φ) {f f' : X →+ X}
    (h : ∀ l : X →+ k, torusLie φ (l.comp f) = torusLie φ (l.comp f')) : f = f' :=
  AddMonoidHom.ext fun x => by
    by_contra hne
    obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hne
    exact hl (DFunLike.congr_fun (torusLieHom_injective φ hφ (h l)) x)

/-- An automorphism whose differential keeps the Lie algebra of a closed torus acts on the torus
through an automorphism of the characters. -/
theorem exists_addEquiv_of_map_eq (hφ : Function.Surjective φ) (a : H ≃ₐc[k] H)
    (ha : ∀ l : X →+ k, PointDerivation.map (a : H →ₐc[k] H) (torusLie φ l) ∈
      LinearMap.range (torusLieHom φ)) :
    ∃ f : X ≃+ X, ∀ x, φ (a x) = AddMonoidAlgebra.mapDomainBialgHom k f.toAddMonoidHom (φ x) := by
  obtain ⟨f, hf⟩ := exists_mapDomain_of_map_mem hφ (a : H →ₐc[k] H) ha
  set t := LinearMap.range (torusLieHom φ)
  set D := (PointDerivation.map (a : H →ₐc[k] H)).toLinearMap
  have hmaps : ∀ y ∈ t, D y ∈ t := by
    rintro _ ⟨l, rfl⟩
    exact ha l
  have hsurj : Function.Surjective (D.restrict hmaps) :=
    LinearMap.injective_iff_surjective.1 fun y z h =>
      Subtype.ext (map_injective a (congrArg Subtype.val h))
  obtain ⟨g, hg⟩ := exists_mapDomain_of_map_mem hφ (a.symm : H →ₐc[k] H) fun l => by
    obtain ⟨⟨y, hy⟩, h⟩ := hsurj ⟨torusLie φ l, l, rfl⟩
    rw [← show D y = torusLie φ l from congrArg Subtype.val h,
      show PointDerivation.map (a.symm : H →ₐc[k] H) (D y) = y from PointDerivation.ext fun x => by
        change PointDerivation.toForm k H y (a (a.symm x)) = _
        rw [BialgEquiv.apply_symm_apply]]
    exact hy
  have hid : ∀ (p q : X →+ X) (A B : H → H),
      (∀ x, φ (A x) = AddMonoidAlgebra.mapDomainBialgHom k p (φ x)) →
      (∀ x, φ (B x) = AddMonoidAlgebra.mapDomainBialgHom k q (φ x)) →
      (∀ x, A (B x) = x) → ∀ χ, p (q χ) = χ := fun p q A B hA hB hAB χ => by
    obtain ⟨x, hx⟩ := hφ (AddMonoidAlgebra.single χ 1)
    have h := hA (B x)
    rw [hAB, hB, hx, AddMonoidAlgebra.mapDomainBialgHom_single,
      AddMonoidAlgebra.mapDomainBialgHom_single] at h
    exact (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k)) h).symm
  exact ⟨{ f with
    invFun := g
    left_inv := hid g f _ _ hg hf fun x => a.symm_apply_apply x
    right_inv := hid f g _ _ hf hg fun x => a.apply_symm_apply x }, hf⟩

end Torus

end HopfAlgebra
