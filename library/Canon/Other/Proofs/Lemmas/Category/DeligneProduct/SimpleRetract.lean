import Canon.Other.Proofs.Lemmas.Algebra.Separable.Tensor
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.PairBase
import Canon.Other.Proofs.Lemmas.Category.SimpleConstituent
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Simple objects of a Deligne product over a perfect field

Over a perfect field the pair of two simple objects is semisimple, so every simple object of the
Deligne product of two finite categories is a direct summand of such a pair.

See more: Deligne, *Catégories tannakiennes*, 5.9 and Proposition 5.13.
-/

open CategoryTheory Limits MonoidalOpposite
open scoped TensorProduct

namespace Canon

universe w

variable {k : Type w} [Field k]
  {C : Type (w + 1)} [Category.{w} C] [Abelian C] [Linear k C] [IsLocallyFinite k C]
  {D : Type (w + 1)} [Category.{w} D] [Abelian D] [Linear k D] [IsLocallyFinite k D]
  {U : C} {V : D}

omit [IsLocallyFinite k C] in
/-- The morphisms from a projective object to a simple one are a simple module over its
endomorphisms, if any is non-zero. -/
theorem isSimpleModule_hom [Projective U] {S : C} [Simple S] {t₀ : U ⟶ S} (h₀ : t₀ ≠ 0) :
    letI : Module (End U)ᵐᵒᵖ (U ⟶ S) := Module.compHom _ (homRep k U S).toRingHom
    IsSimpleModule (End U)ᵐᵒᵖ (U ⟶ S) := by
  let : Module (End U)ᵐᵒᵖ (U ⟶ S) := Module.compHom _ (homRep k U S).toRingHom
  have : Nontrivial (U ⟶ S) := ⟨⟨t₀, 0, h₀⟩⟩
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun t ht f ↦ ?_⟩
  have : Epi t := epi_of_nonzero_to_simple ht
  exact ⟨MulOpposite.op (Projective.factorThru f t), Projective.factorThru_comp f t⟩

variable [PerfectField k] [Projective U] [Projective V]

/-- Over a perfect field the pair of two simple objects is a semisimple module. -/
theorem isSemisimpleModule_pairHom (S : C) [Simple S] (S' : D) [Simple S'] :
    IsSemisimpleModule (PairAlgebra k U V) (PairHom k U V S S') := by
  by_cases h : (∃ t : U ⟶ S, t ≠ 0) ∧ ∃ t : V ⟶ S', t ≠ 0
  · obtain ⟨⟨t, ht⟩, t', ht'⟩ := h
    let : Module (End U)ᵐᵒᵖ (U ⟶ S) := Module.compHom _ (homRep k U S).toRingHom
    let : Module (End V)ᵐᵒᵖ (V ⟶ S') := Module.compHom _ (homRep k V S').toRingHom
    have : IsScalarTower k (End U)ᵐᵒᵖ (U ⟶ S) :=
      ⟨fun c a m ↦ LinearMap.congr_fun (map_smul (homRep k U S) c a) m⟩
    have : IsScalarTower k (End V)ᵐᵒᵖ (V ⟶ S') :=
      ⟨fun c a m ↦ LinearMap.congr_fun (map_smul (homRep k V S') c a) m⟩
    have := isSimpleModule_hom (k := k) ht
    have := isSimpleModule_hom (k := k) ht'
    exact isSemisimpleModule_of_tensorProduct
      (LinearEquiv.refl k ((U ⟶ S) ⊗[k] (V ⟶ S')) :
        (U ⟶ S) ⊗[k] (V ⟶ S') ≃ₗ[k] PairHom k U V S S')
      fun a b m n ↦ PairHom.tmul_smul_tmul a b m n
  · have : Subsingleton (PairHom k U V S S') := by
      rw [not_and_or] at h
      push Not at h
      refine subsingleton_of_forall_eq 0 fun m ↦ ?_
      induction m using TensorProduct.induction_on with
      | zero => rfl
      | add m m' hm hm' => exact (congrArg₂ (· + ·) hm hm').trans (add_zero 0)
      | tmul a b =>
        rcases h with h | h
        · rw [h a]; exact TensorProduct.zero_tmul _ b
        · rw [h b]; exact TensorProduct.tmul_zero _ a
    exact (isSemisimpleModule_iff _ _).2
      ⟨fun N ↦ ⟨⊥, by rw [Subsingleton.elim N ⊤]; exact isCompl_top_bot⟩⟩

/-- Over a perfect field every simple object is a direct summand of a pair of simple
objects. -/
theorem exists_retract_pairBox (Z : FGModuleCat.{w} (PairAlgebra k U V)) [Simple Z] :
    ∃ (S : C) (_ : Simple S) (S' : D) (_ : Simple S'),
      ∃ (i : Z ⟶ (pairBox k U V).obj (S, mop S')) (p : (pairBox k U V).obj (S, mop S') ⟶ Z),
        i ≫ p = 𝟙 Z := by
  have : ∀ X : C, IsArtinianObject X := fun X ↦ (IsLocallyFinite.hasFiniteLength (k := k) X).1
  have : ∀ X : C, IsNoetherianObject X := fun X ↦ (IsLocallyFinite.hasFiniteLength (k := k) X).2
  have : ∀ X : D, IsArtinianObject X := fun X ↦ (IsLocallyFinite.hasFiniteLength (k := k) X).1
  have : ∀ X : D, IsNoetherianObject X := fun X ↦ (IsLocallyFinite.hasFiniteLength (k := k) X).2
  have hbil := isRightExactBilinear_homTensor k U V
  obtain ⟨X, π, hπ⟩ := exists_epi_homTensor Z
  have hne : π ≠ 0 := fun h0 ↦ id_nonzero Z (by
    rw [← cancel_epi π, h0, zero_comp, zero_comp])
  obtain ⟨_, -, _⟩ := hbil.rightExactLinear_right V
  obtain ⟨S, hS, ψ₁, hψ₁⟩ := exists_simple_map_ne_zero
    ((Functor.curry.obj (homTensor k U V)).flip.obj V) π hne
  obtain ⟨_, -, _⟩ := hbil.rightExactLinear_left S
  obtain ⟨S', hS', ψ, hψ⟩ := exists_simple_map_ne_zero
    ((Functor.curry.obj (homTensor k U V)).obj S) ψ₁ hψ₁
  have : Epi ψ := epi_of_nonzero_to_simple hψ
  have hsurj := (ModuleCat.epi_iff_surjective _).1 ((forget₂ (FGModuleCat.{w} (PairAlgebra k U V))
    (ModuleCat.{w} (PairAlgebra k U V))).map_epi ψ)
  have : IsSemisimpleModule (PairAlgebra k U V)
      (((Functor.curry.obj (homTensor k U V)).obj S).obj S').obj :=
    isSemisimpleModule_pairHom S S'
  obtain ⟨N, hN⟩ := exists_isCompl (LinearMap.ker ψ.hom.hom)
  let e := Submodule.quotientEquivOfIsCompl _ _ hN
  let e' := ψ.hom.hom.quotKerEquivOfSurjective hsurj
  refine ⟨S, hS, S', hS', FGModuleCat.ofHom (N.subtype ∘ₗ (e'.symm.trans e).toLinearMap), ψ, ?_⟩
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_))
  obtain ⟨q, rfl⟩ := e'.surjective z
  obtain ⟨n, rfl⟩ := e.symm.surjective q
  change ψ.hom.hom (e (e'.symm (e' (e.symm n))) : N) = e' (e.symm n)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
    Submodule.quotientEquivOfIsCompl_symm_apply]
  rfl

end Canon
