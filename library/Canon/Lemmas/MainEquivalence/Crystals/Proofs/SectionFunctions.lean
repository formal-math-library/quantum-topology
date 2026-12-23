import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SectionModule

/-!
# Maps between sections of crystals

A map that sends the global sections of crystals on a smooth affine scheme to those of their inverse
images along a flat map, and is natural in the crystal, is determined by its values at functions.
The unit of the free crystal generates all sections, and the functions see it.

## Main results

* `DerivedGeometry.SmoothCrystals.eq_zero_of_inverseImage_map`: inverse images of free modules.
* `SatakeTheory.CoarseFunctor.Joint.eq_of_functions`: the theorem.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry TensorProduct

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

/-- **An element of the inverse image of a free module** is zero if the maps to the functions kill
it. -/
theorem eq_zero_of_inverseImage_map {k R S : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra.Smooth k R] [Algebra R S] [IsScalarTower k R S]
    {M N : ModuleCat.{u} (differentialOperators k R)} {e : M}
    (he : Function.Bijective fun P : differentialOperators k R => P • e)
    (i : ModuleCat.of (differentialOperators k R) R ≅ N) {w : (inverseImage k R S).obj M}
    (h : ∀ r, ∃ g : M ⟶ N, g.hom e = i.hom.hom r ∧ ((inverseImage k R S).map g).hom w = 0) :
    w = 0 := by
  let φ : operators k R R →ₗ[R] M := actionMap M (mulOperator_smul M) e
  have hφ : Function.Bijective φ := he.comp
    ⟨fun P Q hPQ => Subtype.ext (congrArg (fun T : differentialOperators k R => T.1) hPQ),
      fun P => ⟨⟨P.1, (mem_operators k R R).2 P.2⟩, rfl⟩⟩
  let E : S ⊗[R] operators k R R ≃ₗ[R] S ⊗[R] M :=
    LinearEquiv.lTensor S (LinearEquiv.ofBijective φ hφ)
  let ι : R ≃ₗ[R] N := { i.toLinearEquiv with
    map_smul' := fun r s => i.hom.hom.map_smul (mulOperator (k := k) r) s }
  obtain ⟨w', hw'⟩ := E.surjective w
  suffices w' = 0 from hw'.symm.trans (this ▸ map_zero E)
  refine transfer_ext fun r => ?_
  obtain ⟨g, hg, hgw⟩ := h r
  let ev : operators k R R →ₗ[R] R :=
    { toFun := fun P => P.1 r
      map_add' := fun P Q => rfl
      map_smul' := fun a P => rfl }
  have h₁ : functionsMap g ∘ₗ φ = ι.toLinearMap ∘ₗ ev := LinearMap.ext fun P =>
    (g.hom.map_smul _ _).trans ((congrArg _ hg).trans (i.hom.hom.map_smul _ _).symm)
  have h₂ : LinearMap.lTensor S ev w' = 0 := by
    refine (LinearEquiv.lTensor S ι).injective (Eq.trans ?_ (map_zero _).symm)
    refine (LinearMap.lTensor_comp_apply S ι.toLinearMap ev w').symm.trans ?_
    rw [← h₁, LinearMap.lTensor_comp_apply]
    exact (congrArg (LinearMap.lTensor S (functionsMap g)) hw').trans hgw
  have h₃ (y : S ⊗[R] operators k R R) :
      contract k R S y r = TensorProduct.rid R S (LinearMap.lTensor S ev y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | tmul s P => rfl
  rw [h₃, h₂, map_zero, map_zero, LinearMap.zero_apply]

end DerivedGeometry.SmoothCrystals

namespace SatakeTheory.CoarseFunctor.Joint

open SmoothCrystals

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra.Smooth k A] [Algebra.Smooth k B]

/-- **Maps from the sections of crystals to those of their inverse images** that are natural in the
crystal are determined by their values at the functions. -/
theorem eq_of_functions {f : A →ₐ[k] B} (hf : f.toRingHom.Flat)
    {S : AffineCrystals k A ⥤ AffineCrystals k B}
    (hS : S = inverse ((Scheme.schemePoints (CommRingCat.of k)).map
      ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op)))
    {O : AffineCrystals k A}
    (i : ModuleCat.of (differentialOperators k A) A ≅ (sectionModule k A).obj O)
    {u v : ∀ N, (sectionModule k A).obj N → (sectionModule k B).obj (S.obj N)}
    (hu : ∀ {N N'} (g : N ⟶ N') (x : (sectionModule k A).obj N),
      u N' ((sectionModule k A).map g x) = (sectionModule k B).map (S.map g) (u N x))
    (hv : ∀ {N N'} (g : N ⟶ N') (x : (sectionModule k A).obj N),
      v N' ((sectionModule k A).map g x) = (sectionModule k B).map (S.map g) (v N x))
    (h : ∀ r : A, u O (i.hom.hom r) = v O (i.hom.hom r)) (N : AffineCrystals k A)
    (x : (sectionModule k A).obj N) : u N x = v N x := by
  subst hS
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨θ⟩ := nonempty_sectionModule_iso f hf
  have hD := isFreeGenerator_crystalUnit k A
  have key : u _ (crystalUnit k A) = v _ (crystalUnit k A) := by
    let z := u _ (crystalUnit k A) - v _ (crystalUnit k A)
    have hz : (θ.inv.app _).hom z = 0 := by
      refine eq_zero_of_inverseImage_map hD.bijective i fun r =>
        ⟨(sectionModule k A).map (hD.lift (i.hom.hom r)), hD.map_lift _, ?_⟩
      have hn := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        (θ.inv.naturality (hD.lift (i.hom.hom r)))) z
      refine hn.symm.trans ((congrArg (θ.inv.app O).hom ?_).trans (map_zero _))
      refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
      refine (hu _ _).symm.trans (Eq.trans ?_ (hv _ _))
      rw [show (sectionModule k A).map (hD.lift (i.hom.hom r)) (crystalUnit k A) = i.hom.hom r from
        hD.map_lift _]
      exact h r
    refine sub_eq_zero.1 ((θ.symm.app _).toLinearEquiv.injective (hz.trans (map_zero _).symm))
  obtain ⟨g, rfl⟩ : ∃ g, (sectionModule k A).map g (crystalUnit k A) = x := ⟨_, hD.map_lift x⟩
  rw [hu, hv, key]

end SatakeTheory.CoarseFunctor.Joint

end
