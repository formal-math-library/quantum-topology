import Canon.Lemmas.Subfactor.InnerProductBimoduleRetract
import Canon.Lemmas.Subfactor.UnitaryBimodFunctorLift
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Unitary functors to bimodules: invariance under monoidal isomorphisms

A monoidal functor that is isomorphic, by a monoidal natural isomorphism, to a functor to the
bimodules of a class `K` that is unitary for inner products on its values is unitary for the
inner products carried along the isomorphism (`Subfactor.IsUnitaryBimodFunctor.of_iso`). Hence a
monoidal functor `G` to the bimodules of `K` is unitary for some inner products on its values
exactly when it is isomorphic, by a monoidal natural isomorphism, to a unitary monoidal functor
to the bimodules of `K` with inner products followed by the functor that forgets the inner
products (`Subfactor.exists_isUnitaryBimodFunctor_iff_exists_isUnitaryMonoidalFunctor`).
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory TensorProduct MulOpposite TensorCat

namespace Subfactor

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]

/-- The inner product carried along an isomorphism `e : X ≅ Y` of bimodules from `Y` to `X`:
`⟨x, x'⟩ = ⟨e x, e x'⟩`. -/
def BimodPairing.ofIso {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (ψ : BimodPairing Y) (e : X ≅ Y) :
    BimodPairing X :=
  ψ.ofRetract e.hom e.inv e.hom_inv_id (𝟙 Y) (fun _ _ => rfl)
    (by rw [Category.id_comp, e.inv_hom_id]) (Category.comp_id _)

/-- The inner product carried along an isomorphism `e` is `⟨x, x'⟩ = ⟨e x, e x'⟩`. -/
theorem BimodPairing.ofIso_apply {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (ψ : BimodPairing Y)
    (e : X ≅ Y) (x x' : X) : ψ.ofIso e x x' = ψ (e.hom.hom x) (e.hom.hom x') :=
  rfl

variable {U : Type u₁} [Category.{v₁} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
  [DaggerCategory U] {K : ObjectProperty (BimodCatB ℂ A)} [K.IsMonoidal]

/-- **Unitarity of a functor to bimodules is invariant under monoidal natural isomorphisms.** If
`G` is unitary for the inner products `φ` and `e : G ≅ G'` is a monoidal natural isomorphism,
then `G'` is unitary for the inner products `φ` carried along `e`. -/
theorem IsUnitaryBimodFunctor.of_iso {G G' : U ⥤ K.FullSubcategory} [G.Monoidal] [G'.Monoidal]
    {φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat} (h : IsUnitaryBimodFunctor G φ) (e : G ≅ G')
    [NatTrans.IsMonoidal e.hom] :
    IsUnitaryBimodFunctor G' fun u => (φ u).ofIso (K.ι.mapIso (e.app u).symm) := by
  obtain ⟨hdag, hμ, hε⟩ := h
  have hnat : ∀ {u v : U} (g : u ⟶ v) (y : (G'.obj u).obj),
      (e.inv.app v).hom.hom ((G'.map g).hom.hom y) = (G.map g).hom.hom ((e.inv.app u).hom.hom y) :=
    fun g y => congrArg (fun f => f.hom.hom y) (e.inv.naturality g)
  have htensor : ∀ (u v : U) (x : (G'.obj u).obj) (y : (G'.obj v).obj),
      (e.inv.app (u ⊗ v)).hom.hom ((Functor.LaxMonoidal.μ G' u v).hom.hom (bimodTensor.tmul x y)) =
        (Functor.LaxMonoidal.μ G u v).hom.hom
          (bimodTensor.tmul ((e.inv.app u).hom.hom x) ((e.inv.app v).hom.hom y)) :=
    fun u v x y => congrArg (fun f => f.hom.hom (bimodTensor.tmul x y))
      (NatTrans.IsMonoidal.tensor (τ := e.inv) u v)
  have hunit : ∀ a : regularBimod ℂ A,
      (e.inv.app (𝟙_ U)).hom.hom ((Functor.LaxMonoidal.ε G').hom.hom a) =
        (Functor.LaxMonoidal.ε G).hom.hom a :=
    fun a => congrArg (fun f => f.hom.hom a) (NatTrans.IsMonoidal.unit (τ := e.inv))
  refine ⟨fun {u v} g y x => ?_, fun u v x x' y y' => ?_, fun a b => ?_⟩
  · show φ u ((e.inv.app u).hom.hom ((G'.map (DaggerCategory.dagger g)).hom.hom y))
      ((e.inv.app u).hom.hom x) =
      φ v ((e.inv.app v).hom.hom y) ((e.inv.app v).hom.hom ((G'.map g).hom.hom x))
    rw [hnat, hnat, hdag]
  · show φ (u ⊗ v)
      ((e.inv.app (u ⊗ v)).hom.hom ((Functor.LaxMonoidal.μ G' u v).hom.hom (bimodTensor.tmul x y)))
      ((e.inv.app (u ⊗ v)).hom.hom
        ((Functor.LaxMonoidal.μ G' u v).hom.hom (bimodTensor.tmul x' y'))) =
      φ v ((e.inv.app v).hom.hom y) ((e.inv.app v).hom.hom
        ((φ u ((e.inv.app u).hom.hom x) ((e.inv.app u).hom.hom x') ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y'))
    rw [htensor, htensor, hμ]
    have hsmul : ∀ (f : (G'.obj v).obj.toModuleCat ⟶ (G.obj v).obj.toModuleCat)
        (c : A ⊗[ℂ] Aᵐᵒᵖ) (z : (G'.obj v).obj.toModuleCat), f.hom (c • z) = c • f.hom z :=
      fun f c z => map_smul f.hom c z
    exact congrArg (φ v _) (hsmul (e.inv.app v).hom _ y').symm
  · show φ (𝟙_ U)
      ((e.inv.app (𝟙_ U)).hom.hom ((Functor.LaxMonoidal.ε G').hom.hom (regularBimod.equiv ℂ A a)))
      ((e.inv.app (𝟙_ U)).hom.hom
        ((Functor.LaxMonoidal.ε G').hom.hom (regularBimod.equiv ℂ A b))) = star a * b
    rw [hunit, hunit, hε]

variable [StarModule ℂ A]

/-- A unitary monoidal functor to the bimodules of `K` with inner products, followed by the
functor that forgets the inner products, is a unitary functor to the bimodules of `K` for the
inner products of its values. -/
theorem isUnitaryBimodFunctor_comp_forget (Ψ : U ⥤ FormBimod K) [Ψ.Monoidal]
    (h : IsUnitaryMonoidalFunctor Ψ) :
    IsUnitaryBimodFunctor (Ψ ⋙ FormBimod.forget K) fun u => (Ψ.obj u).form := by
  obtain ⟨hdag, hμ, hε⟩ := h
  refine ⟨fun {u v} g y x => ?_, fun u v x x' y y' => ?_, fun a b => ?_⟩
  · have h : (Ψ.map (DaggerCategory.dagger g)).hom.hom =
        BimodPairing.adjoint (Ψ.obj u).form (Ψ.obj v).form (Ψ.map g).hom.hom :=
      congrArg (fun f => f.hom.hom) (hdag g)
    show (Ψ.obj u).form ((Ψ.map (DaggerCategory.dagger g)).hom.hom.hom y) x =
      (Ψ.obj v).form y ((Ψ.map g).hom.hom.hom x)
    rw [h]
    exact BimodPairing.adjoint_apply_left _ _ _ y x
  · exact (BimodPairing.apply_apply_of_adjoint_eq
      (BimodPairing.tensor (Ψ.obj u).form (Ψ.obj v).form) (Ψ.obj (u ⊗ v)).form
      (congrArg (fun f => f.hom.hom) (hμ u v))
      (congrArg (fun f => f.hom.hom) (Functor.Monoidal.μ_δ Ψ u v))
      (bimodTensor.tmul x y) (bimodTensor.tmul x' y')).trans
        (BimodPairing.tensor_tmul _ _ x x' y y')
  · exact (BimodPairing.apply_apply_of_adjoint_eq (BimodPairing.unit A) (Ψ.obj (𝟙_ U)).form
      (congrArg (fun f => f.hom.hom) hε) (congrArg (fun f => f.hom.hom) (Functor.Monoidal.ε_η Ψ))
      (regularBimod.equiv ℂ A a) (regularBimod.equiv ℂ A b)).trans (BimodPairing.unit_apply a b)

/-- **A functor to bimodules is unitary for some inner products exactly when it is, up to a
monoidal isomorphism, a unitary monoidal functor to the bimodules with inner products.** A
monoidal functor `G` from a monoidal category with a dagger to the bimodules of a class `K` over
an algebra with a conjugate linear involution is unitary for some inner products on its values
if and only if there are a unitary monoidal functor `Ψ` to the category of the bimodules of `K`
with inner products, whose dagger is the adjoint, and a monoidal natural isomorphism from `Ψ`
followed by the functor that forgets the inner products to `G`. -/
theorem exists_isUnitaryBimodFunctor_iff_exists_isUnitaryMonoidalFunctor
    (G : U ⥤ K.FullSubcategory) [G.Monoidal] :
    (∃ φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat, IsUnitaryBimodFunctor G φ) ↔
      ∃ (Ψ : U ⥤ FormBimod K) (_ : Ψ.Monoidal), IsUnitaryMonoidalFunctor Ψ ∧
        ∃ e : Ψ ⋙ FormBimod.forget K ≅ G, NatTrans.IsMonoidal e.hom := by
  constructor
  · rintro ⟨φ, h⟩
    have hφ := (isUnitaryBimodFunctor_iff_isUnitaryMonoidalFunctor_lift G φ).1 h
    refine ⟨FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ, inferInstance, hφ,
      Iso.refl G, ⟨?_, fun u v => ?_⟩⟩
    · ext : 1
      show (𝟙 _ ≫ 𝟙 _ ≫ (Functor.LaxMonoidal.ε G).hom) ≫ 𝟙 _ = (Functor.LaxMonoidal.ε G).hom
      rw [Category.comp_id, Category.id_comp, Category.id_comp]
    · ext : 1
      show (𝟙 _ ≫ 𝟙 _ ≫ (Functor.LaxMonoidal.μ G u v).hom) ≫ 𝟙 _ =
        (𝟙 (G.obj u).obj ⊗ₘ 𝟙 (G.obj v).obj) ≫ (Functor.LaxMonoidal.μ G u v).hom
      rw [Category.comp_id, Category.id_comp, Category.id_comp, id_tensorHom_id,
        Category.id_comp]
  · rintro ⟨Ψ, _, hΨ, e, he⟩
    exact ⟨_, (isUnitaryBimodFunctor_comp_forget Ψ hΨ).of_iso e⟩

end Subfactor
