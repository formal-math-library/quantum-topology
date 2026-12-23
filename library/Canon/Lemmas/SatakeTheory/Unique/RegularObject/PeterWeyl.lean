import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.SatakeTheory.Existence.FiberSums
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Functionals
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.MapsCone
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.SimpleComodules
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.ValueSections
import Canon.Lemmas.SatakeTheory.Unique.SumImages

/-!
# The regular object of the representations of a reductive group

Let the values of a one-label functor of the representations of a group be those of a functor of all
representations that keeps coproducts and the maps to the regular one.  A section with exterior
products as values has the value at the regular representation as regular object, and this value is
a retract of its convolution with itself.

## Main results

* `SatakeTheory.OneLabelFunctor.isValueSum_regular`: the value at the regular representation.
* `SatakeTheory.OneLabelFunctor.exists_isRegularCone`: the regular object.
-/

universe u w v₁ u₁

open CategoryTheory Limits MonoidalCategory Opposite InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]

/-- The functionals on the finite-dimensional comodules. -/
@[reducible] def functionals : (FDComod.{u, u} k A)ᵒᵖ ⥤ Type u :=
  FDComod.forgetModule.op ⋙ yoneda.obj (ModuleCat.of k k)

variable {k A} [IsAlgClosed k] {𝒳 : Type u₁} [Category.{v₁} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {H : FactorisationOperad.{w} ⥤ 𝒳} (F : OneLabelFunctor (FDComod.{u, u} k A) P)
  {Φ : Comod.{u, u, u} k A ⥤ P.Fiber (steps 1)}
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) Φ]

section

variable (e : ∀ V : FDComod.{u, u} k A, F.toFiber.obj V ≅ Φ.obj V.toComod)
  (hΦ : ∀ V : FDComod.{u, u} k A,
    Function.Bijective (Φ.map : (V.toComod ⟶ regularComodule k A) → _))
  (hss : ∀ N : FDComod.{u, u} k A, FDComod.IsActSemisimple N)
  (hcoeff : ∀ a : A, ∃ N : FDComod.{u, u} k A, a ∈ FDComod.coeffSpan N)
include hΦ hss hcoeff

open FDComod in
/-- **The value at the regular representation** is a sum of values at simple ones. -/
theorem OneLabelFunctor.exists_isFiberSum_regular {K : P.Fiber (steps 1)}
    (j : Φ.obj (regularComodule k A) ≅ K) :
    ∃ (B : Type u) (V : B → FDComod.{u, u} k A) (ξ : ∀ b, (functionals k A).obj (op (V b))),
      (∃ o, Nonempty (V o ≅ 𝟙_ (FDComod.{u, u} k A))) ∧ IsGenerated ξ ∧
        IsFiberSum P (steps 1) fun b => (functionalEquiv e j hΦ (V b) (ξ b)).1 := by
  have : TensorCat.IsSemisimple (FDComod.{u, u} k A) := ⟨fun N => (hss N).isSemisimpleObject⟩
  obtain ⟨Λ, V, hV, hVi, hVa⟩ := exists_simpleComodules k A
  obtain ⟨o, ⟨i⟩⟩ := hVa (𝟙_ _) inferInstance
  have ho : 0 < Module.finrank k (V o) := by
    rw [← finrank_eq_of_iso i, finrank_tensorUnit]
    exact one_pos
  refine ⟨Σ l, Fin (Module.finrank k (V l)), fun b => V b.1, fun b => ModuleCat.ofHom
    ((Module.finBasis k (V b.1)).coord b.2), ⟨⟨o, 0, ho⟩, ⟨i.symm⟩⟩, ?_, (isFiberSum_iff _).2
      (nonempty_isColimit_functionalEquiv e j hΦ V hVi hVa hss hcoeff)⟩
  have h := isGenerated_functionals hVa fun l => (Module.finBasis k (V l)).dualBasis
  simpa only [Module.Basis.coe_dualBasis] using h

include e in
/-- **The value at the regular representation** is a sum of values, one of them at the unit. -/
theorem OneLabelFunctor.isValueSum_regular {K : P.Fiber (steps 1)}
    (j : Φ.obj (regularComodule k A) ≅ K) : IsValueSum.{w, v₁, u₁, u, u + 1, u} F K.1 := by
  obtain ⟨B, V, ξ, ho, -, h⟩ := F.exists_isFiberSum_regular e hΦ hss hcoeff j
  exact ⟨B, V, _, fun b => (functionalEquiv e j hΦ (V b) (ξ b)).2, h, ho⟩

variable [PreservesFiniteCoproducts F.toFiber]

/-- **The regular object of the representations** of a group all of whose representations are
semisimple: the value at the regular one. -/
theorem OneLabelFunctor.exists_isRegularCone (hP : HasTuples P) (hH : IsExteriorSection P H)
    (he : ∀ {V W : FDComod.{u, u} k A} (f : V ⟶ W),
      F.toFiber.map f ≫ (e W).hom = (e V).hom ≫ Φ.map (toComodMap f))
    (j : Φ.obj (regularComodule k A) ≅ hH.single)
    (hs : ∀ {Λ : Type u} {E : Λ → 𝒳} (κ : ∀ l, E l ⟶ H.obj (steps 1)),
      (∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) → IsFiberSum P (steps 1) κ → KeepsSums P κ) :
    ∃ (m : ∀ {V W : FDComod.{u, u} k A}, (functionals k A).obj (op V) →
        (functionals k A).obj (op W) → (functionals k A).obj (op (V ⊗ W)))
      (κ : ∀ {V : FDComod.{u, u} k A}, (functionals k A).obj (op V) →
        (F.toFunctor.obj V ⟶ H.obj (steps 1)))
      (B : Type u) (V : B → FDComod.{u, u} k A) (ξ : ∀ b, (functionals k A).obj (op (V b))),
      (∃ o, Nonempty (V o ≅ 𝟙_ (FDComod.{u, u} k A))) ∧ IsGenerated ξ ∧
        KeepsSums P (fun b => κ (ξ b)) ∧ F.IsRegularCone m H κ ∧
          (∀ {V : FDComod.{u, u} k A} (f : F.toFunctor.obj V ⟶ H.obj (steps 1)),
            P.IsHomLift (𝟙 (steps 1)) f → ∃ ξ, κ ξ = f) ∧
          ∃ ψ : H.obj (steps 2) ⟶ H.obj (steps 1), IsSplitOver P convolvePair ψ := by
  obtain ⟨B, V, ξ, ⟨o, ⟨i⟩⟩, hξ, hsum⟩ := F.exists_isFiberSum_regular e hΦ hss hcoeff j
  let θ := functionalEquiv e j hΦ
  obtain ⟨m, hm⟩ := hH.exists_isCone (F := F) (D := functionals k A) hP θ
    fun f ξ => functionalEquiv_comp e j hΦ (he f) ξ
  have hκ : ∀ b, P.IsHomLift (𝟙 (steps 1)) (θ _ (ξ b)).1 := fun b => (θ _ (ξ b)).2
  have hsum := hs _ hκ hsum
  refine ⟨m, fun {V} ξ => (θ V ξ).1, B, V, ξ, ⟨o, ⟨i⟩⟩, hξ, hsum,
    hm.isRegularCone_of_keepsSums hH hP hξ hsum, fun {V} f hf => ⟨(θ V).symm ⟨f, hf⟩,
      congrArg Subtype.val ((θ V).apply_symm_apply ⟨f, hf⟩)⟩, ?_⟩
  classical
  let f (b : B) : V b ⟶ 𝟙_ (FDComod.{u, u} k A) :=
    if h : o = b then eqToHom (congrArg V h.symm) ≫ i.hom else 0
  have : IsIso (f o) := by
    simp only [f, dif_pos]
    infer_instance
  exact F.exists_isSplitOver hP hκ hsum f o (fun a => H.map (singleStep a))
    fun a => hH.isStronglyCocartesian_step a

end

end SatakeTheory
