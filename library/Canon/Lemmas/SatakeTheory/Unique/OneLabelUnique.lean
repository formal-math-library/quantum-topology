import Canon.Lemmas.ClassicalLanglands.Representation.RegularRepresentation
import Canon.Lemmas.SatakeTheory.Unique.MonoidalOfTensorator
import Canon.Lemmas.SatakeTheory.Unique.OneLabelTransport
import Canon.Lemmas.SatakeCategory.DualGroup.FixedSimples
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# One-label functors are known from the irreducible representations

Two commutative monoidal functors from the representations of a connected reductive group to the
objects over one label are isomorphic, with their products, as soon as their values on irreducible
representations are: the first one is fully faithful, so the second one factors through it by a
braided monoidal endofunctor of the representations, which fixes the irreducible ones and so is
isomorphic to the identity.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.toFiber`: the functor to the category of objects over one label.
* `SatakeTheory.OneLabelFunctor.exists_iso_of_simple`: two functors with isomorphic values on the
  irreducible representations are isomorphic.
-/

universe w v u₁ u

open CategoryTheory Functor Limits MonoidalCategory InfinityCat LanglandsStatement
  FactorisationOperad HopfAlgebra
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

section Fibre

variable {C : Type*} [Category* C] [MonoidalCategory C] {𝒳 : Type*} [Category* 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P}

variable (F) in
/-- The functor to the category of objects over one label. -/
def toFiber : C ⥤ P.Fiber (steps 1) where
  obj V := ⟨F.toFunctor.obj V, IsHomLift.domain_eq P (𝟙 (steps 1)) (F.toFunctor.map (𝟙 V))⟩
  map f := ⟨F.toFunctor.map f, F.isHomLift_map f⟩
  map_id V := Subtype.ext (F.toFunctor.map_id V)
  map_comp f g := Subtype.ext (F.toFunctor.map_comp f g)

/-- A fully faithful functor is full onto the arrows over one label. -/
theorem IsFullyFaithful.full_toFiber (hF : F.IsFullyFaithful) : F.toFiber.Full :=
  ⟨fun x => (hF x.1 x.2).exists.imp fun _ hf => Subtype.ext hf⟩

/-- A fully faithful functor is faithful. -/
theorem IsFullyFaithful.faithful_toFiber (hF : F.IsFullyFaithful) : F.toFiber.Faithful :=
  ⟨fun h => hF.map_injective (congrArg Subtype.val h)⟩

end Fibre

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {𝒳 : Type u₁}
  [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {F G : OneLabelFunctor (FDComod k H) P}

/-- **One-label functors of a reductive group are known from the irreducible representations.** -/
theorem exists_iso_of_simple (hH : IsReductive k H) (hP : HasTuples P) (hF : F.IsFullyFaithful)
    (hFe : F.IsExchanged) (hGe : G.IsExchanged) (hG : G.IsRigid)
    [PreservesFiniteCoproducts F.toFiber] [PreservesFiniteCoproducts G.toFiber]
    (hk : ∀ (c : k) ⦃V W : FDComod k H⦄ (x : F.toFunctor.obj V ⟶ G.toFunctor.obj W)
      [P.IsHomLift (𝟙 (steps 1)) x],
      F.toFunctor.map (c • 𝟙 V) ≫ x = x ≫ G.toFunctor.map (c • 𝟙 W))
    (hs : ∀ V : FDComod k H, Simple V → Nonempty (F.toFiber.obj V ≅ G.toFiber.obj V)) :
    ∃ e : F.toFunctor ≅ G.toFunctor, (∀ V, P.IsHomLift (𝟙 (steps 1)) (e.hom.app V)) ∧
      ∀ (V W : FDComod k H) (h : F.pair V W ⟶ G.pair V W) [P.IsHomLift (𝟙 (steps 2)) h],
        h ≫ G.fst V W = F.fst V W ≫ e.hom.app V → h ≫ G.snd V W = F.snd V W ≫ e.hom.app W →
        h ≫ G.mul V W = F.mul V W ≫ e.hom.app (V ⊗ W) := by
  have := hF.full_toFiber
  have := hF.faithful_toFiber
  have := hH.isSemisimple_comod
  have hall : ∀ V : FDComod k H, Nonempty (F.toFiber.obj V ≅ G.toFiber.obj V) := fun V => by
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject V
    exact ⟨F.toFiber.mapIso i ≪≫
      (isColimitOfPreserves F.toFiber hb.isColimit).coconePointsIsoOfNatIso
        (isColimitOfPreserves G.toFiber hb.isColimit)
        (Discrete.natIso fun l => (hs (S l.as) (hS l.as)).some) ≪≫ (G.toFiber.mapIso i).symm⟩
  obtain ⟨T, θ, hθ⟩ := exists_factorisation (F := F) (G := G) hF fun V => by
    obtain ⟨j⟩ := hall V
    exact ⟨V, (Fiber.fiberInclusion (p := P) (S := steps 1)).mapIso j, j.hom.2⟩
  let θ' : T ⋙ F.toFiber ≅ G.toFiber := NatIso.ofComponents
    (fun V => ⟨⟨θ.hom.app V, hθ V⟩,
      ⟨θ.inv.app V, have : P.IsHomLift (𝟙 (steps 1)) (θ.app V).hom := hθ V
        IsHomLift.lift_id_inv P (steps 1) (θ.app V)⟩,
      Subtype.ext (θ.hom_inv_id_app V), Subtype.ext (θ.inv_hom_id_app V)⟩)
    fun f => Subtype.ext (θ.hom.naturality f)
  have hT : ∀ V, Nonempty (T.obj V ≅ V) := fun V =>
    (hall V).map fun j => F.toFiber.preimageIso (θ'.app V ≪≫ j.symm)
  obtain ⟨m, hm⟩ := exists_isTensorator hP θ hF
  obtain ⟨hmon, rfl⟩ := exists_coreMonoidal T m (hm.natural hP hF) (hm.assoc hP hF)
    (hT (𝟙_ _)).some.symm
  let _ := hmon.toMonoidal
  have : PreservesFiniteCoproducts T := ⟨fun n => by
    have := preservesColimitsOfShape_of_natIso (J := Discrete (Fin n)) θ'.symm
    exact preservesColimitsOfShape_of_reflects_of_preserves T F.toFiber⟩
  have : T.Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
    T.additive_of_preservesBinaryBiproducts
  have : T.Linear k := ⟨fun {V W} f c => by
    refine hF.map_injective ((cancel_mono (θ.hom.app W)).1 ?_)
    have h := hk c (F.toFunctor.map (T.map f) ≫ θ.hom.app W)
    rw [map_comp_app, Category.assoc, ← G.toFunctor.map_comp, ← map_comp_app,
      ← F.toFunctor.map_comp_assoc] at h
    simpa [map_comp_app] using h.symm⟩
  have : TensorCat.IsLocallyFinite k (FDComod k H) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have : (T ⋙ FDComod.forgetModule).PreservesMonomorphisms := ⟨fun f hf => by
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f
    have : IsSplitMono f := ⟨⟨g, (cancel_mono f).1 (by rw [Category.assoc, hg, Category.id_comp])⟩⟩
    infer_instance⟩
  have : (T ⋙ FDComod.forgetModule).PreservesEpimorphisms := ⟨fun f hf => by
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f
    have : IsSplitEpi f := ⟨⟨g, (cancel_epi f).1 (by rw [hg, Category.comp_id])⟩⟩
    infer_instance⟩
  obtain ⟨ι, hι⟩ := hH.exists_monoidal_iso_id T (hm.braiding hP hF hFe hGe hG) fun V _ => hT V
  let e : F.toFunctor ≅ G.toFunctor := isoWhiskerRight ι F.toFunctor ≪≫ θ
  have he : ∀ V, e.hom.app V = F.toFunctor.map (ι.hom.app V) ≫ θ.hom.app V := fun V => rfl
  refine ⟨e, fun V => he V ▸ inferInstance, fun V W h _ h₁ h₂ => ?_⟩
  obtain ⟨x, _, x₁, x₂⟩ := F.exists_pairMap G hP (θ.hom.app V) (θ.hom.app W)
  obtain ⟨c, _, c₁, c₂⟩ := F.exists_pairMap F hP (F.toFunctor.map (ι.hom.app V))
    (F.toFunctor.map (ι.hom.app W))
  obtain rfl : h = c ≫ x := pair_ext hP
    (by rw [h₁, Category.assoc, x₁, reassoc_of% c₁, he])
    (by rw [h₂, Category.assoc, x₂, reassoc_of% c₂, he])
  have hι' : ι.hom.app (V ⊗ W) = (ι.hom.app V ⊗ₘ ι.hom.app W) ≫ LaxMonoidal.μ T V W := by
    simpa using NatTrans.IsMonoidal.tensor (τ := ι.hom) V W
  rw [Category.assoc, hm V W x x₁ x₂, reassoc_of% F.mul_natural _ _ c c₁ c₂, he, hι',
    F.toFunctor.map_comp, Category.assoc]
  rfl

end SatakeTheory.OneLabelFunctor
