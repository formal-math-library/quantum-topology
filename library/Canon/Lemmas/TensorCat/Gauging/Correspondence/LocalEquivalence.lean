/-
The equivariantization is locally an equivalence.
-/
import Canon.Lemmas.TensorCat.Gauging.Correspondence.Assembly
import Canon.Lemmas.TensorCat.Gauging.Correspondence.EssSurj
import Canon.Lemmas.TensorCat.Gauging.Correspondence.Equivariantization
import Canon.Lemmas.TensorCat.Gauging.Correspondence.Full

/-!
# Equivariantization on categories of functors

For braided `G`-crossed fusion categories `X`, `X'` the equivariantization is an equivalence from
the category of functors `X ⟶ X'` to that of the functors `X^G ⟶ X'^G` over the representations.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Bicategory
open Functor.LaxMonoidal

universe w u

namespace TensorCat.Gauging

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {G : Type w} [Group G] [Finite G]

namespace Equivariantization

variable {X X' : BraidedGCrossedFusion.{w, w, w, u} k G}

/-- The isomorphism over the representations carries vectors to vectors. -/
theorem map_repIso (F : X ⟶ X') (V : Rep.FinDim k G) (x : V.obj.V) :
    ε F.functor ≫ F.functor.map (repVec X.carrier V x) ≫ ((repIso F).hom.app V).1 =
      repVec X'.carrier V x :=
  haveI := F.isTensorFunctor.additive
  haveI := F.isTensorFunctor.linear
  (Category.assoc _ _ _).symm.trans
    ((repFunctor_vec X).map_mapIso (repFunctor_vec X') F.η_γ V x)

/-- A functor over the representations between equivariantizations is one induced. -/
theorem exists_map_iso (H : obj X ⟶ obj X') : ∃ F : X ⟶ X', Nonempty (map F ≅ H) := by
  let : BraidedCategory (Equivariant X.crossed.action) := X.crossed.equivariantBraidedCategory
  let : BraidedCategory (Equivariant X'.crossed.action) := X'.crossed.equivariantBraidedCategory
  let : (repFunctor (k := k) X.crossed.action).Braided := repFunctorBraided X.crossed
  let : (repFunctor (k := k) X'.crossed.action).Braided := repFunctorBraided X'.crossed
  have : (repFunctor (k := k) X.crossed.action).Full := (obj X).embedding_full
  have : (repFunctor (k := k) X'.crossed.action).Full := (obj X').embedding_full
  let Hf : Equivariant X.crossed.action ⥤ Equivariant X'.crossed.action := H.functor
  let : Hf.Braided := H.braided
  let θ : repFunctor (k := k) X.crossed.action ⋙ Hf ≅ repFunctor (k := k) X'.crossed.action :=
    H.compIso
  have : NatTrans.IsMonoidal θ.hom := H.compIso_monoidal
  obtain ⟨F, α, hα, hvec⟩ := exists_hom_iso_equivariantFunctor
    (fun A B g W hW j => X.crossed.whiskerRight_comp_equivariantBraiding A B hW j)
    (fun A B g W hW j => X'.crossed.whiskerRight_comp_equivariantBraiding A B hW j)
    (isTensorFunctor_repFunctor X.crossed) (isTensorFunctor_repFunctor X'.crossed)
    (repFunctor_vec X) (repFunctor_vec X') Hf H.isTensorFunctor θ
  have := F.isTensorFunctor.additive
  have := F.isTensorFunctor.linear
  have h := (repFunctor_vec X).mapIso_hom_eq (repFunctor_vec X') F.η_γ
    (φ := Functor.whiskerLeft (repFunctor (k := k) X.crossed.action) α.hom ≫ θ.hom)
    fun V x => (Category.assoc _ _ _).trans (hvec V x)
  exact ⟨F, ⟨BraidedFusionContainingRep.isoMk (F := map F) (F' := H) α hα fun V =>
    congrArg (fun t => NatTrans.app t V) h⟩⟩

/-- A transformation over the representations between induced functors is one induced. -/
theorem exists_map₂_eq {F F' : X ⟶ X'} (σ : map F ⟶ map F') : ∃ τ, map₂ τ = σ := by
  let s : F.equivariantFunctor ⟶ F'.equivariantFunctor := σ.app
  have : NatTrans.IsMonoidal s := σ.isMonoidal
  obtain ⟨τ, hτ, -⟩ := BraidedGCrossedFusion.existsUnique_hom₂ (repFunctor_vec X)
    (repIso F) (repIso F') (map_repIso F) (map_repIso F') s σ.comm
  exact ⟨τ, BraidedFusionContainingRep.hom₂_ext
    (NatTrans.ext (funext fun A => Equivariant.hom_ext (hτ A).symm))⟩

/-- Distinct transformations induce distinct ones. -/
theorem map₂_injective {F F' : X ⟶ X'} {τ τ' : F ⟶ F'} (h : map₂ τ = map₂ τ') : τ = τ' :=
  BraidedGCrossedFusion.hom₂_eq_of_underlying fun A => by
    let s : F.equivariantFunctor ⟶ F'.equivariantFunctor := (map₂ τ).app
    let s' : F.equivariantFunctor ⟶ F'.equivariantFunctor := (map₂ τ').app
    have hs : s = s' := congrArg BraidedFusionContainingRep.Hom₂.app h
    exact (congrArg (fun t : F.equivariantFunctor ⟶ F'.equivariantFunctor => (t.app A).1) hs :)

end Equivariantization

/-- The equivariantization is an equivalence on categories of functors. -/
theorem isEquivalence_mapFunctor_equivariantization
    (X X' : BraidedGCrossedFusion.{w, w, w, u} k G) :
    ((equivariantization : BraidedGCrossedFusion.{w, w, w, u} k G ⥤ᵖ _).mapFunctor X X'
      ).IsEquivalence :=
  isEquivalence_mapFunctor _ (fun _ _ h => Equivariantization.map₂_injective h)
    (fun σ => Equivariantization.exists_map₂_eq σ) fun H => Equivariantization.exists_map_iso H

end TensorCat.Gauging
