/-
The fundamental group acts on the stalks of locally constant sheaves.
-/
import Canon.Lemmas.MicrolocalSheaf.Strata.Sheaves
import Canon.Lemmas.Topology.Sheaves.LocalSystem.TransportHom
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The monodromy of locally constant sheaves

The fundamental group acts on the stalks of the locally constant sheaves. On a path connected space
a map of locally constant sheaves is a map of representations.

## Main definitions

* `TopCat.monodromyFunctor k x`: the action of the fundamental group on the stalks at `x`.
* `MicrolocalSheaf.stratumMonodromy k s`: the same for the sheaves on a stratum of a space.

## Main results

* `TopCat.faithful_monodromyFunctor`, `TopCat.full_monodromyFunctor`
* `MicrolocalSheaf.stratumMonodromyForget`: the underlying vector space is the stalk.
-/

universe u

open CategoryTheory TopologicalSpace

noncomputable section

namespace TopCat

variable {k : Type u} [Field k] {X : TopCat.{u}}

/-- The parallel transport of a locally constant sheaf. -/
def Sheaf.IsLocallyConstant.transport {F : X.Sheaf (ModuleCat.{u} k)} (hF : F.IsLocallyConstant) :
    F.Transport :=
  hF.nonempty_transport.some

variable (k) in
/-- **The monodromy functor**: the fundamental group acts on the stalks of locally constant
sheaves. -/
def monodromyFunctor (x : X) : LocallyConstantSheaves k X ⥤ Rep.{u} k (FundamentalGroup X x) where
  obj F := .of (F.property.transport.monodromy x)
  map {F G} f := Rep.ofHom
    { toLinearMap := ((Presheaf.stalkFunctor _ x).map f.hom.hom).hom
      isIntertwining' g := LinearMap.ext fun a ↦
        (F.property.transport.map_stalkMap G.property.transport F.property f.hom g.toPath a).symm }
  map_id F := Rep.hom_ext (Representation.IntertwiningMap.ext
    (congrArg ModuleCat.Hom.hom ((Presheaf.stalkFunctor _ x).map_id F.obj.presheaf)))
  map_comp f g := Rep.hom_ext (Representation.IntertwiningMap.ext
    (congrArg ModuleCat.Hom.hom ((Presheaf.stalkFunctor _ x).map_comp f.hom.hom g.hom.hom)))

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

instance faithful_monodromyFunctor (x : X) : (monodromyFunctor k x).Faithful where
  map_injective {F G} f _ h := ObjectProperty.hom_ext _
    ((F.property.transport.exists_hom G.property.transport F.property G.property
      fun γ a ↦ Rep.hom_comm_apply ((monodromyFunctor k x).map f) γ a).unique rfl
        (congrArg (fun φ ↦ φ.hom.toLinearMap) h).symm)

instance full_monodromyFunctor (x : X) : (monodromyFunctor k x).Full where
  map_surjective {F G} f := by
    obtain ⟨φ, hφ, -⟩ := F.property.transport.exists_hom G.property.transport F.property G.property
      (L := f.hom.toLinearMap) fun γ a ↦ Rep.hom_comm_apply f γ a
    exact ⟨ObjectProperty.homMk φ, Rep.hom_ext (Representation.IntertwiningMap.ext hφ)⟩

end TopCat

namespace MicrolocalSheaf

open TopCat.Sheaf.Microlocal

variable (k : Type u) [Field k] {X : TopCat.{u}} {S : Set X}

/-- **The monodromy of a stratum**: the fundamental group of a stratum acts on the stalks of the
sheaves on the stratum. -/
def stratumMonodromy (s : S) :
    (stratumSheaves k S).FullSubcategory ⥤ Rep.{u} k (FundamentalGroup S s) :=
  stratumRestriction k S ⋙ TopCat.monodromyFunctor k (X := TopCat.of S) s

/-- The underlying vector space of the monodromy is the stalk. -/
def stratumMonodromyForget (s : S) :
    stratumMonodromy k s ⋙ forget₂ _ (ModuleCat.{u} k) ≅
      (stratumSheaves k S).ι ⋙ moduleStalk k s.1 :=
  Functor.isoWhiskerLeft (stratumSheaves k S).ι (pullbackStalkIso (subspaceInclusion S) s)

end MicrolocalSheaf
