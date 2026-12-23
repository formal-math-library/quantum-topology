import Canon.Lemmas.MicrolocalSheaf.Derived.SheafFunctors
import Canon.Lemmas.MicrolocalSheaf.Manifold.Transfer
import Canon.MicrolocalSheaf.MicroSupport

/-!
# Supported stalks under open and closed embeddings

The vanishing of supported stalks can be tested on an open subspace, and that of a direct image
along a closed embedding on the closed subspace.

## Main results

* `MicrolocalSheaf.supportStalkVanishes_derivedInverseImage_iff`.
* `MicrolocalSheaf.supportStalkVanishes_derivedClosedPushforward_iff`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite Topology
open TopCat.Sheaf.Microlocal

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {X Y : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) Y)]

/-- The vanishing of a supported stalk can be tested on an open subspace: for an open embedding
`j`, the inverse image has vanishing supported stalk at `x` exactly when the object has one at
`j x`. -/
theorem supportStalkVanishes_derivedInverseImage_iff {j : X ⟶ Y} {Ω : Opens X} {Ω' : Opens Y}
    (hΩ : (Opens.map j).obj Ω' = Ω) (hj : IsOpenEmbedding j) (x : X)
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) Y)) :
    SupportStalkVanishes Ω x ((derivedInverseImage k j).obj F) ↔
      SupportStalkVanishes Ω' (j x) F := by
  have := hj.functor_isContinuous
  subst hΩ
  exact supportStalkVanishes_mapDerived_iff (Ω := (Opens.map j).obj Ω') (Ω' := Ω') hj.functor
    (fun V => Opens.ext (Set.image_inter_preimage _ _ _)) (extendByZeroAdjunction hj) (Iso.refl _)
    (fun V => ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, hz, he⟩ => hj.injective he ▸ hz⟩)
    (fun W hW => ⟨(Opens.map j).obj W, hW, by
      rintro _ ⟨z, hz, rfl⟩
      exact hz⟩) F

variable (k) in
/-- The derived direct image along a closed embedding, induced by the exact direct image of
sheaves. -/
def derivedClosedPushforward {i : X ⟶ Y} (hi : IsClosedEmbedding i) :
    DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X) ⥤
      DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) Y) :=
  haveI := pushforward_preservesFiniteColimits (R := k) hi
  haveI : PreservesFiniteLimits (TopCat.Sheaf.pushforward (ModuleCat.{u} k) i) :=
    have := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) i).isRightAdjoint
    inferInstance
  haveI : (TopCat.Sheaf.pushforward (ModuleCat.{u} k) i).Additive :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) i).right_adjoint_additive
  (TopCat.Sheaf.pushforward (ModuleCat.{u} k) i).mapDerivedCategory

/-- The supported stalks of a direct image along a closed embedding are those on the closed
subspace. -/
theorem supportStalkVanishes_derivedClosedPushforward_iff {i : X ⟶ Y} (hi : IsClosedEmbedding i)
    (Ω : Opens Y) (x : X) (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) :
    SupportStalkVanishes Ω (i x) ((derivedClosedPushforward k hi).obj F) ↔
      SupportStalkVanishes ((Opens.map i).obj Ω) x F := by
  have := pushforward_preservesFiniteColimits (R := k) hi
  have : PreservesFiniteLimits (TopCat.Sheaf.pushforward (ModuleCat.{u} k) i) :=
    have := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) i).isRightAdjoint
    inferInstance
  have : (TopCat.Sheaf.pushforward (ModuleCat.{u} k) i).Additive :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) i).right_adjoint_additive
  exact supportStalkVanishes_mapDerived_iff (Opens.map i) (fun V => rfl)
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) i) (Iso.refl _)
    (fun V => Iff.rfl)
    (fun W hW => by
      obtain ⟨V, hV, hVW⟩ := hi.isInducing.isOpen_iff.1 W.2
      exact ⟨⟨V, hV⟩, (Set.ext_iff.1 hVW x).2 hW, fun z hz => (Set.ext_iff.1 hVW z).1 hz⟩) F

/-- Off the closed subspace the supported stalks of a direct image vanish. -/
theorem supportStalkVanishes_derivedClosedPushforward_of_notMem {i : X ⟶ Y}
    (hi : IsClosedEmbedding i) (Ω : Opens Y) {y : Y} (hy : y ∉ Set.range i)
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) :
    SupportStalkVanishes Ω y ((derivedClosedPushforward k hi).obj F) := by
  have := pushforward_preservesFiniteColimits (R := k) hi
  have : PreservesFiniteLimits (TopCat.Sheaf.pushforward (ModuleCat.{u} k) i) :=
    have := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) i).isRightAdjoint
    inferInstance
  have : (TopCat.Sheaf.pushforward (ModuleCat.{u} k) i).Additive :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) i).right_adjoint_additive
  exact supportStalkVanishes_mapDerived_of_eq_bot (Ω' := (Opens.map i).obj Ω) (Opens.map i)
    (fun V => rfl)
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) i) (Iso.refl _)
    (V₀ := ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩) hy
    (Opens.ext (Set.eq_empty_of_forall_notMem fun z hz => hz ⟨z, rfl⟩)) F

end MicrolocalSheaf
