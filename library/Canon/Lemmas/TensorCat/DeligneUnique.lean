/-
The Deligne tensor product is unique up to equivalence.
-/
import Canon.TensorCat.DeligneTensor

/-!
# The Deligne tensor product is unique up to equivalence
-/

section

/-!
## Precomposition with a right exact linear functor

A right exact linear functor `G : P ⥤ P'` induces, for every linear category `L`, a functor
from the category of right exact linear functors `P' ⥤ L` to the category of right exact
linear functors `P ⥤ L`. These functors are equivalences when `G` is an equivalence, and `G`
is an equivalence as soon as they are equivalences for the two targets `L = P` and `L = P'`:
a linear category is determined by the right exact linear functors out of it.
-/

namespace TensorCat

open CategoryTheory

universe w v u

variable {k : Type w} [Field k]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- Precomposition with a right exact linear functor `G : P ⥤ P'`, as a functor from the
category of right exact linear functors `P' ⥤ L` to the category of right exact linear
functors `P ⥤ L`. -/
def precompRightExactLinear (G : P ⥤ P') (hG : IsRightExactLinear k G) (L : Type u)
    [Category.{v} L] [Preadditive L] [Linear k L] :
    (rightExactLinear k P' L).FullSubcategory ⥤ (rightExactLinear k P L).FullSubcategory :=
  (rightExactLinear k P L).lift
    ((rightExactLinear k P' L).ι ⋙ (Functor.whiskeringLeft P P' L).obj G)
    fun H => hG.comp H.property

/-- A right exact linear functor `G : P ⥤ P'` is an equivalence as soon as precomposition
with `G` is essentially surjective on right exact linear functors into `P` and fully
faithful on right exact linear functors into `P'`. -/
theorem isEquivalence_of_precompRightExactLinear (G : P ⥤ P') (hG : IsRightExactLinear k G)
    (h₁ : (precompRightExactLinear G hG P).EssSurj)
    (h₂ : (precompRightExactLinear G hG P').Full)
    (h₃ : (precompRightExactLinear G hG P').Faithful) : G.IsEquivalence := by
  obtain ⟨H, ⟨η⟩⟩ := h₁.mem_essImage ⟨𝟭 P, isRightExactLinear_id⟩
  let η' : G ⋙ H.obj ≅ 𝟭 P := (rightExactLinear k P P).ι.mapIso η
  let X : (rightExactLinear k P' P').FullSubcategory := ⟨H.obj ⋙ G, H.property.comp hG⟩
  let Y : (rightExactLinear k P' P').FullSubcategory := ⟨𝟭 P', isRightExactLinear_id⟩
  let φ : (precompRightExactLinear G hG P').obj X ≅ (precompRightExactLinear G hG P').obj Y :=
    ObjectProperty.isoMk _ ((Functor.associator G H.obj G).symm ≪≫
      Functor.isoWhiskerRight η' G ≪≫ G.leftUnitor ≪≫ G.rightUnitor.symm)
  let ε : H.obj ⋙ G ≅ 𝟭 P' :=
    (rightExactLinear k P' P').ι.mapIso ((precompRightExactLinear G hG P').preimageIso φ)
  exact (CategoryTheory.Equivalence.mk G H.obj η'.symm ε).isEquivalence_functor

end TensorCat

end

section

/-!
## Uniqueness of the Deligne tensor product

The universal property of a right exact bilinear functor `T : M × N → P` is invariant under
natural isomorphism, and for a right exact linear functor `G : P ⥤ P'` the composite
`G ∘ T` is again universal exactly when `G` is an equivalence. Hence two Deligne tensor
products of the same linear categories are equivalent, by an equivalence that carries one
universal functor to the other.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- Isomorphic right exact bilinear functors have isomorphic postcomposition functors. -/
def postcompBilinearIsoOfIso {T T' : M ⥤ N ⥤ P} (e : T ≅ T') (hT : IsRightExactBilinear k T)
    (hT' : IsRightExactBilinear k T') (L : Type u) [Category.{v} L] [Preadditive L]
    [Linear k L] : postcompBilinear k L T hT ≅ postcompBilinear k L T' hT' :=
  NatIso.ofComponents
    (fun H => ObjectProperty.isoMk _
      (Functor.isoWhiskerRight e ((Functor.whiskeringRight N P L).obj H.obj)))
    fun {H H'} θ => by
      apply ObjectProperty.hom_ext
      ext m n
      exact (θ.hom.naturality ((e.hom.app m).app n)).symm

/-- Postcomposition with `G ∘ T` is precomposition with `G` followed by postcomposition
with `T`. -/
def postcompBilinearCompIso (T : M ⥤ N ⥤ P) (hT : IsRightExactBilinear k T) (G : P ⥤ P')
    (hG : IsRightExactLinear k G) (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] :
    postcompBilinear k L (T ⋙ (Functor.whiskeringRight N P P').obj G) (hT.postcomp hG) ≅
      precompRightExactLinear G hG L ⋙ postcompBilinear k L T hT :=
  NatIso.ofComponents (fun H => ObjectProperty.isoMk _ (Iso.refl _)) fun {H H'} θ => by
    apply ObjectProperty.hom_ext
    ext m n
    change θ.hom.app (G.obj ((T.obj m).obj n)) ≫ 𝟙 _ =
      𝟙 _ ≫ θ.hom.app (G.obj ((T.obj m).obj n))
    rw [Category.comp_id, Category.id_comp]

namespace IsDeligneTensorProduct

/-- The universal property of the Deligne tensor product is invariant under natural
isomorphism of the functor of two variables. -/
theorem of_iso {T T' : M ⥤ N ⥤ P} (e : T ≅ T') (h : IsDeligneTensorProduct k T) :
    IsDeligneTensorProduct k T' where
  isRightExactBilinear := h.isRightExactBilinear.of_iso e
  abelian := h.abelian
  isEquivalence L _ _ _ := by
    have := h.isEquivalence L
    exact Functor.isEquivalence_of_iso
      (postcompBilinearIsoOfIso e h.isRightExactBilinear (h.isRightExactBilinear.of_iso e) L)

/-- If a universal right exact bilinear functor followed by a right exact linear functor
`G` is again universal, then `G` is an equivalence. -/
theorem isEquivalence_of_postcomp {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T)
    (G : P ⥤ P') (hG : IsRightExactLinear k G)
    (h' : IsDeligneTensorProduct k (T ⋙ (Functor.whiskeringRight N P P').obj G)) :
    G.IsEquivalence := by
  have key : ∀ (L : Type u) [Category.{v} L] [Abelian L] [Linear k L],
      (precompRightExactLinear G hG L).IsEquivalence := by
    intro L _ _ _
    have := h.isEquivalence L
    have := h'.isEquivalence L
    have : (precompRightExactLinear G hG L ⋙
        postcompBilinear k L T h.isRightExactBilinear).IsEquivalence :=
      Functor.isEquivalence_of_iso (postcompBilinearCompIso T h.isRightExactBilinear G hG L)
    exact Functor.isEquivalence_of_comp_right _ (postcompBilinear k L T h.isRightExactBilinear)
  obtain ⟨a, ha⟩ := h.abelian
  obtain ⟨a', ha'⟩ := h'.abelian
  subst ha ha'
  have := key P
  have := key P'
  exact isEquivalence_of_precompRightExactLinear G hG inferInstance inferInstance inferInstance

/-- The Deligne tensor product is unique up to equivalence: two universal right exact
bilinear functors out of `M × N` differ by a right exact linear equivalence of their
targets. -/
theorem exists_equivalence {T : M ⥤ N ⥤ P} {T' : M ⥤ N ⥤ P'}
    (h : IsDeligneTensorProduct k T) (h' : IsDeligneTensorProduct k T') :
    ∃ (e : P ≌ P') (_ : IsRightExactLinear k e.functor),
      Nonempty (T ⋙ (Functor.whiskeringRight N P P').obj e.functor ≅ T') := by
  obtain ⟨a', ha'⟩ := h'.abelian
  subst ha'
  have := h.isEquivalence P'
  let Φ := postcompBilinear k P' T h.isRightExactBilinear
  let G := Φ.objPreimage ⟨T', h'.isRightExactBilinear⟩
  let φ : T ⋙ (Functor.whiskeringRight N P P').obj G.obj ≅ T' :=
    (rightExactBilinear k M N P').ι.mapIso (Φ.objObjPreimageIso ⟨T', h'.isRightExactBilinear⟩)
  have hG : G.obj.IsEquivalence :=
    h.isEquivalence_of_postcomp G.obj G.property (h'.of_iso φ.symm)
  exact ⟨G.obj.asEquivalence, G.property, ⟨φ⟩⟩

end IsDeligneTensorProduct

end TensorCat

end
