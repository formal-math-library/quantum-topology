import Canon.Bridge.Proofs.TensorCat.TC.Product
import Canon.Lemmas.DeligneProduct.SemisimpleTensor

/-!
# Deligne products of fusion categories

`TensorCat.IsDeligneProduct` says that a functor of two variables is a completion under finite
direct sums, and `Canon.IsDeligneProduct` that it is universal among right exact bilinear functors.
For fusion categories over an algebraically closed field the two agree. In general only the
second is Deligne's product.

## Main results

* `SharedLemmasB.isDeligneTensorProduct_iff`: the universal property, in the two forms of the library.
* `SharedLemmasB.isDeligneProduct_iff`: a completion under direct sums has the universal property,
  and conversely.
-/

open CategoryTheory TensorCat

namespace SharedLemmasB

universe w

variable {k : Type w} [Field k]

section Universal

variable {M : Type (w + 1)} [Category.{w} M] [Abelian M] [Linear k M]
  {N : Type (w + 1)} [Category.{w} N] [Abelian N] [Linear k N]
  {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P] {B : M ⥤ N ⥤ P}

/-- The two forms of the universal property of the Deligne tensor product agree. -/
theorem isDeligneTensorProduct_iff :
    IsDeligneTensorProduct k B ↔ Canon.IsDeligneProduct k B := by
  refine ⟨fun h => h.toOther, fun h => ⟨isRightExactBilinear_iff_other.2 h.isRightExactBilinear,
    ⟨inferInstance, rfl⟩, fun L _ _ _ => ?_⟩⟩
  have key := fun G G' : (rightExactLinear k P L).FullSubcategory =>
    h.map_bijective L G.obj G'.obj (isRightExactLinear_iff_other.1 G.property)
      (isRightExactLinear_iff_other.1 G'.property)
  refine
    { faithful := ⟨fun {G G'} η θ e => InducedCategory.hom_ext ((key G G').1 ?_)⟩
      full := ⟨fun {G G'} β => ?_⟩
      essSurj := ⟨fun F => ?_⟩ }
  · exact congrArg (fun q => q.hom) e
  · obtain ⟨η, hη⟩ := (key G G').2 β.hom
    exact ⟨⟨η⟩, InducedCategory.hom_ext hη⟩
  · obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_iso L F.obj (isRightExactBilinear_iff_other.1 F.property)
    exact ⟨⟨G, isRightExactLinear_iff_other.2 hG⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

end Universal

variable [IsAlgClosed k]
  {C : Type (w + 1)} [Category.{w} C] [Abelian C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  {D : Type (w + 1)} [Category.{w} D] [Abelian D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
  {E : Type (w + 1)} [Category.{w} E] [Abelian E] [Linear k E] {T : C × D ⥤ E}

/-- A functor of two variables on fusion categories over an algebraically closed field is a
completion under finite direct sums exactly when it has the universal property of Deligne's
product. -/
theorem isDeligneProduct_iff :
    TensorCat.IsDeligneProduct k T ↔ Canon.IsDeligneProduct k (Functor.curry.obj T) := by
  rw [← isDeligneTensorProduct_iff]
  refine ⟨fun h => ?_, fun h => h.isDeligneProduct⟩
  obtain ⟨_, _⟩ := DeligneSum.isLocallyFinite_and_isSemisimple (k := k) (C := C) (D := D)
  obtain ⟨G, _, _, _, -⟩ := (DeligneSum.isDeligneProduct_box k C D).exists_functor_isEquivalence h
  have : G.asEquivalence.functor.Additive := inferInstanceAs G.Additive
  have : G.asEquivalence.functor.Linear k := inferInstanceAs (G.Linear k)
  have := IsLocallyFinite.of_equivalence k G.asEquivalence
  have := IsSemisimple.of_isEquivalence G
  exact h.isDeligneTensorProduct

end SharedLemmasB
