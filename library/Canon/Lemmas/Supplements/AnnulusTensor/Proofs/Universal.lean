/-
The relative tensor product over the annulus as a universal shift.
-/
import Canon.Lemmas.FactorizationHomology.LeftActionOfRight
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.Balanced
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.Transformations
import Canon.FurtherTheorems.AnnulusTensor

/-!
# The relative tensor product over the annulus as a universal shift

A functor of two variables is balanced over the category of the annulus if it is a shift for discs
with loops attached to the two module categories.

* `Supplements.isAnnulusTensorProduct`: a universal shift that lifts transformations is a relative
  tensor product over the category of the annulus.
* `Supplements.exists_isUniversal_of_isAnnulusTensorProduct`: a relative tensor product is a
  universal shift.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open FactorizationHomology.Bridge PrTensor
open Published.Links.CocontinuousLinear (isCocontinuousLinear_iff isCocontinuousBilinear_iff)
open TensorCat (BalancedFunctor)

noncomputable section

namespace Supplements

/-- A transformation compatible with two isomorphisms is compatible with their inverses. -/
theorem inv_comp_comm {C : Type*} [Category C] {X X' Y Y' : C} {i : X ≅ Y} {j : X' ≅ Y'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} (h : i.hom ≫ g = f ≫ j.hom) : i.inv ≫ f = g ≫ j.inv :=
  (CommSq.mk h.symm).vert_inv.w.symm

variable {k : Type w} [Field k] {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A]
  [BraidedCategory A]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  {T : Type (w + 1)} [Category.{w} T] [Preadditive T] [Linear k T]
  {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}

section Balanced

variable [MonoidalLeftAction A N] {Λ : ∀ (n : N) (a : A), a ⊙ₗ n ≅ a ⊙ₗ n}
  {Q : MarkedShift (actionAttachments Γ Λ) k T}
  (hB : IsCocontinuousBilinear k (balancedOfShift Q).functor)
  {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{w} L]

theorem existsUnique_map_postcompBalanced (hQ : LiftsTransformations Q)
    {G G' : (cocontinuousLinear k T L).FullSubcategory}
    (σ : (postcompBalanced k L _ hB).obj G ⟶ (postcompBalanced k L _ hB).obj G') :
    ∃! θ : G ⟶ G', (postcompBalanced k L _ hB).map θ = σ := by
  obtain ⟨θ, hθ, hθ'⟩ := hQ ⟨L⟩ G.obj G'.obj ((isCocontinuousLinear_iff _).2 G.property)
    ((isCocontinuousLinear_iff _).2 G'.property) σ.hom.natTrans
    fun m a n => inv_comp_comm (i := G.obj.mapIso (Q.shift m a n).symm)
      (j := G'.obj.mapIso (Q.shift m a n).symm) (σ.hom.comm m a n)
  exact ⟨ObjectProperty.homMk θ, ObjectProperty.hom_ext _ (BalancedFunctor.Hom.ext
      (NatTrans.ext (funext fun m => NatTrans.ext (funext fun n => hθ m n)))),
    fun η hη => ObjectProperty.hom_ext _ (hθ' η.hom fun m n => hη ▸ rfl)⟩

theorem essImage_postcompBalanced_iff (hQ : Q.IsUniversal)
    (F : (cocontinuousBalanced k A M N L).FullSubcategory) :
    (postcompBalanced k L _ hB).essImage F ↔ MatchesLoops Γ Λ F.obj := by
  constructor
  · rintro ⟨G, ⟨e⟩⟩
    exact ((matchesLoops_balancedOfShift Q).postcomp G.obj
      (IsCocontinuousLinear.isRightExactLinear k G.property)).of_iso
        ((cocontinuousBalanced k A M N L).ι.mapIso e)
  · intro h
    obtain ⟨Φ, hΦ, e, he⟩ := hQ.1 ⟨L⟩
      (shiftOfBalanced F.obj ((isCocontinuousBilinear_iff _).2 F.property) h)
    exact ⟨⟨Φ, (isCocontinuousLinear_iff _).1 hΦ⟩, ⟨ObjectProperty.isoMk _
      (BalancedFunctor.isoMk e fun m a n => inv_comp_comm (i := Φ.mapIso (Q.shift m a n))
        (j := (F.obj.balancing m a n).symm) (he m a n))⟩⟩

end Balanced

attribute [local instance] leftActionOfRight

variable [MonoidalRightAction A N] {E : TensorCat.BraidedModuleCategory A N}

variable (Γ E) in
/-- The attachments to a module category with loops and to a braided module category. -/
abbrev annulusAttachments : AttachmentPair A M N :=
  actionAttachments Γ fun n a => (E.aut n a).symm

/-- If the loops make the first factor a module category over the annulus, a universal shift that
lifts transformations is a relative tensor product over the annulus. -/
theorem isAnnulusTensorProduct [IsLocallyPresentable.{w} T]
    (hΓ : IsAnnulusModule fun (a : A) (m : M) => (Γ m a).symm)
    {Q : MarkedShift (annulusAttachments Γ E) k T} (hQ : Q.IsUniversal)
    (hQ' : LiftsTransformations Q) : IsAnnulusTensorProduct k Γ E Q.functor :=
  ⟨hΓ, inferInstance, balancedOfShift Q, (isCocontinuousBilinear_iff _).1 Q.bilinear, rfl,
    fun _ _ _ _ _ => ⟨⟨fun σ => (existsUnique_map_postcompBalanced _ hQ' σ).exists⟩,
      ⟨fun {_ _} _ _ h => (existsUnique_map_postcompBalanced _ hQ' _).unique h rfl⟩,
      essImage_postcompBalanced_iff _ hQ⟩⟩

/-- A relative tensor product over the annulus is a universal shift. -/
theorem exists_isUniversal_of_isAnnulusTensorProduct {B : M ⥤ N ⥤ T}
    (h : IsAnnulusTensorProduct k Γ E B) :
    ∃ Q : MarkedShift (annulusAttachments Γ E) k T, Q.functor = B ∧ Q.IsUniversal := by
  obtain ⟨-, _, B, hB, rfl, h⟩ := h
  let I : (cocontinuousLinear k T T).FullSubcategory :=
    ⟨𝟭 T, inferInstance, inferInstance, inferInstance⟩
  have hl : MatchesLoops Γ (fun n a => (E.aut n a).symm) B :=
    ((h T).2.2 ⟨B, hB⟩).1 ⟨I, ⟨ObjectProperty.isoMk _ (BalancedFunctor.isoMk
      (Iso.refl B.functor) fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)⟩⟩
  refine ⟨shiftOfBalanced B ((isCocontinuousBilinear_iff _).2 hB) hl, rfl, fun T' Q' => ?_,
    fun Θ hΘ ζ hζ => ?_⟩
  · obtain ⟨G, ⟨e⟩⟩ := ((h T'.carrier).2.2 ⟨balancedOfShift Q',
      (isCocontinuousBilinear_iff _).1 Q'.bilinear⟩).2 (matchesLoops_balancedOfShift Q')
    exact ⟨G.obj, (isCocontinuousLinear_iff _).2 G.property,
      BalancedFunctor.functorIso ((cocontinuousBalanced k A M N T').ι.mapIso e),
      fun m a n => inv_comp_comm (i := G.obj.mapIso (B.balancing m a n))
        (j := (Q'.shift m a n).symm) (e.hom.hom.comm m a n)⟩
  · have := (h T).1
    have := (h T).2.1
    let Θ' : (cocontinuousLinear k T T).FullSubcategory := ⟨Θ, (isCocontinuousLinear_iff _).1 hΘ⟩
    let e : (postcompBalanced k T B hB).obj Θ' ≅ (postcompBalanced k T B hB).obj I :=
      ObjectProperty.isoMk _ (BalancedFunctor.isoMk ζ fun m a n => inv_comp_comm
        (i := Θ.mapIso (B.balancing m a n).symm) (j := (B.balancing m a n).symm) (hζ m a n))
    exact ⟨(cocontinuousLinear k T T).ι.mapIso ((postcompBalanced k T B hB).preimageIso e)⟩

end Supplements

end
