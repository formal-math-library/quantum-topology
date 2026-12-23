import Canon.InfinityCat.Cofinal
import Canon.Lemmas.FurtherTheory.BrauerPicardSpace.Coskeleton
import Canon.Lemmas.HigherCat.HomotopyClass

/-!
# Maps to coskeletal simplicial sets

An `N`-coskeletal simplicial set does not see maps that are bijective up to degree `N`.  So products
of coskeletal simplicial sets are coskeletal, and coskeleta preserve homotopy equivalences.

## Main results

* `SSet.isCoskeletal_iff_bijective_precomp`: the characterisation by maps.
* `SSet.isHomotopyEquivalence_of_isCoskeletal`: coskeleta preserve homotopy equivalences.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite FurtherTheory

namespace SSet

variable {N : ℕ} {X : SSet.{u}}

/-- Maps to an `N`-coskeletal simplicial set are the same before and after a map that is bijective
up to degree `N`. -/
theorem bijective_precomp_of_isCoskeletal {A B : SSet.{u}} [SimplicialObject.IsCoskeletal X N]
    (i : A ⟶ B) (hi : ∀ k ≤ N, Function.Bijective (i.app (op ⦋k⦌))) :
    Function.Bijective fun τ : B ⟶ X => i ≫ τ := by
  refine ⟨fun τ τ' h => ?_, fun σ => exists_extension_of_isCoskeletal i hi σ⟩
  let L := (SimplexCategory.Truncated.inclusion N).op
  refine (Functor.homEquivOfIsRightKanExtension X (𝟙 (L ⋙ X)) B).injective ?_
  have key : Functor.whiskerLeft L τ = Functor.whiskerLeft L τ' := by
    have : IsIso (Functor.whiskerLeft L i) := by
      have : ∀ d, IsIso ((Functor.whiskerLeft L i).app d) := by
        rintro ⟨⟨d, hd⟩⟩
        induction d using SimplexCategory.rec with | _ k =>
        exact (isIso_iff_bijective _).2 (hi k hd)
      exact NatIso.isIso_of_isIso_app _
    rw [← cancel_epi (Functor.whiskerLeft L i), ← Functor.whiskerLeft_comp,
      ← Functor.whiskerLeft_comp]
    exact congrArg (Functor.whiskerLeft L) h
  simpa [Functor.homEquivOfIsRightKanExtension] using key

/-- A simplicial set is `N`-coskeletal exactly when it does not see maps that are bijective up to
degree `N`. -/
theorem isCoskeletal_iff_bijective_precomp : SimplicialObject.IsCoskeletal X N ↔
    ∀ {A B : SSet.{u}} (i : A ⟶ B), (∀ k ≤ N, Function.Bijective (i.app (op ⦋k⦌))) →
      Function.Bijective fun τ : B ⟶ X => i ≫ τ := by
  refine ⟨fun _ => bijective_precomp_of_isCoskeletal, fun h => ?_⟩
  have hX (k) (hk : k ≤ N) := bijective_coskUnit N X hk
  obtain ⟨r, (hr : coskUnit N X ≫ r = 𝟙 X)⟩ := (h (coskUnit N X) hX).2 (𝟙 X)
  refine (SimplicialObject.isCoskeletal_iff_isIso X N).2 ⟨r, hr, ?_⟩
  refine (bijective_precomp_of_isCoskeletal (N := N) (coskUnit N X) hX).1 ?_
  change coskUnit N X ≫ r ≫ coskUnit N X = coskUnit N X ≫ 𝟙 _
  rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

/-- Products of coskeletal simplicial sets are coskeletal. -/
instance isCoskeletal_tensor {Y : SSet.{u}} [SimplicialObject.IsCoskeletal X N]
    [SimplicialObject.IsCoskeletal Y N] : SimplicialObject.IsCoskeletal (X ⊗ Y : SSet.{u}) N := by
  refine isCoskeletal_iff_bijective_precomp.2 fun i hi => ?_
  have hX := bijective_precomp_of_isCoskeletal (X := X) (N := N) i hi
  have hY := bijective_precomp_of_isCoskeletal (X := Y) (N := N) i hi
  refine ⟨fun a b h => CartesianMonoidalCategory.hom_ext _ _ (hX.1 ?_) (hY.1 ?_), fun σ => ?_⟩
  · simpa using congrArg (· ≫ fst X Y) h
  · simpa using congrArg (· ≫ snd X Y) h
  · obtain ⟨a, ha⟩ := hX.2 (σ ≫ fst _ _)
    obtain ⟨b, hb⟩ := hY.2 (σ ≫ snd _ _)
    exact ⟨lift a b, CartesianMonoidalCategory.hom_ext _ _ (by simpa using ha) (by simpa using hb)⟩

/-- The point is coskeletal. -/
instance isCoskeletal_unit : SimplicialObject.IsCoskeletal (𝟙_ SSet.{u}) N :=
  isCoskeletal_iff_bijective_precomp.2 fun _ _ =>
    ⟨fun _ _ _ => toUnit_unique _ _, fun _ => ⟨toUnit _, toUnit_unique _ _⟩⟩

/-- Maps to a coskeletal simplicial set are homotopic if they are so after a map that is bijective
in low degrees. -/
theorem nonempty_homotopy_of_isCoskeletal {A B : SSet.{u}} [SimplicialObject.IsCoskeletal X N]
    {i : A ⟶ B} (hi : ∀ k ≤ N, Function.Bijective (i.app (op ⦋k⦌))) {f g : B ⟶ X}
    (H : SSet.Homotopy (i ≫ f) (i ≫ g)) : Nonempty (SSet.Homotopy f g) := by
  have hi' := bijective_precomp_of_isCoskeletal (X := X) (N := N) i hi
  obtain ⟨K, hK⟩ := (bijective_precomp_of_isCoskeletal (X := X) (N := N) (i ▷ Δ[1])
    fun k hk => (hi k hk).prodMap Function.bijective_id).2 H.h
  refine ⟨{ h := K, h₀ := hi'.1 ?_, h₁ := hi'.1 ?_, rel := ?_ }⟩
  · exact ((ι₀_comp_assoc i K).symm.trans (congrArg (ι₀ ≫ ·) hK)).trans H.h₀
  · exact ((ι₁_comp_assoc i K).symm.trans (congrArg (ι₁ ≫ ·) hK)).trans H.h₁
  · ext _ ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- Coskeleta preserve homotopy equivalences. -/
theorem isHomotopyEquivalence_of_isCoskeletal {X Y X' Y' : SSet.{u}}
    [SimplicialObject.IsCoskeletal X' N] [SimplicialObject.IsCoskeletal Y' N] {f : X ⟶ Y}
    (hf : InfinityCat.IsHomotopyEquivalence f) {u : X ⟶ X'} {v : Y ⟶ Y'}
    (hu : ∀ k ≤ N, Function.Bijective (u.app (op ⦋k⦌)))
    (hv : ∀ k ≤ N, Function.Bijective (v.app (op ⦋k⦌))) {f' : X' ⟶ Y'} (w : u ≫ f' = f ≫ v) :
    InfinityCat.IsHomotopyEquivalence f' := by
  obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ := hf
  obtain ⟨g', (hg' : v ≫ g' = g ≫ u)⟩ :=
    (bijective_precomp_of_isCoskeletal (X := X') (N := N) v hv).2 (g ≫ u)
  refine ⟨g', nonempty_homotopy_of_isCoskeletal hu ?_, nonempty_homotopy_of_isCoskeletal hv ?_⟩
  · rw [show u ≫ f' ≫ g' = (f ≫ g) ≫ u by rw [reassoc_of% w, hg', Category.assoc],
      Category.comp_id, ← Category.id_comp u]
    exact HigherCat.homotopyPostcomp H u
  · rw [show v ≫ g' ≫ f' = (g ≫ f) ≫ v by rw [reassoc_of% hg', w, Category.assoc],
      Category.comp_id, ← Category.id_comp v]
    exact HigherCat.homotopyPostcomp H' v

end SSet
