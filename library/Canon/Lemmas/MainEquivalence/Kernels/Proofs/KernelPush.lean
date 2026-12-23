import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImagePush
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelTensor
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafTransforms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Transforms along two perfect stacks

Let `A` and `L` be perfect stacks and `K` a sheaf on `L × V`.  Sheaves on `A × L × T` have a
transform along `V ⟶ T` with the kernel `K`, and it keeps coproducts.

## Main result

* `SatakeTheory.MainEquivalence.exists_kernelPush`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open Limits (PreservesColimitsOfShape)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A L T V : Prestack k} (q : V ⟶ T)
  (K : sheafColours (prod L V))

/-- **The transform with a kernel** along two perfect stacks. -/
theorem exists_kernelPush (hA : IsPerfectArtinStack A) (hL : IsPerfectArtinStack L) :
    ∃ Θ : sheafColours (prod A (prod L T)) ⥤ sheafColours V,
      HasTransform (prod.map (𝟙 A) (prod.map (𝟙 L) q)) (prod.snd A (prod L V) ≫ prod.snd L V)
        ((colourPullback (prod.snd A (prod L V))).obj K) Θ ∧
          ∀ J : Type u, PreservesColimitsOfShape (Discrete J) Θ := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨S, adj, hS, -⟩ := exists_pushforward_prodSnd (hm := hm) hA (prod L V)
  obtain ⟨S', adj', hS', -⟩ := exists_pushforward_prodSnd (hm := hm) hL V
  let a : colourPullback (prod.snd A (prod L V) ≫ prod.snd L V) ⊣ S ⋙ S' :=
    (adj'.comp adj).ofNatIsoLeft (eqToIso (colourPullback_comp rfl).symm)
  refine ⟨kernelTensorOver q K A ⋙ S ⋙ S', ⟨Functor.whiskerLeft (kernelTensorOver q K A) a.counit,
    fun G N => (a.homEquiv N ((kernelTensorOver q K A).obj G)).symm.bijective⟩, fun J => ?_⟩
  have := hS J
  have := hS' J
  have : PreservesColimitsOfShape (Discrete J)
      (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) q))) :=
    Tori.preservesCoproducts_pullbackColourMap (hq := hm) _ J
  have : PreservesColimitsOfShape (Discrete J)
      (tensorRight ((colourPullback (prod.snd A (prod L V))).obj K)) :=
    CoarseFunctor.preservesCoproducts_tensorRight (hm := hm) _ J
  have := Limits.comp_preservesColimitsOfShape (J := Discrete J) S S'
  exact Limits.comp_preservesColimitsOfShape (J := Discrete J) (kernelTensorOver q K A) (S ⋙ S')

end SatakeTheory.MainEquivalence

end
