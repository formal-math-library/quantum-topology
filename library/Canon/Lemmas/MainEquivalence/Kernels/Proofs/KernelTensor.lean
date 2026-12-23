import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageArrows

/-!
# Products with a kernel

Let `K` be a sheaf on `L × V` and `q : V ⟶ T` a map of prestacks.  A sheaf on `L × T` is pulled
back to `L × V` and multiplied with `K`.  The same is done with parameters in a prestack `A`, and a
direct image along `A` has a canonical arrow there.

## Main definitions

* `SatakeTheory.MainEquivalence.kernelTensor`, `SatakeTheory.MainEquivalence.kernelTensorOver`: the
  functors.
* `SatakeTheory.MainEquivalence.kernelImage`: the arrow of a direct image.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- Products of maps commute with the projections to the last factor. -/
theorem map_map_snd_snd {A L V W : Prestack k} (f : W ⟶ V) :
    prod.map (𝟙 A) (prod.map (𝟙 L) f) ≫ prod.snd A (prod L V) ≫ prod.snd L V =
      (prod.snd A (prod L W) ≫ prod.snd L W) ≫ f := by
  rw [← Category.assoc, prod.map_snd, Category.assoc, prod.map_snd, Category.assoc]

variable [CharZero k] {L T V : Prestack k} (q : V ⟶ T) (K : sheafColours (prod L V))

/-- Pullback to `L × V` and tensor product with the kernel `K`. -/
abbrev kernelTensor : sheafColours (prod L T) ⥤ sheafColours (prod L V) :=
  colourPullback (prod.map (𝟙 L) q) ⋙ tensorRight K

variable (A : Prestack k)

/-- Pullback to `A × (L × V)` and tensor product with the kernel `K`. -/
abbrev kernelTensorOver : sheafColours (prod A (prod L T)) ⥤ sheafColours (prod A (prod L V)) :=
  colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) q)) ⋙
    tensorRight ((colourPullback (prod.snd A (prod L V))).obj K)

variable {A} {G : sheafColours (prod A (prod L T))} {G₀ : sheafColours (prod L T)}

/-- An arrow from a pullback along `A`, multiplied with the kernel. -/
def kernelImage (b : (colourPullback (prod.snd A (prod L T))).obj G₀ ⟶ G) :
    (colourPullback (prod.snd A (prod L V))).obj ((kernelTensor q K).obj G₀) ⟶
      (kernelTensorOver q K A).obj G :=
  Functor.OplaxMonoidal.δ (colourPullback (prod.snd A (prod L V))) _ K ≫
    pullImage (u := prod.map (𝟙 A) (prod.map (𝟙 L) q)) (prod.map_snd _ _) b ▷ _

end SatakeTheory.MainEquivalence

end
