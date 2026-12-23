import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageBaseChange
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelTensor
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafTransforms

/-!
# Transforms of jointly epic families

Let the transform with a kernel on `L × V` be an equivalence from sheaves on `L × T` to sheaves on
`V`.  Arrows from pullbacks of sheaves along `L` to the restrictions of a sheaf on `L × T`, times
the kernel, are the same as arrows to the restrictions of its transform.  If they are jointly epic
before the transform, they are afterwards.

## Main results

* `SatakeTheory.MainEquivalence.map_map_comp_pullImage`: restrictions along squares are natural.
* `SatakeTheory.MainEquivalence.HasTransform.exists_areJointlyEpic`: transforms of families.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Restriction along a square is natural.** -/
theorem map_map_comp_pullImage {X Y X' Y' : Prestack k} {p : X ⟶ Y} {u : X' ⟶ X} {p' : X' ⟶ Y'}
    {v : Y' ⟶ Y} (w : u ≫ p = p' ≫ v) {M M' : sheafColours Y} {R R' : sheafColours X}
    {a : (colourPullback p).obj M ⟶ R} {a' : (colourPullback p).obj M' ⟶ R'} {f : M ⟶ M'}
    {g : R ⟶ R'} (h : (colourPullback p).map f ≫ a' = a ≫ g) :
    (colourPullback p').map ((colourPullback v).map f) ≫ pullImage w a' =
      pullImage w a ≫ (colourPullback u).map g := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w.symm
  have hn := e.hom.naturality f
  rw [he, he] at hn
  rw [pullImage, pullImage, Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) hn

variable {L T V : Prestack k} {q : V ⟶ T} {K : sheafColours (prod L V)}
  {G₀ : sheafColours (prod L T)} {I : Type u} {W : I → Prestack k} (f : ∀ i, W i ⟶ V)

/-- **The transform of a jointly epic family** is jointly epic, if the transform is invertible. -/
theorem HasTransform.exists_areJointlyEpic (hL : IsPerfectArtinStack L)
    {Φ : sheafColours (prod L T) ⥤ sheafColours V} [Φ.IsEquivalence]
    (hΦ : HasTransform (prod.map (𝟙 L) q) (prod.snd L V) K Φ) {M : ∀ i, sheafColours (W i)}
    (w : ∀ i, (colourPullback (prod.snd L (W i))).obj (M i) ⟶
      (colourPullback (prod.map (𝟙 L) (f i))).obj ((kernelTensor q K).obj G₀))
    (hw : AreJointlyEpic
      (F := fun i => kernelTensor q K ⋙ colourPullback (prod.map (𝟙 L) (f i))) w) :
    ∃ (P : sheafColours V) (ε : (colourPullback (prod.snd L V)).obj P ⟶ (kernelTensor q K).obj G₀)
      (t : ∀ i, M i ⟶ (colourPullback (f i)).obj P), IsDirectImage _ ε ∧ AreJointlyEpic t ∧
        ∀ i, (colourPullback (prod.snd L (W i))).map (t i) ≫
          MainEquivalence.pullImage (u := prod.map (𝟙 L) (f i)) (prod.map_snd _ _) ε = w i := by
  obtain ⟨ε, hε⟩ := hΦ
  choose t ht using fun i => (IsDirectImage.pullImage hL (f i) (hε G₀) (M i)).2 (w i)
  refine ⟨Φ.obj G₀, ε.app G₀, t, hε G₀, fun P φ φ' h => ?_, ht⟩
  let j := Φ.objObjPreimageIso P
  obtain ⟨g, hg⟩ := Φ.map_surjective (φ ≫ j.inv)
  obtain ⟨g', hg'⟩ := Φ.map_surjective (φ' ≫ j.inv)
  have key (g : G₀ ⟶ Φ.objPreimage P) (i) :
      w i ≫ (kernelTensor q K ⋙ colourPullback (prod.map (𝟙 L) (f i))).map g =
        (colourPullback (prod.snd L (W i))).map (t i ≫ (colourPullback (f i)).map (Φ.map g)) ≫
          MainEquivalence.pullImage (prod.map_snd _ _) (ε.app _) := by
    have hn : (colourPullback (prod.snd L V)).map (Φ.map g) ≫ ε.app _ =
      ε.app G₀ ≫ (kernelTensor q K).map g := ε.naturality g
    rw [Functor.map_comp, Category.assoc, map_map_comp_pullImage _ hn, ← Category.assoc]
    exact congrArg (· ≫ _) (ht i).symm
  have hgg : g = g' := hw g g' fun i => by
    rw [key, key, hg, hg']
    refine congrArg (fun a => (colourPullback (prod.snd L (W i))).map a ≫ _) ?_
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (h i)
  rw [← cancel_mono j.inv, ← hg, ← hg', hgg]

end SatakeTheory.MainEquivalence

end
