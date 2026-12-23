import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TransformedFamily

/-!
# Transforms of universal arrows

Let the transform with a kernel on `L × V` be an equivalence from sheaves on `L × T` to sheaves on
`V`.  If an arrow to the restriction of a sheaf on `L × T`, times the kernel, is universal, then so
is the corresponding arrow to the restriction of its transform.

## Main result

* `SatakeTheory.MainEquivalence.HasTransform.isUniversalArrowTo`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {L T V W : Prestack k} {q : V ⟶ T}
  {K : sheafColours (prod L V)} {f : W ⟶ V} {M : sheafColours W}

/-- **The transform of a universal arrow** is universal, if the transform is invertible. -/
theorem HasTransform.isUniversalArrowTo (hL : IsPerfectArtinStack L)
    {Φ : sheafColours (prod L T) ⥤ sheafColours V} [Φ.IsEquivalence]
    (hΦ : HasTransform (prod.map (𝟙 L) q) (prod.snd L V) K Φ) {G : sheafColours (prod L T)}
    {w : (colourPullback (prod.snd L W)).obj M ⟶
      (colourPullback (prod.map (𝟙 L) f)).obj ((kernelTensor q K).obj G)}
    (hw : (kernelTensor q K ⋙ colourPullback (prod.map (𝟙 L) f)).IsUniversalArrowTo w)
    {P : sheafColours V} {ε : (colourPullback (prod.snd L V)).obj P ⟶ (kernelTensor q K).obj G}
    (hε : IsDirectImage _ ε) {t : M ⟶ (colourPullback f).obj P}
    (ht : (colourPullback (prod.snd L W)).map t ≫
      MainEquivalence.pullImage (u := prod.map (𝟙 L) f) (prod.map_snd _ _) ε = w) :
    (colourPullback f).IsUniversalArrowTo t := by
  obtain ⟨ε₀, hε₀⟩ := hΦ
  obtain ⟨i, hi⟩ := (hε₀ G P).2 ε
  obtain ⟨j, hj⟩ := (hε (Φ.obj G)).2 (ε₀.app G)
  dsimp only at hi hj
  have : IsIso i := ⟨j, (hε _).1 (by simp [hi, hj]), (hε₀ G _).1 (by simp [hi, hj])⟩
  let t' := t ≫ (colourPullback f).map i
  have hi' : (colourPullback (prod.snd L W)).map t' ≫
      MainEquivalence.pullImage (u := prod.map (𝟙 L) f) (prod.map_snd _ _) (ε₀.app G) = w := by
    have h := map_map_comp_pullImage (u := prod.map (𝟙 L) f) (p' := prod.snd L W) (v := f)
      (prod.map_snd _ _) (hi.trans (Category.comp_id ε).symm)
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    rw [Functor.map_comp, Category.assoc, h, ht]
  refine (Functor.IsUniversalArrowTo.postcomp_iff i t).1 ?_
  have h := Functor.IsUniversalArrowTo.map_equivalence_iff (K := 𝟭 _) (U := Φ)
    (G := Φ ⋙ colourPullback f) (G' := colourPullback f) (Functor.rightUnitor _) t'
  refine (iff_of_eq (congrArg _ (Category.comp_id t'))).1 (h.2 fun G' => ?_)
  refine (Function.Bijective.of_comp_iff' (IsDirectImage.pullImage hL f (hε₀ G') M) _).1
    (Eq.mp (congrArg Function.Bijective (funext fun g => ?_)) (hw G'))
  have hn : (colourPullback (prod.snd L V)).map (Φ.map g) ≫ ε₀.app _ =
    ε₀.app G ≫ (kernelTensor q K).map g := ε₀.naturality g
  change _ = (colourPullback (prod.snd L W)).map (t' ≫ (colourPullback f).map (Φ.map g)) ≫ _
  rw [Functor.map_comp, Category.assoc, map_map_comp_pullImage _ hn, ← Category.assoc, hi']
  rfl

end SatakeTheory.MainEquivalence

end
