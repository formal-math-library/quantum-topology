import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ComposedImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UniversalKernelImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UniversalTransform

/-!
# The torus step for universal arrows

Let `A` and `L` be perfect stacks and `K` a sheaf on `L × V` with a dual whose transform is an
equivalence.  A universal arrow to a product with `K` over `A × L` gives a universal arrow to its
direct image along `A × L`.

## Main result

* `SatakeTheory.MainEquivalence.isUniversalArrowTo_torusStep`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- A direct image along a composite is the direct image, along the second map, of one along the
first. -/
theorem IsDirectImage.exists_of_comp {X Y Z : Prestack k} {u : X ⟶ Y} {p : Y ⟶ Z}
    {M : sheafColours Z} {R : sheafColours Y} {S : sheafColours X}
    {b : (colourPullback u).obj R ⟶ S} (hb : IsDirectImage u b)
    {c : (colourPullback (u ≫ p)).obj M ⟶ S} (hc : IsDirectImage (u ≫ p) c) :
    ∃ a : (colourPullback p).obj M ⟶ R, IsDirectImage p a ∧ restrictImage rfl a ≫ b = c := by
  obtain ⟨a, ha⟩ := (hb _).2 (eqToHom (colourPullback_obj_of_comp rfl M).symm ≫ c)
  have h : restrictImage rfl a ≫ b = c := by
    dsimp only at ha
    rw [restrictImage, Category.assoc, ha, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine ⟨a, fun N => ?_, h⟩
  refine (Function.Bijective.of_comp_iff' (hb _) _).1 ?_
  refine (Function.Bijective.of_comp_iff'
    (eqToIso (colourPullback_obj_of_comp rfl N).symm).homFromEquiv.bijective _).1
      (Eq.mp (congrArg Function.Bijective (funext fun φ => ?_)) (hc N))
  have h' := Functor.congr_hom (colourPullback_comp (rfl : u ≫ p = _)) φ
  simp [← h, restrictImage, h']

variable {A L T V W : Prestack k} {q : V ⟶ T} {K : sheafColours (prod L V)} {f : W ⟶ V}
  {M : sheafColours W}

/-- **The torus step keeps universal arrows.** -/
theorem isUniversalArrowTo_torusStep (hA : IsPerfectArtinStack A) (hL : IsPerfectArtinStack L)
    (K' : sheafColours (prod L V)) [ExactPairing K' K]
    {Φ : sheafColours (prod L T) ⥤ sheafColours V} [Φ.IsEquivalence]
    (hΦ : HasTransform (prod.map (𝟙 L) q) (prod.snd L V) K Φ)
    (hf : IsUniversallyLeftAdjointable (f ≫ q)) {R : sheafColours (prod A W)}
    {a : (colourPullback (prod.snd A W)).obj M ⟶ R} (ha : IsDirectImage _ a)
    {G : sheafColours (prod A (prod L T))}
    {w : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj R ⟶
      (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj ((kernelTensorOver q K A).obj G)}
    (hw : (kernelTensorOver q K A ⋙
      colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).IsUniversalArrowTo w)
    {P : sheafColours V} {ε : (colourPullback (prod.snd A (prod L V) ≫ prod.snd L V)).obj P ⟶
      (kernelTensorOver q K A).obj G} (hε : IsDirectImage _ ε) :
    ∃ t : M ⟶ (colourPullback f).obj P, (colourPullback f).IsUniversalArrowTo t ∧
      (colourPullback (prod.snd A (prod L W) ≫ prod.snd L W)).map t ≫
          MainEquivalence.pullImage (map_map_snd_snd f) ε =
        restrictImage (u := prod.map (𝟙 A) (prod.snd L W)) (p := prod.snd A W)
          (p' := prod.snd A (prod L W) ≫ prod.snd L W) (prod.map_snd _ _) a ≫ w := by
  obtain ⟨G₀, b, hb⟩ := exists_isDirectImage hA (prod L T) G
  have hβ : IsDirectImage (prod.snd A (prod L V)) (kernelImage q K b) :=
    Functor.bijective_map_comp_whiskerRight _ (hb.pullImage hA (prod.map (𝟙 L) q)) K' K
  obtain ⟨ε₁, hε₁, rfl⟩ := hβ.exists_of_comp hε
  obtain ⟨v, hv⟩ := (hβ.pullImage hA (prod.map (𝟙 L) f) _).2
    (MainEquivalence.pullImage (prod.map_snd (𝟙 A) (prod.snd L W)) a ≫ w)
  obtain ⟨t, ht⟩ := (hε₁.pullImage hL f M).2 v
  refine ⟨t, hΦ.isUniversalArrowTo hL (isUniversalArrowTo_kernelTensor hA K' hf hw ha hb hv) hε₁
    ht, ?_⟩
  refine (map_comp_pullImage (prod.map_snd (𝟙 A) (prod.map (𝟙 L) f)) (prod.map_snd (𝟙 L) f)
    (map_map_snd_snd f) ε₁ (kernelImage q K b) t).trans
      ((congrArg (fun c => restrictImage rfl c ≫ MainEquivalence.pullImage _ _) ht).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hv).trans ?_)
  rw [MainEquivalence.pullImage, restrictImage, ← Category.assoc, ← Category.assoc, eqToHom_trans]

end SatakeTheory.MainEquivalence

end
