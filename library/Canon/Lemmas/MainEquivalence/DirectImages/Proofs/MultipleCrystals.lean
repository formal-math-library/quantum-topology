import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ActionMultiples
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.CovectorSupport
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.SchemeImages

/-!
# Multiples of a crystal on a product

Let a crystal on `C × Z` be zero off a closed part `V × Z` and there the inverse image of a crystal
`E` on `T × Z` along a map `V ⟶ T`, multiplied with a crystal on `V`.

## Main results

* `SatakeTheory.MainEquivalence.IsMultipleOn.isMultipleBy`: inverse images.
* `SatakeTheory.MainEquivalence.IsMultipleOn.vanishesOff_fst`: the support lies over that of `E`.
* `SatakeTheory.MainEquivalence.IsMultipleOn.range_subset`: so do the covectors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  MonoidalCategory CartesianMonoidalCategory LanglandsTheory LanglandsSpectral
open DerivedGeometry.Prestack
open SatakeTheory.CoarseFunctor.Joint Opposite Simplicial

namespace SatakeTheory.MainEquivalence

/-- Images of multiples under a monoidal functor, in the images of other categories. -/
theorem IsMultipleBy.map_of_iso {𝒱 𝒱' 𝒟 𝒟' ℰ ℰ' 𝒞 𝒞' ι : Type*} [Category* 𝒱] [Category* 𝒱']
    [Category* 𝒟] [Category* 𝒟'] [Category* ℰ] [Category* ℰ'] [Category* 𝒞] [Category* 𝒞']
    [MonoidalCategory 𝒟] [MonoidalCategory 𝒟'] {Φ : 𝒱 ⥤ 𝒟} {Φ' : 𝒱' ⥤ 𝒟'} {Θ : 𝒱 ⥤ 𝒱'}
    {Ψ : 𝒟 ⥤ 𝒟'} [Ψ.Monoidal] {T : ℰ ⥤ 𝒟} {T' : ℰ' ⥤ 𝒟'} {S : 𝒞 ⥤ ℰ} {S' : 𝒞 ⥤ ℰ'}
    {R : 𝒞' ⥤ ℰ} {R' : 𝒞' ⥤ ℰ'} {G : 𝒞} {E : 𝒞'} {δ : ι → (G ⟶ G)} {γ : ι → (E ⟶ E)}
    (h : IsMultipleBy Φ (fun r => T.map (S.map (δ r))) (fun r => T.map (R.map (γ r))))
    (e : Φ ⋙ Ψ ≅ Θ ⋙ Φ') (i : S ⋙ T ⋙ Ψ ≅ S' ⋙ T') (j : R ⋙ T ⋙ Ψ ≅ R' ⋙ T') :
    IsMultipleBy Φ' (fun r => T'.map (S'.map (δ r))) (fun r => T'.map (R'.map (γ r))) :=
  ((h.map Ψ e).of_iso_left (i.symm.app G) fun r => i.inv.naturality (δ r)).of_iso_right (j.app E)
    fun r => j.hom.naturality (γ r)

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images along a composite, in the monoidal categories. -/
def inverseColoursIso {S S' S'' : Over (Spec (CommRingCat.of k))} {g : S ⟶ S'} {f : S' ⟶ S''}
    {h : S ⟶ S''} (w : g ≫ f = h) :
    schemeInverse f ⋙ toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map g) ≅
      schemeInverse h ⋙ toSheafColours _ :=
  Functor.isoWhiskerLeft (schemeInverse f) (coloursPull ((schemeDeRham k).map g)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso (by
      rw [← w, schemeInverse_comp]
      exact congrArg (fun φ => schemeInverse f ⋙ CoarseFunctor.hoPull φ) rfl)) _

/-- **The support of a crystal** without values off an immersed piece is that of its restriction to
the piece. -/
theorem vanishesOff_image {X Y : Over (Spec (CommRingCat.of k))} (i : Y ⟶ X) [IsImmersion i.left]
    {U : Set Y.left} {K : qcohHo.obj (op ((schemeDeRham k).obj X))}
    (hK : vanishesOff X (Set.range i.left) K)
    (hU : vanishesOff Y U ((schemeInverse i).obj K)) : vanishesOff X (i.left '' U) K := by
  rw [schemeInverse_eq] at hU
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1})) = K :=
    SSet.Truncated.HomotopyCategory.mk_surjective K
  refine (vanishesOff_hoObj_iff F).2 fun R p hp hR hT n => ?_
  by_cases h : ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt
    (X := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)) p) ⊆
      (Set.range i.left)ᶜ
  · exact (vanishesOff_hoObj_iff F).1 hK R p hp hR h n
  obtain ⟨x, hx, hxi⟩ := Set.not_subset.1 h
  obtain ⟨z, rfl⟩ := exists_dgPoint_over_of_mem_range i hR hp hx (not_not.1 hxi)
  exact valueTuple_pullback ((schemeDeRham k).map i) F z ▸
    (vanishesOff_hoObj_iff ((underlyingPullback ((schemeDeRham k).map i)).app _ F)).1 hU R z
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra _)
        (op ⦋0⦌)) z).symm.trans hp) hR (fun y hy hyU =>
          hT ((pointRange_classicalPointAt_dgPointsMap i z).ge ⟨y, hy, rfl⟩) ⟨y, hyU, rfl⟩) n

variable {A : Type u} [CommRing A] [Algebra k A] {T Z C V : Over (Spec (CommRingCat.of k))}
  {E : SchemeCrystals (T ⊗ Z)} {G : SchemeCrystals (C ⊗ Z)} {i : V ⟶ C} {a : V ⟶ T}
  {γ : A →ₐ[k] End E} {δ : A →ₐ[k] End G}

/-- **Multiples of crystals restrict** to multiples. -/
theorem IsMultipleOn.isMultipleBy (h : IsMultipleOn i a γ δ)
    {Y V' : Over (Spec (CommRingCat.of k))} {g : Y ⟶ V ⊗ Z} {p : Y ⟶ V'} {b : V' ⟶ V}
    (w : g ≫ fst V Z = p ≫ b) {f : Y ⟶ C ⊗ Z} (hf : g ≫ i ▷ Z = f) {f' : Y ⟶ T ⊗ Z}
    (hf' : g ≫ a ▷ Z = f') :
    IsMultipleBy (colourPullback ((schemeDeRham k).map p))
      (fun r => (toSheafColours _).map ((schemeInverse f).map (δ r)))
      (fun r => (toSheafColours _).map ((schemeInverse f').map (γ r))) := by
  obtain ⟨e, -, -⟩ := exists_colourPullback_square (φ := (schemeDeRham k).map g)
    (ψ := (schemeDeRham k).map (fst V Z)) (φ' := (schemeDeRham k).map p)
    (ψ' := (schemeDeRham k).map b) (by rw [← Functor.map_comp, w, Functor.map_comp])
  exact IsMultipleBy.map_of_iso h e (inverseColoursIso hf) (inverseColoursIso hf')

/-- **The support of a multiple** lies over that of the crystal. -/
theorem IsMultipleOn.vanishesOff_fst (h : IsMultipleOn i a γ δ) [IsImmersion i.left]
    (hG : vanishesOff (C ⊗ Z) (Set.range (i ▷ Z).left) G) {S : Set T.left}
    (hE : vanishesOff (T ⊗ Z) ((fst T Z).left ⁻¹' S) E) :
    vanishesOff (C ⊗ Z) ((fst C Z).left ⁻¹' (i.left '' (a.left ⁻¹' S))) G := by
  obtain ⟨N, e, -⟩ := h
  have hi : IsImmersion (i ▷ Z).left := MorphismProperty.of_isPullback
    (isPullback_fst_whiskerRight i Z) ‹_›
  have h₁ := vanishesOff_of_sheafClass_eq_mul (F := ((schemeInverse (i ▷ Z)).obj G).as.as)
    (M := ((schemeInverse (a ▷ Z)).obj E).as.as) ((CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
      ⟨e⟩).trans (Skeleton.toSkeleton_tensorObj _ _)) (vanishesOff_inverseImage (a ▷ Z) hE)
  have h₂ := vanishesOff_image (i ▷ Z) hG h₁
  refine fun R p hp hR hT => h₂ R p hp hR (hT.trans (Set.compl_subset_compl.2 ?_))
  rintro _ ⟨w, hw, rfl⟩
  have h₃ (Y : Over (Spec (CommRingCat.of k))) (b : V ⟶ Y) :
      (fst Y Z).left ((b ▷ Z).left w) = b.left ((fst V Z).left w) :=
    congrArg (fun f : V ⊗ Z ⟶ Y => f.left w) (whiskerRight_fst b Z)
  exact ⟨(fst V Z).left w, (congrArg (· ∈ S) (h₃ T a)).mp hw, (h₃ C i).symm⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [IsNoetherianRing A]
  {K : CommAlgCat.{u} k} [IsDomain K] {χ : A →ₐ[k] K}
  {z : ((Scheme.schemePoints (.of k)).obj Z).obj K} {θ : FunctorCovector z}

/-- **Covectors of a multiple** of a crystal lie over its support. -/
theorem IsMultipleOn.range_subset (h : IsMultipleOn i a γ δ) [IsClosedImmersion i.left]
    [Smooth (C ⊗ Z).hom] [IsSeparated (C ⊗ Z).hom]
    (hG : vanishesOff (C ⊗ Z) (Set.range (i ▷ Z).left) G) {S : Set T.left} (hS : IsClosed S)
    (hE : vanishesOff (T ⊗ Z) ((fst T Z).left ⁻¹' S) E) (hK : IsField K)
    {v : (algSpec (CommRingCat.of k)).obj (op K) ⟶ V ⊗ Z}
    (hv : v ≫ i ▷ Z ∈
      characteristicPoints ((Scheme.schemePoints (.of k)).map (snd C Z)) δ χ θ) :
    Set.range (v ≫ fst V Z ≫ a).left ⊆ S := by
  obtain ⟨_, hv⟩ := hv
  have h₁ := hv.range_subset hK ((i.left.isClosedEmbedding.isClosedMap _
    (hS.preimage a.left.continuous)).preimage (fst C Z).left.continuous) (h.vanishesOff_fst hG hE)
  rintro _ ⟨p, rfl⟩
  obtain ⟨y, hy, hy'⟩ := h₁ ⟨p, rfl⟩
  have h₂ : (fst C Z).left ((v ≫ i ▷ Z).left p) = i.left ((v ≫ fst V Z).left p) :=
    congrArg (fun f : (algSpec (CommRingCat.of k)).obj (op K) ⟶ C => f.left p)
      (show (v ≫ i ▷ Z) ≫ fst C Z = (v ≫ fst V Z) ≫ i by simp)
  obtain rfl := i.left.isClosedEmbedding.injective (hy'.trans h₂)
  exact hy

end SatakeTheory.MainEquivalence

end
