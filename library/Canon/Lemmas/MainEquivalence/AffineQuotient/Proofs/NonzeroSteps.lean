import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations
import Canon.Lemmas.SatakeTheory.Existence.Values.Purity.SupportedGenerators

/-!
# Products with a vector of an irreducible representation

Let `E` be the sheaf of an irreducible representation of a reductive group on the classifying stack,
and let `κ` be a section of its image under a monoidal functor, not zero.  A product `E ⊗ F ⟶ K` of
sheaves of representations that is not zero does not kill `κ`, because its mate `E ⟶ K ⊗ F^*` is
split.

## Main results

* `MainEquivalence.isSplitMono_of_simple`: maps out of the sheaf of an irreducible representation.
* `MainEquivalence.comp_product_ne_zero`: products with a vector.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Opposite SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack InfinityCat.Operators LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor

namespace MainEquivalence

/-- If a vector is killed by a product, it is killed by the mate of the product. -/
theorem comp_map_tensorRightHomEquiv_eq_zero {C D : Type*} [Category* C] [MonoidalCategory C]
    [Category* D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D] (G : C ⥤ D)
    [G.Monoidal] {E F F' K : C} [ExactPairing F F'] {m : E ⊗ F ⟶ K} {κ : 𝟙_ D ⟶ G.obj E}
    (h : κ ▷ G.obj F ≫ μ G E F ≫ G.map m = 0) :
    κ ≫ G.map (tensorRightHomEquiv E F F' K m) = 0 := by
  let c : 𝟙_ D ⟶ G.obj F ⊗ G.obj F' := ε G ≫ G.map (η_ F F') ≫ δ G F F'
  have h₁ : G.map (tensorRightHomEquiv E F F' K m) = (ρ_ _).inv ≫ G.obj E ◁ c ≫ (α_ _ _ _).inv ≫
      (μ G E F ≫ G.map m) ▷ G.obj F' ≫ μ G K F' := by
    simp [tensorRightHomEquiv, c]
  rw [h₁, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h,
    MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero,
    Limits.comp_zero]

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours

/-- **Maps out of the sheaf of an irreducible representation** of a reductive group, to the sheaf of
a representation, are split or zero. -/
theorem isSplitMono_of_simple (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
    {V W : FDComod.{u, u} k H} [Simple V] {E F : ColoursQCoh hm Z}
    (hE : IsRepresentationClass η (degreeZero V) (toSkeleton E))
    (hF : IsRepresentationClass η (degreeZero W) (toSkeleton F)) {f : E ⟶ F} (hf : f ≠ 0) :
    IsSplitMono f := by
  obtain ⟨Ψ, h₁, h₂, hexact, hcop, hclass⟩ := exists_representationColours (hm := hm) hη
  obtain ⟨e⟩ := hclass V.toComod E hE
  obtain ⟨e'⟩ := hclass W.toComod F hF
  obtain ⟨g, hg⟩ := Ψ.map_surjective (e.hom ≫ f ≫ e'.inv)
  let g' : V ⟶ W := FDComod.ofHom g.1 g.2
  have hg' : g' ≠ 0 := fun h => hf (by
    have h₀ : g = 0 := Comod.hom_ext (congrArg FDComod.Hom.toLinearMap h)
    have : Ψ.Additive := additive_of_preservesCoproducts.{u}
    rw [h₀, Ψ.map_zero] at hg
    simpa using congr(e.inv ≫ $hg ≫ e'.hom).symm)
  have := mono_of_nonzero_from_simple hg'
  have : Mono g := (Comod.forget k H).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).2 (FDComod.injective_of_mono g'))
  have := injective_comod hH V.toComod
  have h₃ : Ψ.map g ≫ Ψ.map (Injective.factorThru (𝟙 _) g) = 𝟙 _ := by
    rw [← Ψ.map_comp, Injective.comp_factorThru, Ψ.map_id]
  refine ⟨⟨e'.inv ≫ Ψ.map (Injective.factorThru (𝟙 _) g) ≫ e.hom, ?_⟩⟩
  rw [hg, Category.assoc, Category.assoc] at h₃
  simpa using congr(e.inv ≫ $h₃ ≫ e.hom)

/-- **A vector followed by a product is not zero** if neither is. -/
theorem comp_product_ne_zero (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
    {V U W : FDComod.{u, u} k H} [Simple V] {E F K : ColoursQCoh hm Z}
    (hE : IsRepresentationClass η (degreeZero V) (toSkeleton E))
    (hF : IsRepresentationClass η (degreeZero U) (toSkeleton F))
    (hK : IsRepresentationClass η (degreeZero W) (toSkeleton K)) {p : E ⊗ F ⟶ K} (hp : p ≠ 0)
    {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]
    (G : ColoursQCoh hm Z ⥤ D) [G.Monoidal] {κ : 𝟙_ D ⟶ G.obj E} (hκ : κ ≠ 0) :
    κ ▷ _ ≫ μ G E F ≫ G.map p ≠ 0 := by
  intro h
  obtain ⟨c, hc, -, hmul⟩ := exists_isRepresentationClass hη
  obtain ⟨U', -, hU⟩ := exists_exactPairing_of_isRepresentationClass hη U
  obtain ⟨F', hF'⟩ : ∃ F' : ColoursQCoh hm Z, toSkeleton F' = c (degreeZero U') :=
    Quotient.exists_rep _
  obtain ⟨_⟩ := hU (x := F) (x' := F') hF (hF' ▸ hc _)
  have hK' : IsRepresentationClass η (degreeZero (W ⊗ U')) (toSkeleton (K ⊗ F')) := by
    rw [Skeleton.toSkeleton_tensorObj, hF', hK.unique hη (hc _), ← hmul _ _ (degreeZero (W ⊗ U'))
      (nonempty_tensorPoint_iso rfl rfl rfl (LinearEquiv.refl k _) fun x y => rfl)]
    exact hc _
  have := isSplitMono_of_simple hH hη hE hK' (f := tensorRightHomEquiv E F F' K p) fun h₀ => hp (by
    rw [← (tensorRightHomEquiv E F F' K).symm_apply_apply p, h₀]
    simp [tensorRightHomEquiv])
  refine hκ ((cancel_mono (G.map (tensorRightHomEquiv E F F' K p))).1 ?_)
  rw [comp_map_tensorRightHomEquiv_eq_zero _ h, Limits.zero_comp]

end MainEquivalence

end
