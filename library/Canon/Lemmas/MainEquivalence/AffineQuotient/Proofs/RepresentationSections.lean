import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationUnion
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations

/-!
# Maps of sheaves from maps of representations

The sheaf of a representation on the classifying stack only depends on its isomorphism class, and
products of representations give products of their sheaves.  If a sheaf represents the maps to the
structure sheaf of a stack over the classifying stack, maps from the dual of a representation `V` to
its representation give sections of the sheaf of `V`.

## Main results

* `MainEquivalence.isRepresentationClass_of_iso`
* `MainEquivalence.isRepresentationClass_pullbackClass`
* `MainEquivalence.exists_product_ne_zero`
* `MainEquivalence.exists_section_ne_zero`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- Isomorphic representations have the same sheaves. -/
theorem isRepresentationClass_of_iso [Algebra.FiniteType k H] (hη : IsClassifyingStack k H η)
    {V W : Comod.{u, u, u} k H} (i : V ≅ W) {c : SheafClasses Z}
    (h : IsRepresentationClass η (inDegreeZero V) c) :
    IsRepresentationClass η (inDegreeZero W) c := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Ψ, -, -, -, -, hΨ⟩ := exists_representationColours (hm := hm) hη
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hη
  obtain ⟨E, rfl⟩ : ∃ E : ColoursQCoh hm Z, toSkeleton E = c := Quotient.exists_rep c
  obtain ⟨F, hF⟩ : ∃ F : ColoursQCoh hm Z, toSkeleton F = x (inDegreeZero W) :=
    Quotient.exists_rep _
  obtain ⟨e⟩ := hΨ V E h
  obtain ⟨e'⟩ := hΨ W F (hF ▸ hx _)
  rw [CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨e.symm ≪≫ Ψ.mapIso i ≪≫ e'⟩, hF]
  exact hx _

/-- The inverse image of the sheaf of a representation is the sheaf of its restriction. -/
theorem isRepresentationClass_pullbackClass {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {ηA : classifyingPoints k A ⟶ Y.obj}
    (hA : IsClassifyingStack k A ηA) {π : H →ₐc[k] A} {f : Y ⟶ Z}
    (hf : IsInducedClassifyingMap π ηA η f) {V : FDComod.{u, u} k H} {W : Comod.{u, u, u} k A}
    (i : ComoduleComplex.restrictComod π V.toComod ≅ W) {c : SheafClasses Z}
    (h : IsRepresentationClass η (degreeZero V) c) :
    IsRepresentationClass ηA (inDegreeZero W) (pullbackClass f c) :=
  isRepresentationClass_of_iso hA i (h.pullbackClass hf)

variable [Algebra.FiniteType k H] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap

/-- Products of representations are products of their sheaves. -/
theorem exists_product_ne_zero (hη : IsClassifyingStack k H η) {V U W : FDComod.{u, u} k H}
    {p : V ⊗ U ⟶ W} (hp : p ≠ 0) {E F K : ColoursQCoh hm Z}
    (hE : IsRepresentationClass η (degreeZero V) (toSkeleton E))
    (hF : IsRepresentationClass η (degreeZero U) (toSkeleton F))
    (hK : IsRepresentationClass η (degreeZero W) (toSkeleton K)) : ∃ q : E ⊗ F ⟶ K, q ≠ 0 := by
  obtain ⟨Ψ, h₁, h₂, hexact, hcop, hclass⟩ := exists_representationColours (hm := hm) hη
  have : Ψ.Additive := additive_of_preservesCoproducts.{u}
  obtain ⟨c, hc, -, hmul⟩ := exists_isRepresentationClass hη
  have h : IsRepresentationClass η (degreeZero (V ⊗ U)) (toSkeleton (E ⊗ F)) := by
    rw [Skeleton.toSkeleton_tensorObj, hE.unique hη (hc _), hF.unique hη (hc _),
      ← hmul _ _ (degreeZero (V ⊗ U))
        (nonempty_tensorPoint_iso rfl rfl rfl (LinearEquiv.refl k _) fun x y => rfl)]
    exact hc _
  obtain ⟨e⟩ := hclass (V ⊗ U).toComod _ h
  obtain ⟨e'⟩ := hclass W.toComod K hK
  refine ⟨e.inv ≫ Ψ.map (Comod.ofHom (M := (V ⊗ U).toComod) (N := W.toComod) p.1 p.2) ≫ e'.hom,
    fun h₀ => hp ?_⟩
  have h₃ : Ψ.map (Comod.ofHom (M := (V ⊗ U).toComod) (N := W.toComod) p.1 p.2) = Ψ.map 0 := by
    rw [Ψ.map_zero]
    simpa using congr(e.hom ≫ $h₀ ≫ e'.inv)
  exact FDComod.hom_ext (congrArg Comod.Hom.toLinearMap (Ψ.map_injective h₃))

/-- **Sections from functions.**  Let the sheaf of a representation `Q` represent the maps to the
structure sheaf of `Y`.  A map that is not zero from the dual of `V` to `Q` gives a section of the
sheaf of `V` on `Y`. -/
theorem exists_section_ne_zero (hη : IsClassifyingStack k H η) {f : Y ⟶ Z}
    {Q : Comod.{u, u, u} k H} {F : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hF : IsRepresentationClass η (inDegreeZero Q) (sheafClass F))
    (h : ∃ α : (sheafPullback f).obj (hoObj F) ⟶ Tori.unitSheaf Y,
      ∀ M, Function.Bijective fun φ : M ⟶ hoObj F => (sheafPullback f).map φ ≫ α)
    {V D : FDComod.{u, u} k H} (p : ExactPairing V D) {ψ : D.toComod ⟶ Q} (hψ : ψ ≠ 0)
    {E : ColoursQCoh hm Z} (hE : IsRepresentationClass η (degreeZero V) (toSkeleton E)) :
    ∃ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E, κ ≠ 0 := by
  obtain ⟨D', ⟨p'⟩, hD⟩ := exists_exactPairing_of_isRepresentationClass hη V
  obtain ⟨Ψ, _, _, hexact, hcop, hclass⟩ := exists_representationColours (hm := hm) hη
  have : Ψ.Additive := additive_of_preservesCoproducts.{u}
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hη
  obtain ⟨F', hF'⟩ : ∃ F' : ColoursQCoh hm Z, toSkeleton F' = sheafClass F := Quotient.exists_rep _
  obtain ⟨E', hE'⟩ : ∃ E' : ColoursQCoh hm Z, toSkeleton E' = x (degreeZero D') :=
    Quotient.exists_rep _
  obtain ⟨α, hα⟩ := exists_couniversal_colours f h hF'
  obtain ⟨_⟩ := hD (x := E) (x' := E') hE (hE' ▸ hx _)
  obtain ⟨e⟩ := hclass D'.toComod E' (hE' ▸ hx _)
  obtain ⟨e'⟩ := hclass _ F' (hF' ▸ hF)
  let i : D' ≅ D := rightDualIso p' p
  let i' : D'.toComod ⟶ D.toComod := Comod.ofHom i.hom.1 i.hom.2
  let j' : D.toComod ⟶ D'.toComod := Comod.ofHom i.inv.1 i.inv.2
  have hij : j' ≫ i' = 𝟙 _ := Comod.hom_ext (congrArg FDComod.Hom.toLinearMap i.inv_hom_id)
  let P := pullbackColourMap hm f
  let _ : ExactPairing (P.obj E) (P.obj E') := Functor.Monoidal.mapExactPairing P E E'
  let u : E' ⟶ F' := e.inv ≫ Ψ.map (i' ≫ ψ) ≫ e'.hom
  let κ := tensorLeftHomEquiv (𝟙_ _) (P.obj E) (P.obj E') (𝟙_ _) ((ρ_ _).hom ≫ P.map u ≫ α)
  refine ⟨κ ≫ (ρ_ _).hom, fun hκ => hψ ?_⟩
  have h₁ : κ = 0 := (cancel_mono (ρ_ (P.obj E)).hom).1 (hκ.trans Limits.zero_comp.symm)
  have h₂ : (ρ_ _).hom ≫ P.map u ≫ α = 0 := by
    refine (tensorLeftHomEquiv (𝟙_ _) (P.obj E) (P.obj E') (𝟙_ _)).injective (h₁.trans ?_)
    simp [tensorLeftHomEquiv]
  have h₃ : u = 0 := (hα E').1 (((cancel_epi (ρ_ (P.obj E')).hom).1
    (h₂.trans Limits.comp_zero.symm)).trans (by simp))
  have h₄ : Ψ.map (i' ≫ ψ) = Ψ.map 0 := by
    rw [Ψ.map_zero]
    simpa [u] using congr(e.hom ≫ $h₃ ≫ e'.inv)
  rw [← Category.id_comp ψ, ← hij, Category.assoc, Ψ.map_injective h₄, Limits.comp_zero]

end MainEquivalence

end
