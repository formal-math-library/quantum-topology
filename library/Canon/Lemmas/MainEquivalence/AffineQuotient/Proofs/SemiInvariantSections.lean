import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ChangeOfGroup
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.CoordinateSection
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeDegrees
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StratumProducts

/-!
# Semi-invariant functions as sections of lines

An affine group acts on an affine scheme, and `χ` is a character of it.  A function that the group
multiplies by `χ` is an equivariant map to the line, so it gives a map of the quotient stack to that
of the line by the multiplicative group.  The inverse image of the coordinate is a section of the
line of `χ` that splits where the function is a unit.

## Main results

* `MainEquivalence.isSplitMono_toBase_iff`: splitting at a point and at its image.
* `MainEquivalence.IsAffineQuotient.exists_section_of_semiInvariant`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack HopfAlgebra LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence
  Functor.LaxMonoidal
open scoped TensorProduct

namespace MainEquivalence

/-- Being a split monomorphism does not change by isomorphisms behind. -/
theorem isSplitMono_comp_isIso_iff {C : Type*} [Category* C] {A B D : C} {f : A ⟶ B} {i : B ⟶ D}
    [IsIso i] : IsSplitMono (f ≫ i) ↔ IsSplitMono f :=
  ⟨fun _ => ⟨⟨i ≫ retraction (f ≫ i), (Category.assoc _ _ _).symm.trans (IsSplitMono.id _)⟩⟩,
    fun _ => inferInstance⟩

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {B Z : Prestack k}

/-- **A map of sheaves splits at the image of a point** if and only if its inverse image splits at
the point. -/
theorem isSplitMono_toBase_iff (s : Z ⟶ B) (z : Z.points _⦋0⦌) {K E : ColoursQCoh hm B}
    (κ : K ⟶ E) : IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map
      ((pullbackColourMap hm s).map κ)) ↔ IsSplitMono ((pullbackColourMap hm
        (pointSlice.toBase B ((Hom.points s).app _ z))).map κ) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨j₀, hj₀, hx⟩ := (pointSlice.leftFibrations_points B ((Hom.points s).app _ z))
    |>.exists_map_of_isStronglyInitial (Hom.points (pointSlice.toBase Z z ≫ s))
    (HomInitial.isStronglyInitial_identity z) (pointSlice.identityPoint B _)
    ((pointSlice.toBase_identityPoint B _).trans
      (congrArg ((Hom.points s).app _) (pointSlice.toBase_identityPoint Z z)).symm)
  have hj₁ : j₀ ≫ (pointSlice B _).proj = (pointSlice Z z).proj := by
    rw [← Hom.points_proj (pointSlice.toBase B _), ← Category.assoc, hj₀, Hom.points_proj]
  let j : pointSlice Z z ⟶ pointSlice B _ := ObjectProperty.homMk (Over.homMk j₀ hj₁)
  have hj : j ≫ pointSlice.toBase B _ = pointSlice.toBase Z z ≫ s :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hj₀)
  have := isEquivalence_pullbackColourMap hm j
    (leftFibrations.isEquivalence_of_isStronglyInitial (pointSlice Z z).property
      (pointSlice B _).property j₀ hj₁ (HomInitial.isStronglyInitial_identity z)
        (hx ▸ HomInitial.isStronglyInitial_identity _))
  let i : pullbackColourMap hm s ⋙ pullbackColourMap hm (pointSlice.toBase Z z) ≅
      pullbackColourMap hm (pointSlice.toBase B _) ⋙ pullbackColourMap hm j :=
    eqToIso ((pullbackColourMap_comp hm rfl).trans (pullbackColourMap_comp hm hj).symm)
  exact ⟨fun _ => Tori.isSplitMono_of_conj i κ, fun _ => Tori.isSplitMono_conj i κ⟩

variable {H R : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {η : classifyingPoints k H ⟶ B.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ B}

/-- **Semi-invariant functions are sections of lines** on the quotient. -/
theorem IsAffineQuotient.exists_section_of_semiInvariant [IsAlgClosed k]
    (hη : IsClassifyingStack k H η) (h : IsAffineQuotient η c ζ f) {χ : H}
    (hχ : IsGroupLikeElem k χ) {r : R} (hr : c.coact r = χ ⊗ₜ r) {O : ColoursQCoh hm B}
    (hO : IsRepresentationClass η (degreeZero (characterComodule χ hχ)) (toSkeleton O)) :
    ∃ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O, ∀ (A : CommAlgCat.{u} k) (τ : R →ₐ[k] A),
      IsSplitMono ((pullbackColourMap hm
        (pointSlice.toBase Z (imagePoint ζ (quotientPoint c A τ)))).map κ) ↔ IsUnit (τ r) := by
  obtain ⟨W, η₀, hη₀⟩ := exists_isUniversalMapTo_isDerivedStack
    (classifyingPoints k (AddMonoidAlgebra k ℤ))
  let B₀ : Prestack k := ⟨W, hη₀.1⟩
  have hη₀ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) (Z := B₀) η₀ := hη₀
  obtain ⟨Z₀, f₀, ζ₀, h₀⟩ := exists_isAffineQuotient hη₀ (lineCoaction k)
  -- the map of quotients
  let π := groupLikeHom (⟨χ, hχ⟩ : GroupLike k H)
  have hπ : π (AddMonoidAlgebra.single 1 1) = χ :=
    (groupLikeHom_single ⟨χ, hχ⟩ 1).trans (congrArg GroupLike.val (zpow_one _))
  obtain ⟨b, hb⟩ := LanglandsTheory.exists_inducedMap hη hη₀ π
  have hρ : c.coact.comp (Polynomial.aeval r) = (Algebra.TensorProduct.map (π : _ →ₐ[k] H)
      (Polynomial.aeval r)).comp (lineCoaction k).coact := Polynomial.algHom_ext (by
    simp only [lineCoaction, AlgHom.comp_apply, Polynomial.aeval_X, hr,
      Algebra.TensorProduct.map_tmul]
    exact congrArg (· ⊗ₜ[k] r) hπ.symm)
  obtain ⟨θ, hθ, e⟩ := h₀.exists_map_along hη₀ h hb hρ
  -- the coordinate
  have hT := AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) (1 : ℤ)
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hη₀
  obtain ⟨O₀, hO₀⟩ : ∃ O₀ : ColoursQCoh hm B₀,
    toSkeleton O₀ = x (degreeZero (characterComodule _ hT)) := Quotient.exists_rep _
  have hO₀' : IsRepresentationClass η₀ (degreeZero (characterComodule _ hT)) (toSkeleton O₀) :=
    hO₀ ▸ hx _
  obtain ⟨κ₀, hκ₀⟩ := h₀.exists_coordinate_section hη₀ hO₀'
  obtain ⟨i⟩ : Nonempty ((pullbackColourMap hm b).obj O₀ ≅ O) := by
    rw [← CategoryTheory.toSkeleton_eq_toSkeleton_iff, RK1.toSkeleton_pullbackColourMap]
    have h₁ {g : H} (hg : IsGroupLikeElem k g) (e : π (AddMonoidAlgebra.single 1 1) = g) :
        (degreeZero (characterComodule _ hT)).restrict π = degreeZero (characterComodule g hg) := by
      subst e
      rfl
    exact (h₁ hχ hπ ▸ hO₀'.pullbackClass hb).unique hη hO
  let ω : pullbackColourMap hm f₀ ⋙ pullbackColourMap hm θ ≅
      pullbackColourMap hm b ⋙ pullbackColourMap hm f :=
    eqToIso ((pullbackColourMap_comp hm hθ).trans (pullbackColourMap_comp hm rfl).symm)
  let j := ω.app O₀ ≪≫ (pullbackColourMap hm f).mapIso i
  refine ⟨ε (pullbackColourMap hm θ) ≫ (pullbackColourMap hm θ).map κ₀ ≫ j.hom, fun A τ => ?_⟩
  rw [Functor.map_comp, isSplitMono_isIso_comp_iff, Functor.map_comp, isSplitMono_comp_isIso_iff,
    isSplitMono_toBase_iff]
  obtain ⟨J, hJ, hJs, -⟩ := exists_pointIdeals_of_section
    (toSkeleton_pullbackColourMap hm f₀ O₀ ▸ pullbackClass_mem_bundleClasses f₀
      (mem_bundleClasses_of_isRepresentationClass hη₀ hO₀')) κ₀
  have hmove {z z' : Z₀.points _⦋0⦌} (d : SSet.Edge z z') (hz : J z = ⊤) : J z' = ⊤ := by
    rw [← hJ d, hz, Ideal.map_top]
  obtain ⟨d, -⟩ := e.areNaturallyEquivalent.exists_edge (nerveEquiv.symm (quotientPoint c A τ))
  obtain ⟨d', -⟩ := e.areNaturallyEquivalent.symm.exists_edge
    (nerveEquiv.symm (quotientPoint c A τ))
  have h₁ : (nerveMap (quotientMapAlong hρ).toFunctor ≫ ζ₀.left).app (op ⦋0⦌)
      (nerveEquiv.symm (quotientPoint c A τ)) =
        imagePoint ζ₀ (quotientPoint (lineCoaction k) A (τ.comp (Polynomial.aeval r))) :=
    congrArg (ζ₀.left.app _) (ComposableArrows.ext₀ rfl)
  have h₂ := hκ₀ A (τ.comp (Polynomial.aeval r))
  rw [AlgHom.comp_apply, Polynomial.aeval_X] at h₂
  rw [← h₂, ← hJs, ← hJs]
  exact ⟨fun h₃ => hmove (d'.ofEq rfl h₁) h₃, fun h₃ => hmove (d.ofEq h₁ rfl) h₃⟩

end MainEquivalence

end
