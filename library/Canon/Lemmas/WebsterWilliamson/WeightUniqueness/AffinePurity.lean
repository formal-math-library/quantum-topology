import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.GeneralDuality
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.GenericDuality
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothDual

/-!
# The dual of a sheaf near a general point of a closed subscheme

Near a general point of a closed subscheme of a smooth affine scheme, the dual of a sheaf with
support in it has stalks in one degree only, and they are dual to those of the sheaf.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_hasDualStalks_affineStack`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k]

/-- Let the complement of `U` be on `V` the zeros of some functions. On `V`, the restriction of a
constant sheaf to this complement is the constant sheaf on the zeros. -/
theorem nonempty_openRestriction_cokernel_iso {S : QuotientStack k} {F : Type} [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U V : OpenPart S}
    {Z : Set (SemiInvariant S)} (h : ∀ p : Chart S F, p.point ∈ V.1 p.ring →
      (p.point ∈ U.1 p.ring ↔ p.locusIdeal Z = ⊤)) (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M) :
    Nonempty ((openRestriction F R V).obj (locallyConstantSheaf F M θ Z) ≅
      (openRestriction F R V).obj ((cokernel (Charts.extensionByZeroAdjunction F R U).counit).obj
        (locallyConstantSheaf F M θ ∅))) := by
  let Z' := (fun c : SemiInvariant S ↦ c.pullback V.inclusion) '' Z
  have hZ (p : Chart (Weil.openSubstack V) F) :
      V.inclusion.onPoints p.point ∈ U.1 p.ring ↔ p.locusIdeal Z' = ⊤ := by
    refine (h ((chartMap V.isSmooth_inclusion).obj p) p.point.2).trans ?_
    rw [Chart.locusIdeal, Chart.locusIdeal, Set.image_image]
    rfl
  obtain ⟨e⟩ := nonempty_inverseImage_closedPartObj_iso (F := F) V.isSmooth_inclusion M θ hZ
  obtain ⟨e', -⟩ := (isOpenQuotient_cokernel_π U (locallyConstantSheaf F M θ ∅)).exists_iso
    (isOpenQuotient_toClosedPart (Charts.openSubstack_of_hom F U) (locallyConstantSheaf F M θ ∅))
  let r := locallyConstantPullback V.isSmooth_inclusion (F := F) (Z := Z) (Z' := Z')
    (fun c hc ↦ ⟨c, hc, rfl⟩) M θ
  have : IsIso r := isIso_locallyConstantPullback _ _ _ subset_rfl
  exact ⟨(openRestrictionIso F R V).app _ ≪≫ asIso r ≪≫ e.symm ≪≫
    (inverseImage V.isSmooth_inclusion R).mapIso e'.symm ≪≫ (openRestrictionIso F R V).symm.app _⟩

/-- **Generic purity** on a smooth affine scheme. Near the general points of a closed subscheme, the
dual of a uniform sheaf without stalks outside it has stalks in one degree only, and they are dual
to those of the sheaf. -/
theorem exists_hasDualStalks_affineStack (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
    [FiniteDimensional ℚ_[ℓ] E] {B : Type} [CommRing B] [Algebra k B] [Algebra.Smooth k B]
    {U : OpenPart (affineStack k B)} (hU : U.1 ≠ ⊤) : ∃ r : ℕ, HasDualStalks F E U r := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hB (A : Type) [CommRing A] [Algebra k A] (y : (affineStack k B).Points A) :
      ∃! f : B →ₐ[k] A, mapPoint (S := affineStack k B) f (AlgHom.id k B) = y :=
    (RefinedNotions.bijective_mapPoint_id A).existsUnique y
  obtain ⟨V₀, hV₀⟩ := exists_openPart_eq_top (affineStack k B)
  obtain ⟨V, r, c, -, hVU, hV, hc⟩ := RefinedNotions.exists_smoothCoordinates
    (fun A _ _ ↦ RefinedNotions.bijective_mapPoint_id A) F fun h ↦ hU (top_le_iff.1 (hV₀ ▸ h))
  obtain ⟨q, hq⟩ : ∃ q : (IntegerRing E)ˣ, (q : IntegerRing E) = Nat.card k :=
    ⟨Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom (isUnit_natCard k ℓ).unit, by simp⟩
  let Y := locallyConstantSheaf (S := affineStack k B) F (adicQuotients ℓ (IntegerRing E))
    (scalarAut _ (q ^ r)) ∅
  let adj := Charts.extensionByZeroAdjunction F (IntegerRing E) U
  have := (Charts.restrictionAdjunction F (IntegerRing E) U).leftAdjoint_preservesColimits
  obtain ⟨K, -, ⟨i⟩⟩ := exists_extension_false_iso F V (IntegerRing E)
  obtain ⟨e⟩ := RefinedNotions.nonempty_extension_closedPart_constant_iso (ℓ := ℓ) hV hc hq 0
  rw [zero_sub] at e
  obtain ⟨e'⟩ := nonempty_openRestriction_cokernel_iso (F := F) (U := U) (Z := Set.range c)
    (fun p hp ↦ (hV _ _ hp).trans (by rw [Chart.locusIdeal, ← Set.range_comp]; rfl))
      (adicQuotients ℓ (IntegerRing E)) (scalarAut _ (q ^ r))
  refine ⟨r, hasDualStalks (fun _ _ _ ↦ hB _) (.of_existsUnique (fun _ _ _ ↦ hB _)
    fun _ _ _ _ _ _ ↦ ⟨1, Subsingleton.elim _ _⟩) hVU hq (kernel_cokernel_counit adj Y) ?_
      fun P hP n f ↦ ?_⟩
  · exact ⟨(Charts.closedPart F _ U true ⋙ Charts.extension F _ V false).mapIso
      ((shiftFunctorZero _ ℤ).symm.app _) ≪≫ e ≪≫ i.app _ ≪≫ K.mapIso (shiftSingleIso _ _ _ ≪≫
        (shiftFunctor _ _).mapIso ((Plus.singleFunctor _ 0).mapIso e') ≪≫
          (shiftSingleIso _ _ _).symm) ≪≫ i.symm.app _⟩
  · obtain ⟨i⟩ := nonempty_systemStalk_cokernel_iso hP f Y
    obtain ⟨j⟩ := nonempty_systemStalk_locallyConstantSheaf_iso (Z := ∅) (P := P) (scalarAut
      (adicQuotients ℓ (IntegerRing E)) (q ^ r)) (fun _ hc ↦ hc.elim) f
    rw [← map_pow, ← pow_mul] at j
    exact ⟨i.symm ≪≫ j⟩

end FurtherNotions.WebsterWilliamson
