import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.AffineBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearCoordinates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ZeroSection

/-!
# Restriction to a zero section

Restriction to a zero section of an affine bundle does not change the cohomology of inverse images.
An example is the subspace of an affine space where some of the coordinates vanish.

## Main results

* `WebsterWilliamson.bijective_comp_constantFunctor_map`: the extensions of an inverse image by the
  constant sheaf and by its restriction to a zero section.
* `WebsterWilliamson.linearStack.bijective_comp_constantFunctor_map`: the maps from functions on
  the zeros of some coordinates to the constant sheaf and to its restriction to the zeros of others.
-/

universe w

open CategoryTheory Abelian StatementNotions

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack StatementNotions.WebsterWilliamson.Edge

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The restriction of the constant sheaf to a zero section of an affine bundle does not change the
extensions of an inverse image. -/
theorem bijective_comp_constantFunctor_map {S T : QuotientStack k} {φ : Map S T} {ι κ : Type}
    [Finite ι] (hφ : φ.IsAffineBundle ι)
    (hφ' : ∀ (C : Type) [CommRing C] [Algebra k C], Function.Bijective (φ.onGroup C))
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] {c : κ → SemiInvariant S}
    {I : Finset κ} (hI : φ.IsZeroSection (c '' I))
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (b : ℤ) (n : ℕ) :
    Function.Bijective fun x :
      Ext ((inverseImage hφ.isSmooth ℤ_[ℓ]).obj X) ((constantFunctor F ℓ c b).obj ∅) n ↦
        x.comp (Ext.mk₀ ((constantFunctor F ℓ c b).map (homOfLE I.empty_subset))) (add_zero n) := by
  have := HasExt.standard (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
  obtain ⟨J⟩ := EtaleCohomology.exists_unitsResolution k
  have h (I : Finset κ) (d) (hd : d ∈ (∅ : Set (SemiInvariant T))) : d.pullback φ ∈ c '' I :=
    hd.elim
  let U := inverseImage (F := F) hφ.isSmooth ℤ_[ℓ]
  let L := constantSheaf F ℓ (∅ : Set (SemiInvariant T)) b
  let r : U.obj L ⟶ (constantFunctor F ℓ c b).obj ∅ :=
    locallyConstantPullback hφ.isSmooth (h ∅) _ _
  have : IsIso r := isIso_locallyConstantPullback _ _ _ (by simp)
  have h₁ : Function.Bijective ((Ext.mk₀ r).postcomp (U.obj X) (add_zero n)) :=
    Function.bijective_iff_has_inverse.2 ⟨(Ext.mk₀ (inv r)).postcomp (U.obj X) (add_zero n),
      fun x ↦ by simp, fun x ↦ by simp⟩
  have h₃ : Function.Bijective (U.mapExtAddHom X L n) :=
    bijective_mapExtAddHom_constantSheaf hφ X ∅ b n
  let r' : U.obj L ⟶ (constantFunctor F ℓ c b).obj I :=
    locallyConstantPullback hφ.isSmooth (h I) _ _
  have hr : r ≫ (constantFunctor F ℓ c b).map (homOfLE I.empty_subset) = r' := rfl
  have h₂ : Function.Bijective fun x : Ext X L n ↦
      (x.mapExactFunctor U).comp (Ext.mk₀ r') (add_zero n) := by
    have hq := hφ.bijective_locusUnit (F := F) hφ' hI (h I)
    refine bijective_mapExactFunctor_comp (adjointSectionsAdjunction ℤ_[ℓ] (hφ.adjunction F))
      isSeparating_freeYoneda (isIso_homEquiv_locallyConstantPullback _ _ (fun _ ↦ rfl) hq) ?_ X n
    refine isPushAcyclic_constantSheaf (adj := hφ.adjunction F) (h := h I) (J := J) b (fun q ↦ ?_)
      (fun q ↦ rfl) fun q ↦
        EtaleCohomology.FlasqueComplex.isTorsionEquiv_algEquiv (.ofBijective _ (hq q))
    rw [hφ.counit_adjunction]
    rfl
  refine (Function.Bijective.of_comp_iff _ (h₁.comp h₃)).1 ?_
  convert h₂ using 2 with x
  simp [← hr]

namespace linearStack

variable {ι κ N : Type} [Fintype κ] (χ : ι → κ → ℤ) (f : N → ι)

theorem isZeroSection_restrict (k : Type) [CommRing k] (I : Set N) :
    (restrict χ k (· ∉ f '' I)).IsZeroSection ((fun i ↦ coordinate χ ∅ k (f i)) '' I) := by
  classical
  intro A _ _ y
  let y' : openPoints (∅ : Set (Finset {i // i ∉ f '' I})) A := y
  let x : openPoints (∅ : Set (Finset ι)) A :=
    ⟨fun i ↦ if h : i ∉ f '' I then y'.1 ⟨i, h⟩ else 0, fun _ h ↦ h.elim⟩
  refine ⟨x, ⟨Subtype.ext (funext fun i ↦ dif_pos i.2), ?_⟩, fun x' ⟨h, h'⟩ ↦
    Subtype.ext (funext fun i ↦ ?_)⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact dif_neg fun h ↦ h ⟨i, hi, rfl⟩
  · by_cases hi : i ∈ f '' I
    · refine Eq.trans ?_ (dif_neg fun h ↦ h hi).symm
      obtain ⟨i, hi, rfl⟩ := hi
      exact h' _ ⟨i, hi, rfl⟩
    · have h₁ : x.1 i = y'.1 ⟨i, hi⟩ := dif_pos hi
      exact (congrFun (congrArg Subtype.val h) ⟨i, hi⟩).trans h₁.symm

/-- The restriction of the constant sheaf to the zeros of some coordinates does not change the maps
from functions on the zeros of other coordinates. -/
theorem bijective_comp_constantFunctor_map
    [HasDerivedCategory.{w} (Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))]
    {J : Finset ι} {I : Finset N} (h : ∀ i ∈ I, f i ∉ J) (b a : ℤ) :
    let P := regularFunctor F ℓ (coordinate χ ∅ k) ⋙ DerivedCategory.singleFunctor _ 0
    let L := constantFunctor F ℓ (fun i ↦ coordinate χ ∅ k (f i)) b ⋙
      DerivedCategory.singleFunctor _ 0
    Function.Bijective fun x : ShiftedHom (P.obj J) (L.obj ∅) a ↦
      (x ≫ (L.map (homOfLE I.empty_subset))⟦a⟧' : ShiftedHom (P.obj J) (L.obj I) a) := by
  have := hasExt_of_hasDerivedCategory
    (Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))
  refine bijective_comp_singleFunctor_map (fun n ↦ ?_) a
  let p (i : ι) : Prop := i ∉ f '' I
  have hp := isAffineBundle_restrict χ k p
  let c := coordinate (fun i : {i // p i} ↦ χ i) ∅ k
  let X := locallyConstantSheaf F _ (regularAut ℓ) (c '' {i | i.1 ∈ J})
  let r : (inverseImage hp.isSmooth ℤ_[ℓ]).obj X ⟶ (regularFunctor F ℓ (coordinate χ ∅ k)).obj J :=
    locallyConstantPullback hp.isSmooth (Z' := coordinate χ ∅ k '' J) (by
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩) _ _
  have : IsIso r := isIso_locallyConstantPullback _ _ _ (by
    rintro _ ⟨i, hi, rfl⟩
    have hi' : p i := by
      rintro ⟨j, hj, rfl⟩
      exact h j hj hi
    exact ⟨_, ⟨⟨i, hi'⟩, hi, rfl⟩, rfl⟩)
  have : Finite {i // ¬ p i} := by
    refine ((I.finite_toSet.image f).subset fun i hi ↦ ?_).to_subtype
    exact not_not.1 hi
  have h₁ := WebsterWilliamson.bijective_comp_constantFunctor_map hp (F := F)
    (fun _ ↦ Function.bijective_id) (isZeroSection_restrict χ f k I) X b n
  have h₂ (Y) : Function.Bijective ((Ext.mk₀ r).precomp Y (zero_add n)) :=
    Function.bijective_iff_has_inverse.2 ⟨(Ext.mk₀ (inv r)).precomp Y (zero_add n),
      fun x ↦ by simp, fun x ↦ by simp⟩
  refine (Function.Bijective.of_comp_iff' (h₂ _) _).1 ?_
  convert h₁.comp (h₂ _) using 1
  exact funext fun x ↦ (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n)).symm

end linearStack

end WebsterWilliamson
