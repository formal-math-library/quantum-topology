import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Basic
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.LinkedMaps
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MiddlePush
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Push-forward from open parts

Let `O` be a part of a prestack in groupoids `X` that is cut out near each point by finitely many
functions: a point lies in `O` where they generate the unit ideal.  Then crystals on `O` extend to
`X`: restriction to `O` has a fully faithful right adjoint.

The part of affine parameters over `O` is covered by the localisations at the functions, so its
unit sheaf is compact, and push-forward from it exists and is computed on affine parameters.

## Main results

* `SatakeTheory.IsFunctionLocus.hasCompactUnits`: complements of function loci have compact units.
* `SatakeTheory.MainEquivalence.exists_rightAdjoint_of_mono`: push-forward along monomorphisms.
* `SatakeTheory.MainEquivalence.exists_rightAdjoint_of_cutOut`: crystals extend from open parts.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.LocalComma
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut isReduced_obj_classicalPointAt)

noncomputable section

namespace SatakeTheory

/-- A monomorphism onto a full simplicial subset that is closed under targets is a left
fibration. -/
theorem leftFibrations_of_range_eq {A B : SSet.{u}} (φ : A ⟶ B) [Mono φ] {T : Set (B _⦋0⦌)}
    (h : Subcomplex.range φ = InfinityCat.fullSubcomplex B T)
    (hT : ∀ x y, SSet.Edge x y → x ∈ T → y ∈ T) : leftFibrations φ := by
  have h₁ : leftFibrations (Subcomplex.range φ).ι := h ▸ leftFibrations_fullSubcomplex_ι T hT
  rw [← Subcomplex.toRange_ι φ]
  exact (MorphismProperty.cancel_left_of_respectsIso SSet.leftHornInclusions.{u}.rlp _ _).2 h₁

section Locus

variable {k : Type u} [Field k] [CharZero k] {K L : SSet.{u + 1}} {v : K ⟶ DGAlgebra k}
  {Λ : Set (K _⦋0⦌)}

/-- The complement of a function locus contains the targets of edges. -/
theorem IsFunctionLocus.notMem_of_edge (h : IsFunctionLocus v Λ) {x y : K _⦋0⦌} (e : SSet.Edge x y)
    (hx : x ∉ Λ) : y ∉ Λ := by
  obtain ⟨n, t, ht⟩ := h x
  have h₁ := (ht (SSet.Edge.id x)).1 hx
  rw [pointMap_edge_id] at h₁
  exact (ht e).2 (span_range_map (pointMap (dgAlgebraPiZero k) v e).hom.toRingHom h₁)

/-- **The complement of a function locus has compact units.** -/
theorem IsFunctionLocus.hasCompactUnits [Quasicategory (DGAlgebra k)] (hv : leftFibrations v)
    (h : IsFunctionLocus v Λ) {φ : L ⟶ K} [Mono φ]
    (hφ : Subcomplex.range φ = InfinityCat.fullSubcomplex K Λᶜ) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) v φ := by
  have hφl : leftFibrations φ :=
    leftFibrations_of_range_eq φ hφ fun _ _ e hx => h.notMem_of_edge e hx
  intro U W g a f hsq hg c hc
  have hw : leftFibrations (g ≫ v) := SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hg hv
  have hf : leftFibrations f := MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    hsq hφl
  have : Mono f := MorphismProperty.of_isPullback (P := .monomorphisms _) hsq ‹_›
  have hfΛ : ∀ x, f.app _ x ∉ g.app (op ⦋0⦌) ⁻¹' Λ := fun x hx => by
    have h₁ : φ.app _ (a.app _ x) ∈ (InfinityCat.fullSubcomplex K Λᶜ).obj (op ⦋0⦌) :=
      hφ ▸ ⟨_, rfl⟩
    have h₂ : φ.app _ (a.app _ x) = g.app _ (f.app _ x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hsq.w (op ⦋0⦌)) x
    exact (vertex_mem_fullSubcomplex_iff _).1 h₁ (h₂ ▸ hx)
  have : IsEmpty (((⊥ : W.Subcomplex) : SSet.{u + 1}) _⦋0⦌) := ⟨fun x => x.2⟩
  refine HasCompactUnit.of_isCutOut (hasPushouts_dgAlgebra k) hw hc hf (E := Unit)
    (fun _ => h.isLocallyCutOut hv g hg c hc) (fun _ V r hr ⟨x, hx⟩ hrΛ => ?_)
    (⊥ : W.Subcomplex).ι (hasCompactUnit_of_isEmpty _) fun m κ hκ => (hfΛ _ (hκ ())).elim
  have hle : Subcomplex.range (r ≫ g) ≤ Subcomplex.range φ := hφ ▸ range_le_fullSubcomplex _ hrΛ
  let l' : V ⟶ L := Subcomplex.lift (r ≫ g) hle ≫ inv (Subcomplex.toRange φ)
  have hl' : l' ≫ φ = r ≫ g := by
    rw [Category.assoc, (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι φ).symm, Subcomplex.lift_ι]
  let l : V ⟶ W := hsq.lift l' r hl'
  have hl : IsPullback l (𝟙 V) f r := by
    have h₁ := (IsPullback.of_vert_isIso (CommSq.mk (by simp) :
      CommSq l (𝟙 V) (𝟙 W) l)).paste_horiz (IsKernelPair.id_of_mono f)
    rwa [Category.comp_id, hsq.lift_snd] at h₁
  have hrw : leftFibrations (r ≫ g ≫ v) := SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hr hw
  have := hrw.innerFibration
  have := quasicategory_of_innerFibration (r ≫ g ≫ v)
  refine ⟨V, l, 𝟙 V, hl, ?_⟩
  rw [Category.id_comp]
  exact hasCompactUnit_of_isStronglyInitial (unitGenerates_moduleFamily k) _ hx

end Locus

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Push-forward along a monomorphism** that is pointwise is a fully faithful right adjoint of
pullback. -/
theorem exists_rightAdjoint_of_mono {U V : Prestack k} (j : U ⟶ V) [Mono (Prestack.dgPointsMap j)]
    (hj : leftFibrations (Prestack.dgPointsMap j)) (h : Prestack.HasPointwisePushforward j) :
    ∃ (R : StableHomotopy (isStableCategory_qcoh U) ⥤ StableHomotopy (isStableCategory_qcoh V))
      (_ : StableHomotopy.map _ _ (underlyingPullback j) ⊣ R), R.Full ∧ R.Faithful := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints V
  have := Prestack.quasicategory_dgPoints U
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  -- push-forward of sections
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects
    (ObjectProperty.homMk (restriction (moduleOneProj k) (Prestack.dgPointsMap j) rfl) :
      sectionsQCat hq (Prestack.dgPoints.algebra V) ⟶ sectionsQCat hq _)
    fun d => (h d).imp fun _ hu => isStronglyFinal_of_toComma hq hu
  have hfin : ∀ d, IsPointwiseFinal ((toComma (moduleOneProj k) (Prestack.dgPoints.algebra V)
      (Prestack.dgPointsMap j) d).app _ (adj.counitObject d)) := fun d => by
    obtain ⟨t, ht⟩ := h d
    have hd := adj.isStronglyFinal_counitObject d
    obtain ⟨e⟩ := hd.nonempty_edge t
    exact ht.of_invertible hq.1 (IsInvertibleEdge.map
      ((isStronglyFinal_of_toComma hq ht).isInvertibleEdge hd e) _)
  obtain ⟨hG⟩ := adj.isInvertibleTransformation_counit_iff_fullyFaithful.1
    (isInvertibleTransformation_counit_of_mono hq hj adj hfin)
  -- sheaves are sections
  let eV := Prestack.sectionsAlong hM V (rfl : Prestack.dgPoints.algebra V = _)
  let eU := Prestack.sectionsAlong hM U (Prestack.algebra_eq_dgPointsMap_comp j rfl)
  have : IsIso eV := Prestack.isIso_sectionsAlong hM rfl
  have : IsIso eU := Prestack.isIso_sectionsAlong hM (Prestack.algebra_eq_dgPointsMap_comp j rfl)
  let EV := Cat.equivOfIso (hoFunctor.mapIso (asIso eV))
  let EU := Cat.equivOfIso (hoFunctor.mapIso (asIso eU))
  let F := (hoFunctor.map (underlyingPullback j)).toFunctor
  have e : F ⋙ EU.functor = EV.functor ⋙ (hoFunctor.map (restriction (moduleOneProj k)
      (Prestack.dgPointsMap j) rfl)).toFunctor := by
    have h₀ := congrArg (fun f => (hoFunctor.map f).toFunctor)
      (Prestack.sectionsAlong_comp_restriction hM j rfl
        (Prestack.algebra_eq_dgPointsMap_comp j rfl) rfl).symm
    rw [Functor.map_comp, Functor.map_comp] at h₀
    exact h₀
  let i : F ≅ EV.functor ⋙ (hoFunctor.map (restriction (moduleOneProj k)
      (Prestack.dgPointsMap j) rfl)).toFunctor ⋙ EU.inverse :=
    Functor.isoWhiskerLeft F EU.unitIso ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso e) EU.inverse
  have ff := EU.fullyFaithfulFunctor.comp
    (Functor.FullyFaithful.comp (G := EV.inverse) hG EV.fullyFaithfulInverse)
  exact ⟨_, (EV.toAdjunction.comp
    (adj.homotopyCategoryAdjunction.comp EU.symm.toAdjunction)).ofNatIsoLeft i.symm,
    ff.full, ff.faithful⟩

variable {X : ClassicalPrestack k}

/-- The points that do not lie over a part that is cut out form a function locus. -/
theorem isFunctionLocus_of_cutOut {S O : Set X.obj} (h : CutOut X S O) :
    IsFunctionLocus (Prestack.dgPoints.algebra X.deRham) {x | classicalPointAt x ∈ O}ᶜ := by
  obtain ⟨τ, hτ, hτn⟩ := exists_natural_reduction naturalOnEdges_toAnimatedPiZeroIso
    (Prestack.dgPoints.algebra X.deRham) (classicalPoints X) X.p (isPullback_classicalPoints X).w
  intro c
  obtain ⟨T, hT⟩ := h (classicalPointAt c) (isReduced_obj_classicalPointAt c)
  let e := T.equivFin
  choose a ha using fun r : T => (hτ c).1 r.1
  refine ⟨T.card, a ∘ e.symm, fun {y} ε => ?_⟩
  have key := span_image_eq_top_iff
    (f := (pointMap (dgAlgebraPiZero k) (Prestack.dgPoints.algebra X.deRham) ε).hom.toRingHom)
    (φ := (X.p.map (classicalHom ε)).hom.toRingHom) (τ := (τ c).hom.toRingHom)
    (σ := (τ y).hom.toRingHom) (fun b => congrArg (fun f => f.hom b) (hτn ε)) (hτ y).1 (hτ y).2.1
    (T := T) (a := a) ha
  exact not_not.trans ((hT _ (classicalHom ε) (isReduced_obj_classicalPointAt y)).2.trans
    (key.trans (Eq.congr_left (congrArg Ideal.span (e.symm.surjective.range_comp _).symm))))

/-- **Crystals extend from open parts**: restriction to a part that is cut out has a fully faithful
right adjoint. -/
theorem exists_rightAdjoint_of_cutOut {Z : ClassicalPrestack k}
    (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory) [Mono (Prestack.dgPointsMap (deRhamMap G))]
    {S O : Set X.obj} (h : CutOut X S O)
    (hG : Subcomplex.range (Prestack.dgPointsMap (deRhamMap G)) =
      InfinityCat.fullSubcomplex _ {x | classicalPointAt x ∈ O}) :
    ∃ (R : StableHomotopy (isStableCategory_qcoh Z.deRham) ⥤
        StableHomotopy (isStableCategory_qcoh X.deRham))
      (_ : StableHomotopy.map _ _ (underlyingPullback (deRhamMap G)) ⊣ R), R.Full ∧ R.Faithful := by
  have := quasicategory_dgAlgebra k
  have hΛ := isFunctionLocus_of_cutOut h
  have hφ := leftFibrations_of_range_eq _ hG fun _ _ e hx => not_not.1
    (hΛ.notMem_of_edge e (not_not.2 hx))
  exact exists_rightAdjoint_of_mono _ hφ (exists_pushforward_of_hasCompactUnits _ hφ
    (hΛ.hasCompactUnits (Prestack.leftFibrations_dgPointsAlgebra _) (by rw [compl_compl, hG]))).1

end MainEquivalence

end SatakeTheory
