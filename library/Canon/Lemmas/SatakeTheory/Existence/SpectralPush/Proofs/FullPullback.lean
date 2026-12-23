import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourEquivalence
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ExteriorInvariants
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.OneLabelMiddle
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.LabelSections
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.LinkedPush

/-!
# Fully faithful pullback to the middle spaces

Let `W` be a prestack such that pullback of sheaves to every product with `W` is fully faithful, as
the classifying stack of a reductive group in characteristic zero.  Over labels that stay apart the
middle space consists of the chains with one point of `W` for each label.  So pullback of sheaves
from the local Hecke space to it is fully faithful.

## Main results

* `SatakeTheory.IsFullyFaithfulPullback`
* `SatakeTheory.isFullyFaithfulPullback_labelled`: families of points.
* `SatakeTheory.isFullyFaithfulPullback_middle`: the middle spaces.
* `SatakeTheory.isIso_middlePoints`: colours of base kind.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsStatement LanglandsTheory ClassicalLanglands

noncomputable section

namespace SatakeTheory

/-- Families without links are all families. -/
theorem linkedFamilies_eq_top {S K B : SSet.{u}} {b : B ⟶ S} {v : K ⟶ S} {J : Type}
    {Λ : J → J → Set (K _⦋0⦌)} (h : ∀ i j, i ≠ j → Λ i j = ∅) : linkedFamilies b v Λ = ⊤ := by
  refine Subfunctor.ext (funext fun n => Set.eq_univ_of_forall fun x i j m θ hm => ?_)
  by_cases hij : i = j
  · rw [hij]
  · have := hm (SimplexCategory.const ⦋0⦌ m.unop 0)
    rw [h i j hij] at this
    exact this.elim

/-- Labels of separate tuples do not meet. -/
theorem IsLabelling.meetingLocus_eq_empty {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} {K : SSet.{u + 1}} {t : K ⟶ (operationTuples X).left}
    {J : Type}
    {l : ∀ x : K _⦋0⦌, J → TupleLabel X (tupleAt t x)} (hl : IsLabelling t l)
    (h : ∀ x, (FactorisationOperation.colour (tupleAt t x).1.1).isHecke = true →
      (FactorisationOperation.colour (tupleAt t x).1.1).cluster = ⊥) {i j : J} (hij : i ≠ j) :
    meetingLocus t l i j = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => hx ((tupleAt t x).2.down.2 _ _ (by
    rw [h x (hl.isHecke x i)]
    exact fun e => hij ((hl.bijective x (hl.isHecke x i)).1 e)))

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {W : Prestack k}

/-- Pullback of sheaves along a map is fully faithful. -/
def IsFullyFaithfulPullback {U V : Prestack k} (φ : U ⟶ V) : Prop :=
  (pullbackColourMap hq φ).Full ∧ (pullbackColourMap hq φ).Faithful

variable {hq}

/-- Composites of maps with fully faithful pullback. -/
theorem IsFullyFaithfulPullback.comp {U V Z : Prestack k} {φ : U ⟶ V} {ψ : V ⟶ Z}
    (h : IsFullyFaithfulPullback hq φ) (h' : IsFullyFaithfulPullback hq ψ) :
    IsFullyFaithfulPullback hq (φ ≫ ψ) := by
  obtain ⟨_, _⟩ := h
  obtain ⟨_, _⟩ := h'
  exact ⟨Functor.Full.of_iso (pullbackColourMapComp hq φ ψ),
    Functor.Faithful.of_iso (pullbackColourMapComp hq φ ψ)⟩

/-- Pullback along equivalences is fully faithful. -/
theorem isFullyFaithfulPullback_of_isEquivalence {U V : Prestack k} {φ : U ⟶ V}
    (h : InfinityCat.IsEquivalence (Hom.points φ)) : IsFullyFaithfulPullback hq φ := by
  have := isEquivalence_pullbackColourMap hq φ h
  exact ⟨inferInstance, inferInstance⟩

/-- Pullback along isomorphisms is fully faithful. -/
theorem isFullyFaithfulPullback_of_isIso {U V : Prestack k} {φ : U ⟶ V} [IsIso (Hom.points φ)] :
    IsFullyFaithfulPullback hq φ := by
  have := pointSlice.quasicategory_base U
  have := pointSlice.quasicategory_base V
  exact isFullyFaithfulPullback_of_isEquivalence (InfinityCat.isEquivalence_of_isIso _)

/-- Labelled families for two sets of labels of one size. -/
theorem exists_iso_labelledFamilies {S K B : SSet.{u + 1}} (b : B ⟶ S) (v : K ⟶ S) {J J' : Type}
    (e : J ≃ J') : ∃ ζ : labelledFamilies b v J' ≅ labelledFamilies b v J,
      ζ.hom ≫ labelledFamilies.proj b v J = labelledFamilies.proj b v J' := by
  obtain ⟨ζ, hζ, hζj⟩ := exists_labelledFamilies_lift (b := b) (v := v)
    (labelledFamilies.proj b v J') (fun j => labelledFamilies.member b v (e j))
    fun j => labelledFamilies.member_comp b v _
  obtain ⟨ζ', hζ', hζj'⟩ := exists_labelledFamilies_lift (b := b) (v := v)
    (labelledFamilies.proj b v J) (fun j => labelledFamilies.member b v (e.symm j))
    fun j => labelledFamilies.member_comp b v _
  exact ⟨⟨ζ, ζ', labelledFamilies_hom_ext
      (by rw [Category.assoc, hζ', hζ, Category.id_comp]) fun j => by
        rw [Category.assoc, hζj', hζj, e.apply_symm_apply, Category.id_comp],
    labelledFamilies_hom_ext (by rw [Category.assoc, hζ, hζ', Category.id_comp]) fun j => by
      rw [Category.assoc, hζj, hζj', e.symm_apply_apply, Category.id_comp]⟩, hζ⟩

/-- Families for no labels are the points of the base. -/
theorem isIso_labelledFamilies_proj {S K B : SSet.{u + 1}} (b : B ⟶ S) (v : K ⟶ S) (J : Type)
    [hJ : IsEmpty J] : IsIso (labelledFamilies.proj b v J) := by
  obtain ⟨ζ, hζ, -⟩ := exists_labelledFamilies_lift (b := b) (v := v) (J := J) (𝟙 K) hJ.elim hJ.elim
  exact ⟨ζ, labelledFamilies_hom_ext
    (by rw [Category.assoc, hζ, Category.comp_id, Category.id_comp]) hJ.elim, hζ⟩

/-- **Pullback to families of points for finitely many labels is fully faithful** when it is so for
products with one factor. -/
theorem isFullyFaithfulPullback_labelled
    (h : ∀ D : Prestack k, IsFullyFaithfulPullback hq (prod.snd W D)) (J : Type) [Finite J] :
    ∀ {U D : Prestack k} (φ : U ⟶ D)
      (e : U.points ≅ (labelledFamilies W.proj D.proj J : SSet.{u + 1})),
        e.hom ≫ labelledFamilies.proj _ _ _ = Hom.points φ → IsFullyFaithfulPullback hq φ := by
  induction J using Finite.induction_empty_option with
  | of_equiv i ih =>
    intro U D φ e he
    obtain ⟨ζ, hζ⟩ := exists_iso_labelledFamilies W.proj D.proj i
    exact ih φ (e ≪≫ ζ) (by rw [Iso.trans_hom, Category.assoc, hζ, he])
  | h_empty =>
    intro U D φ e he
    have := isIso_labelledFamilies_proj W.proj D.proj PEmpty
    have : IsIso (Hom.points φ) := he ▸ inferInstance
    exact isFullyFaithfulPullback_of_isIso
  | @h_option J _ ih =>
    intro U D φ e he
    obtain ⟨y, hy, hsq⟩ := isPullback_labelledFamilies_option (b := W.proj) D.proj J
    let V : Prestack k := ⟨Over.mk (labelledFamilies.proj W.proj D.proj J ≫ D.proj),
      SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _
        (leftFibrations_labelledFamilies W.property D.proj J) D.property⟩
    let ψ : V ⟶ D := ObjectProperty.homMk (Over.homMk (labelledFamilies.proj W.proj D.proj J) rfl)
    have hχ : (e.hom ≫ y) ≫ labelledFamilies.proj W.proj D.proj J = Hom.points φ := by
      rw [Category.assoc, hy, he]
    let χ : U ⟶ V := ObjectProperty.homMk (Over.homMk (e.hom ≫ y) (by
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.proj) hχ)).trans
        (Hom.points_proj φ)))
    let w : U ⟶ W := ObjectProperty.homMk (Over.homMk (e.hom ≫ labelledFamilies.member _ _ none)
      ((Category.assoc _ _ _).trans
        ((congrArg (e.hom ≫ ·) (labelledFamilies.member_comp _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.proj) he).trans
            (Hom.points_proj φ))))))
    have hsq' : IsPullback (Hom.points w) (Hom.points χ) W.proj V.proj :=
      hsq.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]; exact (e.inv_hom_id_assoc _).symm)
        (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]; exact (e.inv_hom_id_assoc _).symm)
        (by simp) (by simp; rfl)
    obtain ⟨i, -, hi⟩ := exists_iso_prod_of_isPullback hsq'
    have hφ : χ ≫ ψ = φ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hχ)
    rw [← hφ, ← hi]
    have : IsIso (Hom.points i.hom) := ⟨Hom.points i.inv,
      congrArg (fun m => Hom.points m) i.hom_inv_id, congrArg (fun m => Hom.points m) i.inv_hom_id⟩
    exact (isFullyFaithfulPullback_of_isIso.comp (h V)).comp
      (ih ψ (Iso.refl _) (Category.id_comp _))

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (lift (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  (hM : leftFibrations (lift (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W))))

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- **The middle space over separate labels** has a point of `W` for each label of Hecke kind. -/
theorem exists_middlePoints_iso {ρ : FactorisationOperation.{u + 1}}
    (hρ : (FactorisationOperation.colour ρ).isHecke = true →
      (FactorisationOperation.colour ρ).cluster = ⊥) :
    ∃ e : operationPoints (middleSpace.toOperation k H (spectralSpace X W)) ρ ≅
        labelledFamilies W.proj (operationPoints.base (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X) ρ) {_j : FactorisationOperation.Label ρ //
            (FactorisationOperation.colour ρ).isHecke = true},
      e.hom ≫ labelledFamilies.proj _ _ _ = operationPointsMap rfl ρ := by
  let t : operationPoints (automorphicPoints.toOperation k H X) ρ ⟶ (operationTuples X).left :=
    Limits.pullback.snd _ _ ≫ automorphicPoints.toTuples k H X
  have e := automorphicPoints.toTuples_hom k H X
  have ht : t ≫ (operationTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ fst _ _) e))).trans
        (Limits.pullback.condition.symm.trans (SSet.comp_const _ _)))
  have ha : t ≫ operationTuples.toAlgebras X =
      operationPoints.base (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X) ρ :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ snd _ _) e)))
  obtain ⟨l, hl⟩ := exists_isLabelling ht
  obtain ⟨m, hm⟩ := hl.exists_isPullback_spectralSpace W
  have htop := linkedFamilies_eq_top (b := W.proj) (v := t ≫ operationTuples.toAlgebras X)
    fun i j hij => hl.meetingLocus_eq_empty (fun x => by
      rwa [(isOverId_tupleAlong ht (Edge.id x)).1]) hij
  have : IsIso (linkedFamilies W.proj (t ≫ operationTuples.toAlgebras X) (meetingLocus t l)).ι := by
    rw [htop]
    infer_instance
  let i := (isPullback_toSpace H (spectralSpace X W) ρ).isoIsPullback _ _ hm
  have key : ∀ v (_ : t ≫ operationTuples.toAlgebras X = v),
      ∃ e : operationPoints (middleSpace.toOperation k H (spectralSpace X W)) ρ ≅
        labelledFamilies W.proj v {_j : FactorisationOperation.Label ρ //
          (FactorisationOperation.colour ρ).isHecke = true},
      e.hom ≫ labelledFamilies.proj _ _ _ = operationPointsMap rfl ρ := by
    rintro _ rfl
    exact ⟨i ≪≫ asIso (linkedFamilies W.proj _ (meetingLocus t l)).ι, (Category.assoc _ _ _).trans
      (IsPullback.isoIsPullback_hom_snd _ _ _ _)⟩
  exact key _ ha

/-- **Pullback to the middle space over separate labels is fully faithful.** -/
theorem isFullyFaithfulPullback_middle
    (h : ∀ D : Prestack k, IsFullyFaithfulPullback hq (prod.snd W D))
    {ρ : FactorisationOperation.{u + 1}} (hρ : (FactorisationOperation.colour ρ).isHecke = true →
      (FactorisationOperation.colour ρ).cluster = ⊥) :
    IsFullyFaithfulPullback hq (operationPrestackMap
      (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl hL hM ρ) := by
  obtain ⟨e, he⟩ := exists_middlePoints_iso (H := H) (X := X) (W := W) hρ
  exact isFullyFaithfulPullback_labelled h _ _ e he

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- **The middle space over colours of base kind** is the local Hecke space. -/
theorem isIso_middlePoints {ρ : FactorisationOperation.{u + 1}}
    (hρ : (FactorisationOperation.colour ρ).isHecke = false) :
    IsIso (Hom.points (operationPrestackMap
      (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl hL hM ρ)) := by
  obtain ⟨e, he⟩ := exists_middlePoints_iso (H := H) (X := X) (W := W) (ρ := ρ) fun h => by
    rw [hρ] at h
    cases h
  have : IsEmpty {_j : FactorisationOperation.Label ρ //
      (FactorisationOperation.colour ρ).isHecke = true} := ⟨fun j => by cases hρ.symm.trans j.2⟩
  have := isIso_labelledFamilies_proj W.proj (operationPoints.base
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) ρ)
      {_j : FactorisationOperation.Label ρ // (FactorisationOperation.colour ρ).isHecke = true}
  have h : IsIso (operationPointsMap (g := middleSpace.toChains k H (spectralSpace X W))
    (ω := automorphicPoints.toOperation k H X) rfl ρ) := he ▸ inferInstance
  exact h

end SatakeTheory
end
