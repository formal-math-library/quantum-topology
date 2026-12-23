import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepParts
import Canon.Lemmas.SatakeTheory.ModuleFibre.BaseActions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourAction

/-!
# Fusion of colours with the same labels

Sheaves on the spread prestack and crystals on the power of the curve give a tuple of Hecke colours
and base colours with the same labels.  An operation that keeps the labels takes it to the tensor
product.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.exists_colours`: the tuple of colours, and all operations that keep the labels.
* `SatakeTheory.exists_steps`: two Hecke colours at one label.
* `SatakeTheory.exists_baseBesideHecke`: a base colour and a Hecke colour.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral (vertexSections toFibre toFamily sectionsOn sectionsPullback)
open LanglandsTheory.Sections (positionPoints positionOperation)
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all stepInert)

noncomputable section

namespace SatakeTheory

section Tensor

variable {k : Type u} [Field k] [CharZero k] {P : Prestack k} {K : SSet.{u + 1}} {r : ℕ}

/-- The family of sheaves `N` is the tensor product of the families `V j`. -/
def IsTensorOfSheaves (V : Fin r → (K ⟶ (Prestack.QCoh P : SSet.{u + 1})))
    (N : K ⟶ (Prestack.QCoh P : SSet.{u + 1})) : Prop :=
  ∃ (x : K ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra P))
    (pr : Fin r → (K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra P)))
    (t : K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra P)),
    IsUniversalTransformation (fun j => V j ≫ (underlying _).ι) (N ≫ (underlying _).ι) (𝟙 _)
      (Category.id_comp _) x pr t

/-- One family is the tensor product of itself. -/
theorem isTensorOfSheaves_one {V N : K ⟶ (Prestack.QCoh P : SSet.{u + 1})}
    (h : AreNaturallyEquivalent V N) : IsTensorOfSheaves (fun _ : Fin 1 => V) N := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  exact exists_isUniversalTransformation (isCoCartesianFibration_moduleFamilyProj k) h

/-- The pointwise tensor product. -/
theorem _root_.InfinityCat.IsPointwiseTensorOf.isTensorOfSheaves
    {V : Fin r → (K ⟶ (Prestack.QCoh P : SSet.{u + 1}))}
    {N : K ⟶ (Prestack.QCoh P : SSet.{u + 1})} {x pr t}
    (h : IsPointwiseTensorOf (Prestack.qcohProj P) V x pr N t) : IsTensorOfSheaves V N := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  exact ⟨x, pr, t, isUniversalTransformation_of_isPointwiseTensorOf
    (isCoCartesianFibration_moduleFamilyProj k) h⟩

end Tensor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {n : ℕ}
  {b : Bool} {Y : FactorisationOperad.{u + 1}}
  (hY : ∀ i j j', (Y.colour i).cluster j j') (e : ∀ i, (Y.colour i).Label ≃ Labels.{u} n)

/-- A map to a colour keeps the labels. -/
def KeepsLabels (f : Y ⟶ oneColour.{u} n b) : Prop :=
  ∀ i (h : f.index i = some (0 : Fin 1)) j, oneLabels n b (f.label i (0 : Fin 1) h j) = e i j

variable (X W) in
/-- The points at a Hecke colour, as points of the spread prestack. -/
def heckePosition (i : Fin (FactorisationOperad.toFinPtd.obj Y).card)
    (hi : (Y.colour i).isHecke = true) :
    positionPoints (π := FactorisationOperad.toFinPtd) (colourOperations X W)
        (ComposableArrows.mk₀ Y) i ⟶ Prestack.dgPoints (spreadPrestack X W (Labels.{u} n)) :=
  colourSpread X W (κ := positionOperation (π := FactorisationOperad.toFinPtd)
    (ComposableArrows.mk₀ Y) i) (hY i) hi (e i)

variable (X W) in
/-- The points at a colour, as tuples. -/
def basePosition (i : Fin (FactorisationOperad.toFinPtd.obj Y).card) :
    positionPoints (π := FactorisationOperad.toFinPtd) (colourOperations X W)
        (ComposableArrows.mk₀ Y) i ⟶ Prestack.dgPoints (tuplesDeRham X (Labels.{u} n)) :=
  colourPoint X W (κ := positionOperation (π := FactorisationOperad.toFinPtd)
    (ComposableArrows.mk₀ Y) i) (hY i) (e i)

variable {e} in
/-- **Transport to an input** that is a Hecke colour keeps the points of the spread prestack. -/
theorem isTransportedMap_heckePosition {f : Y ⟶ oneColour.{u} n true} (hf : KeepsLabels e f)
    {i : Fin (FactorisationOperad.toFinPtd.obj Y).card} (hi : (Y.colour i).isHecke = true)
    (h : positionMap FactorisationOperad.toFinPtd f i = some (0 : Fin 1)) :
    IsTransportedMap (colourAlgebras X W) (toInput h)
      (Prestack.dgPoints.algebra (spreadPrestack X W (Labels.{u} n))) (outputSpread X W f)
      (heckePosition X W hY e i hi) :=
  isTransportedMap_colourSpread (f := toInput h) (cluster_oneOperation n true) (hY i) rfl hi
    (oneLabels n true) (e i) fun j => hf i h j

variable {e} in
/-- **Transport to an input** keeps the tuples. -/
theorem isTransportedMap_basePosition {f : Y ⟶ oneColour.{u} n b} (hf : KeepsLabels e f)
    {i : Fin (FactorisationOperad.toFinPtd.obj Y).card}
    (h : positionMap FactorisationOperad.toFinPtd f i = some (0 : Fin 1)) :
    IsTransportedMap (colourAlgebras X W) (toInput h)
      (Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n)))
      (colourPoint X W (κ := outputOperation f) (cluster_oneOperation n b) (oneLabels n b))
      (basePosition X W hY e i) :=
  isTransportedMap_colourPoint (f := toInput h) (cluster_oneOperation n b) (hY i)
    (oneLabels n b) (e i) fun j => hf i h j

variable [CharZero k] {K : SSet.{u + 1}}
  {M : ∀ i : Fin (FactorisationOperad.toFinPtd.obj Y).card, (Y.colour i).isHecke = false →
    (K ⟶ (Prestack.QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}))}
  {V : Fin (FactorisationOperad.toFinPtd.obj Y).card →
    (K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}))}
  {a' : K ⟶ (vertexSections (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k)
    (ComposableArrows.mk₀ Y) : SSet.{u + 1})}

/-- The pullback of a value along a map of spaces to the spread prestack. -/
theorem exists_pulledValue {i : Fin (FactorisationOperad.toFinPtd.obj Y).card}
    (h : ∀ hi : (Y.colour i).isHecke = true, a' ≫ valueAt _ _ _ _ i = V i ≫
      positionSections (moduleFamilyProj k) (heckePosition X W hY e i hi)
        (colourSpread_algebra X W _ _ _))
    (h' : ∀ hi : (Y.colour i).isHecke = false, a' ≫ valueAt _ _ _ _ i = M i hi ≫
      positionSections (moduleFamilyProj k) (basePosition X W hY e i) (colourPoint_algebra X W _ _))
    (hV : ∀ hi : (Y.colour i).isHecke = false,
      V i = M i hi ≫ Prestack.underlyingPullback (spreadProj X W (Labels.{u} n))) :
    ∃ (v : PositionValue a' i)
      (g : (Prestack.dgPoints (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶ v.space)
      (hg : g ≫ v.base = Prestack.dgPoints.algebra (spreadPrestack X W (Labels.{u} n))),
      V i ≫ (underlying _).ι =
          (v.sections ≫ (underlying _).ι) ≫ sectionsPullback (moduleFamilyProj k) g hg ∧
        ∀ {f : Y ⟶ oneColour.{u} n true}, KeepsLabels e f →
          ∀ hf : positionMap FactorisationOperad.toFinPtd f i = some (0 : Fin 1),
            IsTransportedMap (colourAlgebras X W) (toInput hf) v.base (outputSpread X W f ≫ g)
              v.map := by
  cases hi : (Y.colour i).isHecke with
  | true =>
    refine ⟨{
      space := _
      base := Prestack.dgPoints.algebra (spreadPrestack X W (Labels.{u} n))
      map := heckePosition X W hY e i hi
      map_base := colourSpread_algebra X W _ _ _
      sections := V i
      valueAt_eq := h hi }, 𝟙 _, Category.id_comp _, ?_, fun hf h' => ?_⟩
    · rw [LanglandsSpectral.sectionsPullback_id, Category.comp_id]
      rfl
    · rw [Category.comp_id]
      exact isTransportedMap_heckePosition hY hf hi h'
  | false =>
    refine ⟨{
      space := _
      base := Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n))
      map := basePosition X W hY e i
      map_base := colourPoint_algebra X W _ _
      sections := M i hi
      valueAt_eq := h' hi }, Prestack.dgPointsMap (spreadProj X W (Labels.{u} n)),
        Prestack.dgPointsMap_algebra _, ?_, fun {f} hf h' => ?_⟩
    · rw [hV hi, Category.assoc]
      refine (congrArg (M i hi ≫ ·) ((Subcomplex.lift_ι _ _).trans (congrArg (_ ≫ ·)
        (LanglandsTheory.sectionsPullback_dgPointsMap _).symm))).trans (Category.assoc _ _ _).symm
    · exact (congrArg (fun J => IsTransportedMap _ (toInput h') _ J _) (colourSpread_spreadProj X W
        (κ := outputOperation f) (cluster_oneOperation n true) (oneLabels n true) rfl)).mpr
          (isTransportedMap_basePosition hY hf h')

include hY in
/-- **A tuple of Hecke colours and base colours with the same labels**: every operation that keeps
the labels takes it to the tensor product. -/
theorem exists_colours (hV : ∀ i (hi : (Y.colour i).isHecke = false),
      V i = M i hi ≫ Prestack.underlyingPullback (spreadProj X W (Labels.{u} n))) :
    ∃ w : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1}),
      (∀ {f : Y ⟶ oneColour.{u} n true}, KeepsLabels e f → ∀ {r : ℕ}
        {i₀ : Fin r → Fin (FactorisationOperad.toFinPtd.obj Y).card}, StrictMono i₀ →
        (∀ i, positionMap FactorisationOperad.toFinPtd f i = some (0 : Fin 1) ↔
          i ∈ Set.range i₀) → ∀ {N}, IsTensorOfSheaves (fun j => V (i₀ j)) N →
            Carries (representationFamily.proj X W) f w (N ≫ fromSpreadSheaves X W n)) ∧
      ∀ {f : Y ⟶ oneColour.{u} n false}, KeepsLabels e f → ∀ {r : ℕ}
        {i₀ : Fin r → Fin (FactorisationOperad.toFinPtd.obj Y).card}, StrictMono i₀ →
        (∀ i, positionMap FactorisationOperad.toFinPtd f i = some (0 : Fin 1) ↔
          i ∈ Set.range i₀) → ∀ (hb : ∀ j, (Y.colour (i₀ j)).isHecke = false) {N},
          IsTensorOfSheaves (fun j => M (i₀ j) (hb j)) N →
            Carries (representationFamily.proj X W) f w (N ≫ crystalColour X W n) := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  obtain ⟨a', ha'⟩ := exists_hom_vertexSections (ω := colourOperations X W)
    (β := colourAlgebras X W) (p := moduleFamilyProj k) (σ₀ := ComposableArrows.mk₀ Y)
    fun i => if hi : (Y.colour i).isHecke = true then V i ≫ positionSections (moduleFamilyProj k)
        (heckePosition X W hY e i hi) (colourSpread_algebra X W _ _ _)
      else M i (by simpa using hi) ≫ positionSections (moduleFamilyProj k)
        (basePosition X W hY e i) (colourPoint_algebra X W _ _)
  have h₁ (i) (hi : (Y.colour i).isHecke = true) := (ha' i).trans (dif_pos hi)
  have h₂ (i) (hi : (Y.colour i).isHecke = false) := (ha' i).trans (dif_neg (by simp [hi]))
  have ha : (a' ≫ toFibre _ _ _ _) ≫ (fibre (representationFamily.proj X W) _).ι =
      a' ≫ toFamily _ _ _ _ :=
    (Category.assoc _ _ _).trans (congrArg (a' ≫ ·) (Subcomplex.lift_ι _ _))
  refine ⟨a' ≫ toFibre _ _ _ _, fun hf _ i₀ hi₀ hi N ⟨x, pr, t, h⟩ => ?_,
    fun hf _ i₀ hi₀ hi hb N ⟨x, pr, t, h⟩ => ?_⟩
  · choose v g hg hv ht using fun j => exists_pulledValue (V := V) hY e (h₁ (i₀ j)) (h₂ (i₀ j))
      (hV (i₀ j))
    exact carries_fromSpreadSheaves ha hi₀ hi v hg (fun j => ht j hf _) (funext hv ▸ h)
  · refine carries_crystalColour ha hi₀ hi (fun j => {
      space := _
      base := Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n))
      map := basePosition X W hY e (i₀ j)
      map_base := colourPoint_algebra X W _ _
      sections := M (i₀ j) (hb j)
      valueAt_eq := h₂ (i₀ j) (hb j) }) (g := fun _ => 𝟙 _) (fun _ => Category.id_comp _)
        (fun j => ?_) (x := x) (pr := pr) (t := t) ?_
    · rw [Category.comp_id]
      exact isTransportedMap_basePosition hY hf _
    · simp only [LanglandsSpectral.sectionsPullback_id, Category.comp_id]
      exact h

omit hY e

/-- **Two Hecke colours at one label**: their convolution is the tensor product. -/
theorem exists_steps {V : Fin 2 → (K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} 0)) :
      SSet.{u + 1}))} {N : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1})}
    (h : IsTensorOfSheaves V N) :
    ∃ w : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm (steps.{u + 1} 2)) :
        SSet.{u + 1}),
      (∀ i, Carries (representationFamily.proj X W) (stepInert (p := 1) i) w
        (V i ≫ fromSpreadSheaves X W 0)) ∧
      Carries (representationFamily.proj X W) (stepsMap (all 2) (surjective_all 1)) w
        (N ≫ fromSpreadSheaves X W 0) := by
  obtain ⟨w, hw, -⟩ := exists_colours (n := 0) (Y := steps.{u + 1} 2) (fun _ _ _ => trivial)
    (fun _ => Equiv.ulift.symm) (V := V) (M := fun _ h => nomatch h) (fun _ h => nomatch h)
  exact ⟨w, fun i => hw (f := stepInert (p := 1) i) (fun _ _ _ => rfl)
    (Subsingleton.strictMono fun _ : Fin 1 => i)
    (fun a => (LanglandsTheory.UnitAssociative.stepInert_index_eq_some.{u} i).trans
      ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩)
    (isTensorOfSheaves_one (areNaturallyEquivalent_refl _)),
      hw (f := stepsMap (all 2) (surjective_all 1)) (fun _ _ _ => rfl) (i₀ := id) strictMono_id
        (fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩) h⟩

/-- **A base colour and a Hecke colour with the same labels**: their tensor product is that of the
Hecke colour with the pullback of the crystal. -/
theorem exists_baseBesideHecke {M : K ⟶ (Prestack.QCoh (tuplesDeRham X (Labels.{u} n)) :
      SSet.{u + 1})} {V N : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})}
    (h : IsTensorOfSheaves
      ![M ≫ Prestack.underlyingPullback (spreadProj X W (Labels.{u} n)), V] N) :
    ∃ d : K ⟶ (fibre (representationFamily.proj X W)
        (nerveEquiv.symm (ModuleFibre.baseBesideHecke.{u + 1} n)) : SSet.{u + 1}),
      Carries (representationFamily.proj X W) (ModuleFibre.keepBase n) d
        (M ≫ crystalColour X W n) ∧
      Carries (representationFamily.proj X W) (ModuleFibre.keepHecke n) d
        (V ≫ fromSpreadSheaves X W n) ∧
      Carries (representationFamily.proj X W) (ModuleFibre.tensorBase n) d
        (N ≫ fromSpreadSheaves X W n) := by
  let Y := ModuleFibre.baseBesideHecke.{u + 1} n
  have hY (i : Fin 2) (j j') : (Y.colour i).cluster j j' := by
    match i with
    | 0 => trivial
    | 1 => trivial
  have hs (i : Fin 2) : (Y.colour i).size + 1 = n + 1 := by
    match i with
    | 0 => rfl
    | 1 => rfl
  obtain ⟨w, hw, hw'⟩ := exists_colours (Y := Y) hY
    (fun i => (finCongr (hs i)).trans Equiv.ulift.symm)
    (V := ![M ≫ Prestack.underlyingPullback (spreadProj X W (Labels.{u} n)), V])
    (M := fun _ _ => M) (fun (i : Fin 2) hi => by
      match i with
      | 0 => rfl
      | 1 => exact nomatch hi)
  refine ⟨w, hw' (f := ModuleFibre.keepBase n) (fun (i : Fin 2) h j => ?_)
    (Subsingleton.strictMono fun _ : Fin 1 => (0 : Fin 2)) (fun (i : Fin 2) => ?_) (fun _ => rfl)
    (isTensorOfSheaves_one (areNaturallyEquivalent_refl _)),
    hw (f := ModuleFibre.keepHecke n) (fun (i : Fin 2) h j => ?_)
      (Subsingleton.strictMono fun _ : Fin 1 => (1 : Fin 2)) (fun (i : Fin 2) => ?_)
      (isTensorOfSheaves_one (areNaturallyEquivalent_refl _)),
    hw (f := ModuleFibre.tensorBase n) (fun (i : Fin 2) h j => ?_) (i₀ := id) strictMono_id
      (fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩) h⟩
  · match i, h with
    | 0, _ => rfl
  · match i with
    | 0 => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    | 1 => exact ⟨(nomatch ·), fun ⟨_, h⟩ => nomatch h⟩
  · match i, h with
    | 1, _ => rfl
  · match i with
    | 0 => exact ⟨(nomatch ·), fun ⟨_, h⟩ => nomatch h⟩
    | 1 => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  · match i with
    | 0 => rfl
    | 1 => rfl

end SatakeTheory

end
