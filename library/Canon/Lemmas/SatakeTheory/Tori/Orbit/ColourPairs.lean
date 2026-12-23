import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Operations
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.Lifts
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FurtherColour
import Canon.Lemmas.SatakeTheory.Tori.Scalars.FullTransports
import Canon.Lemmas.SatakeTheory.Tori.Scalars.GlueTransports
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SplitPositions

/-!
# The tensor product with a fixed colour

A colour with labels `J` and one with further labels `Q` are the parts of a pair of colours, whose
convolution has the labels `J` and `Q`.  When objects over such pairs are pairs of objects, every
object `C` over a colour with labels `Q` gives a map, the tensor product with `C`, from the objects
over colours with labels `J` to those over colours with labels `J` and `Q`, for all `J` at once.
Representations over colours are such a family.

See more: Lurie, *Higher algebra*, Section 2.2.4.

## Main definitions

* `SatakeTheory.NewLabels.keepColour`: of a pair of colours, one is kept.
* `SatakeTheory.IsTensorWithColour`: the tensor product with a fixed colour.

## Main results

* `SatakeTheory.exists_isTensorWithColour`: it exists.
* `SatakeTheory.IsTensorWithColour.isCoCartesianEdge_app`: it keeps coCartesian edges.
* `SatakeTheory.IsTensorWithColour.equivalent`: it is the convolution with the colour.
* `SatakeTheory.splitsFibre_keepColour`: representations over pairs of colours are pairs.
-/

universe w u

open CategoryTheory AlgebraicGeometry SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite Limits InfinityCat DerivedGeometry LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

open LanglandsStatement.HeckeActionOperad

namespace NewLabels

/-- Of two colours, the one with the first labels is kept. -/
def keepLabels : besideColour.{w} ⋙ LabelledOperator.colours ⟶
    CategoryTheory.Prod.fst _ _ ⋙ colour where
  app Z := keepFirst Z.1.card Z.2.card
  naturality Z Z' f := by
    refine factorisation_hom_ext (funext fun (a : Fin 2) => ?_)
      (fun (a : Fin 2) (b : Fin 1) h h' i => ?_)
        fun (b : Fin 1) j (a : Fin 2) (a' : Fin 2) ha ha' h => ?_
    · match a with
      | 0 => rfl
      | 1 => rfl
    · obtain rfl := Subsingleton.elim (0 : Fin 1) b
      match a with
      | 0 =>
        exact (FactorisationOperad.compLabel_eq (LabelledOperator.colours.map (besideColour.map f))
          (keepFirst Z'.1.card Z'.2.card) (a := (0 : Fin 2)) (b := (0 : Fin 2)) rfl
            rfl i).trans (FactorisationOperad.compLabel_eq
              (keepFirst Z.1.card Z.2.card) (colour.map f.1) (a := (0 : Fin 2))
                (b := (0 : Fin 1)) rfl rfl i).symm
      | 1 => exact nomatch h'
    · have key (c : Fin 2) (hc : FactorisationOperad.Hom.index
          (keepFirst Z.1.card Z.2.card ≫ colour.map f.1) c = some b) : c = 0 := by
        match c, hc with
        | 0, _ => rfl
        | 1, hc => exact absurd (show none = some b from hc).symm (Option.some_ne_none b)
      obtain rfl := (key a ha.2.fst).trans (key a' ha'.2.fst).symm
      exact absurd h (FactorisationOperad.Hom.before_irrefl _ _ _ _)

/-- Of two colours, the further one is kept. -/
def keepFurther : besideColour.{w} ⋙ LabelledOperator.colours ⟶
    CategoryTheory.Prod.snd _ _ ⋙ colour where
  app Z := (actFirstMap Z.1.card Z.2.card).points
  naturality Z Z' f := by
    refine factorisation_hom_ext (funext fun (a : Fin 2) => ?_)
      (fun (a : Fin 2) (b : Fin 1) h h' i => ?_)
        fun (b : Fin 1) j (a : Fin 2) (a' : Fin 2) ha ha' h => ?_
    · match a with
      | 0 => rfl
      | 1 => rfl
    · obtain rfl := Subsingleton.elim (0 : Fin 1) b
      match a with
      | 1 =>
        exact (FactorisationOperad.compLabel_eq (LabelledOperator.colours.map (besideColour.map f))
          (actFirstMap Z'.1.card Z'.2.card).points (a := (1 : Fin 2)) (b := (1 : Fin 2)) rfl
            rfl i).trans (FactorisationOperad.compLabel_eq
              (actFirstMap Z.1.card Z.2.card).points (colour.map f.2) (a := (1 : Fin 2))
                (b := (0 : Fin 1)) rfl rfl i).symm
      | 0 => exact nomatch h'
    · have key (c : Fin 2) (hc : FactorisationOperad.Hom.index
          ((actFirstMap Z.1.card Z.2.card).points ≫ colour.map f.2) c = some b) : c = 1 := by
        match c, hc with
        | 1, _ => rfl
        | 0, hc => exact absurd (show none = some b from hc).symm (Option.some_ne_none b)
      obtain rfl := (key a ha.2.fst).trans (key a' ha'.2.fst).symm
      exact absurd h (FactorisationOperad.Hom.before_irrefl _ _ _ _)

/-- One of two sets of labels. -/
def part (i : Fin 2) : NewLabels.{w} 0 × NewLabels.{w} 0 ⥤ NewLabels.{w} 0 :=
  match i with
  | 0 => CategoryTheory.Prod.fst _ _
  | 1 => CategoryTheory.Prod.snd _ _

/-- Of two colours, one is kept. -/
def keepColour (i : Fin 2) : besideColour.{w} ⋙ LabelledOperator.colours ⟶ part i ⋙ colour :=
  match i with
  | 0 => keepLabels
  | 1 => keepFurther

end NewLabels

open NewLabels

section Tensor

variable {R : SSet.{w}} (r : R ⟶ nerve FactorisationOperad.{w}) {Q : NewLabels.{w} 0}

/-- The labels of a colour, with fixed further ones. -/
abbrev withFixed (Q : NewLabels.{w} 0) :
    pullback r (nerveMap colour) ⟶ nerve (NewLabels.{w} 0 × NewLabels.{w} 0) :=
  pullback.snd r (nerveMap colour) ≫ nerveMap (CategoryTheory.Prod.sectL _ Q)

/-- The map `T` is the *tensor product with the colour* `C`, the convolution of the pairs `v` of a
colour with `C`. -/
structure IsTensorWithColour (C : (fibre r (nerveEquiv.symm (colour.obj Q)) : SSet.{w}) _⦋0⦌)
    (v : pullback r (nerveMap colour) ⟶ newColours r) (T : pullback r (nerveMap colour) ⟶
      pullback r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))) : Prop where
  /-- The labels of the pairs. -/
  pair_snd : v ≫ pullback.snd r (nerveMap LabelledOperator.colours) =
    withFixed r Q ≫ nerveMap besideColour
  /-- The first part of a pair is the given colour. -/
  keepLabels : IsTransportOf r keepLabels (withFixed r Q) (v ≫ pullback.fst _ _) (pullback.fst _ _)
  /-- The other part of a pair is `C`. -/
  keepFurther : IsTransportOf r keepFurther (withFixed r Q) (v ≫ pullback.fst _ _)
    (SSet.const C.1)
  /-- The labels of the tensor product. -/
  comp_snd : T ≫ pullback.snd r (nerveMap _) = pullback.snd r (nerveMap colour)
  /-- The tensor product is the convolution. -/
  convolve : IsTransportOf r convolve (withFixed r Q) (v ≫ pullback.fst _ _) (T ≫ pullback.fst _ _)

variable {r} {C : (fibre r (nerveEquiv.symm (colour.obj Q)) : SSet.{w}) _⦋0⦌}

variable (C) in
/-- The parts of the pairs of a colour with `C`. -/
def partsWith (i : Fin 2) : pullback r (nerveMap colour) ⟶ R :=
  match i with
  | 0 => pullback.fst _ _
  | 1 => SSet.const C.1

/-- The labels of the parts. -/
theorem partsWith_comp (i : Fin 2) :
    partsWith C i ≫ r = withFixed r Q ≫ nerveMap (part i ⋙ colour) := by
  match i with
  | 0 => exact pullback.condition
  | 1 =>
    have h : CategoryTheory.Prod.sectL _ Q ⋙ part.{w} 1 ⋙ colour =
        (Functor.const _).obj (colour.obj Q) :=
      CategoryTheory.Functor.hext (fun J => rfl) fun J J' f => heq_of_eq (colour.map_id Q)
    refine Eq.trans ?_ ((congrArg (pullback.snd r (nerveMap colour) ≫ nerveMap ·) h).trans
      ((congrArg (_ ≫ ·) (nerveMap_const _)).trans (comp_const _ _))).symm
    exact (congrArg (SSet.const C ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)

variable (hr : IsCoCartesianFibration r)
  (hR : ∀ Z : NewLabels.{w} 0 × NewLabels.{w} 0, SplitsFibre r fun i => (keepColour i).app Z)

include hr hR

variable (C) in
/-- **The tensor product with a fixed colour exists.** -/
theorem exists_isTensorWithColour : ∃ v T, IsTensorWithColour r C v T := by
  obtain ⟨s, hs⟩ := exists_isTransportOf_of_splitsFibre hr hR (partsWith_comp (C := C))
  have hs₀ := (hs 0).start_comp_eq
  obtain ⟨e, he⟩ := exists_isTransportOf hr convolve s (withFixed r Q) hs₀
  let v : pullback r (nerveMap colour) ⟶ newColours r :=
    pullback.lift s (withFixed r Q ≫ nerveMap besideColour) hs₀
  let T : pullback r (nerveMap colour) ⟶
      pullback r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour)) :=
    pullback.lift e (pullback.snd _ _) he.comp_eq
  have hv : v ≫ pullback.fst _ _ = s := pullback.lift_fst _ _ _
  have hT : T ≫ pullback.fst _ _ = e := pullback.lift_fst _ _ _
  exact ⟨v, T, pullback.lift_snd _ _ _, hv ▸ hs 0, hv ▸ hs 1, pullback.lift_snd _ _ _,
    hv ▸ hT ▸ he⟩

namespace IsTensorWithColour

variable {v : pullback r (nerveMap colour) ⟶ newColours r} {T : pullback r (nerveMap colour) ⟶
  pullback r (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))}
  (h : IsTensorWithColour r C v T)

include h

omit hr hR in
/-- The parts of the pairs. -/
theorem isTransportOf_keepColour (i : Fin 2) : IsTransportOf r (keepColour i) (withFixed r Q)
    (v ≫ pullback.fst _ _) (partsWith C i) :=
  match i with
  | 0 => h.keepLabels
  | 1 => h.keepFurther

/-- **The tensor product with a fixed colour keeps coCartesian edges.** -/
theorem isCoCartesianEdge_app {e : (pullback r (nerveMap colour)) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.snd r (nerveMap colour)) e) :
    IsCoCartesianEdge (pullback.snd r (nerveMap _)) (T.app _ e) := by
  have h₀ := isCoCartesianEdge_of_splitsFibre hr hR h.keepLabels.start_comp_eq
    h.isTransportOf_keepColour (x := e) fun i => ?_
  · obtain ⟨H, -, hH₀, hH₁, hHe⟩ := h.convolve
    have := isCoCartesianEdge_app_end hr.1 H e (hH₀ ▸ h₀) hHe
    rw [hH₁] at this
    exact .of_isPullback (IsPullback.of_hasPullback _ _) this
  · match i with
    | 0 => exact hr.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _) he
    | 1 => exact (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => IsCoCartesianEdge r (R.map θ.op C.1))
        (Subsingleton.elim _ _)).mp (isCoCartesianEdge_σ_zero hr.1 C.1)

/-- **The tensor product is the convolution** of any pairs with these parts. -/
theorem equivalent {K : SSet.{w}} {a : K ⟶ pullback r (nerveMap colour)} {s e : K ⟶ R}
    (hs : ∀ i, IsTransportOf r (keepColour i) (a ≫ withFixed r Q) s (a ≫ partsWith C i))
    (he : IsTransportOf r NewLabels.convolve (a ≫ withFixed r Q) s e) :
    AreNaturallyEquivalentOver r e (a ≫ T ≫ pullback.fst _ _) :=
  have := hr.1
  he.equivalent hr (h.convolve.comp_left a) (areNaturallyEquivalentOver_of_splitsFibre hr hR
    (hs 0).start_comp_eq (h.keepLabels.comp_left a).start_comp_eq hs
      (fun i => (h.isTransportOf_keepColour i).comp_left a)
        fun _ => CatTransfer.areNaturallyEquivalentOver_rfl _)

end IsTensorWithColour

end Tensor

/-- **Representations over two colours** are pairs of one over each colour. -/
theorem splitsFibre_keepColour {k : Type u} [Field k] [Algebra ℚ k]
    (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
    (Z : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0) :
    SplitsFibre (representationFamily.proj X W) fun i => (keepColour i).app Z := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  refine splitsFibre_family (π := FactorisationOperad.toFinPtd) (r := fun i : Fin 2 => i)
    Function.bijective_id (fun i => ?_) (LanglandsSpectral.leftFibrations_dgPointsOver X W)
    (fun i => ?_) hm.1 (LanglandsSpectral.hasPartitionExtensions_of_isCoCartesianFamily hm)
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X W)
  · refine ⟨rfl, @fun (a : Fin 2) (s : Fin 1) => ?_⟩
    obtain rfl := Subsingleton.elim 0 s
    match i, a with
    | 0, 0 => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | 0, 1 => exact ⟨(nomatch ·), (nomatch ·)⟩
    | 1, 0 => exact ⟨(nomatch ·), (nomatch ·)⟩
    | 1, 1 => exact ⟨fun _ => rfl, fun _ => rfl⟩
  · refine liftsAlongParts_representationPoints X W _ fun (a : Fin 2) (b : Fin 1) h => ?_
    obtain rfl := Subsingleton.elim 0 b
    match i, a, h with
    | 0, 0, _ => exact ⟨Function.bijective_id, fun _ _ h => h, fun h => h⟩
    | 1, 1, _ => exact ⟨Function.bijective_id, fun _ _ h => h, fun h => h⟩

end SatakeTheory
