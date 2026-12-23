import Canon.Lemmas.CategoryTheory.Monoidal.EquivalentSpans
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.TupleArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TupleDiagonals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.TupleSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledSpreads

/-!
# Couniversal arrows over tuples with two sets of labels

Let a sheaf on the prestack of all finite subsets of a curve with a map to `W` from their
neighbourhood be given for every object of a category.  Couniversal arrows to its values over the
tuples with two sets of labels give couniversal arrows near the entries of pairs of tuples, where
the further tuple has any finite set of labels.

## Main definitions

* `SatakeTheory.CoarseFunctor.labelSpans`: pairs of tuples as tuples with two sets of labels.
* `SatakeTheory.CoarseFunctor.LabelArrows`: the arrows over the tuples with two sets of labels.
* `SatakeTheory.CoarseFunctor.LabelArrows.IsSymmetric`: permutations of the further labels.
* `SatakeTheory.CoarseFunctor.LabelArrows.IsCompatibleWith`: permutations of the given labels.
* `SatakeTheory.CoarseFunctor.LabelArrows.toTuples`: the arrows near the entries of pairs of tuples.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tupleArrows_of_labelArrows`: they keep the compatibilities.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne TensorPullback
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open SubsetFamily FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Labels

variable {J : Type u} [Finite J] [Nonempty J] {n m : ℕ} (e : J ≃ Labels.{u} n)

/-- The further labels and the given ones as labels. -/
def allLabels : J ⊕ Labels.{u} m ≃ Labels.{u} (n + m + 1) :=
  ((e.trans Equiv.ulift).sumCongr Equiv.ulift).trans
    ((unionLabels n m).trans Equiv.ulift.symm)

theorem relabel_comp_relabel {I I' I'' : Type u} [Finite I] [Nonempty I] [Finite I'] [Nonempty I']
    [Finite I''] [Nonempty I''] {φ : I' → I} {φ' : I'' → I'} {ψ : I'' → I} (h : φ ∘ φ' = ψ) :
    relabel (X := X) φ ≫ relabel φ' = relabel ψ := by
  subst h
  rfl

/-- The tuple with the further labels. -/
def furtherTuple : SubsetFamily.tuples X J ≅ .tuples X (Labels.{u} n) where
  hom := relabel e.symm
  inv := relabel e
  hom_inv_id := relabel_comp_relabel e.symm_comp_self
  inv_hom_id := relabel_comp_relabel e.self_comp_symm

theorem joinLabels_comp_right : (joinLabels (X := X) (allLabels (m := m) e)).hom ≫
    relabel (fun i : Labels.{u} m => ⟨rightLabel n m i.down⟩) = union.snd :=
  (joinLabels (X := X) (allLabels (m := m) e)).hom_inv_id_assoc union.snd

theorem joinLabels_comp_left : (joinLabels (X := X) (allLabels (m := m) e)).hom ≫
    relabel (fun i : Labels.{u} n => ⟨leftLabel n m i.down⟩) =
      union.fst ≫ (furtherTuple e).hom := by
  refine Eq.trans (congrArg (_ ≫ ·) ?_) ((joinLabels (X := X) (allLabels (m := m)
    e)).hom_inv_id_assoc (union.fst ≫ (furtherTuple e).hom))
  refine congrArg (relabel (X := X)) (funext fun i => ?_)
  change (⟨leftLabel n m i.down⟩ : Labels.{u} (n + m + 1)) = ⟨leftLabel n m (e (e.symm i)).down⟩
  rw [e.apply_symm_apply]

variable {t : J → J} {s : Labels.{u} m → Labels.{u} m}

theorem furtherTuple_relabel {τ : Labels.{u} n → Labels.{u} n} (h : ∀ j, τ (e j) = e (t j)) :
    (furtherTuple (X := X) e).hom ≫ relabel τ = relabel t ≫ (furtherTuple e).hom := by
  refine (relabel_comp_relabel (funext fun i => ?_)).trans (relabel_comp_relabel rfl).symm
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [Function.comp_apply, Function.comp_apply, h, e.symm_apply_apply, e.symm_apply_apply]

theorem joinLabels_relabel {τ : Labels.{u} (n + m + 1) → Labels.{u} (n + m + 1)}
    (h : ∀ j, τ (allLabels e (.inl j)) = allLabels e (.inl (t j)))
    (h' : ∀ i, τ (allLabels e (.inr i)) = allLabels e (.inr (s i))) :
    (joinLabels (X := X) (allLabels (m := m) e)).hom ≫ relabel τ =
      relabelPair t s ≫ (joinLabels (allLabels e)).hom := by
  rw [← Iso.comp_inv_eq, Category.assoc, ← Iso.eq_inv_comp]
  refine SubsetFamily.Hom.ext ?_
  ext R y
  refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
  · exact congrArg y (h j)
  · exact congrArg y (h' i)

end Labels

/-- A permutation of labels. -/
def permutation {n : ℕ} (s : Equiv.Perm (Labels.{u} n)) :
    (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨n, Fin.elim0⟩ :=
  (⟨fun i => (s ⟨i⟩).down, fun i => ⟨(s.symm ⟨i⟩).down, congrArg ULift.down
    (s.apply_symm_apply ⟨i⟩)⟩, fun i => i.elim0⟩ : NewLabels.Hom _ _)

instance {n : ℕ} (s : Equiv.Perm (Labels.{u} n)) : IsIso (permutation s) :=
  ⟨permutation s.symm,
    NewLabels.Hom.ext (funext fun i => congrArg ULift.down (s.symm_apply_apply ⟨i⟩)),
    NewLabels.Hom.ext (funext fun i => congrArg ULift.down (s.apply_symm_apply ⟨i⟩))⟩

variable (X) (W : Prestack k)

section Spreads

variable {J J' Q Q' : NewLabels.{u + 1} 0} (t : J ⟶ J') (s : Q ⟶ Q')

theorem map_union_comp_firstLabels :
    (labelledSpreads X W).map (NewLabels.union.map ((t, s) : (J, Q) ⟶ (J', Q'))).op ≫
        (firstLabels X W).app (op (J, Q)) =
      (firstLabels X W).app (op (J', Q')) ≫ (labelledSpreads X W).map t.op :=
  (firstLabels X W).naturality (Quiver.Hom.op ((t, s) : (J, Q) ⟶ (J', Q')))

theorem map_union_comp_secondLabels :
    (labelledSpreads X W).map (NewLabels.union.map ((t, s) : (J, Q) ⟶ (J', Q'))).op ≫
        (secondLabels X W).app (op (J, Q)) =
      (secondLabels X W).app (op (J', Q')) ≫ (labelledSpreads X W).map s.op :=
  (secondLabels X W).naturality (Quiver.Hom.op ((t, s) : (J, Q) ⟶ (J', Q')))

end Spreads

section Families

variable {A : SubsetFamily X} {I I' : Type u} [Finite I] [Nonempty I] [Finite I'] [Nonempty I']

/-- The tuple of a family of tuples, with other labels. -/
theorem map_comp_spreadDiagonal {f : A ⟶ .tuples X I} {φ : I' → I} {g : A ⟶ .tuples X I'}
    (h : f ≫ relabel φ = g) :
    ((spreads X W).map f ≫ (tuplesSpreadIso X W I).hom) ≫ spreadDiagonal X W φ =
      (spreads X W).map g ≫ (tuplesSpreadIso X W I').hom := by
  subst h
  rw [Functor.map_comp, Category.assoc, Category.assoc, map_relabel_comp_tuplesSpreadIso]

/-- The set of the entries of a family of tuples. -/
theorem map_toSubsets_eq (f : A ≅ .tuples X I) :
    (spreads X W).map (toSubsets A) ≫ (allSpreadIso X W).hom =
      ((spreads X W).map f.hom ≫ (tuplesSpreadIso X W I).hom) ≫ spreadRange X W I := by
  rw [← iso_comp_toSubsets f, Functor.map_comp, Category.assoc, map_toSubsets_allSpreadIso,
    Category.assoc]

end Families

section Spans

variable (m : ℕ) {κ : Type*} {J : κ → Type u} [∀ i, Finite (J i)] [∀ i, Nonempty (J i)]
  {n : κ → ℕ} (e : ∀ i, J i ≃ Labels.{u} (n i))

/-- The given tuple as a tuple with labels. -/
def secondTuple : (spreads X W).obj (.tuples X (Labels.{u} m)) ⟶
    (labelledSpreads X W).obj (op ⟨m, Fin.elim0⟩) :=
  (tuplesSpreadIso X W (Labels.{u} m)).hom

instance : IsIso (secondTuple X W m) :=
  (tuplesSpreadIso X W (Labels.{u} m)).isIso_hom

theorem map_relabel_comp_secondTuple (s : Equiv.Perm (Labels.{u} m)) :
    (spreads X W).map (relabel s) ≫ secondTuple X W m =
      secondTuple X W m ≫ (labelledSpreads X W).map (permutation s).op :=
  map_relabel_comp_tuplesSpreadIso s

/-- **Pairs of tuples as tuples with two sets of labels.** -/
def labelSpans : SpanMaps (Y := (labelledSpreads X W).obj (op ⟨m, Fin.elim0⟩))
    (Z := fun J => (labelledSpreads X W).obj (op J))
    (V := fun J => (labelledSpreads X W).obj (op (NewLabels.union.obj (J, ⟨m, Fin.elim0⟩))))
    (fun J => (secondLabels X W).app (op (J, ⟨m, Fin.elim0⟩)))
    (fun J => (firstLabels X W).app (op (J, ⟨m, Fin.elim0⟩)))
    (fun J => spreadRange X W (Labels.{u} J.card))
    (fun J => spreadRange X W (Labels.{u} (NewLabels.union.obj (J, ⟨m, Fin.elim0⟩)).card))
    (fun i => (spreads X W).map
      (union.snd : union (.tuples X (J i)) (.tuples X (Labels.{u} m)) ⟶ _))
    (fun i => (spreads X W).map
      (union.fst : union (.tuples X (J i)) (.tuples X (Labels.{u} m)) ⟶ _))
    (fun i => (spreads X W).map (toSubsets (.tuples X (J i))))
    (fun i => (spreads X W).map (toSubsets (union (.tuples X (J i)) (.tuples X (Labels.{u} m)))))
    (allSpreadIso X W).hom (secondTuple X W m) where
  index i := ⟨n i, Fin.elim0⟩
  second i := (spreads X W).map (furtherTuple (e i)).hom ≫ (tuplesSpreadIso X W _).hom
  map i := (spreads X W).map (joinLabels (allLabels (m := m) (e i))).hom ≫
    (tuplesSpreadIso X W _).hom
  map_comp_first i := map_comp_spreadDiagonal X W (joinLabels_comp_right (e i))
  map_comp_second i := (map_comp_spreadDiagonal X W (joinLabels_comp_left (e i))).trans
    ((congrArg (· ≫ _) ((spreads X W).map_comp _ _)).trans (Category.assoc _ _ _))
  base_second i := map_toSubsets_eq X W (furtherTuple (e i))
  base_map i := map_toSubsets_eq X W (joinLabels (allLabels (e i)))

section Permutations

variable {i : κ} {t : J i → J i} {s : Labels.{u} m → Labels.{u} m}
  {f : (⟨n i, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨n i, Fin.elim0⟩}
  {g : (⟨m, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨m, Fin.elim0⟩}
  (hf : ∀ j, ULift.up (NewLabels.Hom.label f (e i j).down) = e i (t j))
  (hg : ∀ j, ULift.up (NewLabels.Hom.label g (ULift.down j)) = s j)

include hf

theorem second_labelSpans_map : (labelSpans X W m e).second i ≫ (labelledSpreads X W).map f.op =
    (spreads X W).map (relabel t) ≫ (labelSpans X W m e).second i :=
  (map_comp_spreadDiagonal X W (furtherTuple_relabel (e i) hf)).trans ((congrArg (· ≫ _)
    ((spreads X W).map_comp _ _)).trans (Category.assoc _ _ _))

include hg

theorem map_labelSpans_map : (labelSpans X W m e).map i ≫ (labelledSpreads X W).map
      (NewLabels.union.map
        ((f, g) : ((⟨n i, Fin.elim0⟩, ⟨m, Fin.elim0⟩) : NewLabels 0 × NewLabels 0) ⟶ (_, _))).op =
    (spreads X W).map (relabelPair t s) ≫ (labelSpans X W m e).map i := by
  refine (map_comp_spreadDiagonal X W (joinLabels_relabel (e i) (fun j => ?_) fun j => ?_)).trans
    ((congrArg (· ≫ _) ((spreads X W).map_comp _ _)).trans (Category.assoc _ _ _))
  · exact congrArg ULift.up ((NewLabels.union_map_left _ _).trans
      (congrArg (leftLabel (n i) m) (congrArg ULift.down (hf j))))
  · exact congrArg ULift.up ((NewLabels.union_map_right _ _).trans
      (congrArg (rightLabel (n i) m) (congrArg ULift.down (hg j))))

end Permutations

end Spans

variable [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {𝒞 : Type*} [Category* 𝒞]
  (N : 𝒞 ⥤ ColoursQCoh hm (ranSpread X W))

/-- Couniversal arrows over the tuples with two sets of labels. -/
abbrev LabelArrows {Q : NewLabels.{u + 1} 0}
    (C : ColoursQCoh hm ((labelledSpreads X W).obj (op Q))) (R : 𝒞 ⥤ 𝒞) :=
  PairArrows (colourPullbacks hm) (firstLabels X W) (secondLabels X W)
    (fun J => spreadRange X W (Labels.{u} J.card)) N C R

namespace LabelArrows

variable {X W N}

section Symmetry

variable {Q : NewLabels.{u + 1} 0} {C C' : ColoursQCoh hm ((labelledSpreads X W).obj (op Q))}
  {R R' : 𝒞 ⥤ 𝒞}

/-- The arrows do not depend on the order of the further labels. -/
def IsSymmetric (θ : LabelArrows X W N C R) : Prop :=
  ∀ {J : NewLabels.{u + 1} 0} (t : J ⟶ J) [IsIso t], CouniversalArrows.IsNaturalAlong θ (j := J)
    (r := (labelledSpreads X W).map t.op)
    (s := (labelledSpreads X W).map (NewLabels.union.map ((t, 𝟙 Q) : (J, Q) ⟶ (J, Q))).op)
    ((map_union_comp_secondLabels X W t (𝟙 Q)).trans
      (congrArg (_ ≫ ·) ((labelledSpreads X W).map_id _)))
    (map_union_comp_firstLabels X W t (𝟙 Q)) (labelledSpreads_map_comp_spreadRange X W t)
    (labelledSpreads_map_comp_spreadRange X W _)

/-- Two systems of arrows are compatible with a map of sheaves over a permutation of their labels,
and with a map of the values of the functors. -/
def IsCompatibleWith (θ : LabelArrows X W N C R) (θ' : LabelArrows X W N C' R') (s : Q ⟶ Q)
    (f : C ⟶ ((colourPullbacks hm).map ((labelledSpreads X W).map s.op)).obj C') {G : 𝒞}
    (ρ : R'.obj G ⟶ R.obj G) : Prop :=
  CouniversalArrows.IsCompatible θ θ' f
    (s := fun J => (labelledSpreads X W).map (NewLabels.union.map ((𝟙 J, s) : (J, Q) ⟶ (J, Q))).op)
    (fun J => map_union_comp_secondLabels X W (𝟙 J) s)
    (fun J => (map_union_comp_firstLabels X W (𝟙 J) s).trans
      (congrArg (_ ≫ ·) ((labelledSpreads X W).map_id _)))
    (fun _ => labelledSpreads_map_comp_spreadRange X W _) ρ

end Symmetry

variable {m : ℕ} {C C' : ColoursQCoh hm ((labelledSpreads X W).obj (op ⟨m, Fin.elim0⟩))}
  {R R' : 𝒞 ⥤ 𝒞} {κ : Type*} {J : κ → Type u} [∀ i, Finite (J i)] [∀ i, Nonempty (J i)]
  {n : κ → ℕ} (e : ∀ i, J i ≃ Labels.{u} (n i))

instance (i : κ) : ((colourPullbacks hm).map ((labelSpans X W m e).second i)).IsEquivalence :=
  have : IsIso ((labelSpans X W m e).second i) :=
    ((spreads X W).mapIso (furtherTuple (e i)) ≪≫ tuplesSpreadIso X W _).isIso_hom
  isEquivalence_pullbackColourMap_of_isIso hm _

instance (i : κ) : ((colourPullbacks hm).map ((labelSpans X W m e).map i)).IsEquivalence :=
  have : IsIso ((labelSpans X W m e).map i) :=
    ((spreads X W).mapIso (joinLabels (allLabels (e i))) ≪≫ tuplesSpreadIso X W _).isIso_hom
  isEquivalence_pullbackColourMap_of_isIso hm _

/-- The arrows near the entries of pairs of tuples. -/
def toTuples (θ : LabelArrows X W N (Q := ⟨m, Fin.elim0⟩) C R) :
    TupleArrows hm W J (N ⋙ (colourPullbacks hm).map (allSpreadIso X W).hom)
      (((colourPullbacks hm).map (secondTuple X W m)).obj C) R :=
  CouniversalArrows.transport (labelSpans X W m e) θ

variable {e} {θ : LabelArrows X W N (Q := ⟨m, Fin.elim0⟩) C R}

theorem IsSymmetric.toTuples (h : IsSymmetric θ) : (toTuples e θ).IsSymmetric := by
  intro i t
  let f := permutation ((e i).permCongr t)
  have hf (j : J i) : ULift.up (NewLabels.Hom.label f (e i j).down) = e i (t j) :=
    congrArg (fun j => e i (t j)) ((e i).symm_apply_apply j)
  exact CouniversalArrows.IsNaturalAlong.transport (φ := labelSpans X W m e) (h f) _ _ _ _
    (second_labelSpans_map X W m e hf) (map_labelSpans_map X W m e hf fun _ => rfl)

/-- Maps near tuples come from maps over the tuples with labels, and compatibility does. -/
theorem exists_isCompatibleWith_toTuples (s : Equiv.Perm (Labels.{u} m))
    (f' : ((colourPullbacks hm).map (secondTuple X W m)).obj C ⟶
      ((colourPullbacks hm).map ((spreads X W).map (relabel s))).obj
        (((colourPullbacks hm).map (secondTuple X W m)).obj C')) :
    ∃ f : C ⟶ ((colourPullbacks hm).map ((labelledSpreads X W).map (permutation s).op)).obj C',
      ∀ {R R'} (θ : LabelArrows X W N C R) (θ' : LabelArrows X W N C' R') {G : 𝒞}
        (ρ : R'.obj G ⟶ R.obj G), IsCompatibleWith θ θ' (permutation s) f ρ →
          (toTuples e θ).IsCompatibleWith (toTuples e θ') s f' ρ := by
  have : ((colourPullbacks hm).map (secondTuple X W m)).IsEquivalence :=
    isEquivalence_pullbackColourMap_of_isIso hm _
  have h := fun hs hs₁ hv => CouniversalArrows.exists_isCompatible_transport
    (F := colourPullbacks hm) (C := 𝒞) (c := C) (c' := C') (labelSpans X W m e)
    (r := (labelledSpreads X W).map (permutation s).op)
    (s := fun J => (labelledSpreads X W).map
      (NewLabels.union.map ((𝟙 J, permutation s) : (J, _) ⟶ (J, _))).op)
    hs hs₁ hv (r' := (spreads X W).map (relabel s)) f'
    (s' := fun _ => (spreads X W).map (relabelPair id s))
    (fun _ => map_relabelPair_snd W id s)
    (fun _ => (map_relabelPair_fst W id s).trans (congrArg (_ ≫ ·) (map_relabel_id W)))
    (fun _ => map_relabelPair_toSubsets W Function.surjective_id s.surjective)
    (map_relabel_comp_secondTuple X W m s)
    (fun i => map_labelSpans_map X W m e (i := i) (t := id) (fun _ => rfl) fun _ => rfl)
  obtain ⟨f, hf⟩ := h (fun J => map_union_comp_secondLabels X W (𝟙 J) (permutation s))
    (fun J => (map_union_comp_firstLabels X W (𝟙 J) (permutation s)).trans
      (congrArg (_ ≫ ·) ((labelledSpreads X W).map_id _)))
    (fun J => labelledSpreads_map_comp_spreadRange X W _)
  exact ⟨f, fun θ θ' _ ρ H => hf θ θ' ρ H⟩

/-- The arrows near tuples are natural in the given sheaf. -/
theorem isMap_toTuples {θ' : LabelArrows X W N (Q := ⟨m, Fin.elim0⟩) C' R'} {f : C ⟶ C'} {G : 𝒞}
    {ρ : R'.obj G ⟶ R.obj G} (H : CouniversalArrows.IsMap θ θ' f ρ) :
    CouniversalArrows.IsMap (toTuples e θ) (toTuples e θ')
      (((colourPullbacks hm).map (secondTuple X W m)).map f) ρ :=
  H.transport (φ := labelSpans X W m e)

end LabelArrows

variable {X W N}

/-- **Couniversal arrows near the entries of tuples** from those over the tuples with two sets of
labels. -/
theorem exists_tupleArrows_of_labelArrows {m : ℕ} {κ : Type*} (J : κ → Type u)
    [∀ i, Finite (J i)] [∀ i, Nonempty (J i)] :
    ∃ E : ∀ {C : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))} {R : 𝒞 ⥤ 𝒞}
        (_ : LabelArrows X W N (Q := ⟨m, Fin.elim0⟩) C R), TupleArrows hm W J
          (N ⋙ (colourPullbacks hm).map (allSpreadIso X W).hom)
            (((colourPullbacks hm).map (tuplesSpreadIso X W (Labels.{u} m)).hom).obj C) R,
      (∀ {C R} (θ : LabelArrows X W N (Q := ⟨m, Fin.elim0⟩) C R), LabelArrows.IsSymmetric θ →
        (E θ).IsSymmetric) ∧
      (∀ {C C' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))} (s : Equiv.Perm (Labels.{u} m))
        f, ∃ (t : (⟨m, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨m, Fin.elim0⟩) (_ : IsIso t)
          (f₀ : C ⟶ ((colourPullbacks hm).map ((labelledSpreads X W).map t.op)).obj C'),
          ∀ {R R'} (θ : LabelArrows X W N (Q := ⟨m, Fin.elim0⟩) C R)
            (θ' : LabelArrows X W N (Q := ⟨m, Fin.elim0⟩) C' R') {G : 𝒞} (ρ : R'.obj G ⟶ R.obj G),
            LabelArrows.IsCompatibleWith θ θ' t f₀ ρ → (E θ).IsCompatibleWith (E θ') s f ρ) ∧
      ∀ {C C' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))} (f : C ⟶ C') {R R'}
        (θ : LabelArrows X W N (Q := ⟨m, Fin.elim0⟩) C R)
        (θ' : LabelArrows X W N (Q := ⟨m, Fin.elim0⟩) C' R') {G : 𝒞} (ρ : R'.obj G ⟶ R.obj G),
        CouniversalArrows.IsMap θ θ' f ρ → CouniversalArrows.IsMap (E θ) (E θ')
          (((colourPullbacks hm).map (tuplesSpreadIso X W (Labels.{u} m)).hom).map f) ρ := by
  have h (i : κ) : ∃ n, Nonempty (J i ≃ Labels.{u} n) := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (J i)
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.2
      (Fin.pos_iff_nonempty.2 ⟨e (Classical.arbitrary (J i))⟩)
    exact ⟨n, ⟨e.trans Equiv.ulift.symm⟩⟩
  choose n e using h
  exact ⟨fun θ => θ.toTuples fun i => (e i).some, fun _ h => h.toTuples,
    fun s f => ⟨permutation s, inferInstance, LabelArrows.exists_isCompatibleWith_toTuples s f⟩,
    fun _ _ _ _ _ _ _ H => LabelArrows.isMap_toTuples H⟩

end SatakeTheory.CoarseFunctor

end
