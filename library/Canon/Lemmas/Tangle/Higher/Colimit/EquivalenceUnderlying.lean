import Canon.Lemmas.Tangle.Higher.Colimit.SequenceCocone
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Tangle.Higher.BordColimit

/-!
# The sequence of framed tangle categories inside the shifted sequences

The sequence of the underlying `(∞, k)`-categories of framed tangles is, level by level, the
shifted sequence for `m = 0` at the levels of the tangles, so the comparison of its colimit with
framed bordisms is a weak equivalence when the shifted comparisons are.

## Main results

* `HigherTangle.Bridge.isWeakEquivalence_colimitToBord_app_of_desc`.
-/

open CategoryTheory Limits Simplicial Opposite

namespace HigherTangle.Bridge

open HigherBord HigherCat

variable (k : ℕ)

/-- Entries `⦋1⦌` put in after none are entries put in front. -/
theorem prependIndexFunctor_comp_insertIndexIter : ∀ j,
    prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k ⋙ insertIndexIter 0 k j =
      prependIndexFunctor (fun _ : Fin (0 + j) => ⦋1⦌) k
  | 0 => rfl
  | j + 1 => (congrArg (· ⋙ insertIndex (0 + j) k)
      (prependIndexFunctor_comp_insertIndexIter j)).trans
        (prependIndexFunctor_one_succ (0 + j) k).symm

/-- The level of the shifted sequence over a level of the framed tangle categories. -/
noncomputable abbrev underlyingLevel (K : (Fin k → SimplexCategory)ᵒᵖ) :
    Fin 2 × (Fin (0 + k) → SimplexCategory)ᵒᵖ :=
  (1, (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).op.obj K)

variable {k}

/-- Morphisms between equal objects that agree form a commutative square. -/
theorem comp_eqToHom_of_heq {A B A' B' : SSet.{0}} {f : A ⟶ B} {g : A' ⟶ B'} (hA : A = A')
    (hB : B = B') (h : HEq f g) : f ≫ eqToHom hB = eqToHom hA ≫ g := by
  subst hA hB
  rw [eq_of_heq h, eqToHom_refl, Category.comp_id, eqToHom_refl, Category.id_comp]

/-- Composing with the change of an equal target does not change the components. -/
theorem app_comp_eqToHom_heq {D : Type} [SmallCategory D] {F G H : D ⥤ SSet.{0}} (α : F ⟶ G)
    (h : G = H) (X : D) : HEq (α.app X) ((α ≫ eqToHom h).app X) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- Stabilisation at equal indices. -/
theorem stabilisation_app_heq {a b : ℕ} (h : a = b)
    {A : (Fin (a + k) → SimplexCategory)ᵒᵖ} {B : (Fin (b + k) → SimplexCategory)ᵒᵖ}
    (hA : HEq A B) : HEq ((Tang.stabilisationDelooped a k).app A) ((Tang.stabilisationDelooped b k).app B) := by
  subst h
  rw [eq_of_heq hA]

/-- The maps to framed bordisms at equal indices. -/
theorem toBord_app_heq {a b : ℕ} (h : a = b)
    {A : (Fin (a + k) → SimplexCategory)ᵒᵖ} {B : (Fin (b + k) → SimplexCategory)ᵒᵖ}
    (hA : HEq A B) : HEq ((Tang.toBord a k).app A) ((Tang.toBord b k).app B) := by
  subst h
  rw [eq_of_heq hA]

/-- The indices with the entries `⦋1⦌` in front at equal lengths. -/
theorem prepend_obj_heq {a b : ℕ} (h : a = b) (K : (Fin k → SimplexCategory)ᵒᵖ) :
    HEq ((prependIndexFunctor (fun _ : Fin a => ⦋1⦌) k).op.obj K)
      ((prependIndexFunctor (fun _ : Fin b => ⦋1⦌) k).op.obj K) := by
  subst h
  rfl

variable (K : (Fin k → SimplexCategory)ᵒᵖ) (j : ℕ)

/-- The index of the shifted sequence at a stage is the index with `j` entries in front. -/
theorem insertIndexIter_obj_heq :
    HEq ((insertIndexIter 0 k j).op.obj ((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).op.obj K))
      ((prependIndexFunctor (fun _ : Fin j => ⦋1⦌) k).op.obj K) :=
  (heq_of_eq (congrArg op (Functor.congr_obj (prependIndexFunctor_comp_insertIndexIter k j)
    K.unop))).trans (prepend_obj_heq (Nat.zero_add j) K)

/-- The objects of the two sequences at a level agree. -/
theorem tangSequence_obj_underlying :
    ((tangSequence 0 k).obj j).obj (underlyingLevel k K) =
      ((Tang.stabilisationSequence k).obj j).obj K := by
  have key : ∀ {a b : ℕ} (_ : a = b) {A : (Fin (a + k) → SimplexCategory)ᵒᵖ}
      {B : (Fin (b + k) → SimplexCategory)ᵒᵖ}, HEq A B →
        (Tang 0 a k).obj A = (Tang 0 b k).obj B := by
    intro a b h A B hA
    subst h
    rw [eq_of_heq hA]
  exact key (Nat.zero_add j) (insertIndexIter_obj_heq K j)

/-- The maps of the two sequences at a level agree. -/
theorem tangSequence_map_underlying :
    ((tangSequence 0 k).map (homOfLE j.le_succ)).app (underlyingLevel k K) ≫
        eqToHom (tangSequence_obj_underlying K (j + 1)) =
      eqToHom (tangSequence_obj_underlying K j) ≫
        ((Tang.stabilisationSequence k).map (homOfLE j.le_succ)).app K := by
  refine comp_eqToHom_of_heq _ _ ?_
  simp only [tangSequence, Tang.stabilisationSequence, Functor.ofSequence_map_homOfLE_succ]
  refine (heq_of_eq (Tang.stabilisationPointed_app (0 + j) k _).2).trans ?_
  refine (stabilisation_app_heq (Nat.zero_add j) (insertIndexIter_obj_heq K j)).trans ?_
  exact app_comp_eqToHom_heq (Functor.whiskerLeft _ (Tang.stabilisationDelooped j k)) _ K

/-- The maps to framed bordisms agree at a level. -/
theorem tangSequenceCocone_underlying
    (h : (tangSequenceCocone 0 k).pt.obj (underlyingLevel k K) =
      ((PBordFrGamma k k).obj (1 : ℕ)).obj K) :
    ((tangSequenceCocone 0 k).ι.app j).app (underlyingLevel k K) ≫ eqToHom h =
      eqToHom (tangSequence_obj_underlying K j) ≫ (underlyingToBord j k).app K := by
  refine comp_eqToHom_of_heq _ _ ?_
  refine (heq_of_eq (tangSequenceCocone_app 0 k j (underlyingLevel k K))).trans ?_
  refine (comp_eqToHom_heq _ _).trans ?_
  refine (heq_of_eq (Tang.toBordPointed_app (0 + j) k _).2).trans ?_
  refine (toBord_app_heq (Nat.zero_add j) (insertIndexIter_obj_heq K j)).trans ?_
  exact app_comp_eqToHom_heq (Functor.whiskerLeft _ (Tang.toBord j k)) _ K

/-- **Reduction of the first conjunct**: the comparison of the colimit of the framed tangle
categories with framed bordisms is a weak equivalence at a level when the comparison of a colimit
of the shifted sequence for `m = 0` is one over it. -/
theorem isWeakEquivalence_colimitToBord_app_of_desc
    (h : IsWeakEquivalence ((colimit.desc (tangSequence 0 k) (tangSequenceCocone 0 k)).app
      (underlyingLevel k K))) :
    IsWeakEquivalence ((Tang.colimitToBord k).app K) := by
  let ev := (evaluation (Fin 2 × (Fin (0 + k) → SimplexCategory)ᵒᵖ) SSet.{0}).obj
    (underlyingLevel k K)
  let ev' := (evaluation (Fin k → SimplexCategory)ᵒᵖ SSet.{0}).obj K
  have hQ := isColimitOfPreserves ev (colimit.isColimit (tangSequence 0 k))
  have hP := isColimitOfPreserves ev' (colimit.isColimit (Tang.stabilisationSequence k))
  let w : tangSequence 0 k ⋙ ev ≅ Tang.stabilisationSequence k ⋙ ev' :=
    NatIso.ofComponents (fun j => eqToIso (tangSequence_obj_underlying K j)) fun {a b} f => by
      have key : ∀ (a : ℕ) b (hab : a ≤ b),
          (tangSequence 0 k ⋙ ev).map (homOfLE hab) ≫
              eqToHom (tangSequence_obj_underlying K b) =
            eqToHom (tangSequence_obj_underlying K a) ≫
              (Tang.stabilisationSequence k ⋙ ev').map (homOfLE hab) := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => simp [ev, ev']
        | succ b hab ih =>
          rw [show homOfLE (Nat.le_succ_of_le hab) = homOfLE hab ≫ homOfLE b.le_succ from rfl,
            Functor.map_comp, Functor.map_comp, Category.assoc]
          refine (congrArg (_ ≫ ·) (tangSequence_map_underlying K b)).trans ?_
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ih).trans
            (Category.assoc _ _ _))
      exact key a b f.le
  have hY : (tangSequenceCocone 0 k).pt.obj (underlyingLevel k K) =
      ((PBordFrGamma k k).obj (1 : ℕ)).obj K :=
    (Functor.congr_obj (arrowFunctor_comp (deloopIndexUnit 0 k)
      (Functor.uncurry.obj (PBordFrGamma k k))) _).trans
      (Functor.congr_obj (prependIndex_comp_underlyingEm (PBordFrGamma k k) 0) K)
  have e : (hQ.coconePointsIsoOfNatIso hP w).hom ≫ (Tang.colimitToBord k).app K =
      (colimit.desc (tangSequence 0 k) (tangSequenceCocone 0 k)).app (underlyingLevel k K) ≫
        eqToHom hY := by
    refine hQ.hom_ext fun j => ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom_assoc]
    refine Eq.trans ?_ (congrArg (· ≫ eqToHom hY)
      (congr_app (colimit.ι_desc (tangSequenceCocone 0 k) j) (underlyingLevel k K))).symm
      |>.trans (Category.assoc _ _ _)
    refine Eq.trans ?_ (tangSequenceCocone_underlying K j hY).symm
    refine congrArg (eqToHom (tangSequence_obj_underlying K j) ≫ ·) ?_
    unfold Tang.colimitToBord
    change (colimit.ι (Tang.stabilisationSequence k) j ≫ colimit.desc _ _).app K = _
    rw [colimit.ι_desc]
    rfl
  refine (isWeakEquivalence_of_isIso (hQ.coconePointsIsoOfNatIso hP w).hom).of_comp_left ?_
  rw [e]
  exact h.comp (isWeakEquivalence_of_isIso _)

end HigherTangle.Bridge
