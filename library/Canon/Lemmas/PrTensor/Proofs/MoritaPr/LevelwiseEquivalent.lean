import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CompletionDescent
import Canon.Lemmas.HigherCat.FullSubcomplexComparison
import Canon.PrTensor.Presentation.MoritaPr

/-!
# Levelwise equivalence is an equivalence relation

Levelwise equivalence of functors from Segal's category to n-uple simplicial spaces is symmetric and
transitive, whatever the universes of the spaces, and natural bijections are such equivalences.  So
a functor is levelwise equivalent to its lifts to larger universes.

## Main results

* `PrTensor.isLevelwiseEquivalent_of_eqvGen`: zigzags of levelwise weak equivalences.
* `PrTensor.isLevelwiseEquivalent_of_isBijective`: natural bijections.
* `PrTensor.IsLevelwiseEquivalent.symm`, `PrTensor.IsLevelwiseEquivalent.trans`.
-/

universe w v v' v''

open CategoryTheory HigherCat HigherCat.Bridge ComparisonTheorems.TCPresentation
open BraidedDualizability.BrTensModel.Small (UTrans)

namespace PrTensor

section Diagrams

variable {J : Type} [SmallCategory J]

/-- Levelwise weakly equivalent diagrams have levelwise weak equivalences to the same injectively
fibrant diagrams. -/
theorem exists_isWeakEquivalence_iff {D D' X : J ⥤ SSet.{w}} (hX : Canon.IsInjectivelyFibrant X)
    (f : D ⟶ D') (hf : ∀ j, IsWeakEquivalence (f.app j)) :
    (∃ a : D ⟶ X, ∀ j, IsWeakEquivalence (a.app j)) ↔
      ∃ b : D' ⟶ X, ∀ j, IsWeakEquivalence (b.app j) := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ⟨f ≫ b, fun j ↦ (hf j).comp (hb j)⟩⟩
  obtain ⟨c, hc⟩ := (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
    (fun j ↦ (isWeakEquivalence_iff _).2 (hf j)) hX).bijective_mapπ₀.2
      (SSet.π₀.mk (Canon.mapSpace.ofHom a))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨b, rfl⟩ := Canon.mapSpace.ofHom_surjective x
  rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at hc
  obtain ⟨H, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hX hc
  exact ⟨b, fun j ↦ (hf j).of_comp_left
    ((isWeakEquivalence_iff_of_homotopy (H.app j) (h₀ j) (h₁ j)).2 (ha j))⟩

/-- Diagrams joined by a zigzag of levelwise weak equivalences have such maps to a third one. -/
theorem exists_cospan_of_eqvGen {D D' : J ⥤ SSet.{w}}
    (h : Relation.EqvGen (fun X Y : J ⥤ SSet.{w} ↦ ∃ f : X ⟶ Y, ∀ j, IsWeakEquivalence (f.app j))
      D D') :
    ∃ (X : J ⥤ SSet.{w}) (a : D ⟶ X) (b : D' ⟶ X),
      ∀ j, IsWeakEquivalence (a.app j) ∧ IsWeakEquivalence (b.app j) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{w}
  obtain ⟨X, i, -, hX, hi⟩ := Canon.InjectiveReplacement.exists_replacement (Y := D ⋙ R)
    fun j ↦ hR _
  have key : (∃ a : D ⟶ X, ∀ j, IsWeakEquivalence (a.app j)) ↔
      ∃ b : D' ⟶ X, ∀ j, IsWeakEquivalence (b.app j) := by
    clear hi i
    induction h with
    | rel Y Z h => exact exists_isWeakEquivalence_iff hX h.choose h.choose_spec
    | refl Y => rfl
    | symm Y Z _ ih => exact ih.symm
    | trans Y Z W _ _ ih ih' => exact ih.trans ih'
  have ha : ∀ j, IsWeakEquivalence ((Functor.whiskerLeft D η ≫ i).app j) := fun j ↦
    (hη (D.obj j)).comp ((isWeakEquivalence_iff _).1 (hi j))
  obtain ⟨b, hb⟩ := key.1 ⟨_, ha⟩
  exact ⟨X, _, b, fun j ↦ ⟨ha j, hb j⟩⟩

/-- A levelwise weak equivalence of diagrams lifts to a larger universe. -/
theorem exists_ulift_map {X Y : J ⥤ SSet.{w}} (f : X ⟶ Y) (hf : ∀ j, IsWeakEquivalence (f.app j)) :
    ∃ g : X ⋙ SSet.uliftFunctor.{v} ⟶ Y ⋙ SSet.uliftFunctor.{v},
      ∀ j, IsWeakEquivalence (g.app j) :=
  ⟨Functor.whiskerRight f _, fun j ↦ (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff.{v} _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (hf j)))⟩

/-- Two successive lifts of a diagram to larger universes can be exchanged. -/
theorem exists_ulift_swap (D : J ⥤ SSet.{w}) :
    ∃ g : (D ⋙ SSet.uliftFunctor.{v}) ⋙ SSet.uliftFunctor.{v'} ⟶
        (D ⋙ SSet.uliftFunctor.{v'}) ⋙ SSet.uliftFunctor.{v},
      ∀ j, IsWeakEquivalence (g.app j) := by
  refine ⟨{ app j := { app _ := ↾fun x ↦ ⟨⟨x.down.down⟩⟩ } }, fun j ↦ ?_⟩
  exact isWeakEquivalence_of_uhom (X := D.obj j) (X' := D.obj j)
    (Y := ((D ⋙ SSet.uliftFunctor.{v}) ⋙ SSet.uliftFunctor.{v'}).obj j)
    (Y' := ((D ⋙ SSet.uliftFunctor.{v'}) ⋙ SSet.uliftFunctor.{v}).obj j)
    (S := ⟨fun _ x ↦ ⟨⟨x⟩⟩, fun _ _ ↦ rfl⟩) (T := ⟨fun _ x ↦ ⟨⟨x⟩⟩, fun _ _ ↦ rfl⟩)
    (fun _ ↦ (Equiv.ulift.trans Equiv.ulift).symm.bijective)
    (fun _ ↦ (Equiv.ulift.trans Equiv.ulift).symm.bijective) (fun _ _ ↦ rfl)
    (isWeakEquivalence_id _)

/-- Levelwise equivalence of diagrams of any universes is transitive. -/
theorem exists_cospan_trans {D : J ⥤ SSet.{v}} {E : J ⥤ SSet.{v'}} {F : J ⥤ SSet.{v''}}
    {X : J ⥤ SSet.{max v v'}} {Y : J ⥤ SSet.{max v' v''}}
    (a : D ⋙ SSet.uliftFunctor.{v'} ⟶ X) (b : E ⋙ SSet.uliftFunctor.{v} ⟶ X)
    (c : E ⋙ SSet.uliftFunctor.{v''} ⟶ Y) (d : F ⋙ SSet.uliftFunctor.{v'} ⟶ Y)
    (hab : ∀ j, IsWeakEquivalence (a.app j) ∧ IsWeakEquivalence (b.app j))
    (hcd : ∀ j, IsWeakEquivalence (c.app j) ∧ IsWeakEquivalence (d.app j)) :
    ∃ (Z : J ⥤ SSet.{max v v''}) (a : D ⋙ SSet.uliftFunctor.{v''} ⟶ Z)
      (b : F ⋙ SSet.uliftFunctor.{v} ⟶ Z),
      ∀ j, IsWeakEquivalence (a.app j) ∧ IsWeakEquivalence (b.app j) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{max v v''}
  let r (X Y : J ⥤ SSet.{max v v' v''}) : Prop := ∃ f : X ⟶ Y, ∀ j, IsWeakEquivalence (f.app j)
  have hDE : Relation.EqvGen r _ _ := .trans _ _ _
    (.rel _ _ (exists_ulift_map.{max v v', v''} a fun j ↦ (hab j).1))
    (.symm _ _ (.rel _ _ (exists_ulift_map.{max v v', v''} b fun j ↦ (hab j).2)))
  have hEF : Relation.EqvGen r _ _ := .trans _ _ _
    (.rel _ _ (exists_ulift_map.{max v' v'', v} c fun j ↦ (hcd j).1))
    (.symm _ _ (.rel _ _ (exists_ulift_map.{max v' v'', v} d fun j ↦ (hcd j).2)))
  have hDF : Relation.EqvGen r _ _ := .trans _ _ _ (.rel _ _ (exists_ulift_swap.{v, v'', v'} D))
    (.trans _ _ _ hDE (.trans _ _ _ (.rel _ _ (exists_ulift_swap.{v', v, v''} E))
      (.trans _ _ _ hEF (.rel _ _ (exists_ulift_swap.{v'', v', v} F)))))
  have hη' (G : J ⥤ SSet.{max v v''}) : ∃ g : G ⟶ G ⋙ R, ∀ j, IsWeakEquivalence (g.app j) :=
    ⟨Functor.whiskerLeft G η, fun j ↦ hη _⟩
  obtain ⟨g, hg⟩ := hη' (D ⋙ SSet.uliftFunctor.{v''})
  obtain ⟨g', hg'⟩ := hη' (F ⋙ SSet.uliftFunctor.{v})
  obtain ⟨S, s, t, -, hs, ht⟩ := exists_span_of_ulift.{max v v'', v'} (fun j ↦ hR _) (fun j ↦ hR _)
    (.trans _ _ _ (.symm _ _ (.rel _ _ (exists_ulift_map g hg)))
      (.trans _ _ _ hDF (.rel _ _ (exists_ulift_map g' hg'))))
  exact exists_cospan_of_eqvGen (.trans _ _ _ (.rel _ _ ⟨g, hg⟩)
    (.trans _ _ _ (.symm _ _ (.rel _ _ ⟨s, hs⟩)) (.trans _ _ _ (.rel _ _ ⟨t, ht⟩)
      (.symm _ _ (.rel _ _ ⟨g', hg'⟩)))))

end Diagrams

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v'} n} {C : SegalGamma ⥤ NUpleSimplicialSpace.{v''} n}

/-- The lift of a functor from Segal's category, read as a diagram. -/
def uncurryUlift (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n) :
    Functor.uncurry.obj (A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v'}) ≅
      Functor.uncurry.obj A ⋙ SSet.uliftFunctor.{v'} :=
  NatIso.ofComponents fun _ ↦ Iso.refl _

/-- Functors from Segal's category are levelwise equivalent when the diagrams are. -/
theorem isLevelwiseEquivalent_iff : IsLevelwiseEquivalent A B ↔
    ∃ (X : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{max v v'})
      (a : Functor.uncurry.obj A ⋙ SSet.uliftFunctor.{v'} ⟶ X)
      (b : Functor.uncurry.obj B ⋙ SSet.uliftFunctor.{v} ⟶ X),
      ∀ j, IsWeakEquivalence (a.app j) ∧ IsWeakEquivalence (b.app j) :=
  ⟨fun ⟨X, a, b, h⟩ ↦ ⟨Functor.uncurry.obj X, (uncurryUlift A).inv ≫ Functor.uncurry.map a,
    (uncurryUlift B).inv ≫ Functor.uncurry.map b, fun j ↦
      ⟨(isWeakEquivalence_of_isIso _).comp (h j.1 j.2).1,
        (isWeakEquivalence_of_isIso _).comp (h j.1 j.2).2⟩⟩,
  fun ⟨X, a, b, h⟩ ↦ ⟨Functor.curry.obj X,
    (Functor.currying.unitIso.app _).hom ≫ Functor.curry.map ((uncurryUlift A).hom ≫ a),
    (Functor.currying.unitIso.app _).hom ≫ Functor.curry.map ((uncurryUlift B).hom ≫ b), fun m K ↦
      ⟨(isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_of_isIso _).comp (h (m, K)).1),
        (isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_of_isIso _).comp (h (m, K)).2)⟩⟩⟩

/-- Levelwise equivalence is reflexive. -/
theorem IsLevelwiseEquivalent.refl (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n) :
    IsLevelwiseEquivalent A A :=
  ⟨_, 𝟙 _, 𝟙 _, fun _ _ ↦ ⟨isWeakEquivalence_of_isIso _, isWeakEquivalence_of_isIso _⟩⟩

/-- Levelwise equivalence is symmetric. -/
theorem IsLevelwiseEquivalent.symm (h : IsLevelwiseEquivalent A B) : IsLevelwiseEquivalent B A :=
  let ⟨X, a, b, h⟩ := h
  ⟨X, b, a, fun m K ↦ (h m K).symm⟩

/-- Functors joined by a zigzag of levelwise weak equivalences are levelwise equivalent. -/
theorem isLevelwiseEquivalent_of_eqvGen {A B : SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
    (h : Relation.EqvGen (fun X Y : SegalGamma ⥤ NUpleSimplicialSpace.{v} n ↦
      ∃ f : X ⟶ Y, ∀ m K, IsWeakEquivalence ((f.app m).app K)) A B) :
    IsLevelwiseEquivalent A B := by
  obtain ⟨X, a, b, h⟩ := exists_cospan_of_eqvGen (eqvGen_uncurry h)
  obtain ⟨a, ha⟩ := exists_ulift_map.{v, v} a fun j ↦ (h j).1
  obtain ⟨b, hb⟩ := exists_ulift_map.{v, v} b fun j ↦ (h j).2
  exact isLevelwiseEquivalent_iff.2 ⟨_, a, b, fun j ↦ ⟨ha j, hb j⟩⟩

/-- Levelwise equivalence is transitive. -/
theorem IsLevelwiseEquivalent.trans (h : IsLevelwiseEquivalent A B)
    (h' : IsLevelwiseEquivalent B C) : IsLevelwiseEquivalent A C := by
  obtain ⟨X, a, b, hab⟩ := isLevelwiseEquivalent_iff.1 h
  obtain ⟨Y, c, d, hcd⟩ := isLevelwiseEquivalent_iff.1 h'
  exact isLevelwiseEquivalent_iff.2 (exists_cospan_trans a b c d hab hcd)

/-- Natural bijections are levelwise equivalences. -/
theorem isLevelwiseEquivalent_of_isBijective (U : ∀ m, UTrans (A.obj m) (B.obj m))
    (hU : ∀ {m m'} (φ : m ⟶ m'), (U m).Commutes (U m') (A.map φ) (B.map φ))
    (hb : ∀ m, (U m).IsBijective) : IsLevelwiseEquivalent A B :=
  ⟨B ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v},
    { app m :=
      { app K := uliftMap ((U m).app K)
        naturality _ _ f := by
          ext i x
          exact congrArg ULift.up ((U m).natural f i x.down) }
      naturality _ _ φ := by
        ext K i x
        exact congrArg ULift.up (hU φ K i x.down) },
    𝟙 _, fun m K ↦ ⟨have := isIso_uliftMap _ (hb m K); isWeakEquivalence_of_isIso _,
      isWeakEquivalence_id _⟩⟩

/-- A functor is levelwise equivalent to its lift to a larger universe. -/
theorem isLevelwiseEquivalent_ulift (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n) :
    IsLevelwiseEquivalent A (A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v'}) :=
  isLevelwiseEquivalent_of_isBijective
    (fun _ ↦ ⟨fun _ ↦ ⟨fun _ x ↦ ⟨x⟩, fun _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl⟩) (fun _ _ _ _ ↦ rfl)
    fun _ _ _ ↦ Equiv.ulift.symm.bijective

end PrTensor
