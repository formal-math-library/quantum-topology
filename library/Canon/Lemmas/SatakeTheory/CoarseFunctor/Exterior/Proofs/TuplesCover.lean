import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.LanglandsStatement.TuplesPower
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.CoverProducts
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.TupleProducts

/-!
# Perfect covers of the tuples of points

A perfect cover of the de Rham prestack of a scheme gives one of the de Rham prestack of the tuples
of its points, for every finite non-empty set of labels.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isPerfectCover_tuplesDeRham_of_scheme`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands
open AlgebraicGeometry.BeilinsonDrinfeld (power tuple coord power_hom_ext coord_tuple coord_comp)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u}

/-- A map of prestacks that is an isomorphism on points is one. -/
theorem isIso_of_isIso_points [CommRing k] {A B : Prestack k} {f : A ⟶ B}
    (h : IsIso (Hom.points f)) : IsIso f :=
  have : IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map f) := h
  isIso_of_reflects_iso f (ObjectProperty.ι _ ⋙ Over.forget _)

/-- A prestack whose points are pairs of points of two others is their product. -/
theorem isIso_prodLift_of_isPullback [CommRing k] {Z A B : Prestack k} {a : Z ⟶ A} {b : Z ⟶ B}
    (h : IsPullback (Hom.points a) (Hom.points b) A.proj B.proj) : IsIso (prod.lift a b) := by
  have hP := IsPullback.of_hasPullback A.proj B.proj
  refine isIso_of_isIso_points ?_
  have : Hom.points (prod.lift a b) = (h.isoIsPullback _ _ hP).hom := hP.hom_ext
    ((congrArg Hom.points (prod.lift_fst a b)).trans (h.isoIsPullback_hom_fst _ _ hP).symm)
    ((congrArg Hom.points (prod.lift_snd a b)).trans (h.isoIsPullback_hom_snd _ _ hP).symm)
  rw [this]
  exact Iso.isIso_hom _

variable [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- **Perfect covers of the tuples of points** from a perfect cover for one label. -/
theorem exists_isPerfectCover_tuplesDeRham_of_scheme {Y : Prestack k}
    {q : Y ⟶ (schemePrestack X).deRham} (hq : IsPerfectCover q) (ι : Type u) [Finite ι]
    [Nonempty ι] : ∃ (Y' : Prestack k) (q' : Y' ⟶ tuplesDeRham X ι), IsPerfectCover q' := by
  have equiv : ∀ {α β : Type u} (_ : α ≃ β),
      (∃ (Y' : Prestack k) (q' : Y' ⟶ tuplesDeRham X α), IsPerfectCover q') →
        ∃ (Y' : Prestack k) (q' : Y' ⟶ tuplesDeRham X β), IsPerfectCover q' := by
    rintro α β e ⟨Y', q', h⟩
    have : IsIso (tuplesDiagonal X e.symm) := ⟨tuplesDiagonal X e, by
      rw [← tuplesDiagonal_comp, e.symm_comp_self, tuplesDiagonal_id], by
      rw [← tuplesDiagonal_comp, e.self_comp_symm, tuplesDiagonal_id]⟩
    exact ⟨Y', _, h.comp_isIso (tuplesDiagonal X e.symm)⟩
  have point : ∃ (Y' : Prestack k) (q' : Y' ⟶ tuplesDeRham X PUnit.{u + 1}),
      IsPerfectCover q' := by
    have := isIso_of_isIso_points (isIso_points_tuplesToPower X PUnit.{u + 1})
    have : IsIso (tuple fun _ : PUnit.{u + 1} => 𝟙 X) := ⟨coord (𝟙 _) PUnit.unit,
      (coord_comp _ _ _).symm.trans ((congrArg (coord · _) (Category.comp_id _)).trans
        (coord_tuple _ _)), power_hom_ext fun i => (coord_comp _ _ i).trans
          ((congrArg (_ ≫ ·) (coord_tuple _ i)).trans (Category.comp_id _))⟩
    let e : (schemePrestack X).deRham ⟶ (schemeDeRham k).obj (power X PUnit.{u + 1}) :=
      (schemeDeRham k).map (tuple fun _ => 𝟙 X)
    have : IsIso e := Functor.map_isIso (schemeDeRham k) _
    exact ⟨Y, _, (hq.comp_isIso e).comp_isIso (inv (tuplesToPower X PUnit.{u + 1}))⟩
  refine Finite.induction_empty_option (P := fun ι => Nonempty ι → ∃ (Y' : Prestack k)
    (q' : Y' ⟶ tuplesDeRham X ι), IsPerfectCover q') (fun e h hβ => equiv e (h (e.nonempty)))
    (fun h => h.elim fun x => x.elim) (fun {α} _ h _ => ?_) ι ‹_›
  rcases isEmpty_or_nonempty α with h' | h'
  · exact equiv (Equiv.ofUnique _ _) point
  · obtain ⟨Y₁, q₁, h₁⟩ := h h'
    obtain ⟨Y₂, q₂, h₂⟩ := point
    have := isIso_prodLift_of_isPullback (Tori.isPullback_tuplesDiagonal X α PUnit.{u + 1})
    exact equiv (Equiv.optionEquivSumPUnit α).symm ⟨_, _, (h₁.prodMap h₂).comp_isIso (inv (prod.lift
      (tuplesDiagonal X (Sum.inl : α → α ⊕ PUnit.{u + 1}))
      (tuplesDiagonal X (Sum.inr : PUnit.{u + 1} → α ⊕ PUnit.{u + 1}))))⟩

end SatakeTheory.CoarseFunctor
