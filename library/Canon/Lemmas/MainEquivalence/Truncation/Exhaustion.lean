import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.MarkedDescent.Slices
import Canon.Lemmas.InfinityCat.Replacement.Pullback
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Descent along an increasing union

CoCartesian sections over a quasicategory that is the union of a chain of full simplicial subsets,
each closed under targets of edges, are compatible families of sections over the members.

## Main results

* `SatakeTheory.MainEquivalence.descends_of_exhaustion`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace SatakeTheory.MainEquivalence

variable {J : Type u} [LinearOrder J] {K X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- Sections descend along a chain of simplicial subsets one of which is everything. -/
theorem descends_of_eq_top (hq : InnerFibration q) (v : K ⟶ S) (A : Jᵒᵖ ⥤ K.Subcomplex) {j₀ : J}
    (hj₀ : A.obj (op j₀) = ⊤) :
    MarkedPair.Descends q v (replacement.desc (P := A ⋙ Subcomplex.toSSetFunctor)
      { app := fun j => (A.obj j).ι }) := by
  have hA (j : J) : A.obj (op j) ≤ A.obj (op (max j j₀)) := by
    rcases le_total j j₀ with h | h
    · rw [max_eq_right h, hj₀]
      exact le_top
    · rw [max_eq_left h]
  let D : J ⥤ J := Monotone.functor (f := fun j => max j j₀) fun i j h => max_le_max_right j₀ h
  refine replacement.descends_of_shift hq v _ D { app := fun j => homOfLE (le_max_left j j₀) }
    (j₀ := j₀) { app := fun j => homOfLE (le_max_right j j₀) }
    (Functor.whiskerRight (H := D.op ⋙ A) { app := fun j => homOfLE (hA j.unop) }
      Subcomplex.toSSetFunctor)
    (Subcomplex.lift (𝟙 K) (hj₀ ▸ le_top)) rfl (fun i => rfl) (fun i => rfl) fun i => rfl

/-- **CoCartesian sections descend along an exhaustion** of a quasicategory by full simplicial
subsets that are closed under targets. -/
theorem descends_of_exhaustion [Quasicategory K] (hq : IsCoCartesianFibration q) (v : K ⟶ S)
    {P : Jᵒᵖ ⥤ SSet.{u}} (ε : P ⟶ (Functor.const Jᵒᵖ).obj K) (hε : ∀ j, Mono (ε.app j))
    (T : J → Set (K _⦋0⦌))
    (hT : ∀ j, Subcomplex.range (ε.app (op j)) = InfinityCat.fullSubcomplex K (T j))
    (hT' : ∀ j {x y : K _⦋0⦌}, SSet.Edge x y → x ∈ T j → y ∈ T j) (hcov : ∀ x, ∃ j, x ∈ T j) :
    MarkedPair.Descends q v (replacement.desc ε) := by
  refine MarkedPair.descends_of_forall_slice hq _ fun x => ?_
  obtain ⟨j₀, hj₀⟩ := hcov x
  let p := altSlice.forget (SSet.const x : Δ[0] ⟶ K)
  have hle {i j : Jᵒᵖ} (f : i ⟶ j) : Subcomplex.range (ε.app i) ≤ Subcomplex.range (ε.app j) := by
    rintro n _ ⟨y, rfl⟩
    exact ⟨(P.map f).app n y, ConcreteCategory.congr_hom (NatTrans.congr_app (ε.naturality f) n) y⟩
  let A : Jᵒᵖ ⥤ (altSlice (SSet.const x : Δ[0] ⟶ K)).Subcomplex :=
    { obj := fun j => (Subcomplex.range (ε.app j)).preimage p
      map := fun f => homOfLE fun n => Set.preimage_mono (hle f n) }
  have hA : A.obj (op j₀) = ⊤ := by
    refine (Subcomplex.preimage_eq_top_iff _ _).2
      ((hT j₀).symm ▸ range_le_fullSubcomplex _ fun y => ?_)
    obtain ⟨e⟩ := (HomInitial.isStronglyInitial_identity x).nonempty_edge y
    exact hT' j₀ (e.map p) (Set.mem_of_eq_of_mem (SSet.yonedaEquiv_const x) hj₀)
  let α (j : Jᵒᵖ) : (A.obj j : SSet.{u}) ⟶ P.obj j :=
    Subcomplex.fromPreimage _ p ≫ inv (Subcomplex.toRange (ε.app j))
  have hα (j : Jᵒᵖ) : α j ≫ ε.app j = (A.obj j).ι ≫ p := by
    rw [← Subcomplex.toRange_ι (ε.app j), Category.assoc, IsIso.inv_hom_id_assoc]
    rfl
  refine replacement.descends_toBase p hq.1 _ (P' := A ⋙ Subcomplex.toSSetFunctor)
    (ε' := { app := fun j => (A.obj j).ι })
    { app := α
      naturality := fun i j f => ?_ } hα ?_ ?_ (descends_of_eq_top hq.1 _ A hA)
  · refine (cancel_mono (ε.app j)).1 ((Category.assoc _ _ _).trans
      ((congrArg ((A ⋙ Subcomplex.toSSetFunctor).map f ≫ ·) (hα j)).trans ?_))
    exact (hα i).symm.trans ((congrArg (α i ≫ ·) ((ε.naturality f).trans
      (Category.comp_id _)).symm).trans (Category.assoc _ _ _).symm)
  · exact fun i n y z _ h => Subtype.ext h
  · intro i n y z h
    have hz : z ∈ (A.obj i).obj n := ⟨y, h⟩
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    have := (mono_iff_injective ((ε.app i).app n)).1 inferInstance
    exact this ((ConcreteCategory.congr_hom (NatTrans.congr_app (hα i) n) ⟨z, hz⟩).trans h.symm)

end SatakeTheory.MainEquivalence

end
