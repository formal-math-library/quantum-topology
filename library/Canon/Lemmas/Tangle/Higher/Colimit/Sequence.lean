import Canon.Lemmas.HigherCat.HomotopyClass
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Homotopies out of the colimit of a sequence of simplicial sets

The product with a simplicial set keeps colimits, so that homotopies on the members of a sequence
of simplicial sets that commute with the maps of the sequence are one homotopy on its colimit.
Hence two maps out of such a colimit have the same homotopy class when such homotopies join
their restrictions to the members.

## Main results

* `HigherTangle.Bridge.sequenceTensorDesc`: maps out of the product with the colimit.
* `HigherTangle.Bridge.homotopyOfSequence`: the homotopy on the colimit.
* `HigherTangle.Bridge.mk_eq_of_sequence`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits

namespace HigherTangle.Bridge

open HigherCat

variable {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) {W : SSet.{u}}

/-- Maps out of the product of the members of a sequence with `A` that commute with the maps of
the sequence give a map out of the product of its colimit with `A`. -/
noncomputable def sequenceTensorDesc (A : SSet.{u}) (H : ∀ n, F.obj n ⊗ A ⟶ W)
    (hH : ∀ n, F.map (homOfLE n.le_succ) ▷ A ≫ H (n + 1) = H n) : c.pt ⊗ A ⟶ W :=
  (isColimitOfPreserves (tensorRight A) hc).desc
    { pt := W
      ι := NatTrans.ofSequence (F := F ⋙ tensorRight A) (G := (Functor.const ℕ).obj W) H
        fun n => (hH n).trans (Category.comp_id _).symm }

/-- The map out of the product with the colimit on a member of the sequence. -/
@[reassoc (attr := simp)]
theorem ι_whiskerRight_sequenceTensorDesc (A : SSet.{u}) (H : ∀ n, F.obj n ⊗ A ⟶ W)
    (hH : ∀ n, F.map (homOfLE n.le_succ) ▷ A ≫ H (n + 1) = H n) (n : ℕ) :
    c.ι.app n ▷ A ≫ sequenceTensorDesc hc A H hH = H n :=
  (isColimitOfPreserves (tensorRight A) hc).fac
    { pt := W, ι := _ } n

variable {u v : c.pt ⟶ W}

/-- Homotopies on the members of a sequence that commute with its maps give one on the
colimit. -/
noncomputable def homotopyOfSequence
    (H : ∀ n, SSet.Homotopy (c.ι.app n ≫ u) (c.ι.app n ≫ v))
    (hH : ∀ n, F.map (homOfLE n.le_succ) ▷ _ ≫ (H (n + 1)).h = (H n).h) :
    SSet.Homotopy u v where
  h := sequenceTensorDesc hc _ (fun n => (H n).h) hH
  h₀ := hc.hom_ext fun n => by
    have h := (H n).h₀
    have e : c.ι.app n ≫ SSet.ι₀ = SSet.ι₀ ≫ c.ι.app n ▷ (Δ[1] : SSet.{u}) := by simp
    rw [reassoc_of% e, ι_whiskerRight_sequenceTensorDesc]
    exact h
  h₁ := hc.hom_ext fun n => by
    have h := (H n).h₁
    have e : c.ι.app n ≫ SSet.ι₁ = SSet.ι₁ ≫ c.ι.app n ▷ (Δ[1] : SSet.{u}) := by simp
    rw [reassoc_of% e, ι_whiskerRight_sequenceTensorDesc]
    exact h
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Two maps out of the colimit of a sequence have the same homotopy class when homotopies
between them on the members commute with the maps of the sequence. -/
theorem mk_eq_of_sequence (hc : IsColimit c)
    (H : ∀ n, SSet.Homotopy (c.ι.app n ≫ u) (c.ι.app n ≫ v))
    (hH : ∀ n, F.map (homOfLE n.le_succ) ▷ _ ≫ (H (n + 1)).h = (H n).h) :
    HomotopyClass.mk u = HomotopyClass.mk v :=
  HomotopyClass.mk_eq_of_homotopy (homotopyOfSequence hc H hH)

end HigherTangle.Bridge
