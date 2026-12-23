/-
The summands of standard tableaux as summands of the comodules of words.
-/
import Canon.Lemmas.Hecke.Seminormal.Bridge
import Canon.Lemmas.KazhdanWenzl.WordSummands
import Canon.Lemmas.Published5.VectorDeterminant

/-!
# Path idempotents and seminormal matrices

A standard Young tableau with `m` cells is also recorded by the sequence of its cells, and the path
idempotent of the tableau is the diagonal matrix unit of this sequence for the seminormal matrices.
So the summand of the tableau in the tensor power of the vector comodule of `O_q(SL_n)` is a summand
of the comodule of words.

* `Links5.Hecke.seminormalRep_eq_zero_iff`: an element acts by zero on the module of a Young diagram
  exactly when the block of this diagram vanishes in its seminormal matrix.
* `Links5.Hecke.summandIso`: **the summands of a standard tableau agree.**
-/

universe u

namespace Links5.Hecke

open HeckeAlgebraB.Seminormal Published5

section SeminormalMatrix

variable {k : Type*} [Field k] {m : ℕ} {μ : YoungDiagram}

variable {t : kˣ} (ht : HeckeAlgebraB.ContentRep.Admissible t) (hq : IsGeneric (t : k))

include ht in
/-- An element acts by zero in the seminormal representation of `μ` exactly when its seminormal
matrix vanishes on the block of `μ`. -/
theorem seminormalRep_eq_zero_iff (hμ : μ.card = m) (x : HeckeAlgebraB k ((t : k) - 1) (t : k) m) :
    seminormalRep hq hμ x = 0 ↔ ∀ U V : YoungDiagram.Std m, U.shape = μ → V.shape = μ →
      HeckeAlgebraB.ContentRep.seminormalRep ht m x U V = 0 := by
  rw [seminormalRep_eq_conj, map_eq_zero_iff _ (AlgEquiv.injective _)]
  exact yrep_eq_zero_iff_seminormalRep ht hq ⟨μ, hμ⟩ x

/-- An element acts by zero in the seminormal representations of all Young diagrams with at most `n`
rows exactly when its seminormal matrix vanishes on the tableaux with at most `n` rows. -/
theorem forall_seminormalRep_eq_zero_iff (n : ℕ) (x : HeckeAlgebraB k ((t : k) - 1) (t : k) m) :
    (∀ (μ : YoungDiagram) (hμ : μ.card = m), μ.colLen 0 ≤ n → seminormalRep hq hμ x = 0) ↔
      ∀ U V : YoungDiagram.Std m, U.shape.colLen 0 ≤ n →
        HeckeAlgebraB.ContentRep.seminormalRep ht m x U V = 0 := by
  constructor
  · intro h U V hU
    by_cases hUV : U.shape = V.shape
    · exact (seminormalRep_eq_zero_iff ht hq U.card_shape x).1 (h _ U.card_shape hU) U V rfl
        hUV.symm
    · exact HeckeAlgebraB.ContentRep.seminormalRep_apply_of_shape_ne ht x U V hUV
  · intro h μ hμ hn
    exact (seminormalRep_eq_zero_iff ht hq hμ x).2 fun U V hU _ => h U V (hU ▸ hn)

end SeminormalMatrix

open CategoryTheory CategoryTheory.Limits MonoidalCategory QuantumGroup QuantumGroup.OqSL
  HeckeAlgebraB Published5.OqSL BraidRep

section Retract

variable {C : Type*} [Category C] {X X' Y Y' : C}

/-- Two images of the same idempotent, up to an isomorphism of the objects on which it acts, are
isomorphic. -/
def retractIso (e : X ≅ X') (s : Retract Y X) (s' : Retract Y' X')
    (h : s.r ≫ s.i = e.hom ≫ (s'.r ≫ s'.i) ≫ e.inv) : Y ≅ Y' where
  hom := s.i ≫ e.hom ≫ s'.r
  inv := s'.i ≫ e.inv ≫ s.r
  hom_inv_id := by
    have h1 : e.hom ≫ s'.r ≫ s'.i ≫ e.inv = s.r ≫ s.i := by simp [h]
    simp only [Category.assoc]
    rw [reassoc_of% h1, s.retract, Category.comp_id, s.retract]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [reassoc_of% h]
    simp

/-- Two composites that meet in a retract. -/
theorem comp_comp_comp_comp {Z Z' W W' : C} (a : Z ⟶ W) (f : W ⟶ X) (r : X ⟶ Y) (i : Y ⟶ X)
    (g : X ⟶ W') (b : W' ⟶ Z') : (a ≫ f ≫ r) ≫ i ≫ g ≫ b = a ≫ (f ≫ r ≫ i) ≫ g ≫ b := by
  simp

/-- The image of an idempotent is a retract. -/
noncomputable def imageRetract [HasImages C] [HasEqualizers C] {p : X ⟶ X} (hp : p ≫ p = p) :
    Retract (image p) X where
  i := image.ι p
  r := factorThruImage p
  retract := by
    rw [← cancel_epi (factorThruImage p), ← cancel_mono (image.ι p)]
    simp [hp]

end Retract

variable {k : Type u} [Field k] {q : kˣ} {n m : ℕ} {μ : YoungDiagram}
  (ht : ContentRep.Admissible (q ^ 2)) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)

/-- **The summands of a standard tableau agree.** -/
noncomputable def summandIso (T : StandardYoungTableau μ) :
    tableauSummand n hq hμ T ≅ wordSummand q n ht (Tableau.cellSeq hμ T) :=
  retractIso (wordPowIso q n m).symm
    (imageRetract (p := heckeAction q n m (matrixUnit hq.isUnit hμ T T)) (by
      rw [← End.mul_def, ← map_mul, matrixUnit_mul_matrixUnit hq]))
    ⟨wordSummandι q n ht _, wordSummandπ q n ht _, wordSummandι_π q n ht _⟩ (by
      refine (image.fac _).trans ?_
      rw [heckeAction_eq_conj, wordSummandπ_ι, matrixUnit_self_eq (t := q ^ 2) ht _ hμ T]
      rfl)

end Links5.Hecke
