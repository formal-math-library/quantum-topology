import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TotalColours
import Canon.Lemmas.MainEquivalence.HighestParts.SimpleLabels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordProjections

/-!
# Degrees of words

Words of graded representations of one degree each have a degree, the sum of those of the labels.
It is the degree of the product of the labels.  Summands of the labels give words of the same
degree.  If the labels are simple, they are irreducible labels, and their degrees are natural
numbers.

## Main results

* `SatakeTheory.MainEquivalence.HasDegree.hasWeight_total`: the degree of the product.
* `SatakeTheory.MainEquivalence.HasDegree.of_retract`: the degree of the words in summands.
* `SatakeTheory.MainEquivalence.HasDegree.exists_isIrreducibleLabel`: the degrees of simple labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral HopfAlgebra FDComod Opposite SatakeTheory.CoarseFunctor _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence.HasDegree

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ}
  {x : point k ⟶ schemeDeRham X}

omit [CharZero k] in
private theorem hasWeight_tensorTuple {n : ℕ} {V : Fin n → (levelRepresentations ψ).FullSubcategory}
    {c : Fin n → ℤ} (h : ∀ j, HasWeight (degreeCocharacter k H) (c j) (V j).obj) :
    HasWeight (degreeCocharacter k H) (∑ j, c j) (tensorTuple fun j => op (V j)).unop.obj := by
  induction n with
  | zero => exact fun v => mem_weightSpace_unitObj (degreeCocharacter k H) v
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (h 0).tensor (ih fun j => h j.succ)

/-- **The degree of a word** is that of the product of its labels. -/
theorem hasWeight_total {a : LabelWord x (levelRepresentations ψ).FullSubcategory} {w : ℤ}
    (h : HasDegree a w) : HasWeight (degreeCocharacter k H) w a.total.unop.obj := by
  obtain ⟨b, c, hb, hc, rfl⟩ := h
  exact hb.tensor (hasWeight_tensorTuple hc)

/-- **Summands of the labels** give words of the same degree. -/
theorem of_retract {n : ℕ} {C : sheafColours (pointTuples X n)}
    {L L' : (levelRepresentations ψ).FullSubcategory ×
      (Fin n → (levelRepresentations ψ).FullSubcategory)} {w : ℤ}
    (h : HasDegree (x := x) ⟨n, L, C⟩ w) {i : L' ⟶ L} {p : L ⟶ L'} (hip : i ≫ p = 𝟙 L') :
    HasDegree (x := x) ⟨n, L', C⟩ w := by
  obtain ⟨b, c, hb, hc, e⟩ := h
  exact ⟨b, c, hb.of_retract (i := i.1.hom) (r := p.1.hom) (congrArg (fun f => f.1.hom) hip),
    fun j => (hc j).of_retract (i := (i.2 j).hom) (r := (p.2 j).hom)
      (congrArg (fun f => (f.2 j).hom) hip), e⟩

/-- **The degrees of simple labels** are natural numbers, if each representation of the group has a
weight that is at least zero. -/
theorem exists_isIrreducibleLabel
    (hψ : ∀ V : FDComod.{u, u} k H, (∀ n, 0 ≤ n → FDComod.weightSpace ψ V n = ⊥) → Subsingleton V)
    {a : LabelWord x (levelRepresentations ψ).FullSubcategory} {w : ℕ} (h : HasDegree a w)
    (h₀ : Simple a.labels.1.obj) (h₁ : ∀ j, Simple (a.labels.2 j).obj) :
    ∃ d : Fin (a.length + 1) → ℕ, IsIrreducibleLabel (d 0) a.labels.1 ∧
      (∀ j, IsIrreducibleLabel (d j.succ) (a.labels.2 j)) ∧ ∑ j, d j = w := by
  obtain ⟨b, c, hb, hc, e⟩ := h
  have hn (V : (levelRepresentations ψ).FullSubcategory) [Simple V.obj] : Nontrivial V.obj :=
    Module.finrank_pos_iff.1 (finrank_ne_zero_of_simple V.obj).bot_lt
  have := hn a.labels.1
  have := fun j => hn (a.labels.2 j)
  lift b to ℕ using nonneg_of_hasWeight hψ hb
  lift c to Fin a.length → ℕ using fun j => nonneg_of_hasWeight hψ (hc j)
  have e' : b + ∑ j, c j = w := Nat.cast_injective (R := ℤ) (by simpa using e)
  exact ⟨Fin.cons b c, isIrreducibleLabel_of_simple hb,
    fun j => isIrreducibleLabel_of_simple (hc j), (Fin.sum_univ_succ _).trans e'⟩

end SatakeTheory.MainEquivalence.HasDegree

end
