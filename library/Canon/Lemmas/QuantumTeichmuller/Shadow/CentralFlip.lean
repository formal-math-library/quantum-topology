/-
The central monomials of the punctures under diagonal exchanges.
-/
import Canon.Lemmas.QuantumTeichmuller.CoordinateChangeFamily

/-!
# The central monomials of the punctures under diagonal exchanges

For a set `v` of cusps, as the orbit of a puncture, let `K h` be the number of ends in `v` of a
lift of the edge `h`; the weight with all coordinates `1` belongs to the whole surface.  A
diagonal exchange carries these weights of one triangulation to those of the other, and they
pair to zero with the exchanged edge, so the coordinate change carries the corresponding
monomials `P` and `H` to each other (Bonahon–Liu, Lemma 24).

## Main results

* `FareySet.IdealTriangulation.IsCoordinateChange.map_monomial_of_flip`: the coordinate change on
  a monomial whose image pairs to zero with the exchanged edge.
* `FareySet.IdealTriangulation.IsFlip.flipMap_ends`, `IsFlip.flipMap_one`: the weights.
-/

open Skein Skein.QuantumTorus

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T T' : IdealTriangulation G p cusp ι} {i : ι}

section Algebra

variable {R : Type*} [CommRing R] [IsDomain R] {κ : Rˣ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}

/-- A family of coordinate changes agrees with the coordinate change of a diagonal exchange on
the inner edges. -/
theorem IsCoordinateChange.apply_eq_innerFlipHom [IsFareyAction G C]
    (hΘ : IsCoordinateChange κ Θ) (hf : T.IsFlip T' i) :
    (Θ T T' : T'.InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ) =
      innerFlipHom κ hf := by
  have hi : T.IsInnerEdge i := hf.isInnerEdge
  have hi' : T'.IsInnerEdge i := hf.symm.isInnerEdge
  obtain ⟨a1, a2⟩ := hΘ.2.2.2 T T' i hi hi' hf
  obtain ⟨b1, b2⟩ := innerFlipHom_innerFractionGen (R := R) κ hf hi hi'
  have : Fintype {j : ι // T'.IsInnerEdge j} := Fintype.ofFinite _
  refine Skein.QuantumTorus.FractionField.algHom_ext_single ?_
  rintro ⟨h, hh'⟩
  change Θ T T' (T'.innerFractionGen κ h hh') = innerFlipHom κ hf (T'.innerFractionGen κ h hh')
  by_cases hne : h = i
  · subst hne
    exact a1.trans b1.symm
  · have hh : T.IsInnerEdge h := (hf.isInnerEdge_iff h).2 hh'
    obtain ⟨a3, a4, a5, a6⟩ := a2 h hh hh' hne
    obtain ⟨b3, b4, b5, b6⟩ := b2 h hh hh' hne
    rcases lt_trichotomy 0 (T.adjacency h i) with h0 | h0 | h0
    · exact (a3 h0).trans (b3 h0).symm
    · by_cases hc : T.cornerCount i h = 0
      · exact (a5 h0.symm hc).trans (b5 h0.symm hc).symm
      · exact (a6 h0.symm hc).trans (b6 h0.symm hc).symm
    · exact (a4 h0).trans (b4 h0).symm

/-- **The coordinate change on a monomial** whose image pairs to zero with the exchanged edge:
it is the monomial of the image weight. -/
theorem IsCoordinateChange.map_monomial_of_flip (hΘ : IsCoordinateChange κ Θ)
    (hf : T.IsFlip T' i) {a : {j : ι // T.IsInnerEdge j} → ℤ}
    {a' : {j : ι // T'.IsInnerEdge j} → ℤ}
    (hM : T.flipMap i (T'.innerExtend a') = T.innerExtend a)
    (h0 : T.edgeForm (T.innerExtend a) (Pi.single i 1) = 0) :
    Θ T T' (toFractionField κ T'.edgeFormInner (e κ T'.edgeFormInner a')) =
      toFractionField κ T.edgeFormInner (e κ T.edgeFormInner a) := by
  have := T.isFareyAction
  have h1 : innerFlipHom κ hf (toFractionField κ T'.edgeFormInner (e κ T'.edgeFormInner a')) =
      toFractionField κ T.edgeFormInner (e κ T.edgeFormInner a) := by
    apply innerHom_injective κ T
    rw [innerHom_innerFlipHom, innerHom_toFractionField_e, isMutation_flipHom κ hf, hM, h0,
      Skein.dilogRatio_zero, one_mul, innerHom_toFractionField_e]
  rw [← h1, ← hΘ.apply_eq_innerFlipHom hf]
  rfl

end Algebra

/-- The weight `1` on all edges pairs to zero with an edge that can be exchanged. -/
theorem IsFlip.edgeForm_one [IsFareyAction G C] (hf : T.IsFlip T' i) :
    T.edgeForm 1 (Pi.single i 1) = 0 := by
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, -, -, -⟩ := hf.exists_square
  rw [T.edgeForm_single_right]
  simp only [Pi.one_apply, adjacency, mul_one, Finset.sum_sub_distrib]
  rw [← Nat.cast_sum, ← Nat.cast_sum, hq.sum_cornerCount_right hi, hq.sum_cornerCount_left hi,
    sub_self]

/-- The lattice map of a diagonal exchange fixes the weight `1` on all edges. -/
theorem IsFlip.flipMap_one [IsFareyAction G C] (hf : T.IsFlip T' i) : T.flipMap i 1 = 1 := by
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, -, -, -⟩ := hf.exists_square
  rw [flipMap_apply]
  simp only [Pi.one_apply, mul_one]
  rw [← Nat.cast_sum, hq.sum_cornerCount_left hi]
  simp

section Ends

variable {v : Set C} [DecidablePred (· ∈ v)] {K K' : ι → ℤ}

/-- A diagonal exchange carries the numbers of ends in a set of cusps to each other. -/
theorem IsFlip.flipMap_ends [IsFareyAction G C] (hf : T.IsFlip T' i)
    (hK : ∀ (a b : C) (h : ι), T.label s(a, b) = some h →
      K h = (if a ∈ v then 1 else 0) + (if b ∈ v then 1 else 0))
    (hK' : ∀ (a b : C) (h : ι), T'.label s(a, b) = some h →
      K' h = (if a ∈ v then 1 else 0) + (if b ∈ v then 1 else 0)) :
    T.flipMap i K' = K := by
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, hi', ⟨ha, hb, hc, hd⟩, ⟨ha', hb', hc', hd'⟩⟩ :=
    hf.exists_square
  funext h
  by_cases hne : h = i
  · subst hne
    rw [flipMap_apply_self, hK _ _ _ hi, hK' _ _ _ hi']
    simp only [hq.cornerCount_left hi ha hc]
    push_cast
    simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [hK' _ _ _ ha', hK' _ _ _ hc']
    ring
  · obtain ⟨s, hs⟩ := T.exists_label_eq h
    induction s using Sym2.ind with
    | _ x y => rw [flipMap_apply_of_ne _ hne, hK _ _ _ hs, hK' _ _ _ ((hf.2 _ h hne).1 hs)]

/-- The numbers of ends in a set of cusps pair to zero with an edge that can be exchanged. -/
theorem IsFlip.edgeForm_ends [IsFareyAction G C] (hf : T.IsFlip T' i)
    (hK : ∀ (a b : C) (h : ι), T.label s(a, b) = some h →
      K h = (if a ∈ v then 1 else 0) + (if b ∈ v then 1 else 0)) :
    T.edgeForm K (Pi.single i 1) = 0 := by
  obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, -, hi, -, ⟨ha, hb, hc, hd⟩, -⟩ := hf.exists_square
  rw [T.edgeForm_single_right]
  simp only [adjacency, hq.cornerCount_left hi ha hc, hq.cornerCount_right hi hb hd]
  push_cast
  simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hK _ _ _ ha, hK _ _ _ hb, hK _ _ _ hc, hK _ _ _ hd]
  ring

end Ends

end IdealTriangulation

end FareySet
