import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.PivotImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.SymmetricClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ThomClass

/-!
# The column of a pivot

Let an index be a pivot of a web, and let the strands on the left of its vertex have the colour one.
Then the entries in the column of the index are coordinates of a sum of line bundles.

## Main definitions

* `WebsterWilliamson.Web.Pivot.rows`: the other rows of the block of the index.
* `WebsterWilliamson.Web.Pivot.column`: the map to the sum of line bundles.

## Main results

* `WebsterWilliamson.Web.Pivot.isSmooth_column`
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson.Web.Pivot

open QuotientStack

variable {N : ℕ} {V : Web N} (p : V.Pivot)

/-- The other rows of the block of the index. -/
def rows : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ i ≠ p.index ∧ V.vertex p.vertex i = V.vertex p.vertex p.index

variable {p} (hp : Function.Injective (V.edge (V.left p.vertex))) (k : Type) [Field k]

/-- The character of a strand on the left, divided by that of the index on the right. -/
def weight (i : Fin N) : Character (V.edges.stack k) :=
  V.edges.strandCharacter k (V.left p.vertex) i (fun _ h ↦ hp h) /
    V.edges.strandCharacter k (V.right p.vertex) p.index p.eq_of_right

variable (J : Finset (Fin N))

/-- The characters of the entries in the column of the index. -/
abbrev weights : Fin J.card → Character (V.edges.stack k) :=
  weight hp k ∘ J.orderEmbOfFin rfl

theorem mul_mul_apply {A : Type*} [CommRing A] {b c : Fin N → Fin N} {i q : Fin N}
    (hi : ∀ j, b j = b i → j = i) (hq : ∀ j, c j = c q → j = q) (l : blockSubgroup b A)
    (g : Matrix (Fin N) (Fin N) A) (r : blockSubgroup c A) :
    (l.1.1 * g * (r⁻¹).1.1) i q =
      (blockSubgroup.entry A i hi l / blockSubgroup.entry A q hq r).1 * g i q := by
  rw [mul_apply, Finset.sum_eq_single q, mul_apply, Finset.sum_eq_single i, div_eq_mul_inv,
    ← map_inv, Units.val_mul, mul_right_comm]
  · rfl
  · intro j _ hj
    rw [l.2 _ _ fun h ↦ hj (hi j h.symm), zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · intro j _ hj
    rw [(r⁻¹).2 _ _ fun h ↦ hj (hq j h), mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- The entries in the column of the index. -/
def column : Map (V.stack k) (lineSum (weights hp k J)) where
  onGroup A _ _ := (V.toEdges.map k).onGroup A
  onPoints {A} _ _ x := lineSum.point _ ((V.toEdges.map k).onPoints x)
    fun j ↦ (V.points A x p.vertex).1.1 (J.orderEmbOfFin rfl j) p.index
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul {A} _ _ t x := Prod.ext ((V.toEdges.map k).onPoints_smul t x) <| funext fun _ ↦
    mul_mul_apply (fun _ h ↦ hp h) p.eq_of_right (V.group A t (V.left p.vertex)) _
      (V.group A t (V.right p.vertex))

variable {J} (hJ : J ⊆ p.rows)

include hJ in
/-- The entries in the column of the index are coordinates. -/
theorem isSmooth_column : (column hp k J).IsSmooth := by
  classical
  refine QuotientStack.Map.IsSmooth.of_exists_lift (φ := column hp k J)
    (fun A _ _ I hI x y hxy ↦ ?_) fun A _ _ I hI t ↦ V.edges.surjective_mapGroup hI t
  choose z hz using fun a ↦ blockSubgroup.surjective_map (V.vertex a) hI (V.points _ x a)
  let σ := J.orderIsoOfFin rfl
  let y' : Fin J.card → A := y.2
  let c (i : Fin N) : A := if h : i ∈ J then y' (σ.symm ⟨i, h⟩) else (z p.vertex).1.1 i p.index
  have hc (a) : c (σ a).1 = y' a := (dif_pos (σ a).2).trans (congrArg y' (σ.symm_apply_apply a))
  let M := (z p.vertex).1.1.updateCol p.index c
  have hM (i) (hi : i ∉ J) (j) : M i j = (z p.vertex).1.1 i j := by
    obtain rfl | hj := eq_or_ne j p.index
    exacts [updateCol_self.trans (dif_neg hi), updateCol_ne hj]
  obtain ⟨g, hg, hg'⟩ := blockSubgroup.exists_map_eq hI (M := M) (g := V.points _ x p.vertex)
    (by
      ext i j
      obtain rfl | hj := eq_or_ne j p.index
      · by_cases hi : i ∈ J
        · obtain ⟨a, ha⟩ := σ.surjective ⟨i, hi⟩
          obtain rfl : (σ a).1 = i := congrArg Subtype.val ha
          exact (congrArg _ (updateCol_self.trans (hc a))).trans (congrFun congr(($hxy).2) a).symm
        · exact (congrArg _ (hM i hi _)).trans congr(($(hz p.vertex)).1.1 i _)
      · exact (congrArg _ (updateCol_ne hj)).trans congr(($(hz p.vertex)).1.1 i j)) fun i j h ↦ by
      obtain rfl | hj := eq_or_ne j p.index
      · rw [hM i fun hi ↦ h (Finset.mem_filter.1 (hJ hi)).2.2]
        exact (z p.vertex).2 _ _ h
      · exact (updateCol_ne hj).trans ((z p.vertex).2 _ _ h)
  refine ⟨(V.points A).symm (Function.update z p.vertex g), (V.points _).injective
    (funext fun a ↦ ?_), Prod.ext (funext nofun) (funext fun a ↦ ?_)⟩
  · change blockSubgroup.map _ _ (Function.update z p.vertex g a) = _
    obtain rfl | h := eq_or_ne a p.vertex
    · rw [Function.update_self]
      exact hg'
    · rw [Function.update_of_ne h]
      exact hz a
  · change (Function.update z p.vertex g p.vertex).1.1 (σ a) p.index = _
    rw [Function.update_self, hg]
    exact updateCol_self.trans (hc a)

end WebsterWilliamson.Web.Pivot
