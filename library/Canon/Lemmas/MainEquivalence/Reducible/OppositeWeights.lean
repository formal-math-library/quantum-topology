import Canon.Lemmas.MainEquivalence.Action.GeneratorReduction
import Canon.Lemmas.MainEquivalence.Reducible.Weights

/-!
# Generators with heads

Let `G i` be compact generators with weights `d i` of a triangulated category `C`, and let
`G i ⟶ S i` be maps that induce bijections on maps from the shifts of the `G j` with `d i ≤ d j`.
For local systems of a parabolic subgroup, `G i` is a sheaf induced from a Levi subgroup, and `S i`
is its restriction to the local systems of the latter.  The fibres have smaller weights.  So a
localizing subcategory contains everything if it contains the `G i` of negative weight and the other
`S i`.

If two such categories with opposite weights have functors to a third one which agree on the `S i`,
a localizing subcategory of the third one contains all images if it contains those of the `G i` of
negative weight on both sides and those of the `S i` of weight zero.

## Main results

* `SatakeTheory.MainEquivalence.weightsLE_of_head`: the fibres have smaller weights.
* `SatakeTheory.MainEquivalence.prop_of_heads`: generation by heads.
* `SatakeTheory.MainEquivalence.prop_of_opposite_weights`: **two opposite sides**.
-/

universe w v u

open CategoryTheory Limits Pretriangulated Triangulated Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

section Head

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] {ι : Type w} {G : ι → C}
  {d : ι → ℤ}

/-- A map `g : X ⟶ S` is a **head** for the generators of weight at least `b` if it induces
bijections on the maps from their shifts. -/
def IsHead (G : ι → C) (d : ι → ℤ) (b : ℤ) {X S : C} (g : X ⟶ S) : Prop :=
  ∀ j, b ≤ d j → ∀ n : ℤ, Function.Bijective fun a : (G j)⟦n⟧ ⟶ X => a ≫ g

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The fibre of a head** has weights less than `b`. -/
theorem weightsLE_of_head {b : ℤ} {N X S : C} {f : N ⟶ X} {g : X ⟶ S} {δ : S ⟶ N⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang C) (hg : IsHead G d b g) : weightsLE G d (b - 1) N := by
  rw [weightsLE_iff]
  intro j hj n a
  have hj : b ≤ d j := by omega
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hgδ : g ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
  have haf : a ≫ f = 0 := (hg j hj n).1 (by simp [hfg])
  obtain ⟨c, hc⟩ : ∃ c : (G j)⟦n⟧⟦(1 : ℤ)⟧ ⟶ S, a⟦(1 : ℤ)⟧' = c ≫ δ :=
    Triangle.coyoneda_exact₁ _ hT (a⟦(1 : ℤ)⟧' )
      ((Functor.map_comp _ _ _).symm.trans ((congrArg _ haf).trans (Functor.map_zero _ _ _)))
  let e : (G j)⟦n + 1⟧ ≅ (G j)⟦n⟧⟦(1 : ℤ)⟧ := shiftAdd (G j) n 1
  obtain ⟨b, hb⟩ := (hg j hj (n + 1)).2 (e.hom ≫ c)
  obtain rfl : c = e.inv ≫ b ≫ g := (Iso.eq_inv_comp _).2 hb.symm
  refine (shiftFunctor C (1 : ℤ)).map_injective ?_
  rw [hc, Category.assoc, Category.assoc, hgδ, comp_zero, comp_zero, Functor.map_zero]

variable [HasCoproducts.{w} C] [IsTriangulated C] [LocallySmall.{w} C]
  (hG : ∀ i, factorsFiniteSums.{w} C (G i))
  (h₀ : ∀ Z, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
  (hd : ∀ i, weightsLE G d (d i) (G i)) (Q : ObjectProperty C) [Q.IsLocalizing.{w}]

include hG h₀ hd

/-- A localizing subcategory that contains the generators of weight less than `b` contains the
source of a head if and only if it contains the target. -/
theorem prop_iff_of_head {b : ℤ} {X S : C} {g : X ⟶ S} (hg : IsHead G d b g)
    (hQ : ∀ i, d i < b → Q (G i)) : Q X ↔ Q S := by
  obtain ⟨N, f, δ, hT⟩ := distinguished_cocone_triangle₁ g
  have hN : Q N := prop_of_weightsLE hG h₀ hd Q (fun i hi => hQ i (by omega))
    (weightsLE_of_head hT hg)
  exact ⟨fun h => Q.ext_of_isTriangulatedClosed₃ _ hT hN h,
    fun h => Q.ext_of_isTriangulatedClosed₂ _ hT hN h⟩

/-- **Generation by heads.** A localizing subcategory that contains the generators of negative
weight and the heads of the others contains everything. -/
theorem prop_of_heads {S : ι → C} {g : ∀ i, G i ⟶ S i} (hg : ∀ i, IsHead G d (d i) (g i))
    (hQ : ∀ i, d i < 0 → Q (G i)) (hS : ∀ i, 0 ≤ d i → Q (S i)) (X : C) : Q X := by
  have key (m : ℕ) : ∀ i, d i < m → Q (G i) := by
    induction m with
    | zero => exact fun i hi => hQ i hi
    | succ m ih =>
      intro i hi
      rcases lt_or_ge (d i) 0 with h | h
      · exact hQ i h
      · exact (prop_iff_of_head hG h₀ hd Q (hg i) fun j hj => ih j (by omega)).2 (hS i h)
  obtain ⟨A, Z, f, g, h, hT, hA, hZ⟩ := exists_colocalization G hG X
  have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).1
    (h₀ Z ((rightOrthogonal_localizing_iff G Z).1 hZ))
  exact Q.prop_of_iso (asIso f)
    (localizing_le G Q (fun i => key ((d i).toNat + 1) i (by omega)) _ hA)

end Head

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Preadditive C]
  [Preadditive C'] [Preadditive D] [HasShift C ℤ] [HasShift C' ℤ] [HasShift D ℤ] [HasZeroObject C]
  [HasZeroObject C'] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated C'] [Pretriangulated D] [IsTriangulated C]
  [IsTriangulated C'] [HasCoproducts.{w} C] [HasCoproducts.{w} C'] [LocallySmall.{w} C]
  [LocallySmall.{w} C'] {ι : Type w} {d : ι → ℤ} {G S : ι → C} {G' S' : ι → C'}

/-- **Two opposite sides.** Let two categories with compact generators `G i` and `G' i` of weights
`d i` and `- d i` have functors to a third one which agree on the heads of the generators.  A
localizing subcategory that contains the images of the generators of negative weight on both sides
and of the heads of weight zero contains all images. -/
theorem prop_of_opposite_weights (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (h₀ : ∀ Z, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
    (hd : ∀ i, weightsLE G d (d i) (G i)) {g : ∀ i, G i ⟶ S i}
    (hg : ∀ i, IsHead G d (d i) (g i)) (hG' : ∀ i, factorsFiniteSums.{w} C' (G' i))
    (h₀' : ∀ Z, (∀ (i : ι) (n : ℤ) (f : (G' i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
    (hd' : ∀ i, weightsLE G' (-d) (-d i) (G' i)) {g' : ∀ i, G' i ⟶ S' i}
    (hg' : ∀ i, IsHead G' (-d) (-d i) (g' i)) (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] (F' : C' ⥤ D) [F'.CommShift ℤ]
    [F'.IsTriangulated] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F']
    (e : ∀ i, Nonempty (F'.obj (S' i) ≅ F.obj (S i))) (P : ObjectProperty D) [P.IsLocalizing.{w}]
    (h : ∀ i, d i < 0 → P (F.obj (G i))) (h' : ∀ i, 0 < d i → P (F'.obj (G' i)))
    (hS : ∀ i, d i = 0 → P (F.obj (S i))) (X : C) : P (F.obj X) := by
  have := P.isLocalizing_inverseImage F
  have := P.isLocalizing_inverseImage F'
  refine prop_of_heads hG h₀ hd (P.inverseImage F) hg h (fun i hi => ?_) X
  rcases hi.eq_or_lt' with hi | hi
  · exact hS i hi
  · exact P.prop_of_iso (e i).some ((prop_iff_of_head hG' h₀' hd' (P.inverseImage F') (hg' i)
      fun j hj => h' j (hi.trans (neg_lt_neg_iff.1 hj))).1 (h' i hi))

end SatakeTheory.MainEquivalence
