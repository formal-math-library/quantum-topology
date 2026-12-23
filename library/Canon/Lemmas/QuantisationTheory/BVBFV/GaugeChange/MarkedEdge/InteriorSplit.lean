/-
The product of a glued graph with a mark inside the cluster.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.MarkSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Limit

/-!
# A glued graph with a mark inside the cluster

With the outer factors first, the product of a glued graph with a form of one degree less at an
internal edge of the cluster has the sign of the outer graph times that of the cluster, times the
sign of the degrees before the mark.

## Main definitions

* `QuantisationTheory.BVBFV.outerDegreeSum`: the degree of the outer factors.

## Main results

* `QuantisationTheory.BVBFV.sortingSign_mul_dataSign_glueGraph`: the sign of the split order.
* `QuantisationTheory.BVBFV.graphSign_mul_wedgeValue_glueGraph_set`: **the marked product.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {K j o r : ℕ} {l : List (G.variables ι).Point}
  (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}
  (s : {g // Q g = none} ≃ Fin r) {w : Fin r → ι ⊕ ι}
  {P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
    (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length}

/-- The degree of the factors of an outer graph. -/
def outerDegreeSum {τ' : Fin o → V.Monomial} (w : Fin r → ι ⊕ ι)
    (P' : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length) : ℕ :=
  ((outerFactorSlots w P').map (outerDegree P')).sum

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An outer slot has the degree of the outer graph. -/
theorem slotDegree_outerSlot (a : OuterSlot V G r (fun i => τ (e (Sum.inr i))) l) :
    slotDegree (glueGraph e s P') (outerSlot e s a) = outerDegree P' a := by
  rcases a with (i | b) | a
  · rfl
  · rfl
  · have h := glueGraph_slotInsertion e s (P' := P') a
    rcases hPa : P' a with a' | c <;> rw [hPa] at h <;>
      simp [outerSlot, slotDegree, insertionDegree, h, outerDegree, hPa]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An inner slot has the degree of the cluster. -/
theorem slotDegree_innerSlot
    {a : GraphSlot V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)}
    (ha : a ∈ innerFactorSlots e Q) :
    slotDegree (glueGraph e s P') (innerSlot e (l := l) a) = slotDegree (innerTarget e Q) a := by
  rcases a with (i | b) | g
  · rfl
  · exact b.elim0
  · simp only [innerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
      and_false, exists_false, false_or, exists_eq_right, List.mem_filter, Bool.and_eq_true] at ha
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 ha.2.1
    simp [innerSlot, slotDegree, glueGraph_internal e s hg, innerTarget, hg, insertionDegree]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The sign of the split order is that of the outer graph times that of the cluster. -/
theorem sortingSign_mul_dataSign_glueGraph
    (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q) (hw : ∀ g, w (s g) = g.1.field)
    (hP' : IsOuterGraph w P') (x : Fin K → M) (y : Fin (boundaryCount G l) → N) (dim : ℕ) :
    sortingSign (keyed slotItemDegree (splitKey e s w P') (actionSlots V G τ l)) *
        dataSign (dim : ℤ) (((outerFactorSlots w P').map (outerSlot e s) ++
          (innerFactorSlots e Q).map (innerSlot e)).map (slotData (glueGraph e s P'))) =
      outerSign e w P' dim * clusterSign e s := by
  rw [show slotData (glueGraph e s P') = factorData ∘ slotFactor (glueGraph e s P') x y from rfl,
    ← List.map_map, ← parameterSign_eq_dataSign, List.map_append, List.map_map, List.map_map,
    parameterSign_append_right _ _ (fun f hf => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
      rcases a with (i | b) | h
      · rfl
      · exact b.elim0
      · simp only [innerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
          and_false, exists_false, false_or, exists_eq_right, List.mem_filter,
          Bool.and_eq_true] at ha
        obtain ⟨h', hh⟩ := Option.isSome_iff_exists.1 ha.2.1
        simp [slotFactor, innerSlot, slotPosition, glueGraph_internal e s hh]),
    parameterSign_congr (gs := (outerFactorSlots w P').map fun a =>
      ((⟨outerDegree P' a, 0⟩, outerVariable P' a) :
        Factor n (o + 1) (boundaryCount G l) l.length)) (by
      simp only [List.map_map]
      refine List.map_congr_left fun a _ => ?_
      rcases a with (i | b) | a
      · rfl
      · rfl
      · have h := glueGraph_slotInsertion e s (P' := P') a
        rcases hPa : P' a with a' | c <;> rw [hPa] at h <;>
          simp [slotFactor, outerSlot, slotPosition, slotDegree, insertionDegree, h, outerDegree,
            outerVariable, hPa]), sortingSign_splitKey e s hQ hw hP', outerSign]
  ac_rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
open Classical in
/-- **The product of a glued graph with a mark at an internal edge.** -/
theorem graphSign_mul_wedgeValue_glueGraph_set
    (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q) (hw : ∀ g, w (s g) = g.1.field)
    (hP' : IsOuterGraph w P') (hdeg : ∀ t, G.deg t ≤ n + 1)
    {k : Fin (innerFactorSlots e Q).length}
    {i : Fin (graphSlots V G τ l (glueGraph e s P')).length}
    (hi : (graphSlots V G τ l (glueGraph e s P')).get i =
      innerSlot e ((innerFactorSlots e Q).get k))
    (x : Fin K → M) (y : Fin (boundaryCount G l) → N)
    (b : HomForm (ConfigurationVector n K (boundaryCount G l)))
    (hb : b.1 + 1 = slotDegree (innerTarget e Q) ((innerFactorSlots e Q).get k))
    {D : ℕ} (v : Fin D → ConfigurationVector n K (boundaryCount G l)) :
    signValue (graphSign (glueGraph e s P')) *
          (-1) ^ slotDegreeSum (glueGraph e s P')
            ((graphSlots V G τ l (glueGraph e s P')).take i) *
        wedgeValue (((graphSlots V G τ l (glueGraph e s P')).map
          (slotHom (glueGraph e s P') x y)).set i b) v =
      signValue (outerSign e w P' (configurationDimension n K (boundaryCount G l)) *
            clusterSign e s) *
          (-1) ^ (outerDegreeSum w P' +
            (((innerFactorSlots e Q).take k).map (slotDegree (innerTarget e Q))).sum) *
        wedgeValue ((outerFactorSlots w P').map (slotHom (glueGraph e s P') x y ∘ outerSlot e s) ++
          ((innerFactorSlots e Q).map (slotHom (glueGraph e s P') x y ∘ innerSlot e)).set k b)
          v := by
  set Γ := glueGraph e s P'
  set O := (outerFactorSlots w P').map (outerSlot e s (l := l))
  set I := (innerFactorSlots e Q).map (innerSlot e (l := l))
  set a := innerSlot e (l := l) ((innerFactorSlots e Q).get k)
  set pre := O ++ I.take k
  set post := I.drop (k + 1)
  have hk : k.1 < I.length := by simp [I]
  have hIk : I[k.1] = a := by simp [I, a]
  have hsplit : O ++ I = pre ++ a :: post := by
    rw [List.append_assoc, ← hIk, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hperm : (pre ++ a :: post).Perm (graphSlots V G τ l Γ) :=
    hsplit ▸ splitFactorSlots_perm e s hQ hw hP'
  have hkeys : ((pre ++ a :: post).flatMap (slotBlock Γ)).Pairwise
      fun z z' => splitKey e s w P' z < splitKey e s w P' z' :=
    hsplit ▸ pairwise_splitKey e s hQ hP'
  have hnd : (pre ++ a :: post).Nodup := hperm.nodup_iff.2 (nodup_graphSlots Γ)
  have hne : ∀ c ∈ pre ++ post, c ≠ a := fun c hc h =>
    (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 hnd)).1 (h ▸ hc)
  rw [graphSign_mul_wedgeValue_set (isGraph_glueGraph e s hQ hw hP') hdeg (splitKey e s w P')
    hperm hkeys hi x y b
    (hb.trans (slotDegree_innerSlot e s (List.get_mem _ k)).symm) v]
  rw [← hsplit, sortingSign_mul_dataSign_glueGraph e s hQ hw hP' x y, hsplit]
  have hpre : slotDegreeSum Γ pre = outerDegreeSum w P' +
      (((innerFactorSlots e Q).take k).map (slotDegree (innerTarget e Q))).sum := by
    simp only [slotDegreeSum, outerDegreeSum, pre, O, I, List.map_append, List.sum_append,
      ← List.map_take, List.map_map]
    refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun c _ =>
      slotDegree_outerSlot e s c)) (congrArg List.sum (List.map_congr_left fun c hc =>
        slotDegree_innerSlot e s (List.mem_of_mem_take hc)))
  rw [hpre]
  congr 2
  have hmap : ∀ L : List (GraphSlot V G τ l), (∀ c ∈ L, c ∈ pre ++ post) →
      L.map (update (slotHom Γ x y) a b) = L.map (slotHom Γ x y) := fun L hL =>
    List.map_congr_left fun c hc => update_of_ne (hne c (hL c hc)) _ _
  rw [List.map_append, List.map_cons, update_self,
    hmap _ fun c hc => List.mem_append_left _ hc, hmap _ fun c hc => List.mem_append_right _ hc,
    List.set_eq_take_append_cons_drop, if_pos (by simp), ← List.map_map, ← List.map_map,
    List.map_append, List.append_assoc, List.map_take, List.map_drop]

end QuantisationTheory.BVBFV
