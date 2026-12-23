/-
The factors of a graph with a marked edge in a closed cluster.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.Faces
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.MarkSign
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SplitIntegrand
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SingleEdge

/-!
# A closed cluster with the mark and the graph of the others

A graph whose cluster is closed is the graph of the cluster, without variables, side by side with
a graph of the other vertices on all variables.  With the mark on an edge of the cluster its
product of factors, with the signs of the mark, is on split vectors the product of those of the two
graphs, with the sign of ordering the vertices and that of the degree of the outer factors.

## Main definitions

* `QuantisationTheory.BVBFV.closedSplit`: no variables for the cluster, all for the others.
* `QuantisationTheory.BVBFV.markHom`: the form at the marked edge.

## Main results

* `QuantisationTheory.BVBFV.wedgeValue_append_split`: two lists on vectors of the two parts, in any
  numbers.
* `QuantisationTheory.BVBFV.valueList_markedFactors`: the values of the factors with the mark.
* `QuantisationTheory.BVBFV.wedgeValue_markedFactors_split`: **the product.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

/-- **Two lists of forms on vectors of the first part followed by vectors of the second**: the
products multiply, whatever the numbers of the vectors. -/
theorem wedgeValue_append_split {V V₁ V₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (L₁ : V →L[ℝ] V₁) (L₂ : V →L[ℝ] V₂) (A : List (HomForm V₁)) (B : List (HomForm V₂))
    {D₁ D₂ D : ℕ} (hD : D = D₁ + D₂) {w : Fin D → V} {w₁ : Fin D₁ → V₁} {w₂ : Fin D₂ → V₂}
    (hw₁ : ∀ i, L₁ (w i) = Fin.append w₁ (fun _ => 0) (Fin.cast hD i))
    (hw₂ : ∀ i, L₂ (w i) = Fin.append (fun _ => 0) w₂ (Fin.cast hD i)) :
    wedgeValue (A.map (fun f => f.comp L₁) ++ B.map fun f => f.comp L₂) w =
      wedgeValue A w₁ * wedgeValue B w₂ := by
  subst hD
  set fst := ContinuousLinearMap.fst ℝ V₁ V₂
  set snd := ContinuousLinearMap.snd ℝ V₁ V₂
  have hL : A.map (fun f => f.comp L₁) ++ B.map (fun f => f.comp L₂) =
      (A.map (·.comp fst) ++ B.map (·.comp snd)).map fun f => f.comp (L₁.prod L₂) := by
    simp only [List.map_append, List.map_map]
    rfl
  have hw : ⇑(L₁.prod L₂) ∘ w =
      Fin.append (fun i => (w₁ i, (0 : V₂))) fun j => ((0 : V₁), w₂ j) := funext fun i => by
    refine Prod.ext ((hw₁ i).trans ?_) ((hw₂ i).trans ?_) <;>
      (rw [Fin.cast_eq_self]; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp)
  rw [hL, wedgeValue_map_comp, hw]
  have hB : degreeSum (B.map (·.comp snd)) = degreeSum B := degreeSum_map_comp B snd
  by_cases hd : degreeSum B = D₂
  · rw [wedgeValue_fst_append A _ (hB.trans hd), wedgeValue_map_comp]
    rfl
  rw [wedgeValue_of_degreeSum_ne hd, mul_zero]
  rcases lt_or_ge D₁ (degreeSum A) with h | h
  · exact wedgeValue_append_frame_eq_zero A _ h _ _
  by_cases hs : degreeSum A + degreeSum B = D₁ + D₂
  swap
  · refine wedgeValue_of_degreeSum_ne ?_ _
    rw [degreeSum_append, hB, degreeSum_map_comp]
    exact hs
  obtain ⟨r, hr⟩ : ∃ r, degreeSum A + (r + 1) = D₁ := ⟨D₁ - degreeSum A - 1, by omega⟩
  have hsnd : B.map (·.comp snd) = (B.map (·.comp snd)).map fun f =>
      f.comp (((ContinuousLinearMap.id ℝ V₁).comp fst).prod snd) := by
    rw [List.map_map]
    rfl
  rw [hsnd]
  refine (wedgeValue_append_frame A (B.map (·.comp snd)) (ContinuousLinearMap.id ℝ V₁) hr
    w₁ w₂).trans ?_
  have h0 : fibreContraction (r + 1) w₂ (B.map (·.comp snd)) = 0 :=
    ContinuousAlternatingMap.ext fun v => by
      rw [fibreContraction_apply, wedgeValue_map_comp, ← wedgeForm_apply]
      exact (wedgeForm (r + 1 + D₂) B).toAlternatingMap.map_coord_zero (Fin.castAdd D₂ 0)
        (by simp [snd])
  rw [h0]
  simp [Manifold.WedgeAlgebra.wedgeAt_apply, Manifold.WedgeAlgebra.altSum]

variable {n : ℕ} {P : PolarisedManifold n} {q : ℕ} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

section List

/-- No variables for the cluster and all of them for the other vertices. -/
def closedSplit (l : List (G.variables ι).Point) : ListSplit [] l l where
  inner :=
    { position := fun a => a.elim0
      strictMono := fun a => a.elim0
      get_position := fun a => a.elim0 }
  outer :=
    { position := id
      strictMono := strictMono_id
      get_position := fun _ => rfl }
  bijective := ⟨fun a b h => by
      rcases a with a | a
      · exact a.elim0
      rcases b with b | b
      · exact b.elim0
      exact congrArg Sum.inr h, fun a => ⟨Sum.inr a, rfl⟩⟩

/-- The boundary vertices of the outer part are all of them. -/
theorem closedSplit_vertex (l : List (G.variables ι).Point) :
    (closedSplit l).outer.vertex = id := by
  funext b
  have hget : Injective (boundaryPositions G l).get :=
    List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
  exact hget ((closedSplit l).outer.get_vertex b)

end List

variable (lam : P.PairForm q)

section Mark

variable {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- The form at an edge with the mark. -/
def markHom (g g' : HalfEdge V G τ l) (x : Fin k → P.M) (y : Fin (boundaryCount G l) → P.N) :
    HomForm (ConfigurationVector n k (boundaryCount G l)) :=
  ⟨q, (PointFactor.pair g.vertex g'.vertex q lam).value G x y⟩

variable {lam} {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
  {i : Fin (graphSlots V G τ l Γ).length} {g g' : HalfEdge V G τ l}

/-- The values of the factors with the mark. -/
theorem valueList_markedFactors (hi : (graphSlots V G τ l Γ).get i = Sum.inr g)
    (hg : Γ g = Sum.inl g') (x : Fin k → P.M) (y : Fin (boundaryCount G l) → P.N) :
    valueList G (markedFactors lam Γ i) x y =
      ((graphSlots V G τ l Γ).map (slotHom Γ x y)).set i.1 (markHom lam g g' x y) := by
  rw [markedFactors_eq hi hg, valueList, List.map_set, map_value_graphPointFactors]
  rfl

end Mark

variable {S l : List (G.variables ι).Point} (f : VariableEmbedding S l) {a K : ℕ}
  (ev : Fin a → Fin K) {τ : Fin K → V.Monomial}

/-- The mark at a place of a part is that of the part, pulled back. -/
theorem markHom_insertion (g g' : HalfEdge V G (fun i => τ (ev i)) S) (x : Fin K → P.M)
    (y : Fin (boundaryCount G l) → P.N) :
    markHom lam (f.insertion ev g) (f.insertion ev g') x y =
      (markHom lam g g' (x ∘ ev) (y ∘ f.vertex)).comp (f.restrict ev) := by
  rcases g with g | g <;> rcases g' with g' | g' <;> rfl

omit f ev

variable {j o : ℕ} (e : Fin j ⊕ Fin o ≃ Fin K)
  {Q₁ : (closedSplit l).OuterEdge e τ → (closedSplit l).OuterEdge e τ ⊕ Fin l.length}
  {Q₂ : (closedSplit l).InnerEdge e τ →
    (closedSplit l).InnerEdge e τ ⊕ Fin ([] : List (G.variables ι).Point).length}

omit lam in
/-- Without variables there are no parameters. -/
theorem dataItems_slotData_nil {k : ℕ} {τ : Fin k → V.Monomial}
    (Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      HalfEdge V G τ [] ⊕ Fin ([] : List (G.variables ι).Point).length)
    (s : List (GraphSlot V G τ ([] : List (G.variables ι).Point))) :
    dataItems (s.map (slotData Q)) = [] := by
  refine List.filterMap_eq_nil_iff.2 fun d hd => ?_
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hd
  simp only [slotData]
  rcases slotPosition Q z with _ | c
  · rfl
  · exact c.elim0

omit lam in
/-- A sign of data, split over the two parts. -/
theorem dataSign_closedSplit (h₁ : IsGraph V G _ l Q₁) (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hA : ((graphSlots V G _ l Q₁).map fun s => (slotDegree Q₁ s : ℤ)).sum =
      ((o * (n + 1) + boundaryCount G l * n : ℕ) : ℤ)) :
    dataSign (configurationDimension n K (boundaryCount G l) : ℤ)
      (((graphSlots V G _ l Q₁).map (placeMap (closedSplit l).outer (e ∘ Sum.inr)) ++
          (graphSlots V G _ [] Q₂).map (placeMap (closedSplit l).inner (e ∘ Sum.inl))).map
        (slotData (splitGraph (closedSplit l) e Q₁ Q₂))) =
      dataSign (configurationDimension n o (boundaryCount G l) : ℤ)
          ((graphSlots V G _ l Q₁).map (slotData Q₁)) *
        dataSign (configurationDimension n j (boundaryCount G ([] : List (G.variables ι).Point)) : ℤ)
          ((graphSlots V G _ [] Q₂).map (slotData Q₂)) := by
  set dA := (graphSlots V G _ l Q₁).map (slotData Q₁)
  set dB := (graphSlots V G _ [] Q₂).map (slotData Q₂)
  have hmap : ((graphSlots V G _ l Q₁).map (placeMap (closedSplit l).outer (e ∘ Sum.inr)) ++
      (graphSlots V G _ [] Q₂).map (placeMap (closedSplit l).inner (e ∘ Sum.inl))).map
        (slotData (splitGraph (closedSplit l) e Q₁ Q₂)) = dA ++ dB := by
    simp only [List.map_append, List.map_map, dA, dB]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun s _ => ?_)
      (List.map_congr_left fun s _ => ?_)
    · refine ((isSubgraph_outer (closedSplit l) e Q₁ Q₂).slotData_placeMap (c := 0)
        (fun i => (Nat.zero_add _).symm) s).trans ?_
      simp
    · refine ((isSubgraph_inner (closedSplit l) e Q₁ Q₂).slotData_placeMap (c := 0)
        (fun i => i.elim0) s).trans ?_
      simp
  have hB : dataItems dB = [] := dataItems_slotData_nil Q₂ _
  have hT : Even (degreeTotal (dataItems dA)) := by
    have h2 := slotDegree_add_listDegree h₁ hdeg
    rw [hA, configurationDimension, Int.cast_add, add_eq_left, ← Int.cast_zero,
      ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
    rw [degreeTotal_graphSlots h₁]
    exact even_iff_two_dvd.2 (by simpa using h2)
  rw [hmap, configurationDimension, dimension_split (closedSplit l) e, Nat.cast_add,
    dataSign_product, hB, Int.negOnePow_even, one_mul]
  obtain ⟨t, ht⟩ := hT
  refine ⟨((j * (n + 1) + boundaryCount G ([] : List (G.variables ι).Point) * n : ℕ) : ℤ) * t, ?_⟩
  rw [ht]
  simp [crossParity, degreeTotal]
  ring

/-- **The product with the mark on an edge of a closed cluster**, on vectors of the other vertices
followed by those of the cluster: the products of the two graphs with their signs, times the sign
of ordering the vertices and that of the degree of the other vertices. -/
theorem wedgeValue_markedFactors_split (hdeg : ∀ r, G.deg r ≤ n + 1) (hq : q + 1 = n)
    (h₁ : IsGraph V G _ l Q₁) (h₂ : IsGraph V G _ ([] : List (G.variables ι).Point) Q₂)
    {g g' : (closedSplit l).InnerEdge e τ}
    {i₂ : Fin (graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).length}
    (hi₂ : (graphSlots V G _ [] Q₂).get i₂ = Sum.inr g) (hg : Q₂ g = Sum.inl g')
    {i : Fin (graphSlots V G τ l (splitGraph (closedSplit l) e Q₁ Q₂)).length}
    (hi : (graphSlots V G τ l (splitGraph (closedSplit l) e Q₁ Q₂)).get i =
      Sum.inr ((closedSplit l).innerInsertion e g))
    (x : Fin K → P.M) (y : Fin (boundaryCount G l) → P.N)
    {N D : ℕ} (hD : N = o * (n + 1) + boundaryCount G l * n + D)
    {w : Fin N → ConfigurationVector n K (boundaryCount G l)}
    {w₁ : Fin (o * (n + 1) + boundaryCount G l * n) → ConfigurationVector n o (boundaryCount G l)}
    {w₂ : Fin D → ConfigurationVector n j (boundaryCount G ([] : List (G.variables ι).Point))}
    (hw₁ : ∀ r, (closedSplit l).outer.restrict (e ∘ Sum.inr) (w r) =
      Fin.append w₁ (fun _ => 0) (Fin.cast hD r))
    (hw₂ : ∀ r, (closedSplit l).inner.restrict (e ∘ Sum.inl) (w r) =
      Fin.append (fun _ => 0) w₂ (Fin.cast hD r)) :
    signValue (graphSign (splitGraph (closedSplit l) e Q₁ Q₂)) *
        (-1) ^ slotDegreeSum (splitGraph (closedSplit l) e Q₁ Q₂)
          ((graphSlots V G τ l (splitGraph (closedSplit l) e Q₁ Q₂)).take i) *
        wedgeValue (valueList G (markedFactors lam (splitGraph (closedSplit l) e Q₁ Q₂) i) x y) w =
      signValue ((closedSplit l).unitsSign e) * (-1) ^ (o * (n + 1) + boundaryCount G l * n) *
        ((signValue (graphSign Q₁) * wedgeValue ((graphSlots V G _ l Q₁).map
            (slotHom Q₁ (x ∘ e ∘ Sum.inr) y)) w₁) *
          (signValue (graphSign Q₂) *
            (-1) ^ slotDegreeSum Q₂ ((graphSlots V G _ [] Q₂).take i₂) *
            wedgeValue (valueList G (markedFactors lam Q₂ i₂) (x ∘ e ∘ Sum.inl)
              (y ∘ (closedSplit l).inner.vertex)) w₂)) := by
  classical
  set Γ := splitGraph (closedSplit l) e Q₁ Q₂
  have hΓ : IsGraph V G τ l Γ := (isGraph_splitGraph (closedSplit l) e Q₁ Q₂).2 ⟨h₁, h₂⟩
  set po := placeMap (closedSplit l).outer (e ∘ Sum.inr) (V := V) (τ := τ)
  set pi := placeMap (closedSplit l).inner (e ∘ Sum.inl) (V := V) (τ := τ)
  set a : GraphSlot V G τ l := Sum.inr ((closedSplit l).innerInsertion e g)
  have hΓg : Γ ((closedSplit l).innerInsertion e g) = Sum.inl ((closedSplit l).innerInsertion e g') := by
    rw [show Γ ((closedSplit l).innerInsertion e g) = _ from isSubgraph_inner (closedSplit l) e Q₁ Q₂ g, hg]
    rfl
  have hslots : (graphSlots V G _ l Q₁).map po ++ (graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).map pi =
      ((graphSlots V G _ l Q₁).map po ++ ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂).map pi) ++ a :: ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).drop (i₂ + 1)).map pi := by
    conv_lhs => rw [← List.take_append_drop i₂.1 (graphSlots V G _ ([] : List (G.variables ι).Point) Q₂), List.drop_eq_getElem_cons i₂.2]
    rw [List.map_append, List.map_cons, ← List.append_assoc]
    refine congrArg (fun b => ((graphSlots V G _ l Q₁).map po ++ ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂).map pi) ++
      b :: ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).drop (i₂ + 1)).map pi) ?_
    rw [show (graphSlots V G _ ([] : List (G.variables ι).Point) Q₂)[i₂.1] = Sum.inr g from hi₂]
    rfl
  have hperm := perm_graphSlots_splitGraph (closedSplit l) e (Q₁ := Q₁) (Q₂ := Q₂)
  have hpair := pairwise_splitKey (closedSplit l) e h₁ h₂
  rw [hslots] at hperm hpair
  have hb : (markHom lam ((closedSplit l).innerInsertion e g) ((closedSplit l).innerInsertion e g') x y).1 + 1 =
      slotDegree Γ a := by
    show q + 1 = insertionDegree (Γ ((closedSplit l).innerInsertion e g))
    rw [hΓg]
    exact hq
  have hmark := graphSign_mul_wedgeValue_set hΓ hdeg (splitKey (closedSplit l) e Q₁ Q₂) hperm hpair hi x y
    (markHom lam ((closedSplit l).innerInsertion e g) ((closedSplit l).innerInsertion e g') x y) hb w
  rw [valueList_markedFactors hi hΓg, hmark, sortingSign_splitKey (closedSplit l) e h₁ h₂]
  have hpre : slotDegreeSum Γ ((graphSlots V G _ l Q₁).map po ++ ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂).map pi) =
      slotDegreeSum Q₁ (graphSlots V G _ l Q₁) + slotDegreeSum Q₂ ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂) := by
    simp only [slotDegreeSum, List.map_append, List.map_map, List.sum_append]
    refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun s _ => ?_))
      (congrArg List.sum (List.map_congr_left fun s _ => ?_))
    · exact (isSubgraph_outer (closedSplit l) e Q₁ Q₂).slotDegree_placeMap s
    · exact (isSubgraph_inner (closedSplit l) e Q₁ Q₂).slotDegree_placeMap s
  set A := (graphSlots V G _ l Q₁).map (slotHom Q₁ (x ∘ e ∘ Sum.inr) y)
  set B := valueList G (markedFactors lam Q₂ i₂) (x ∘ e ∘ Sum.inl) (y ∘ (closedSplit l).inner.vertex) with hB
  have hlist : (((graphSlots V G _ l Q₁).map po ++ ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂).map pi) ++ a :: ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).drop (i₂ + 1)).map pi).map
      (update (slotHom Γ x y) a (markHom lam ((closedSplit l).innerInsertion e g) ((closedSplit l).innerInsertion e g') x y)) =
      A.map (fun h => h.comp ((closedSplit l).outer.restrict (e ∘ Sum.inr))) ++
        B.map fun h => h.comp ((closedSplit l).inner.restrict (e ∘ Sum.inl)) := by
    have hnd : (((graphSlots V G _ l Q₁).map po ++ ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂).map pi) ++ a :: ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).drop (i₂ + 1)).map pi).Nodup :=
      hperm.nodup_iff.2 (nodup_graphSlots Γ)
    have hne : ∀ c ∈ (graphSlots V G _ l Q₁).map po ++ ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).take i₂).map pi ++ ((graphSlots V G _ ([] : List (G.variables ι).Point) Q₂).drop (i₂ + 1)).map pi, c ≠ a :=
      fun c hc h => (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 hnd)).1 (h ▸ hc)
    have hin : ∀ s, slotHom Γ x y (pi s) = (slotHom Q₂ (x ∘ e ∘ Sum.inl)
        (y ∘ (closedSplit l).inner.vertex) s).comp ((closedSplit l).inner.restrict (e ∘ Sum.inl)) :=
      fun s => (isSubgraph_inner (closedSplit l) e Q₁ Q₂).slotHom_placeMap h₂ x y s
    have hout : ∀ s, slotHom Γ x y (po s) = (slotHom Q₁ (x ∘ e ∘ Sum.inr) y s).comp
        ((closedSplit l).outer.restrict (e ∘ Sum.inr)) := fun s => by
      have h := (isSubgraph_outer (closedSplit l) e Q₁ Q₂).slotHom_placeMap h₁ x y s
      rwa [show (closedSplit l).outer.vertex = id from closedSplit_vertex l] at h
    rw [hB, valueList_markedFactors hi₂ hg, List.set_eq_take_append_cons_drop,
      if_pos (by simp)]
    simp only [List.map_append, List.map_cons, ← List.map_take, ← List.map_drop, List.map_map,
      update_self, A, List.append_assoc]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun s hs => ?_) (congrArg₂ (· ++ ·)
      (List.map_congr_left fun s hs => ?_) (congrArg₂ List.cons ?_
        (List.map_congr_left fun s hs => ?_)))
    · exact (update_of_ne (hne _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem hs)))) _ _).trans (hout s)
    · exact (update_of_ne (hne _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem hs)))) _ _).trans (hin s)
    · exact markHom_insertion lam (closedSplit l).inner (e ∘ Sum.inl) g g' x y
    · exact (update_of_ne (hne _ (List.mem_append_right _ (List.mem_map_of_mem hs))) _ _).trans
        (hin s)
  rw [hlist, wedgeValue_append_split _ _ A B hD hw₁ hw₂, hpre]
  by_cases hA : wedgeValue A w₁ = 0
  · rw [hA]
    simp
  have hsum : slotDegreeSum Q₁ (graphSlots V G _ l Q₁) = o * (n + 1) + boundaryCount G l * n := by
    have h : (degreeSum A : ℤ) = _ := degreeSum_map_slotHom Q₁ (x ∘ e ∘ Sum.inr) y
      (graphSlots V G _ l Q₁)
    have hA' : degreeSum A = o * (n + 1) + boundaryCount G l * n := by
      by_contra h'
      exact hA (wedgeValue_of_degreeSum_ne h' _)
    rw [hA'] at h
    simp only [slotDegreeSum]
    simpa [slotDegreeSum, Nat.cast_list_sum, Function.comp_def, ← @Nat.cast_inj ℤ] using h.symm
  have hsumZ : ((graphSlots V G _ l Q₁).map fun s => (slotDegree Q₁ s : ℤ)).sum =
      ((o * (n + 1) + boundaryCount G l * n : ℕ) : ℤ) := by
    rw [← hsum]
    simp [slotDegreeSum, Function.comp_def]
  rw [← hslots, dataSign_closedSplit e h₁ hdeg hsumZ, hsum, pow_add]
  simp only [graphSign, signValue_mul]
  ring

end QuantisationTheory.BVBFV
