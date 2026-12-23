/-
Edges and coordinates of a component inside the whole gluing.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellCounts
import Canon.Lemmas.NormalSurfaces.Closing.Basic
import Canon.Lemmas.NormalSurfaces.Decide.Components

/-!
# A component inside its gluing

The end pairs of a component are end pairs of the whole gluing, and coordinates on a component
become coordinates of the whole by zeros elsewhere.  This keeps solutions, extreme solutions and
Euler characteristics.  A gluing closes when each of its components does, as the growths of the
components can be carried out one after another.

## Main definitions and results

* `NormalSurfaces.componentEndPair`, injective, with image the classes of the component.
* `NormalSurfaces.extendFromComponent`, with `hasEulerCharacteristic_extendFromComponent`.
* `NormalSurfaces.exists_not_closes_component`.

This file contains lemmas and auxiliary definitions only.
-/

open TetrahedralGluing NormalSurface

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {r : Fin n}

/-- A tetrahedron lies in its own component. -/
theorem inComponent_refl (t : Fin n) : InComponent g t t := fun _ _ => rfl

/-- Components of tetrahedra in one component agree. -/
theorem inComponent_congr {r t : Fin n} (h : InComponent g r t) (u : Fin n) :
    InComponent g t u ↔ InComponent g r u :=
  forall₂_congr fun s hs => by rw [h s hs]

/-! ### End pairs -/

variable (g r) in
/-- The class in the whole gluing of a class of the component. -/
def componentEndPair : (componentGluing g r).EndPair → g.EndPair :=
  Quot.lift (fun p => g.endPair (componentEmb g r p.1, p.2.1, p.2.2)) fun p _
      ⟨a, hi, hj, h⟩ => by
    subst h
    obtain ⟨h1, h2⟩ := componentGluing_partner g r p.1 a
    rw [h2, show componentEmb g r _ = _ from congrArg Prod.fst h1, g.endPair_map hi hj]

/-- The map of classes on a representative. -/
theorem componentEndPair_endPair (p : Fin (componentCard g r) × Fin 4 × Fin 4) :
    componentEndPair g r ((componentGluing g r).endPair p) =
      g.endPair (componentEmb g r p.1, p.2.1, p.2.2) :=
  rfl

variable (g r) in
open scoped Classical in
/-- The class in the component of a class of the whole gluing, if there is one. -/
noncomputable def componentClass : g.EndPair → Option (componentGluing g r).EndPair :=
  Quot.lift
    (fun p => if h : InComponent g r p.1 then
      some ((componentGluing g r).endPair ((exists_componentEmb_eq g h).choose, p.2)) else none)
    fun ⟨t, i, j⟩ _ ⟨a, hi, hj, h⟩ => by
      subst h
      by_cases ht : InComponent g r t
      · obtain ⟨k, rfl⟩ := exists_componentEmb_eq g ht
        obtain ⟨h1, h2⟩ := componentGluing_partner g r k a
        have hp := (inComponent_partner_iff g r (componentEmb g r k, a)).2 ht
        have e : ∀ (m : Fin (componentCard g r)) (h : InComponent g r (componentEmb g r m)),
            (exists_componentEmb_eq g h).choose = m := fun m h =>
          componentEmb_injective g r (exists_componentEmb_eq g h).choose_spec
        have hk : (exists_componentEmb_eq g hp).choose = ((componentGluing g r).partner (k, a)).1 :=
          componentEmb_injective g r
            ((exists_componentEmb_eq g hp).choose_spec.trans (congrArg Prod.fst h1).symm)
        simp only [dif_pos ht, dif_pos hp, e k ht, hk, ← h2]
        rw [(componentGluing g r).endPair_map hi hj]
      · simp only [dif_neg ht,
          dif_neg (mt (inComponent_partner_iff g r (t, a)).1 ht)]

/-- A class of the component is found again. -/
theorem componentClass_componentEndPair (C : (componentGluing g r).EndPair) :
    componentClass g r (componentEndPair g r C) = some C := by
  obtain ⟨⟨i, p⟩, rfl⟩ := (componentGluing g r).exists_endPair C
  show (dite _ _ _) = _
  rw [dif_pos (inComponent_componentEmb g r i)]
  congr
  exact componentEmb_injective g r
    (exists_componentEmb_eq g (inComponent_componentEmb g r i)).choose_spec

/-- The classes that come from the component. -/
theorem isSome_componentClass (p : Fin n × Fin 4 × Fin 4) :
    (componentClass g r (g.endPair p)).isSome = true ↔ InComponent g r p.1 := by
  classical
  show (dite _ _ _ : Option (componentGluing g r).EndPair).isSome = true ↔ _
  split_ifs with h <;> simp [h]

/-- The map of classes is injective. -/
theorem componentEndPair_injective : Function.Injective (componentEndPair g r) := fun C D h =>
  Option.some_injective _ (by rw [← componentClass_componentEndPair C, h,
    componentClass_componentEndPair D])

/-- The map of classes commutes with reversing. -/
theorem componentEndPair_reverse (C : (componentGluing g r).EndPair) :
    componentEndPair g r ((componentGluing g r).reverse C) =
      g.reverse (componentEndPair g r C) := by
  obtain ⟨p, rfl⟩ := (componentGluing g r).exists_endPair C
  rfl

/-- The map of classes commutes with taking tails. -/
theorem componentEndPair_tail (C : (componentGluing g r).EndPair) :
    componentEndPair g r ((componentGluing g r).tail C) = g.tail (componentEndPair g r C) := by
  obtain ⟨p, rfl⟩ := (componentGluing g r).exists_endPair C
  rfl

/-! ### Closing -/

/-- The vertices reached from a vertex of the component through edges of the component and edges
elsewhere are reached in the component. -/
theorem edgesConnect_componentEndPair {K : Set g.EndPair}
    {L : Set (componentGluing g r).EndPair} (hK : ∀ C ∈ K, componentClass g r C = none)
    {u v : g.EndPair} (h : EdgesConnect g (K ∪ componentEndPair g r '' L) u v) :
    ((componentClass g r u).isSome ↔ (componentClass g r v).isSome) ∧
      ∀ a b, componentClass g r u = some a → componentClass g r v = some b →
        EdgesConnect (componentGluing g r) L a b := by
  have htail : ∀ C, (componentClass g r (g.tail C)).isSome = (componentClass g r C).isSome ∧
      (componentClass g r (g.reverse C)).isSome = (componentClass g r C).isSome := by
    intro C
    obtain ⟨p, rfl⟩ := g.exists_endPair C
    exact ⟨Bool.eq_iff_iff.2
        (by rw [g.tail_endPair, isSome_componentClass, isSome_componentClass]),
      Bool.eq_iff_iff.2 (by rw [g.reverse_endPair, isSome_componentClass, isSome_componentClass])⟩
  induction h with
  | rel u v h =>
    obtain ⟨C, hC, rfl, rfl⟩ := h
    refine ⟨by simp [htail], fun a b ha hb => ?_⟩
    rcases hC with hC | ⟨D, hD, rfl⟩
    · have := (htail C).1
      simp [ha, hK C hC] at this
    · rw [← componentEndPair_tail, componentClass_componentEndPair, Option.some.injEq] at ha
      rw [← componentEndPair_reverse, ← componentEndPair_tail, componentClass_componentEndPair,
        Option.some.injEq] at hb
      exact .rel _ _ ⟨D, hD, ha, hb⟩
  | refl u =>
    exact ⟨Iff.rfl, fun a b ha hb => Option.some_injective _ (ha.symm.trans hb) ▸ .refl a⟩
  | symm u v _ ih => exact ⟨ih.1.symm, fun a b ha hb => .symm _ _ (ih.2 b a hb ha)⟩
  | trans u w v _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun a b ha hb => ?_⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (ih.1.1 (by simp [ha]))
    exact .trans _ _ _ (ih.2 a c ha hc) (ih'.2 c b hc hb)

/-- A growth in the component is carried out after one that stayed outside it. -/
theorem GrownEdges.union_component {K : Set g.EndPair}
    {L : Set (componentGluing g r).EndPair} (hK : GrownEdges g K)
    (hout : ∀ C ∈ K, componentClass g r C = none) (hL : GrownEdges (componentGluing g r) L) :
    GrownEdges g (K ∪ componentEndPair g r '' L) := by
  have hadd : ∀ (L : Set (componentGluing g r).EndPair) (C : (componentGluing g r).EndPair),
      K ∪ componentEndPair g r '' addEdge _ L C =
        addEdge g (K ∪ componentEndPair g r '' L) (componentEndPair g r C) := fun L C => by
    simp only [addEdge, Set.image_insert_eq, componentEndPair_reverse, Set.union_insert]
  have hmem : ∀ {L : Set (componentGluing g r).EndPair} {C : (componentGluing g r).EndPair},
      componentEndPair g r C ∈ K ∪ componentEndPair g r '' L ↔ C ∈ L := fun {L C} => by
    refine ⟨fun h => h.elim (fun h => ?_) fun ⟨D, hD, e⟩ =>
      componentEndPair_injective e ▸ hD,
      fun h => Or.inr ⟨C, h, rfl⟩⟩
    simpa [componentClass_componentEndPair] using hout _ h
  induction hL with
  | empty => simpa using hK
  | @tree L t i j _ hij hcon ih =>
    rw [hadd, componentEndPair_endPair]
    refine ih.tree _ i j hij fun h => hcon ((edgesConnect_componentEndPair hout h).2 _ _ ?_ ?_)
    exacts [componentClass_componentEndPair ((componentGluing g r).endPair (t, i, i)),
      componentClass_componentEndPair ((componentGluing g r).endPair (t, j, j))]
  | @face L t i j k _ hij hjk hik h1 h2 h3 ih =>
    rw [hadd, componentEndPair_endPair]
    exact ih.face _ i j k hij hjk hik (hmem.2 h1) (hmem.2 h2) fun h => h3 (hmem.1 h)

/-- **A gluing that does not close has a component that does not close.** -/
theorem exists_not_closes_component (h : ¬Closes g) : ∃ r, ¬Closes (componentGluing g r) := by
  classical
  by_contra hall
  push Not at hall
  have key : ∀ S : Finset (Fin n), ∃ K, GrownEdges g K ∧
      (∀ t i j, i ≠ j → (∃ s ∈ S, InComponent g s t) → g.endPair (t, i, j) ∈ K) ∧
      ∀ r, (∀ s ∈ S, ¬InComponent g s r) → ∀ C ∈ K, componentClass g r C = none := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨∅, .empty, by simp, by simp⟩
    | @insert r S hr ih =>
      obtain ⟨K, hK, hcover, hout⟩ := ih
      by_cases hs : ∃ s ∈ S, InComponent g s r
      · obtain ⟨s, hs, hsr⟩ := hs
        refine ⟨K, hK, fun t i j hij ⟨u, hu, hut⟩ => hcover t i j hij ?_,
          fun t ht => hout t fun u hu => ht u (Finset.mem_insert_of_mem hu)⟩
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact ⟨s, hs, (inComponent_congr hsr t).1 hut⟩
        · exact ⟨u, hu, hut⟩
      push Not at hs
      obtain ⟨L, hL, hfull⟩ := hall r
      refine ⟨K ∪ componentEndPair g r '' L, hK.union_component (hout r hs) hL,
        fun t i j hij ⟨u, hu, hut⟩ => ?_, fun t ht C hC => ?_⟩
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · obtain ⟨k, rfl⟩ := exists_componentEmb_eq g hut
          exact Or.inr ⟨_, hfull k i j hij, componentEndPair_endPair (k, i, j)⟩
        · exact Or.inl (hcover t i j hij ⟨u, hu, hut⟩)
      · rcases hC with hC | ⟨D, -, rfl⟩
        · exact hout t (fun u hu => ht u (Finset.mem_insert_of_mem hu)) C hC
        · obtain ⟨⟨k, p⟩, rfl⟩ := (componentGluing g r).exists_endPair D
          refine dif_neg fun hk => ht r (Finset.mem_insert_self r S) ?_
          exact (inComponent_congr (inComponent_componentEmb g r k) t).1
            ((inComponent_congr hk t).2 (inComponent_refl t))
  obtain ⟨K, hK, hcover, -⟩ := key Finset.univ
  exact h ⟨K, hK, fun t i j hij =>
    hcover t i j hij ⟨t, Finset.mem_univ t, inComponent_refl t⟩⟩

/-! ### Coordinates -/

variable (g r) in
/-- A coordinate of the component as one of the whole gluing. -/
def componentPiece (p : Fin (componentCard g r) × Fin 10) : Fin n × Fin 10 :=
  (componentEmb g r p.1, p.2)

/-- Coordinates of the component are coordinates of the whole. -/
theorem componentPiece_injective : Function.Injective (componentPiece g r) := fun _ _ h =>
  Prod.ext (componentEmb_injective g r (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2

variable (g r) in
/-- Coordinates of a component with zeros elsewhere. -/
noncomputable def extendFromComponent (x : Fin (componentCard g r) × Fin 10 → ℕ) :
    Fin n × Fin 10 → ℕ :=
  Function.extend (componentPiece g r) x 0

variable {x : Fin (componentCard g r) × Fin 10 → ℕ}

/-- The extended coordinates in the component. -/
theorem extendFromComponent_componentEmb (i : Fin (componentCard g r)) (k : Fin 10) :
    extendFromComponent g r x (componentEmb g r i, k) = x (i, k) :=
  componentPiece_injective.extend_apply x 0 (i, k)

/-- The extended coordinates outside the component. -/
theorem extendFromComponent_of_not {t : Fin n} (ht : ¬InComponent g r t) (k : Fin 10) :
    extendFromComponent g r x (t, k) = 0 :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => ht (by
    obtain rfl : componentEmb g r p.1 = t := congrArg Prod.fst hp
    exact inComponent_componentEmb g r p.1)

/-- A sum over all pieces is one over those of the component. -/
theorem sum_extend_eq {M : Type*} [AddCommMonoid M] (F : Fin n → M)
    (h : ∀ t, ¬InComponent g r t → F t = 0) :
    ∑ t, F t = ∑ i, F (componentEmb g r i) :=
  (Fintype.sum_of_injective _ (componentEmb_injective g r) _ F (fun t ht => h t fun hc =>
    ht (exists_componentEmb_eq g hc)) fun _ => rfl).symm

/-- The arcs of extended coordinates. -/
theorem arcSum_extendFromComponent (i : Fin (componentCard g r)) (a b : Fin 4) :
    arcSum (extendFromComponent g r x) (componentEmb g r i, a) b = arcSum x (i, a) b := by
  simp [arcSum, extendFromComponent_componentEmb]

/-- No arc lies outside the component. -/
theorem arcSum_extendFromComponent_of_not {t : Fin n} (ht : ¬InComponent g r t) (a b : Fin 4) :
    arcSum (extendFromComponent g r x) (t, a) b = 0 := by
  simp [arcSum, extendFromComponent_of_not ht]

/-- Extended solutions solve. -/
theorem solvesAll_extendFromComponent (hx : SolvesAll (componentGluing g r).matchingEquations x) :
    SolvesAll g.matchingEquations (extendFromComponent g r x) := by
  rw [solvesAll_matchingEquations_iff] at hx ⊢
  rintro ⟨t, a⟩ b
  by_cases ht : InComponent g r t
  · obtain ⟨i, rfl⟩ := exists_componentEmb_eq g ht
    obtain ⟨h1, h2⟩ := componentGluing_partner g r i a
    rw [← h1, ← h2, arcSum_extendFromComponent, arcSum_extendFromComponent, hx (i, a) b]
  · rw [arcSum_extendFromComponent_of_not ht, show g.partner (t, a) =
      ((g.partner (t, a)).1, (g.partner (t, a)).2) from rfl,
      arcSum_extendFromComponent_of_not (mt (inComponent_partner_iff g r (t, a)).1 ht)]

/-- Extended coordinates are compatible. -/
theorem isCompatible_extendFromComponent (hx : IsCompatible x) :
    IsCompatible (extendFromComponent g r x) := fun t k l hk hl hne => by
  by_cases ht : InComponent g r t
  · obtain ⟨i, rfl⟩ := exists_componentEmb_eq g ht
    simpa [extendFromComponent_componentEmb] using hx i k l hk hl hne
  · simp [extendFromComponent_of_not ht]

/-- Extension adds no octagon. -/
theorem octagonCount_extendFromComponent :
    octagonCount (extendFromComponent g r x) = octagonCount x := by
  rw [octagonCount, sum_extend_eq (g := g) (r := r) _
    fun t ht => by simp [extendFromComponent_of_not ht]]
  simp [octagonCount, extendFromComponent_componentEmb]

/-- Extension keeps the Euler characteristic. -/
theorem hasEulerCharacteristic_extendFromComponent
    (hx : SolvesAll (componentGluing g r).matchingEquations x) {χ : ℤ}
    (hχ : (componentGluing g r).HasEulerCharacteristic x χ) :
    g.HasEulerCharacteristic (extendFromComponent g r x) χ := by
  classical
  have hy := (g.solvesAll_matchingEquations_iff _).1 (solvesAll_extendFromComponent hx)
  have hedge : ∀ o : OrientedEdge (Fin n), ¬InComponent g r o.1.1 →
      edgeCount (extendFromComponent g r x) o = 0 := fun o ho => by
    simp [edgeCount, arcSum_extendFromComponent_of_not ho]
  have hw : g.coordinateWeight (extendFromComponent g r x) =
      (componentGluing g r).coordinateWeight x := by
    rw [coordinateWeight, coordinateWeight]
    congr 1
    let _ := Fintype.ofFinite g.EdgeClass
    let _ := Fintype.ofFinite (componentGluing g r).EdgeClass
    let Φ : (componentGluing g r).EdgeClass → g.EdgeClass := fun C =>
      ⟨componentEndPair g r C.1, fun h =>
        C.2 (componentEndPair_injective ((componentEndPair_tail C.1).trans h))⟩
    refine (Fintype.sum_of_injective Φ (fun C D h => Subtype.ext
      (componentEndPair_injective (Subtype.ext_iff.1 h))) _ _ (fun D hD => hedge _ fun hc => hD ?_)
      fun C => ?_).symm
    · obtain ⟨i, hi⟩ := exists_componentEmb_eq g hc
      refine ⟨(componentGluing g r).edgeClass ⟨(i, (g.exists_edgeClass D).choose.1.2),
        (g.exists_edgeClass D).choose.2⟩, Subtype.ext ?_⟩
      have := congrArg Subtype.val (g.exists_edgeClass D).choose_spec
      simp only [edgeClass] at this
      simp only [Φ, edgeClass, componentEndPair_endPair, hi]
      exact this
    · obtain ⟨⟨⟨i, a, b⟩, hab⟩, ho⟩ : ∃ o, (componentGluing g r).edgeClass o = C :=
        ⟨_, ((componentGluing g r).exists_edgeClass C).choose_spec⟩
      rw [g.edgeCount_eq_of_edgeClass_eq hy (o' := ⟨(componentEmb g r i, a, b), hab⟩)
        ((g.exists_edgeClass (Φ C)).choose_spec.trans (Subtype.ext (by subst ho; rfl))),
        (componentGluing g r).edgeCount_eq_of_edgeClass_eq
          (((componentGluing g r).solvesAll_matchingEquations_iff x).1 hx)
          (o' := ⟨(i, a, b), hab⟩)
          (((componentGluing g r).exists_edgeClass C).choose_spec.trans ho.symm)]
      simp [edgeCount, arcSum_extendFromComponent]
  rw [HasEulerCharacteristic, eulerTwice] at hχ ⊢
  rw [hw, ← hχ, sum_extend_eq (g := g) (r := r) _
      (fun t ht => by simp [arcSum_extendFromComponent_of_not ht]),
    Fintype.sum_prod_type, sum_extend_eq (g := g) (r := r) _
      (fun t ht => by simp [extendFromComponent_of_not ht]),
    Fintype.sum_prod_type]
  simp [arcSum_extendFromComponent, extendFromComponent_componentEmb]

end NormalSurfaces
