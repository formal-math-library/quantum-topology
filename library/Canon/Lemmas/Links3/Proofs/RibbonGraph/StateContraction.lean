import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Contract
import Canon.Published3.RibbonGraph.Contraction
import Mathlib.GroupTheory.Perm.List
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel

/-!
# Contraction of an edge of a state

A state in the sense of `Canon.CodeValue.State` is a family of vertices, each with its slots in a
cyclic order and filled with a diagram, whose slots are joined in pairs by edges.  Without the
diagrams it is a ribbon graph.  The step `Canon.CodeValue.Contract` of states is the official
contraction `Published3.RibbonGraph.contract` of this ribbon graph if the edge joins two different
vertices, and the deletion `Published3.RibbonGraph.delete` if it is a loop whose ends are
neighbours.  For other loops there is no such step.

## Main results

* `Published3.Links.StateContraction.exists_underlies`: a ribbon graph underlies every state with
  distinct slots that is closed under its edges.
* `Published3.Links.StateContraction.underlies_contract`, `underlies_delete`: the ribbon graph that
  underlies the state after the step.
* `Published3.Links.StateContraction.existsUnique_contract_iff`: the edges along which there is a
  step.
-/

open Combinatorics Canon.CodeValue

namespace Published3.Links.StateContraction

section Perm

variable {H X : Type*}

theorem headD_append_cons (Q R : List X) (y a : X) : (Q ++ y :: R).headD a = Q.headD y := by
  cases Q <;> rfl

variable [DecidableEq H] [DecidableEq X] {σ : Equiv.Perm H} {τ : Equiv.Perm X}

/-- The point that follows `a` in a cyclic list that can be turned to start with `a`. -/
theorem formPerm_eq_headD {l M : List X} {a : X} (hn : l.Nodup) (h : l ~r (a :: M)) :
    l.formPerm a = M.headD a := by
  rw [List.formPerm_eq_of_isRotated hn h]
  rcases M with _ | ⟨b, M⟩
  · simp
  · exact List.formPerm_apply_head _ _ _ (h.nodup_iff.1 hn)

/-- Taking the first point out of a cyclic list. -/
theorem takeOut_formPerm {l : List X} {a : X} (h : (a :: l).Nodup) :
    RibbonGraph.takeOut (a :: l).formPerm a = l.formPerm := by
  rcases l with _ | ⟨b, l⟩
  · ext
    simp [RibbonGraph.takeOut]
  · rw [RibbonGraph.takeOut, List.formPerm_apply_head _ _ _ h, List.formPerm_cons_cons,
      ← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- Taking out a point is compatible with an injection under which the permutations agree at two
points. -/
theorem map_takeOut {ι : H → X} (hι : Function.Injective ι) {a z : H} (ha : ι (σ a) = τ (ι a))
    (hz : ι (σ z) = τ (ι z)) :
    ι (RibbonGraph.takeOut σ a z) = RibbonGraph.takeOut τ (ι a) (ι z) := by
  simp only [RibbonGraph.takeOut, Equiv.Perm.mul_apply, hι.map_swap, ha, hz]

/-- If a permutation runs through the cyclic list `a, P, b, Q`, then it runs through `P, Q` after
`a` and `b` have been taken out. -/
theorem map_takeOut_takeOut {ι : H → X} (hι : Function.Injective ι) {a b : H} {P Q : List X}
    (hn : (ι a :: (P ++ ι b :: Q)).Nodup)
    (h : ∀ z, ι z ∈ ι a :: (P ++ ι b :: Q) → ι (σ z) = (ι a :: (P ++ ι b :: Q)).formPerm (ι z))
    {z : H} (hz : ι z ∈ P ++ Q) :
    ι (RibbonGraph.takeOut (RibbonGraph.takeOut σ a) b z) = (P ++ Q).formPerm (ι z) := by
  have h1 : ∀ z, ι z ∈ ι a :: (P ++ ι b :: Q) →
      ι (RibbonGraph.takeOut σ a z) = (P ++ ι b :: Q).formPerm (ι z) := fun z hz => by
    rw [map_takeOut hι (h a (by simp)) (h z hz), takeOut_formPerm hn]
  have hr : (P ++ ι b :: Q) ~r (ι b :: (Q ++ P)) := List.isRotated_append
  have hn' : (P ++ ι b :: Q).Nodup := (List.nodup_cons.1 hn).2
  rw [map_takeOut hι (h1 b (by simp)) (h1 z (by simp at hz ⊢; tauto)),
    List.formPerm_eq_of_isRotated hn' hr, takeOut_formPerm (hr.nodup_iff.1 hn')]
  rw [List.formPerm_eq_of_isRotated (List.nodup_cons.1 (hr.nodup_iff.1 hn')).2
    List.isRotated_append]

/-- If a permutation runs through the cyclic lists `a, D` and `b, C`, then it runs through
`a, C, b, D` after its values at `a` and `b` have been exchanged. -/
theorem map_mul_swap {ι : H → X} (hι : Function.Injective ι) {a b : H} {C D : List X}
    (hn : (ι a :: (C ++ ι b :: D)).Nodup)
    (ha : ∀ z, ι z ∈ ι a :: D → ι (σ z) = (ι a :: D).formPerm (ι z))
    (hb : ∀ z, ι z ∈ ι b :: C → ι (σ z) = (ι b :: C).formPerm (ι z)) (z : H)
    (hz : ι z ∈ ι a :: (C ++ ι b :: D)) :
    ι ((σ * Equiv.swap a b) z) = (ι a :: (C ++ ι b :: D)).formPerm (ι z) := by
  have hD : (ι a :: D).Nodup := hn.sublist (by simp)
  have hC : (ι b :: C).Nodup := by
    refine List.Nodup.sublist (l₂ := ι b :: (D ++ ι a :: C)) (by simp) ?_
    exact ((List.isRotated_append (l := ι a :: C) (l' := ι b :: D)).nodup_iff).1 (by simpa using hn)
  rw [Equiv.Perm.mul_apply]
  by_cases hza : z = a
  · subst hza
    rw [Equiv.swap_apply_left, hb b (by simp), formPerm_eq_headD hC (.refl _),
      formPerm_eq_headD hn (.refl _), headD_append_cons]
  by_cases hzb : z = b
  · subst hzb
    rw [Equiv.swap_apply_right, ha a (by simp), formPerm_eq_headD hD (.refl _),
      formPerm_eq_headD (M := D ++ ι a :: C) hn
        (by simpa using List.isRotated_append (l := ι a :: C) (l' := ι z :: D)), headD_append_cons]
  rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
  have hz' : ι z ∈ C ∨ ι z ∈ D := by
    simpa [hι.eq_iff, hza, hzb] using hz
  rcases hz' with hz' | hz'
  · obtain ⟨P, Q, rfl⟩ := List.append_of_mem hz'
    rw [hb z (by simp), formPerm_eq_headD (M := Q ++ ι b :: P) hC
        (by simpa using List.isRotated_append (l := ι b :: P) (l' := ι z :: Q)),
      formPerm_eq_headD (M := Q ++ ι b :: (D ++ ι a :: P)) hn
        (by simpa using List.isRotated_append (l := ι a :: P) (l' := ι z :: (Q ++ ι b :: D))),
      headD_append_cons, headD_append_cons]
  · obtain ⟨P, Q, rfl⟩ := List.append_of_mem hz'
    rw [ha z (by simp), formPerm_eq_headD (M := Q ++ ι a :: P) hD
        (by simpa using List.isRotated_append (l := ι a :: P) (l' := ι z :: Q)),
      formPerm_eq_headD (M := Q ++ ι a :: (C ++ ι b :: P)) hn
        (by simpa using List.isRotated_append (l := ι a :: (C ++ ι b :: P)) (l' := ι z :: Q)),
      headD_append_cons, headD_append_cons]

end Perm

section State

variable {κ X : Type} {e : X → End κ} [DecidableEq X] {V H : Type*} [Fintype V] [Finite H]

/-- The ribbon graph `R` underlies the state `S`, whose slots name its half-edges along `ι`: the
vertices of the state are numbered by those of `R`, the slots of each are the half-edges there in
the same cyclic order, and the edges of the state are those of `R`. -/
structure Underlies (G : Edges e) (S : State e) (R : RibbonGraph V H) (ι : H → X) : Prop where
  injective : Function.Injective ι
  partner : ∀ h, G.partner (ι h) = ι (R.flip h)
  exists_vertex : ∃ v : V → Vertex e, S = Finset.univ.val.map (fun i => (v i).cls) ∧
    ∀ i, (v i).slots.Nodup ∧ (∀ x, x ∈ (v i).slots ↔ ∃ h, R.vert h = i ∧ ι h = x) ∧
      ∀ h, R.vert h = i → ι (R.next h) = (v i).slots.formPerm (ι h)

variable {G : Edges e} {S T : State e} {R : RibbonGraph V H} {ι : H → X}

/-- The slots of a state over a ribbon graph are distinct. -/
theorem Underlies.nodup (hR : Underlies G S R ι) : (stateSlots S).Nodup := by
  obtain ⟨v, rfl, hv⟩ := hR.exists_vertex
  rw [stateSlots, Multiset.bind_map, Multiset.nodup_bind]
  refine ⟨fun i _ => Multiset.coe_nodup.2 (hv i).1, ?_⟩
  refine Multiset.Nodup.pairwise (fun i _ j _ hij => ?_) Finset.univ.nodup
  refine Multiset.disjoint_left.2 fun {x} hx hx' => hij ?_
  obtain ⟨h, rfl, rfl⟩ := ((hv i).2.1 x).1 hx
  obtain ⟨h', rfl, hh⟩ := ((hv j).2.1 _).1 hx'
  rw [hR.injective hh]

omit [Fintype V] [Finite H] in
/-- **A ribbon graph underlies every state** with distinct slots that is closed under its edges. -/
theorem exists_underlies (hn : (stateSlots S).Nodup)
    (hS : ∀ x ∈ stateSlots S, G.partner x ∈ stateSlots S) :
    ∃ (n : ℕ) (H : Type) (_ : Finite H) (R : RibbonGraph (Fin n) H) (ι : H → X),
      Underlies G S R ι := by
  obtain ⟨l, rfl⟩ : ∃ l : List (Vertex e), S = ↑(l.map Vertex.cls) := by
    obtain ⟨S', rfl⟩ := Multiset.map_surjective_of_surjective
      (Quotient.mk_surjective (s := rotSetoid e)) S
    obtain ⟨l, rfl⟩ := Quot.exists_rep S'
    exact ⟨l, rfl⟩
  have hval : (↑(l.map Vertex.cls) : State e) =
      Finset.univ.val.map fun i : Fin l.length => l[i].cls := by
    rw [Fin.univ_val_map]
    exact congrArg _ (List.ext_getElem (by simp) (by simp))
  have hslots : stateSlots (↑(l.map Vertex.cls) : State e) = ↑(l.map Vertex.slots).flatten := by
    clear hn hS hval
    induction l with
    | nil => rfl
    | cons v l ih => exact (stateSlots_cons v _).trans (congrArg _ ih)
  -- the half-edges are the places in the lists of slots
  let ι : (Σ i : Fin l.length, Fin l[i].slots.length) → X := fun p => l[p.1].slots[p.2]
  have hι : Function.Injective ι := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h1 := List.nodup_flatten.1 (Multiset.coe_nodup.1 (hslots ▸ hn))
    have h2 : ∀ i j : Fin l.length, i < j → l[i].slots.Disjoint l[j].slots := fun i j hij =>
      (List.pairwise_map.1 h1.2).rel_get_of_lt hij
    have h3 : ι ⟨i, a⟩ ∈ l[i].slots := List.getElem_mem _
    have h4 : ι ⟨j, b⟩ ∈ l[j].slots := List.getElem_mem _
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact (h2 i j hij h3 (h ▸ h4)).elim
    · obtain rfl := Fin.ext ((h1.1 l[i].slots
        (List.mem_map_of_mem (List.getElem_mem _))).getElem_inj_iff.1 h)
      rfl
    · exact (h2 j i hij h4 (h ▸ h3)).elim
  have hmem : ∀ x, x ∈ stateSlots (↑(l.map Vertex.cls) : State e) ↔ ∃ p, ι p = x := fun x => by
    rw [hslots, Multiset.mem_coe, List.mem_flatten]
    constructor
    · rintro ⟨_, h1, h2⟩
      obtain ⟨v, h3, rfl⟩ := List.mem_map.1 h1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h3
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h2
      exact ⟨⟨⟨i, hi⟩, ⟨k, hk⟩⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, List.mem_map_of_mem (List.getElem_mem p.1.2), List.getElem_mem _⟩
  choose flip hflip using fun p => (hmem _).1 (hS (ι p) ((hmem _).2 ⟨p, rfl⟩))
  refine ⟨l.length, _, inferInstance, {
    vert := Sigma.fst
    flip := flip
    flip_flip := fun p => hι (by rw [hflip, hflip, G.partner_partner])
    flip_ne := fun p h => G.partner_ne (ι p) (by rw [← hflip, h])
    next := Equiv.sigmaCongrRight fun i => finRotate _
    vert_next := fun p => rfl
    exists_pow_next_eq := ?_ }, ι, hι, fun p => (hflip p).symm, fun i => l[i], hval, fun i => ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ (rfl : i = j)
    have := a.neZero
    refine ⟨(b - a).1, ?_⟩
    have h1 : ∀ n : ℕ, ((Equiv.sigmaCongrRight fun i : Fin l.length =>
        finRotate l[i].slots.length) ^ n) ⟨i, a⟩ = ⟨i, (finRotate _)^[n] a⟩ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']; rfl
    rw [h1, ← finCycle_eq_finRotate_iterate]
    simp
  · have h1 : l[i].slots.Nodup := nodup_of_mem hn
      (Multiset.mem_coe.2 (List.mem_map_of_mem (List.getElem_mem _)))
    refine ⟨h1, fun x => ⟨fun hx => ?_, ?_⟩, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨i, ⟨k, hk⟩⟩, rfl, rfl⟩
    · rintro ⟨⟨_, a⟩, rfl, rfl⟩
      exact List.getElem_mem _
    · rintro ⟨j, a⟩ (rfl : j = i)
      have := a.neZero
      refine Eq.trans ?_ (List.formPerm_apply_getElem _ h1 a a.2).symm
      change l[j].slots[(finRotate _ a : ℕ)] = _
      congr 1
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- A vertex of the state that has a slot of the vertex with the number `i` is this vertex. -/
theorem cls_eq_of_slot (hR : Underlies G S R ι) {v : V → Vertex e}
    (hS : S = Finset.univ.val.map (fun i => (v i).cls))
    (hv : ∀ i x, x ∈ (v i).slots ↔ ∃ h, R.vert h = i ∧ ι h = x) {u : Vertex e} (hu : u.cls ∈ S)
    {h : H} (hx : ι h ∈ u.slots) : u.cls = (v (R.vert h)).cls :=
  cls_eq_of_mem hR.nodup hu
    (hS ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)) hx ((hv _ _).2 ⟨h, rfl, rfl⟩)

variable [DecidableEq V] [DecidableEq H]

/-- The numbers other than `i`, each with the value of a function there. -/
theorem map_univ_ne {α : Type*} (i : V) (f : V → α) :
    (Finset.univ : Finset {j // j ≠ i}).val.map (fun j : {j // j ≠ i} => f j) =
      (Finset.univ.val.erase i).map f := by
  have h : (Finset.univ : Finset {j // j ≠ i}).map (Function.Embedding.subtype _) =
      Finset.univ.erase i := by
    ext j
    simp
  rw [← Finset.erase_val, ← h, Finset.map_val, Multiset.map_map]
  rfl

/-- The vertex of `R / e` at which a half-edge lies. -/
theorem contract_vert_val {h : H} (hh : R.vert h ≠ R.vert (R.flip h))
    (z : {x // x ≠ h ∧ x ≠ R.flip h}) : ((RibbonGraph.contract R h hh).vert z : V) =
      if R.vert z = R.vert (R.flip h) then R.vert h else R.vert z := by
  change (RibbonGraph.contractVert R hh (R.vert z)).1 = _
  unfold RibbonGraph.contractVert
  split_ifs <;> rfl

/-- **The step along an edge between two vertices is the contraction of the edge**: if the ribbon
graph `R` underlies the state `S`, then `R / e` underlies the state after the step. -/
theorem underlies_contract (hR : Underlies G S R ι) {h : H} (hh : R.vert h ≠ R.vert (R.flip h))
    (hT : Contract G (ι h) S T) : Underlies G T (RibbonGraph.contract R h hh) (fun x => ι x) := by
  obtain ⟨v, hS, hv⟩ := hR.exists_vertex
  have hv' := fun i => (hv i).2.1
  have hn := hR.nodup
  have hmem₀ : ∀ i z, ι z ∈ (v i).slots ↔ R.vert z = i := fun i z => (hv' i _).trans
    ⟨fun ⟨z', h1, h2⟩ => hR.injective h2 ▸ h1, fun h1 => ⟨z, h1, rfl⟩⟩
  cases hT with
  | close u A B hu S' =>
    exfalso
    have h1 := cls_eq_of_slot hR hS hv' (Multiset.mem_cons_self _ _) (h := h) (by simp [hu])
    have h2 := cls_eq_of_slot hR hS hv' (Multiset.mem_cons_self _ _) (h := R.flip h)
      (by simp [hu, hR.partner])
    have h3 := (Quotient.exact (h1.symm.trans h2) : Vertex.Rot _ _).isRotated.mem_iff (a := ι h)
    obtain ⟨z, hz, hz'⟩ := (hv' _ _).1 (h3.1 ((hv' _ _).2 ⟨h, rfl, rfl⟩))
    exact hh (by rw [← hz, hR.injective hz'])
  | join u w A B C hu hw₀ S' =>
    have hw : w.slots = ι (R.flip h) :: C := by rw [hw₀, hR.partner]
    have h1 := cls_eq_of_slot hR hS hv' (Multiset.mem_cons_self _ _) (h := h) (by simp [hu])
    have h2 := cls_eq_of_slot hR hS hv' (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      (h := R.flip h) (by simp [hw])
    have r1 := (Quotient.exact h1 : Vertex.Rot _ _).isRotated
    have r2 := (Quotient.exact h2 : Vertex.Rot _ _).isRotated
    have hu' : u.slots ~r (ι h :: (B ++ A)) := by
      simpa [hu] using List.isRotated_append (l := A) (l' := ι h :: B)
    -- the slots that are joined, in their cyclic order
    have hN : (ι h :: (C ++ ι (R.flip h) :: (B ++ A))).Nodup := by
      have h3 : (u.slots ++ w.slots).Nodup := by
        rw [stateSlots_cons, stateSlots_cons, ← add_assoc, Multiset.nodup_add] at hn
        exact hn.1
      refine (List.Perm.nodup_iff ?_).1 h3
      rw [hu, hw, ← List.singleton_append (l := C ++ _), ← List.singleton_append (l := B ++ A),
        ← List.singleton_append (l := C)]
      simp only [← Multiset.coe_eq_coe, ← Multiset.coe_add]
      abel
    have hnext := fun z => map_takeOut_takeOut hR.injective hN (map_mul_swap (σ := R.next)
      hR.injective hN
      (fun z hz => by
        have hz' := r1.mem_iff.1 (hu'.mem_iff.2 hz)
        obtain ⟨z', h3, h4⟩ := (hv' _ _).1 hz'
        obtain rfl := hR.injective h4
        rw [(hv _).2.2 z' h3]
        exact congrArg (· (ι z')) (List.formPerm_eq_of_isRotated (hv _).1 (r1.symm.trans hu')))
      (fun z hz => by
        have hz' := r2.mem_iff.1 (hw ▸ hz)
        obtain ⟨z', h3, h4⟩ := (hv' _ _).1 hz'
        obtain rfl := hR.injective h4
        rw [(hv _).2.2 z' h3]
        exact congrArg (· (ι z')) (List.formPerm_eq_of_isRotated (hv _).1 (hw ▸ r2.symm))))
      (z := z)
    -- the new vertex
    have hg : (u.graft w A _ _ B C hu hw₀ (G.flip (ι h))).slots = A ++ (C ++ B) := rfl
    generalize u.graft w A _ _ B C hu hw₀ (G.flip (ι h)) = g at hg
    refine ⟨hR.injective.comp Subtype.val_injective, fun z => hR.partner z,
      fun i => if i.1 = R.vert h then g else v i, ?_, fun i => ?_⟩
    · rw [map_univ_ne (R.vert (R.flip h)) fun i => (if i = R.vert h then g else v i).cls]
      have h3 : R.vert h ∈ Finset.univ.val.erase (R.vert (R.flip h)) :=
        (Multiset.mem_erase_of_ne hh).2 (Finset.mem_univ_val _)
      rw [← Multiset.cons_erase (Finset.mem_univ_val (R.vert (R.flip h))), Multiset.map_cons,
        ← Multiset.cons_erase h3, Multiset.map_cons, Multiset.cons_swap, ← h1, ← h2,
        Multiset.cons_inj_right, Multiset.cons_inj_right] at hS
      rw [← Multiset.cons_erase h3, Multiset.map_cons, if_pos rfl, hS, Multiset.cons_inj_right]
      refine Multiset.map_congr rfl fun i hi => ?_
      rw [if_neg]
      rintro rfl
      exact Multiset.Nodup.notMem_erase (Finset.univ.nodup.erase _) hi
    · by_cases hi : i.1 = R.vert h
      · simp only [if_pos hi, hg]
        have hr : (A ++ (C ++ B)) ~r (C ++ (B ++ A)) := by
          simpa using List.isRotated_append (l := A) (l' := C ++ B)
        have hN' : (A ++ (C ++ B)).Nodup := hr.nodup_iff.2 (hN.sublist (by simp))
        have hN₂ : (ι (R.flip h) :: (B ++ A ++ C)).Nodup :=
          (List.isRotated_append (l := C) (l' := ι (R.flip h) :: (B ++ A))).nodup_iff.1
            (List.nodup_cons.1 hN).2
        have hmem : ∀ z : H, ι z ∈ A ++ (C ++ B) ↔ (z ≠ h ∧ z ≠ R.flip h) ∧
            (R.vert z = R.vert h ∨ R.vert z = R.vert (R.flip h)) := fun z => by
          have h3 := r1.mem_iff.trans (hmem₀ _ z)
          have h4 := r2.mem_iff.trans (hmem₀ _ z)
          rw [← h3, ← h4, hu, hw]
          refine ⟨fun hz => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rintro rfl
            exact (List.nodup_cons.1 hN).1 (by simp at hz ⊢; tauto)
          · rintro rfl
            exact (List.nodup_cons.1 hN₂).1 (by simp at hz ⊢; tauto)
          · simp at hz ⊢
            tauto
          · rintro ⟨⟨h5, h6⟩, hz⟩
            simp [hR.injective.eq_iff, h5, h6] at hz ⊢
            tauto
        refine ⟨hN', fun x => ⟨fun hx => ?_, ?_⟩, fun z hz => ?_⟩
        · obtain ⟨z, rfl⟩ : ∃ z, ι z = x := by
            have h3 : x ∈ u.slots ∨ x ∈ w.slots := by
              rw [hu, hw]
              simp at hx ⊢
              tauto
            rcases h3 with h3 | h3
            · exact ((hv' _ _).1 (r1.mem_iff.1 h3)).imp fun _ h => h.2
            · exact ((hv' _ _).1 (r2.mem_iff.1 h3)).imp fun _ h => h.2
          obtain ⟨h3, h4⟩ := (hmem z).1 hx
          refine ⟨⟨z, h3⟩, ?_, rfl⟩
          rw [← Subtype.coe_inj, contract_vert_val, hi, ite_eq_left_iff]
          exact h4.resolve_right
        · rintro ⟨z, hz, rfl⟩
          rw [← Subtype.coe_inj, contract_vert_val, hi] at hz
          refine (hmem z).2 ⟨z.2, ?_⟩
          split_ifs at hz with h3
          exacts [.inr h3, .inl hz]
        · rw [List.formPerm_eq_of_isRotated hN' hr]
          refine hnext z (hr.mem_iff.1 ((hmem z).2 ⟨z.2, ?_⟩))
          rw [← Subtype.coe_inj, contract_vert_val, hi] at hz
          split_ifs at hz with h3
          exacts [.inr h3, .inl hz]
      · simp only [if_neg hi]
        refine ⟨(hv i).1, fun x => (hv' i x).trans ⟨?_, ?_⟩, fun z hz => ?_⟩
        · rintro ⟨z, hz, rfl⟩
          refine ⟨⟨z, ?_, ?_⟩, ?_, rfl⟩
          · rintro rfl
            exact hi hz.symm
          · rintro rfl
            exact i.2 hz.symm
          · rw [← Subtype.coe_inj, contract_vert_val, if_neg (hz.trans_ne i.2), hz]
        · rintro ⟨z, hz, rfl⟩
          refine ⟨z, ?_, rfl⟩
          rw [← Subtype.coe_inj, contract_vert_val] at hz
          split_ifs at hz with h3
          exacts [(hi hz.symm).elim, hz]
        · rw [← Subtype.coe_inj, contract_vert_val] at hz
          split_ifs at hz with h3
          · exact (hi hz.symm).elim
          rw [← (hv i).2.2 z hz]
          have h4 : R.next z ≠ h := fun h4 => hi (by rw [← hz, ← R.vert_next, h4])
          have h5 : R.next z ≠ R.flip h := fun h5 => i.2 (by rw [← hz, ← R.vert_next, h5])
          have h6 : (R.next * Equiv.swap h (R.flip h)) z = R.next z := by
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne z.2.1 z.2.2]
          refine congrArg ι ?_
          change RibbonGraph.takeOut (RibbonGraph.takeOut (R.next * Equiv.swap h (R.flip h)) h)
            (R.flip h) z = R.next z
          rw [RibbonGraph.takeOut_apply z.2.2, RibbonGraph.takeOut_apply z.2.1, h6, if_neg h4,
            if_neg h5]

/-- **The step along a loop with neighbouring ends is the deletion of the loop**: if the ribbon
graph `R` underlies the state `S`, then `R - e` underlies the state after the step. -/
theorem underlies_delete (hR : Underlies G S R ι) {h : H} (hh : R.next h = R.flip h)
    (hT : Contract G (ι h) S T) : Underlies G T (RibbonGraph.delete R h) (fun x => ι x) := by
  obtain ⟨v, hS, hv⟩ := hR.exists_vertex
  have hv' := fun i => (hv i).2.1
  have hn := hR.nodup
  have hmem₀ : ∀ i z, ι z ∈ (v i).slots ↔ R.vert z = i := fun i z => (hv' i _).trans
    ⟨fun ⟨z', h1, h2⟩ => hR.injective h2 ▸ h1, fun h1 => ⟨z, h1, rfl⟩⟩
  have hvh : R.vert (R.flip h) = R.vert h := by rw [← hh, R.vert_next]
  cases hT with
  | join u w A B C hu hw S' =>
    exfalso
    have h1 := cls_eq_of_slot hR hS hv' (Multiset.mem_cons_self _ _) (h := h) (by simp [hu])
    have h2 := cls_eq_of_slot hR hS hv' (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      (h := R.flip h) (by simp [hw, hR.partner])
    rw [hvh] at h2
    exact cls_ne_of_pair hn (x := ι h) (by simp [hu])
      ((Quotient.exact (h1.trans h2.symm) : Vertex.Rot _ _).isRotated.mem_iff.1 (by simp [hu]))
  | close u A B hu₀ S' =>
    have hu : u.slots = A ++ ι h :: ι (R.flip h) :: B := by rw [hu₀, hR.partner]
    have h1 := cls_eq_of_slot hR hS hv' (Multiset.mem_cons_self _ _) (h := h) (by simp [hu])
    have r1 := (Quotient.exact h1 : Vertex.Rot _ _).isRotated
    have hu' : u.slots ~r (ι h :: ([] ++ ι (R.flip h) :: (B ++ A))) := by
      simpa [hu] using List.isRotated_append (l := A) (l' := ι h :: ι (R.flip h) :: B)
    have hN := hu'.nodup_iff.1 (nodup_of_mem hn (Multiset.mem_cons_self _ _))
    have hnext := fun z => map_takeOut_takeOut (σ := R.next) hR.injective hN
      (fun z hz => by
        rw [(hv _).2.2 z ((hmem₀ _ z).1 (r1.mem_iff.1 (hu'.mem_iff.2 hz)))]
        exact congrArg (· (ι z)) (List.formPerm_eq_of_isRotated (hv _).1 (r1.symm.trans hu')))
      (z := z)
    -- the new vertex
    have hg : (u.close A _ _ B hu₀ (G.flip (ι h))).slots = A ++ B := rfl
    generalize u.close A _ _ B hu₀ (G.flip (ι h)) = g at hg
    refine ⟨hR.injective.comp Subtype.val_injective, fun z => hR.partner z,
      fun i => if i = R.vert h then g else v i, ?_, fun i => ?_⟩
    · beta_reduce
      rw [← Multiset.cons_erase (Finset.mem_univ_val (R.vert h)), Multiset.map_cons, ← h1,
        Multiset.cons_inj_right] at hS
      rw [← Multiset.cons_erase (Finset.mem_univ_val (R.vert h)), Multiset.map_cons, if_pos rfl, hS,
        Multiset.cons_inj_right]
      refine Multiset.map_congr rfl fun i hi => ?_
      rw [if_neg]
      rintro rfl
      exact Finset.univ.nodup.notMem_erase hi
    · by_cases hi : i = R.vert h
      · subst hi
        simp only [if_true, hg]
        have hr : (A ++ B) ~r ([] ++ (B ++ A)) := List.isRotated_append
        have hN' : (A ++ B).Nodup := hr.nodup_iff.2 (hN.sublist (by simp))
        have hmem : ∀ z : H, ι z ∈ A ++ B ↔ (z ≠ h ∧ z ≠ R.flip h) ∧ R.vert z = R.vert h :=
          fun z => by
          rw [← r1.mem_iff.trans (hmem₀ _ z), hu]
          refine ⟨fun hz => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rintro rfl
            exact (List.nodup_cons.1 hN).1 (by simp at hz ⊢; tauto)
          · rintro rfl
            exact (List.nodup_cons.1 (List.nodup_cons.1 hN).2).1 (by simp at hz ⊢; tauto)
          · simp at hz ⊢
            tauto
          · rintro ⟨⟨h5, h6⟩, hz⟩
            simpa [hR.injective.eq_iff, h5, h6] using hz
        refine ⟨hN', fun x => ⟨fun hx => ?_, ?_⟩, fun z hz => ?_⟩
        · obtain ⟨z, -, rfl⟩ := (hv' _ x).1 (r1.mem_iff.1 (by rw [hu]; simp at hx ⊢; tauto))
          exact ⟨⟨z, ((hmem z).1 hx).1⟩, ((hmem z).1 hx).2, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact (hmem z).2 ⟨z.2, hz⟩
        · rw [List.formPerm_eq_of_isRotated hN' hr]
          exact hnext z (hr.mem_iff.1 ((hmem z).2 ⟨z.2, hz⟩))
      · simp only [if_neg hi]
        refine ⟨(hv i).1, fun x => (hv' i x).trans ⟨?_, ?_⟩, fun z hz => ?_⟩
        · rintro ⟨z, hz, rfl⟩
          refine ⟨⟨z, ?_, ?_⟩, hz, rfl⟩
          · rintro rfl
            exact hi hz.symm
          · rintro rfl
            exact hi (hz.symm.trans hvh)
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, rfl⟩
        · replace hz : R.vert z = i := hz
          rw [← (hv i).2.2 z hz]
          have h4 : R.next z ≠ h := fun h4 => hi (by rw [← hz, ← R.vert_next, h4])
          have h5 : R.next z ≠ R.flip h := fun h5 => hi (by rw [← hz, ← R.vert_next, h5, hvh])
          refine congrArg ι ?_
          change RibbonGraph.takeOut (RibbonGraph.takeOut R.next h) (R.flip h) z = R.next z
          rw [RibbonGraph.takeOut_apply z.2.2, RibbonGraph.takeOut_apply z.2.1, if_neg h4,
            if_neg h5]

omit [DecidableEq H] in
/-- **The edges along which there is a step**: those between two different vertices, and the loops
whose ends are neighbours, the first of them being named.  The step has only one result. -/
theorem existsUnique_contract_iff (hR : Underlies G S R ι) (h : H) :
    (∃! T, Contract G (ι h) S T) ↔ R.vert h ≠ R.vert (R.flip h) ∨ R.next h = R.flip h := by
  have hn := hR.nodup
  have key : (∃! T, Contract G (ι h) S T) ↔ ∃ T, Contract G (ι h) S T :=
    ⟨fun ⟨T, hT, _⟩ => ⟨T, hT⟩, fun ⟨T, hT⟩ => ⟨T, hT, fun T' hT' => hT'.unique hT hn⟩⟩
  rw [key]
  obtain ⟨v, hS, hv⟩ := hR.exists_vertex
  have hv' := fun i => (hv i).2.1
  constructor
  · rintro ⟨T, hT⟩
    by_cases hh : R.vert h = R.vert (R.flip h)
    · right
      cases hT with
      | join u w A B C hu hw S' =>
        exfalso
        have h1 := cls_eq_of_slot hR hS hv' (Multiset.mem_cons_self _ _) (h := h) (by simp [hu])
        have h2 := cls_eq_of_slot hR hS hv' (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          (h := R.flip h) (by simp [hw, hR.partner])
        rw [← hh] at h2
        exact cls_ne_of_pair hn (x := ι h) (by simp [hu])
          ((Quotient.exact (h1.trans h2.symm) : Vertex.Rot _ _).isRotated.mem_iff.1 (by simp [hu]))
      | close u A B hu S' =>
        have h1 := cls_eq_of_slot hR hS hv' (Multiset.mem_cons_self _ _) (h := h) (by simp [hu])
        have r1 := (Quotient.exact h1 : Vertex.Rot _ _).isRotated
        have hu' : u.slots ~r (ι h :: G.partner (ι h) :: (B ++ A)) := by
          simpa [hu] using List.isRotated_append (l := A) (l' := ι h :: G.partner (ι h) :: B)
        refine hR.injective ?_
        rw [(hv _).2.2 h rfl, formPerm_eq_headD (hv _).1 (r1.symm.trans hu'), ← hR.partner]
        rfl
    · exact Or.inl hh
  · have hx := (hv' _ _).2 ⟨h, rfl, rfl⟩
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hx
    rintro (hh | hh)
    · have h3 : R.vert (R.flip h) ∈ Finset.univ.val.erase (R.vert h) :=
        (Multiset.mem_erase_of_ne hh.symm).2 (Finset.mem_univ_val _)
      rw [← Multiset.cons_erase (Finset.mem_univ_val (R.vert h)), Multiset.map_cons,
        ← Multiset.cons_erase h3, Multiset.map_cons] at hS
      obtain ⟨C, D, hCD⟩ := List.append_of_mem ((hv' _ _).2 ⟨R.flip h, rfl, rfl⟩)
      obtain ⟨w, hw, hw'⟩ := exists_cls_eq (v := v (R.vert (R.flip h)))
        (l := G.partner (ι h) :: (D ++ C)) (by
          rw [hCD, hR.partner]
          exact List.isRotated_append)
      rw [hS, ← hw]
      exact ⟨_, .join (v (R.vert h)) w A B _ (by simpa using hAB) hw' _⟩
    · rw [← Multiset.cons_erase (Finset.mem_univ_val (R.vert h)), Multiset.map_cons] at hS
      have hr : (v (R.vert h)).slots ~r (ι h :: (B ++ A)) := by
        rw [hAB]
        exact List.isRotated_append
      have h3 : (B ++ A).headD (ι h) = G.partner (ι h) := by
        rw [← formPerm_eq_headD (hv _).1 hr, ← (hv _).2.2 h rfl, hh, hR.partner]
      obtain ⟨M, hM⟩ : ∃ M, B ++ A = G.partner (ι h) :: M := by
        generalize B ++ A = L at h3
        rcases L with _ | ⟨a, L⟩
        · exact absurd h3.symm (G.partner_ne _)
        · exact ⟨L, congrArg (· :: L) h3⟩
      obtain ⟨w, hw, hw'⟩ := exists_cls_eq (hM ▸ hr)
      rw [hS, ← hw]
      exact ⟨_, .close w [] M hw' _⟩

end State

end Published3.Links.StateContraction
