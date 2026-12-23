import Canon.Other.Proofs.FiniteType.Jacobi.ChordInclusion
import Canon.Other.Proofs.Lemmas.FiniteType.ChordResolution.Relations

/-!
# Chord diagrams inject into closed Jacobi diagrams

Reading a closed diagram through names of its edges, the resolution of its vertices gives a linear
map from closed diagrams to chord diagrams modulo four-term relations, which is left inverse to
the inclusion of chord diagrams.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

namespace ChordResolution

variable {R : Type*} [CommRing R] {X : Skeleton} {n : ℕ} {D D' : JacobiDiagram X Empty}

/-- The names along the skeleton of a diagram with named edges. -/
def words (D : JacobiDiagram X Empty) (lab : D.Ends → ℕ) : Words X :=
  fun c => List.ofFn fun p : Fin (D.numPoints c) => lab (pointEnd c p)

/-- The names at a vertex, read from its end `i`. -/
def tripleAt (D : JacobiDiagram X Empty) (lab : D.Ends → ℕ) (w : Fin D.numVertices) (i : Fin 3) :
    Triple :=
  (lab (vertexEnd w i), lab (vertexEnd w (i + 1)), lab (vertexEnd w (i + 2)))

/-- The triples at the vertices of a diagram with named edges. -/
def triples (D : JacobiDiagram X Empty) (lab : D.Ends → ℕ) : Multiset Triple :=
  (Finset.univ.val).map fun w => tripleAt D lab w 0

/-- A name for every edge. -/
def edgeName (D : JacobiDiagram X Empty) (a : D.Ends) : ℕ :=
  min (Fintype.equivFin D.Ends a : ℕ) (Fintype.equivFin D.Ends (D.mate a) : ℕ)

/-- Different edges have different names. -/
theorem isEdgeLabelling_edgeName (D : JacobiDiagram X Empty) :
    D.IsEdgeLabelling (edgeName D) := by
  refine ⟨fun a => by rw [edgeName, edgeName, mate_mate, min_comm], fun a b hb h => ?_⟩
  have hinj : ∀ {x y : D.Ends}, (Fintype.equivFin D.Ends x : ℕ) = Fintype.equivFin D.Ends y →
      x = y := fun e => (Fintype.equivFin D.Ends).injective (Fin.ext e)
  simp only [edgeName] at h
  rcases min_choice (Fintype.equivFin D.Ends b : ℕ) (Fintype.equivFin D.Ends (D.mate b) : ℕ) with
    e | e <;>
  rcases min_choice (Fintype.equivFin D.Ends a : ℕ) (Fintype.equivFin D.Ends (D.mate a) : ℕ) with
    e' | e' <;> rw [e, e'] at h
  · exact absurd (hinj h) hb
  · exact (hinj h).symm
  · rw [← hinj h, mate_mate]
  · exact absurd (D.mate_involutive.injective (hinj h)) hb

variable (R n) in
/-- The resolution of a diagram with named edges. -/
def value (D : JacobiDiagram X Empty) (lab : D.Ends → ℕ) : FramedChordSpace R X n :=
  eval R n (words D lab) (triples D lab)

/-- The triples read from any ends differ by rotations. -/
theorem isRotation_tripleAt (D : JacobiDiagram X Empty) (lab : D.Ends → ℕ)
    (w : Fin D.numVertices) (i j : Fin 3) :
    (tripleAt D lab w i).IsRotation (tripleAt D lab w j) := by
  fin_cases i <;> fin_cases j <;>
    simp [tripleAt, Triple.IsRotation, Triple.rot]

/-- A closed diagram has its ends at vertices or on the skeleton. -/
theorem occ_eq_card (D : JacobiDiagram X Empty) (lab : D.Ends → ℕ) (x : ℕ) :
    occ (words D lab) (triples D lab) x = (Finset.univ.filter fun a => lab a = x).card := by
  have : IsEmpty (Fin D.numLegs) := ⟨fun j => (D.colour j).elim⟩
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.univ_eq_empty (α := Fin D.numLegs), Finset.sum_empty, add_zero, Fintype.sum_prod_type,
    Fintype.sum_sigma, add_comm, occ]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    have hl : ∀ l : List ℕ, l.count x = (l.map fun y => if y = x then 1 else 0).sum := fun l => by
      induction l with
      | nil => rfl
      | cons y l ih => by_cases hy : y = x <;> simp [hy, ih]; omega
    rw [words, hl, List.map_ofFn, List.sum_ofFn]
    rfl
  · rw [vertexNames, triples, Multiset.bind_map, Multiset.count_bind]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.sum_univ_three, tripleAt, Triple.names, Multiset.coe_count, List.count_cons,
      List.count_nil, beq_iff_eq, zero_add, vertexEnd]
    omega

/-- Naming the edges gives a state. -/
theorem isState_of_labelling {lab : D.Ends → ℕ} (h : D.IsEdgeLabelling lab) :
    IsState (words D lab) (triples D lab) := fun x => by
  rw [occ_eq_card]
  by_cases hx : ∃ a, lab a = x
  · obtain ⟨a, rfl⟩ := hx
    refine .inr (Finset.card_eq_two.2 ⟨a, D.mate a, (D.mate_ne a).symm, ?_⟩)
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hb => or_iff_not_imp_left.2 fun hne => (h.2 a b hne hb).symm, ?_⟩
    rintro (rfl | rfl)
    · rfl
    · exact h.1 a
  · exact .inl (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ ha => hx ⟨a, ha⟩))

/-- The resolution does not depend on the labelling. -/
theorem value_eq_of_labelling {lab lab' : D.Ends → ℕ} (h : D.IsEdgeLabelling lab)
    (h' : D.IsEdgeLabelling lab') : value R n D lab' = value R n D lab := by
  classical
  let f : ℕ → ℕ := fun x => if hx : ∃ a, lab a = x then lab' hx.choose else 0
  have same : ∀ a b, lab b = lab a → lab' b = lab' a := fun a b e => by
    rcases eq_or_ne b a with rfl | hb
    · rfl
    · rw [← h.2 a b hb e, h'.1]
  have same' : ∀ a b, lab' b = lab' a → lab b = lab a := fun a b e => by
    rcases eq_or_ne b a with rfl | hb
    · rfl
    · rw [← h'.2 a b hb e, h.1]
  have hf : ∀ a, f (lab a) = lab' a := fun a => by
    have hx : ∃ b, lab b = lab a := ⟨a, rfl⟩
    simp only [f, dif_pos hx]
    exact same a _ hx.choose_spec
  have hinj : Set.InjOn f {x | occ (words D lab) (triples D lab) x ≠ 0} := fun x hx y hy e => by
    simp only [Set.mem_ofPred_eq, occ_eq_card, ← Nat.pos_iff_ne_zero, Finset.card_pos,
      Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    rw [hf, hf] at e
    exact same' b a e
  rw [value, value, ← eval_rename (isState_of_labelling h) hinj]
  congr 1
  · funext c
    simp [words, List.map_ofFn, Function.comp_def, hf]
  · simp [triples, tripleAt, Function.comp_def, Triple.map, hf]

/-- A renumbering of points rotates the words on the circles. -/
theorem sameOrder_ofFn {k : X.Component → ℕ} {e : ∀ c, Equiv.Perm (Fin (k c))}
    (he : X.IsRenumbering e) (c : X.Component) (g : Fin (k c) → ℕ) :
    X.SameOrder c (List.ofFn fun p => g (e c p)) (List.ofFn g) := by
  cases c with
  | inr i => exact .of_eq (by simp [he.2 i])
  | inl i =>
    obtain ⟨r, hr⟩ := he.1 i
    refine List.IsRotated.symm ⟨r, List.ext_getElem (by simp) fun p h₁ h₂ => ?_⟩
    simp only [List.getElem_rotate, List.getElem_ofFn, List.length_ofFn, hr]
    exact congrArg g (Fin.ext (by rw [val_finRotate_pow]))

/-- Isomorphic diagrams have the same resolution. -/
theorem value_eq_of_iso (e : D.Iso D') {lab : D.Ends → ℕ} (h : D.IsEdgeLabelling lab)
    {lab' : D'.Ends → ℕ} (h' : D'.IsEdgeLabelling lab') :
    value R n D lab = value R n D' lab' := by
  let g : D.Ends → D'.Ends := relabelEnd e.vertexEquiv e.rotation e.numPoints_eq
    (fun c => e.pointPerm c) e.legEquiv
  have hg : Function.Injective g :=
    relabelEnd_injective e.vertexEquiv e.rotation e.numPoints_eq e.pointPerm e.legEquiv
  have h'' : D.IsEdgeLabelling (lab' ∘ g) :=
    ⟨fun a => (congrArg lab' (e.mate_comm a)).trans (h'.1 (g a)), fun a b hb hab =>
      hg ((e.mate_comm a).trans (h'.2 (g a) (g b) (hg.ne hb) hab))⟩
  rw [← value_eq_of_labelling h h'', value, value,
    eval_congr_order _ _ (words D' lab') (fun c => ?_) (isState_of_labelling h'')]
  · have hrot := eval_rotate_all (R := R) (n := n)
      (fun w => tripleAt D' lab' (e.vertexEquiv w) (e.rotation w))
      (fun w => tripleAt D' lab' (e.vertexEquiv w) 0)
      (fun w => isRotation_tripleAt D' lab' _ _ _) Finset.univ.val (words D' lab') 0
    have huniv : (Finset.univ.val).map (fun w => tripleAt D' lab' (e.vertexEquiv w) 0) =
        triples D' lab' := by
      rw [triples, ← Multiset.map_univ_val_equiv e.vertexEquiv, Multiset.map_map]; rfl
    rw [add_zero, add_zero, huniv] at hrot
    rw [hrot (isState_of_labelling h'), triples]
    refine congrArg _ (Multiset.map_congr rfl fun w _ => ?_)
    simp only [tripleAt, Function.comp_apply, g, relabelEnd, Sum.map_inl, zero_add, add_comm]
  · have hw : words D' lab' c = List.ofFn fun p : Fin (D.numPoints c) =>
        lab' (pointEnd c (Fin.cast (congrFun e.numPoints_eq c) p)) :=
      List.ofFn_congr (congrFun e.numPoints_eq c).symm _
    rw [hw]
    exact sameOrder_ofFn e.isRenumbering c fun p =>
      lab' (pointEnd c (Fin.cast (congrFun e.numPoints_eq c) p))

/-- A labelling of a diagram gives one of the diagram with its edges moved. -/
theorem isEdgeLabelling_rewire {lab : D.Ends → ℕ} (h : D.IsEdgeLabelling lab)
    (g : Equiv.Perm D.Ends) : (D.rewire g).IsEdgeLabelling (lab ∘ g.symm) := by
  refine ⟨fun (a : D.Ends) => ?_, fun (a b : D.Ends) hb e => ?_⟩
  · show lab (g.symm (g (D.mate (g.symm a)))) = lab (g.symm a)
    rw [Equiv.symm_apply_apply]
    exact h.1 _
  · show g (D.mate (g.symm a)) = b
    rw [h.2 _ _ (g.symm.injective.ne hb) e, Equiv.apply_symm_apply]

/-- AS holds for the resolution. -/
theorem value_flipVertex {lab : D.Ends → ℕ} (h : D.IsEdgeLabelling lab)
    (w : Fin D.numVertices) :
    value R n D lab + value R n (D.flipVertex w)
      (lab ∘ (Equiv.swap (vertexEnd w 1) (vertexEnd w 2) : Equiv.Perm D.Ends).symm) = 0 := by
  have hsplit : (Finset.univ.val : Multiset (Fin D.numVertices)) =
      w ::ₘ (Finset.univ.val.erase w) := (Multiset.cons_erase (Finset.mem_univ w)).symm
  have hT : triples D lab =
      tripleAt D lab w 0 ::ₘ (Finset.univ.val.erase w).map fun v => tripleAt D lab v 0 := by
    rw [triples, hsplit, Multiset.map_cons, Multiset.erase_cons_head]
  have hS := isState_of_labelling h
  rw [hT] at hS
  refine Eq.trans (congrArg₂ (· + ·) (congrArg (eval R n (words D lab)) hT) ?_)
    (eval_add_flip _ _ _ hS)
  have hw : words (D.flipVertex w)
      (lab ∘ (Equiv.swap (vertexEnd w 1) (vertexEnd w 2) : Equiv.Perm D.Ends).symm) =
      words D lab := by
    funext c
    refine congrArg List.ofFn (funext fun p => congrArg lab ?_)
    exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
  rw [value, hw]
  refine congrArg _ ?_
  show Multiset.map _ (Finset.univ.val : Multiset (Fin D.numVertices)) = _
  conv_lhs => rw [hsplit]
  refine (Multiset.map_cons _ _ _).trans ?_
  refine congrArg₂ (· ::ₘ ·) ?_ (Multiset.map_congr rfl fun v hv => ?_)
  · simp [tripleAt, Triple.flip, flipVertex, rewire, Equiv.swap_apply_def]
  · have hne : v ≠ w := ((Multiset.Nodup.mem_erase_iff Finset.univ.nodup).1 hv).1
    simp [tripleAt, flipVertex, rewire, Equiv.swap_apply_def, hne]

/-- IHX holds for the resolution. -/
theorem value_ihxCycle {lab : D.Ends → ℕ} (h : D.IsEdgeLabelling lab)
    {u : Fin D.numVertices} {i : Fin 3} {w : Fin D.numVertices} {j : Fin 3} (huw : u ≠ w)
    (he : D.mate (vertexEnd u i) = vertexEnd w j) :
    value R n D lab +
      value R n (D.rewire (D.ihxCycle u i w j)) (lab ∘ (D.ihxCycle u i w j).symm) +
      value R n (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j))
        (lab ∘ (D.ihxCycle u i w j * D.ihxCycle u i w j).symm) = 0 := by
  classical
  set g := D.ihxCycle u i w j with hg
  let V := ((Finset.univ.val.erase u).erase w).map fun v => tripleAt D lab v 0
  have hsplit : (Finset.univ.val : Multiset (Fin D.numVertices)) =
      u ::ₘ w ::ₘ (Finset.univ.val.erase u).erase w := by
    rw [Multiset.cons_erase ((Multiset.Nodup.mem_erase_iff Finset.univ.nodup).2
      ⟨huw.symm, Finset.mem_univ w⟩), Multiset.cons_erase (Finset.mem_univ u)]
  have hew : lab (vertexEnd w j) = lab (vertexEnd u i) := he ▸ h.1 _
  have hi : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by decide
  have nu : (vertexEnd u (i + 1) : D.Ends) ≠ vertexEnd u (i + 2) := fun e =>
    (hi i).2.2 (Prod.mk.inj (Sum.inl.inj e)).2
  have nuw : ∀ a b : Fin 3, (vertexEnd u a : D.Ends) ≠ vertexEnd w b := fun a b e =>
    huw (Prod.mk.inj (Sum.inl.inj e)).1
  have hga : g (vertexEnd u (i + 1)) = vertexEnd u (i + 2) ∧
      g (vertexEnd u (i + 2)) = vertexEnd w (j + 1) ∧
      g (vertexEnd w (j + 1)) = vertexEnd u (i + 1) := by
    simp [hg, ihxCycle, Equiv.swap_apply_def, nu, nuw, fun a b => (nuw a b).symm]
  have hfix : ∀ x : D.Ends, x ≠ vertexEnd u (i + 1) → x ≠ vertexEnd u (i + 2) →
      x ≠ vertexEnd w (j + 1) → g x = x := fun x h₁ h₂ h₃ => by
    simp [hg, ihxCycle, Equiv.swap_apply_def, h₁, h₂, h₃]
  have s₁ : g.symm (vertexEnd u (i + 1)) = vertexEnd w (j + 1) ∧
      g.symm (vertexEnd u (i + 2)) = vertexEnd u (i + 1) ∧
      g.symm (vertexEnd w (j + 1)) = vertexEnd u (i + 2) :=
    ⟨(Equiv.symm_apply_eq _).2 hga.2.2.symm, (Equiv.symm_apply_eq _).2 hga.1.symm,
      (Equiv.symm_apply_eq _).2 hga.2.1.symm⟩
  have s₂ : (g * g).symm (vertexEnd u (i + 1)) = vertexEnd u (i + 2) ∧
      (g * g).symm (vertexEnd u (i + 2)) = vertexEnd w (j + 1) ∧
      (g * g).symm (vertexEnd w (j + 1)) = vertexEnd u (i + 1) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply] <;> simp [hga]
  have general : ∀ p : Equiv.Perm D.Ends, (∀ x : D.Ends, x ≠ vertexEnd u (i + 1) →
      x ≠ vertexEnd u (i + 2) → x ≠ vertexEnd w (j + 1) → p.symm x = x) →
      value R n (D.rewire p) (lab ∘ p.symm) = eval R n (words D lab) (ihxTerm (lab (vertexEnd u i))
        (lab (p.symm (vertexEnd u (i + 1)))) (lab (p.symm (vertexEnd u (i + 2))))
        (lab (p.symm (vertexEnd w (j + 1)))) (lab (vertexEnd w (j + 2))) V) := by
    intro p hp
    have hpl : (D.rewire p).IsEdgeLabelling (lab ∘ p.symm) := isEdgeLabelling_rewire h p
    let r : Fin D.numVertices → Fin 3 := fun v => if v = u then i else if v = w then j else 0
    have hrot := eval_rotate_all (R := R) (n := n)
      (fun v => tripleAt (D.rewire p) (lab ∘ p.symm) v (r v))
      (fun v => tripleAt (D.rewire p) (lab ∘ p.symm) v 0)
      (fun v => isRotation_tripleAt _ _ _ _ _) Finset.univ.val
      (words (D.rewire p) (lab ∘ p.symm)) 0 (by rw [add_zero]; exact isState_of_labelling hpl)
    rw [add_zero, add_zero] at hrot
    refine hrot.trans (congrArg₂ (eval R n) ?_ ?_)
    · funext c
      refine congrArg List.ofFn (funext fun q => congrArg lab ?_)
      exact hp _ Sum.inr_ne_inl Sum.inr_ne_inl Sum.inr_ne_inl
    · show Multiset.map (fun v : Fin D.numVertices =>
        tripleAt (D.rewire p) (lab ∘ p.symm) v (r v)) (Finset.univ.val) = _
      conv_lhs => rw [hsplit]
      rw [Multiset.map_cons, Multiset.map_cons, ihxTerm]
      have pu : p.symm (vertexEnd u i) = vertexEnd u i :=
        hp _ (fun e => (hi i).1 (Prod.mk.inj (Sum.inl.inj e)).2.symm)
          (fun e => (hi i).2.1 (Prod.mk.inj (Sum.inl.inj e)).2.symm) (nuw _ _)
      have pw : ∀ k, k ≠ j + 1 → p.symm (vertexEnd w k) = vertexEnd w k := fun k hk =>
        hp _ (nuw _ _).symm (nuw _ _).symm fun e => hk (Prod.mk.inj (Sum.inl.inj e)).2
      refine congrArg₂ (· ::ₘ ·) ?_ (congrArg₂ (· ::ₘ ·) ?_
        (Multiset.map_congr rfl fun v hv => ?_))
      · simp only [r, if_true]
        exact congrArg (Prod.mk · _) (congrArg lab pu)
      · simp only [r, if_neg huw.symm, if_true]
        exact Prod.ext ((congrArg lab (pw j (hi j).1.symm)).trans hew)
          (Prod.ext rfl (congrArg lab (pw (j + 2) (hi j).2.2.symm)))
      · rw [Multiset.Nodup.mem_erase_iff (Finset.univ.nodup.erase _),
          Multiset.Nodup.mem_erase_iff Finset.univ.nodup] at hv
        have pv : ∀ k, p.symm (vertexEnd v k) = vertexEnd v k := fun k =>
          hp _ (fun e => hv.2.1 (Prod.mk.inj (Sum.inl.inj e)).1)
            (fun e => hv.2.1 (Prod.mk.inj (Sum.inl.inj e)).1)
            (fun e => hv.1 (Prod.mk.inj (Sum.inl.inj e)).1)
        simp only [r, if_neg hv.2.1, if_neg hv.1, tripleAt]
        exact congrArg₂ Prod.mk (congrArg lab (pv _))
          (congrArg₂ Prod.mk (congrArg lab (pv _)) (congrArg lab (pv _)))
  have e₀ := general 1 (fun x _ _ _ => rfl)
  have e₁ := general g fun x h₁ h₂ h₃ => (Equiv.symm_apply_eq _).2 (hfix x h₁ h₂ h₃).symm
  have e₂ := general (g * g) fun x h₁ h₂ h₃ => (Equiv.symm_apply_eq _).2
    (by rw [Equiv.Perm.mul_apply, hfix x h₁ h₂ h₃, hfix x h₁ h₂ h₃])
  rw [e₁, e₂, s₁.1, s₁.2.1, s₁.2.2, s₂.1, s₂.2.1, s₂.2.2]
  refine Eq.trans (congrArg (· + _ + _) (e₀ : value R n D lab = _))
      (ihxSum_eq_zero V _ _ _ _ _ _ ?_)
  have hS := isState_of_labelling h
  refine hS.of_names ?_
  rw [triples, hsplit]
  simp only [ihxTerm, Multiset.map_cons, vertexNames_cons]
  rw [(isRotation_tripleAt D lab u 0 i).names.symm, (isRotation_tripleAt D lab w 0 j).names.symm]
  simp only [tripleAt, hew]
  rfl

/-- STU holds for the resolution. -/
theorem value_mergePoints {lab : D.Ends → ℕ} (h : D.IsEdgeLabelling lab) (x : X.Component)
    (p : ℕ) (hp : p + 1 < D.numPoints x) :
    ∃ labS, (D.mergePoints x p hp).IsEdgeLabelling labS ∧
      value R n (D.mergePoints x p hp) labS = value R n D lab -
        value R n (D.swapPoints x p hp) (lab ∘
          (Equiv.swap (pointEnd x ⟨p, by omega⟩) (pointEnd x ⟨p + 1, hp⟩) :
            Equiv.Perm D.Ends).symm) := by
  classical
  obtain ⟨β, hβ⟩ := Infinite.exists_notMem_finset (Finset.univ.image lab)
  have hβ : ∀ a, lab a ≠ β := fun a e => hβ (Finset.mem_image.2 ⟨a, Finset.mem_univ a, e⟩)
  let F := D.mergeEnd x p hp
  have hF : Function.Bijective F := D.mergeEnd_bijective x p hp
  let val : D.Ends ⊕ Fin 2 → ℕ := Sum.elim lab fun _ => β
  let labS : (D.mergePoints x p hp).Ends → ℕ := fun a => val (Fintype.bijInv hF a)
  have hlab : ∀ e, labS (F e) = val e := fun e =>
    congrArg val (Fintype.leftInverse_bijInv hF e)
  have hS : (D.mergePoints x p hp).IsEdgeLabelling labS := by
    constructor
    · intro a
      obtain ⟨e, rfl⟩ := hF.2 a
      refine (congrArg labS (D.mate_mergePoints x p hp e)).trans ((hlab _).trans
        (Eq.trans ?_ (hlab e).symm))
      rcases e with e | e
      · exact h.1 e
      · rfl
    · intro a b hb hab
      obtain ⟨e, rfl⟩ := hF.2 a
      obtain ⟨e', rfl⟩ := hF.2 b
      replace hab := (hlab e').symm.trans (hab.trans (hlab e))
      refine (D.mate_mergePoints x p hp e).trans (congrArg F ?_)
      have hne : e' ≠ e := fun he => hb (by rw [he])
      rcases e with e | k <;> rcases e' with e' | k'
      · exact congrArg Sum.inl (h.2 e e' (fun he => hne (by rw [he])) hab)
      · exact absurd hab.symm (hβ e)
      · exact absurd hab (hβ e')
      · exact congrArg Sum.inr ((by decide : ∀ i i' : Fin 2, i' ≠ i → i.rev = i') k k'
          fun he => hne (by rw [he]))
  refine ⟨labS, hS, ?_⟩
  set a := lab (pointEnd x ⟨p, by omega⟩) with ha
  set b := lab (pointEnd x ⟨p + 1, hp⟩) with hb
  have hptp : labS (pointEnd x ⟨p, by simp only [mergePoints, ofBijection, if_true]; omega⟩) = β :=
    hlab (.inr 1)
  have hpt : ∀ (y : X.Component) (q : ℕ) (hq : q < (D.mergePoints x p hp).numPoints y)
      (q' : ℕ) (hq' : q' < D.numPoints y), ¬(y = x ∧ q = p) →
      q' = (if y = x ∧ p < q then q + 1 else q) →
      labS (pointEnd y ⟨q, hq⟩) = lab (pointEnd y ⟨q', hq'⟩) := by
    intro y q hq q' hq' hne hqq
    refine Eq.trans (congrArg labS ?_) (hlab (.inl (pointEnd y ⟨q', hq'⟩)))
    simp only [F, mergeEnd]
    rw [dif_neg (by rintro ⟨rfl, e⟩; simp at e hqq hne; split_ifs at hqq <;> omega),
      dif_neg (by rintro ⟨rfl, e⟩; simp at e hqq hne; split_ifs at hqq <;> omega)]
    refine congrArg (fun z => pointEnd y z) (Fin.ext ?_)
    show q = if y = x ∧ p + 1 < q' then q' - 1 else q'
    by_cases hy : y = x
    · subst hy; simp at hne hqq ⊢; split_ifs at hqq ⊢ <;> omega
    · simp [hy] at hqq ⊢; omega
  have hlast : tripleAt (D.mergePoints x p hp) labS (Fin.last _) 0 = (β, b, a) := by
    refine Prod.ext (hlab (.inr 0)) (Prod.ext ?_ ?_)
    · refine Eq.trans (congrArg labS ?_) (hlab (.inl (pointEnd x ⟨p + 1, hp⟩)))
      simp [F, mergeEnd]
      rfl
    · refine Eq.trans (congrArg labS ?_) (hlab (.inl (pointEnd x ⟨p, by omega⟩)))
      simp [F, mergeEnd]
      rfl
  have hV : triples (D.mergePoints x p hp) labS = (β, b, a) ::ₘ triples D lab := by
    show Multiset.map _ (Finset.univ.val : Multiset (Fin (D.numVertices + 1))) = _
    rw [Fin.univ_castSuccEmb, Finset.cons_val, Finset.map_val]
    refine (Multiset.map_cons _ _ _).trans ?_
    refine congrArg₂ (· ::ₘ ·) hlast
      ((Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun v _ => ?_))
    exact congrArg₂ Prod.mk (hlab (.inl (vertexEnd v 0))) (congrArg₂ Prod.mk
      (hlab (.inl (vertexEnd v 1))) (hlab (.inl (vertexEnd v 2))))
  have hW : ∀ (u v : ℕ) (l : D.Ends → ℕ),
      (∀ z, z ≠ pointEnd x ⟨p, by omega⟩ → z ≠ pointEnd x ⟨p + 1, hp⟩ → l z = lab z) →
      l (pointEnd x ⟨p, by omega⟩) = u → l (pointEnd x ⟨p + 1, hp⟩) = v →
      subst β [u, v] (words (D.mergePoints x p hp) labS) = words D l := by
    intro u v l hl hu hv
    funext y
    by_cases hy : y = x
    · subst hy
      have hβW : words (D.mergePoints y p hp) labS y =
          (words D lab y).take p ++ β :: (words D lab y).drop (p + 2) := by
        have hk : (D.mergePoints y p hp).numPoints y = D.numPoints y - 1 := if_pos rfl
        refine List.ext_getElem ?_ fun q h₁ h₂ => ?_
        · simp [words, hk]; omega
        simp only [words, List.getElem_ofFn, List.getElem_append, List.length_take,
            List.length_ofFn]
        simp only [words, List.length_ofFn] at h₁
        rcases Nat.lt_trichotomy q p with hq | rfl | hq
        · rw [dif_pos (by omega)]
          simp only [List.getElem_take, List.getElem_ofFn]
          exact hpt y q h₁ q (by omega) (by omega) (by simp; omega)
        · rw [dif_neg (by omega)]
          simp only [Nat.min_eq_left (show q ≤ D.numPoints y by omega), Nat.sub_self,
            List.getElem_cons_zero]
          exact hptp
        · rw [dif_neg (by omega), List.getElem_cons, dif_neg (by omega)]
          simp only [List.getElem_drop, List.getElem_ofFn]
          refine (hpt y q h₁ (q + 1) (by omega) (by omega) (by simp [hq])).trans ?_
          exact congrArg (fun z => lab (pointEnd y z)) (Fin.ext (by simp; omega))
      have hnot : β ∉ words D lab y := by simp [words, hβ]
      show ((words (D.mergePoints y p hp) labS y).flatMap fun z => if z = β then [u, v] else [z]) =
          _
      rw [hβW, List.flatMap_append, List.flatMap_cons, if_pos rfl,
        flatMap_eq_self fun e => hnot (List.mem_of_mem_take e),
        flatMap_eq_self fun e => hnot (List.mem_of_mem_drop e), List.cons_append, List.cons_append,
        List.nil_append]
      refine List.ext_getElem (by simp [words]; omega) fun q h₁ h₂ => ?_
      simp only [words, List.getElem_append, List.length_take, List.length_ofFn,
        List.getElem_take, List.getElem_ofFn, List.getElem_cons, List.getElem_drop]
      simp only [words, List.length_ofFn] at h₂
      have pe : ∀ (s t : ℕ) (hs : s < D.numPoints y) (ht : t < D.numPoints y), s ≠ t →
          (pointEnd y ⟨s, hs⟩ : D.Ends) ≠ pointEnd y ⟨t, ht⟩ := fun s t hs ht hst e =>
        hst (by simpa using e)
      split_ifs with c₁ c₂ c₃
      · exact (hl _ (pe _ _ _ _ (by omega)) (pe _ _ _ _ (by omega))).symm
      · rw [← hu]; congr 3; omega
      · rw [← hv]; congr 3; omega
      · refine Eq.trans ?_ (hl _ (pe _ _ _ _ (by omega)) (pe _ _ _ _ (by omega))).symm
        congr 3; omega
    · have hk : (D.mergePoints x p hp).numPoints y = D.numPoints y := if_neg hy
      rw [subst_apply_of_notMem]
      · refine List.ext_getElem (by simp [words, hk]) fun q h₁ h₂ => ?_
        simp only [words, List.getElem_ofFn]
        rw [hl _ (by simp [hy]) (by simp [hy])]
        simp only [words, List.length_ofFn] at h₁ h₂
        exact hpt y q h₁ q h₂ (fun e => hy e.1) (by simp [hy])
      · simp only [words, List.mem_ofFn, not_exists]
        rintro ⟨q, hq⟩ e
        rw [hpt y q hq q (hk ▸ hq) (fun e => hy e.1) (by simp [hy])] at e
        exact hβ _ e
  rw [value, hV, eval_eq_step (hV ▸ isState_of_labelling hS)
    (show Attach _ _ (β, b, a) (triples D lab) from
      ⟨⟨x, List.mem_ofFn.2 ⟨_, hptp⟩⟩, (β, b, a), rfl, .refl _⟩), step]
  set s : Equiv.Perm D.Ends :=
    Equiv.swap (pointEnd x ⟨p, by omega⟩) (pointEnd x ⟨p + 1, hp⟩)
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [hW a b lab (fun _ _ _ => rfl) rfl rfl]; rfl
  · rw [hW b a (lab ∘ s.symm) (fun z h₁ h₂ => congrArg lab (Equiv.swap_apply_of_ne_of_ne h₁ h₂))
      (congrArg lab (Equiv.swap_apply_left _ _)) (congrArg lab (Equiv.swap_apply_right _ _))]
    refine congrArg (eval R n (words D (lab ∘ s.symm))) (Multiset.map_congr rfl fun v _ => ?_)
    exact (congrArg₂ Prod.mk (congrArg lab (Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr
      Sum.inl_ne_inr)) (congrArg₂ Prod.mk
        (congrArg lab (Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr))
        (congrArg lab (Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr)))).symm

variable (R n) in
/-- The resolution of a closed diagram. -/
def resolveDiagram (D : JacobiDiagram X Empty) : FramedChordSpace R X n :=
  value R n D (edgeName D)

/-- Any names of the edges compute the resolution of a diagram. -/
theorem resolveDiagram_eq {lab : D.Ends → ℕ} (h : D.IsEdgeLabelling lab) :
    resolveDiagram R n D = value R n D lab :=
  value_eq_of_labelling h (isEdgeLabelling_edgeName D)

/-- The resolution kills the relations between diagrams. -/
theorem linearCombination_resolveDiagram (r : JacobiDiagram X Empty →₀ R)
    (hr : r ∈ jacobiRelations R) :
    Finsupp.linearCombination R (resolveDiagram R n) r = 0 := by
  rcases hr with ((⟨D, E, ⟨e⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, i, w, j, huw, h, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩ <;>
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
  · rw [resolveDiagram, resolveDiagram, sub_eq_zero]
    exact value_eq_of_iso e (isEdgeLabelling_edgeName D) (isEdgeLabelling_edgeName E)
  · have hl := isEdgeLabelling_edgeName D
    rw [resolveDiagram_eq (D := D.flipVertex w) (isEdgeLabelling_rewire hl _)]
    exact value_flipVertex hl w
  · have hl := isEdgeLabelling_edgeName D
    rw [resolveDiagram_eq (D := D.rewire (D.ihxCycle u i w j)) (isEdgeLabelling_rewire hl _),
      resolveDiagram_eq (D := D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j))
        (isEdgeLabelling_rewire hl _)]
    exact value_ihxCycle hl huw h
  · have hl := isEdgeLabelling_edgeName T
    obtain ⟨labS, hS, hval⟩ := value_mergePoints (R := R) (n := n) hl x p hp
    rw [resolveDiagram_eq hS, hval,
      resolveDiagram_eq (D := T.swapPoints x p hp) (isEdgeLabelling_rewire hl _), resolveDiagram]
    simp [swapPoints]

variable (R X n) in
/-- The map from closed diagrams to chord diagrams modulo four-term relations that resolves all
vertices. -/
def resolution : ClosedJacobiSpace R X →ₗ[R] FramedChordSpace R X n :=
  JacobiModule.lift (fun D => resolveDiagram R n D.1) fun r hr =>
    (Finsupp.linearCombination_mapDomain (v' := resolveDiagram R n) R Subtype.val r).symm.trans
      (linearCombination_resolveDiagram _ hr)

/-- Resolution is left inverse to the inclusion of chord diagrams. -/
theorem resolution_toClosedJacobiSpace (y : FramedChordSpace R X n) :
    resolution R X n (FramedChordSpace.toClosedJacobiSpace R y) = y := by
  refine LinearMap.congr_fun (f := resolution R X n ∘ₗ FramedChordSpace.toClosedJacobiSpace R)
    (g := LinearMap.id) (FramedChordSpace.linearMap_ext fun D => ?_) y
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  show resolution R X n (FramedChordSpace.toClosedJacobiSpace R _) = _
  rw [FramedChordSpace.toClosedJacobiSpace, FramedChordSpace.lift_ofDiagram]
  refine (JacobiModule.lift_mk _ _ _ _).trans ?_
  let lab : w.toJacobiDiagram.Ends → ℕ := fun a =>
    ((ChordWord.wordLabel w.word a).map Fin.val).getD 0
  have hsome : ∀ a : w.toJacobiDiagram.Ends, ∃ k, ChordWord.wordLabel w.word a = some k := by
    rintro (⟨v, _⟩ | q | j)
    · exact v.elim0
    · exact ⟨_, w.wordLabel_point q⟩
    · exact j.elim0
  have hl : w.toJacobiDiagram.IsEdgeLabelling lab := by
    refine ⟨fun a => congrArg (fun o => ((o : Option (Fin n)).map Fin.val).getD 0)
      (w.isEdgeLabelling_toJacobiDiagram.1 a), fun a b hb e => ?_⟩
    refine w.isEdgeLabelling_toJacobiDiagram.2 a b hb ?_
    obtain ⟨k, hk⟩ := hsome a
    obtain ⟨k', hk'⟩ := hsome b
    simp only [lab, hk, hk', Option.map_some, Option.getD_some] at e
    rw [hk, hk', Fin.ext e]
  show resolveDiagram R n w.toJacobiDiagram = _
  rw [resolveDiagram_eq hl, value]
  have h0 : triples w.toJacobiDiagram lab = 0 := rfl
  have hw : words w.toJacobiDiagram lab = fun c => (w.word c).map Fin.val := funext fun c => by
    refine List.ext_getElem (by simp [words, ChordWord.toJacobiDiagram]) fun q h₁ h₂ => ?_
    simp only [List.length_map] at h₂
    simp only [words, lab, List.getElem_ofFn, List.getElem_map, ChordWord.wordLabel]
    show (Option.map Fin.val (w.word c)[q]?).getD 0 = _
    rw [List.getElem?_eq_getElem h₂]
    rfl
  rw [h0, hw, eval_zero, wordClass_map Fin.val_injective w.word fun a => ?_,
    ChordWord.classOf_word_fin]
  · rfl
  by_contra! hne
  have := w.count_eq_two a
  simp [List.count_eq_zero.2 (hne _)] at this

end ChordResolution

namespace FramedChordSpace

/-- The inclusion of chord diagrams modulo four-term relations into closed Jacobi diagrams is
injective, for every skeleton and every ring of coefficients. -/
theorem toClosedJacobiSpace_injective {R : Type*} [CommRing R] {X : Skeleton} {n : ℕ} :
    Function.Injective (toClosedJacobiSpace R :
      FramedChordSpace R X n → ClosedJacobiSpace R X) :=
  Function.LeftInverse.injective ChordResolution.resolution_toClosedJacobiSpace

end FramedChordSpace

end Canon.FiniteType
