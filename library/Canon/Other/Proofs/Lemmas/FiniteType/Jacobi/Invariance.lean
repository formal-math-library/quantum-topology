import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Connected

/-!
# The components of a Jacobi diagram under the defining moves

Isomorphisms, reversing a cyclic order and IHX moves keep the condition that no component is
closed. The relations between Jacobi diagrams are homogeneous in the number of legs.
-/

namespace Canon.FiniteType

namespace JacobiDiagram

variable {X : Skeleton} {C : Type*} {D D' : JacobiDiagram X C}

/-- A rewiring that moves ends only within components keeps the components. -/
theorem reach_rewire_iff {g : Equiv.Perm D.Ends} (hg : ∀ a, D.Reach a (g a))
    (hg' : ∀ a, (D.rewire g).Reach a (g a)) (a b : D.Ends) :
    (D.rewire g).Reach a b ↔ D.Reach a b := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
      refine ih.trans ?_
      rcases h with h | h
      · rename_i p q _
        have h' : g (D.mate (g.symm p)) = q := h
        obtain ⟨r, rfl⟩ := g.surjective p
        rw [Equiv.symm_apply_apply] at h'
        rw [← h']
        exact ((Reach.symm (hg r)).trans (reach_mate (D := D) r)).trans (hg _)
      · exact Relation.ReflTransGen.single (Or.inr h)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
      refine ih.trans ?_
      rcases h with h | h
      · rename_i p q _
        have h' : (D.rewire g).mate (g p) = g q := by
          change g (D.mate (g.symm (g p))) = g q
          rw [Equiv.symm_apply_apply, h]
        exact ((hg' p).trans (Relation.ReflTransGen.single (Or.inl h'))).trans
          (Reach.symm (hg' q))
      · exact Relation.ReflTransGen.single (Or.inr h)

theorem hasNoClosedComponent_rewire_iff {g : Equiv.Perm D.Ends} (hg : ∀ a, D.Reach a (g a))
    (hg' : ∀ a, (D.rewire g).Reach a (g a)) :
    (D.rewire g).HasNoClosedComponent ↔ D.HasNoClosedComponent :=
  forall_congr' fun _ ↦ exists_congr fun _ ↦ reach_rewire_iff hg hg' _ _

/-- Reversing a cyclic order keeps the components. -/
theorem hasNoClosedComponent_flipVertex (D : JacobiDiagram X C) (w : Fin D.numVertices) :
    (D.flipVertex w).HasNoClosedComponent ↔ D.HasNoClosedComponent := by
  have key : ∀ a, Equiv.swap (vertexEnd w 1) (vertexEnd w 2) a = a ∨
      ∃ i j, a = vertexEnd w i ∧
        Equiv.swap (vertexEnd w 1) (vertexEnd w 2) a = (vertexEnd w j : D.Ends) := by
    intro a
    rcases eq_or_ne a (vertexEnd w 1) with rfl | h1
    · exact Or.inr ⟨1, 2, rfl, Equiv.swap_apply_left _ _⟩
    rcases eq_or_ne a (vertexEnd w 2) with rfl | h2
    · exact Or.inr ⟨2, 1, rfl, Equiv.swap_apply_right _ _⟩
    exact Or.inl (Equiv.swap_apply_of_ne_of_ne h1 h2)
  refine hasNoClosedComponent_rewire_iff (fun a ↦ ?_) (fun a ↦ ?_)
  all_goals
    rcases key a with h | ⟨i, j, h, h'⟩
    · rw [h]
      exact Relation.ReflTransGen.refl
    · rw [h', h]
      exact Relation.ReflTransGen.single (Or.inr ⟨w, i, j, rfl, rfl⟩)

/-- An IHX move does not touch the ends of its middle edge. -/
theorem ihxCycle_apply_of_ne (D : JacobiDiagram X C) (u : Fin D.numVertices) (i : Fin 3)
    (w : Fin D.numVertices) (j : Fin 3) {a : D.Ends} (h₁ : a ≠ vertexEnd u (i + 1))
    (h₂ : a ≠ vertexEnd u (i + 2)) (h₃ : a ≠ vertexEnd w (j + 1)) :
    D.ihxCycle u i w j a = a := by
  rw [ihxCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h₂ h₃,
    Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- An IHX move, made once or repeatedly, keeps the components. -/
theorem hasNoClosedComponent_ihxCycle_pow (D : JacobiDiagram X C) {u : Fin D.numVertices}
    {i : Fin 3} {w : Fin D.numVertices} {j : Fin 3} (huw : u ≠ w)
    (h : D.mate (vertexEnd u i) = vertexEnd w j) (n : ℕ) :
    (D.rewire (D.ihxCycle u i w j ^ n)).HasNoClosedComponent ↔ D.HasNoClosedComponent := by
  set g := D.ihxCycle u i w j ^ n
  let S : D.Ends → Prop := fun a ↦ ∃ k, a = vertexEnd u k ∨ a = vertexEnd w k
  have hS : ∀ a, ¬S a → g a = a := fun a ha ↦
    Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (D.ihxCycle_apply_of_ne u i w j
      (fun e ↦ ha ⟨_, Or.inl e⟩) (fun e ↦ ha ⟨_, Or.inl e⟩) (fun e ↦ ha ⟨_, Or.inr e⟩)) n
  have hfix : ∀ (v : Fin D.numVertices) (k : Fin 3), v = u ∧ k = i ∨ v = w ∧ k = j →
      g (vertexEnd v k) = vertexEnd v k := by
    intro v k hv
    have : ∀ x : Fin 3, x + 1 ≠ x ∧ x + 2 ≠ x := by decide
    apply Equiv.Perm.pow_apply_eq_self_of_apply_eq_self
    rcases hv with ⟨hv, hk⟩ | ⟨hv, hk⟩ <;> rw [hv, hk] <;> apply ihxCycle_apply_of_ne <;>
      simp [huw, huw.symm, (this i).1.symm, (this i).2.symm, (this j).1.symm]
  have hSS : ∀ a, S a → S (g a) := fun a ha ↦ by
    by_contra hb
    exact hb (by rw [g.injective (hS _ hb)]; exact ha)
  have main : ∀ E : D.Ends → D.Ends → Prop,
      (∀ v k l, E (vertexEnd v k) (vertexEnd v l)) → E (vertexEnd u i) (vertexEnd w j) →
      E (vertexEnd w j) (vertexEnd u i) → ∀ a, a = g a ∨ Relation.ReflTransGen E a (g a) := by
    intro E hv h₁ h₂ a
    by_cases ha : S a
    · right
      obtain ⟨l, hl⟩ := hSS a ha
      obtain ⟨k, hk⟩ := ha
      rcases hk with hk | hk <;> rcases hl with hl | hl <;> rw [hk] <;> rw [hk] at hl <;> rw [hl]
      · exact .single (hv _ _ _)
      · exact ((Relation.ReflTransGen.single (hv u k i)).tail h₁).tail (hv w j l)
      · exact ((Relation.ReflTransGen.single (hv w k j)).tail h₂).tail (hv u i l)
      · exact .single (hv _ _ _)
    · exact Or.inl (hS a ha).symm
  refine hasNoClosedComponent_rewire_iff (fun a ↦ ?_) (fun a ↦ ?_)
  · rcases main D.Adj (fun v k l ↦ Or.inr ⟨v, k, l, rfl, rfl⟩) (Or.inl h)
      (Or.inl (by rw [← h, mate_mate])) a with e | e
    · rw [← e]
      exact Relation.ReflTransGen.refl
    · exact e
  · have hu : g.symm (vertexEnd u i) = vertexEnd u i :=
      g.symm_apply_eq.2 (hfix u i (Or.inl ⟨rfl, rfl⟩)).symm
    have hw : g.symm (vertexEnd w j) = vertexEnd w j :=
      g.symm_apply_eq.2 (hfix w j (Or.inr ⟨rfl, rfl⟩)).symm
    rcases main (D.rewire g).Adj (fun v k l ↦ Or.inr ⟨v, k, l, rfl, rfl⟩)
      (Or.inl (by
        change g (D.mate (g.symm (vertexEnd u i))) = _
        rw [hu, h, hfix w j (Or.inr ⟨rfl, rfl⟩)]))
      (Or.inl (by
        change g (D.mate (g.symm (vertexEnd w j))) = _
        rw [hw, ← h, mate_mate, hfix u i (Or.inl ⟨rfl, rfl⟩)])) a with e | e
    · rw [← e]
      exact Relation.ReflTransGen.refl
    · exact e

/-- The map of ends of an isomorphism. -/
abbrev Iso.endMap (e : D.Iso D') : D.Ends → D'.Ends :=
  relabelEnd e.vertexEquiv e.rotation e.numPoints_eq (fun x ↦ e.pointPerm x) e.legEquiv

theorem Iso.endMap_bijective (e : D.Iso D') : Function.Bijective e.endMap := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨Function.Injective.sumMap ?_ (Function.Injective.sumMap ?_ e.legEquiv.injective), ?_⟩
  · rintro ⟨w, i⟩ ⟨w', i'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain rfl := e.vertexEquiv.injective h.1
    simp [add_right_cancel h.2]
  · rintro ⟨x, p⟩ ⟨x', p'⟩ h
    have hx : x = x' := congrArg Sigma.fst h
    subst hx
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact congrArg (Sigma.mk x) ((e.pointPerm x).injective (Fin.cast_injective _ h))
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
      e.numPoints_eq, Fin.equiv_iff_eq.1 ⟨e.vertexEquiv⟩, Fin.equiv_iff_eq.1 ⟨e.legEquiv⟩]

theorem Iso.adj_endMap_iff (e : D.Iso D') (a b : D.Ends) :
    D'.Adj (e.endMap a) (e.endMap b) ↔ D.Adj a b := by
  constructor
  · rintro (h | ⟨w, i, j, ha, hb⟩)
    · exact Or.inl (e.endMap_bijective.1 ((e.mate_comm a).trans h))
    · refine Or.inr ?_
      rcases a with ⟨v, k⟩ | a | a <;> simp only [Iso.endMap, relabelEnd, Sum.map_inl,
        Sum.map_inr, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at ha
      rcases b with ⟨v', k'⟩ | b | b <;> simp only [Iso.endMap, relabelEnd, Sum.map_inl,
        Sum.map_inr, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at hb
      exact ⟨v, k, k', rfl, by rw [e.vertexEquiv.injective (ha.1.trans hb.1.symm)]⟩
  · rintro (h | ⟨w, i, j, rfl, rfl⟩)
    · exact Or.inl (by rw [← h]; exact (e.mate_comm a).symm)
    · exact Or.inr ⟨e.vertexEquiv w, i + e.rotation w, j + e.rotation w, rfl, rfl⟩

theorem Iso.reach_endMap_iff (e : D.Iso D') (a b : D.Ends) :
    D'.Reach (e.endMap a) (e.endMap b) ↔ D.Reach a b := by
  let E := Equiv.ofBijective _ e.endMap_bijective
  constructor
  · intro h
    have := Relation.ReflTransGen.lift (p := D.Adj) E.symm (fun x y hxy ↦ by
      change D.Adj (E.symm x) (E.symm y)
      obtain ⟨x, rfl⟩ := E.surjective x
      obtain ⟨y, rfl⟩ := E.surjective y
      simpa using (e.adj_endMap_iff x y).1 hxy) (e.endMap a) (e.endMap b) h
    simpa [Function.onFun, E, Equiv.ofBijective_symm_apply_apply, Reach] using this
  · exact fun h ↦
      Relation.ReflTransGen.lift e.endMap (fun x y ↦ (e.adj_endMap_iff x y).2) a b h

/-- Isomorphic diagrams both or neither have a closed component. -/
theorem Iso.hasNoClosedComponent_iff (e : D.Iso D') :
    D'.HasNoClosedComponent ↔ D.HasNoClosedComponent := by
  have hv : ∀ w, D'.Reach (e.endMap (vertexEnd w 0)) (vertexEnd (e.vertexEquiv w) 0) :=
    fun w ↦ reach_vertexEnd (D := D') (e.vertexEquiv w) (0 + e.rotation w) 0
  constructor
  · intro h w
    obtain ⟨b, hb⟩ := h (e.vertexEquiv w)
    obtain ⟨c, hc⟩ := e.endMap_bijective.2 (.inr b)
    rcases c with ⟨v, k⟩ | c
    · simp [Iso.endMap, relabelEnd] at hc
    · exact ⟨c, (e.reach_endMap_iff _ _).1 (hc ▸ (hv w).trans hb)⟩
  · intro h w
    obtain ⟨v, rfl⟩ := e.vertexEquiv.surjective w
    obtain ⟨b, hb⟩ := h v
    exact ⟨_, (Reach.symm (hv v)).trans ((e.reach_endMap_iff _ _).2 hb)⟩

end JacobiDiagram

section Stable

open JacobiDiagram

variable {C : Type*}

/-- Having no closed component is a stable predicate. -/
theorem isStablePredicate_hasNoClosedComponent :
    IsStablePredicate fun D : JacobiDiagram (Skeleton.circles 0) C ↦ D.HasNoClosedComponent := by
  refine ⟨fun D D' ⟨e⟩ ↦ e.hasNoClosedComponent_iff.symm, hasNoClosedComponent_flipVertex,
    fun D u i w j huw h ↦ ⟨?_, ?_⟩⟩
  · have := hasNoClosedComponent_ihxCycle_pow D huw h 1
    rwa [pow_one] at this
  · have := hasNoClosedComponent_ihxCycle_pow D huw h 2
    rwa [pow_two] at this

end Stable

section Relations

open JacobiDiagram

variable {R : Type*} [CommRing R] {X : Skeleton} {C : Type*} {P : JacobiDiagram X C → Prop}

/-- A diagram and the same with one cyclic order reversed sum to zero. -/
theorem JacobiModule.mk_add_mk_flipVertex {D : JacobiDiagram X C} (w : Fin D.numVertices)
    (h : P D) (h' : P (D.flipVertex w)) :
    (JacobiModule.mk D h : JacobiModule R P) + JacobiModule.mk (D.flipVertex w) h' = 0 := by
  rw [JacobiModule.mk, JacobiModule.mk, ← map_add]
  refine JacobiModule.ofCombination_eq_zero ?_
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  exact Or.inl (Or.inl (Or.inr ⟨D, w, rfl⟩))

/-- The three terms of an IHX relation sum to zero. -/
theorem JacobiModule.mk_add_mk_ihxCycle {D : JacobiDiagram X C} {u : Fin D.numVertices}
    {i : Fin 3} {w : Fin D.numVertices} {j : Fin 3} (huw : u ≠ w)
    (he : D.mate (vertexEnd u i) = vertexEnd w j) (h : P D)
    (h₁ : P (D.rewire (D.ihxCycle u i w j)))
    (h₂ : P (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j))) :
    (JacobiModule.mk D h : JacobiModule R P) + JacobiModule.mk _ h₁ + JacobiModule.mk _ h₂ = 0 := by
  rw [JacobiModule.mk, JacobiModule.mk, JacobiModule.mk, ← map_add, ← map_add]
  refine JacobiModule.ofCombination_eq_zero ?_
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  exact Or.inl (Or.inr ⟨D, u, i, w, j, huw, he, rfl⟩)

end Relations

section Homogeneous

open JacobiDiagram

variable {R : Type*} [CommRing R] {X : Skeleton} {C : Type*}

/-- All diagrams of one relation have the same number of legs. -/
theorem numLegs_eq_of_mem_jacobiRelations {r : JacobiDiagram X C →₀ R}
    (hr : r ∈ jacobiRelations R) :
    ∃ l, ∀ D, r D ≠ 0 → D.numLegs = l := by
  classical
  have key : ∀ (D : JacobiDiagram X C) (E : JacobiDiagram X C),
      (Finsupp.single D (1 : R)) E ≠ 0 → E = D :=
    fun D E h ↦ (Finsupp.single_apply_ne_zero.1 h).1
  rcases hr with ((⟨D, D', ⟨e⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, i, w, j, -, -, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩
  · refine ⟨D.numLegs, fun E h ↦ ?_⟩
    by_cases h₁ : (Finsupp.single D (1 : R)) E = 0
    · rw [key D' E (by simpa [h₁] using h)]
      exact (Fin.equiv_iff_eq.1 ⟨e.legEquiv⟩).symm
    · rw [key D E h₁]
  · refine ⟨D.numLegs, fun E h ↦ ?_⟩
    by_cases h₁ : (Finsupp.single D (1 : R)) E = 0
    · rw [key _ E (by simpa [h₁] using h)]
      rfl
    · rw [key D E h₁]
  · refine ⟨D.numLegs, fun E h ↦ ?_⟩
    by_cases h₁ : (Finsupp.single D (1 : R)) E = 0
    · by_cases h₂ : (Finsupp.single (D.rewire (D.ihxCycle u i w j)) (1 : R)) E = 0
      · rw [key _ E (by simpa [h₁, h₂] using h)]
        rfl
      · rw [key _ E h₂]
        rfl
    · rw [key D E h₁]
  · refine ⟨T.numLegs, fun E h ↦ ?_⟩
    by_cases h₁ : (Finsupp.single T (1 : R)) E = 0
    · by_cases h₂ : (Finsupp.single (T.mergePoints x p hp) (1 : R)) E = 0
      · rw [key _ E (by simpa [h₁, h₂] using h)]
        rfl
      · rw [key _ E h₂]
        rfl
    · rw [key T E h₁]

end Homogeneous

end Canon.FiniteType
