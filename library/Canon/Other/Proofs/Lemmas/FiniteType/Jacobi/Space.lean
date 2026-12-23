import Canon.Other.Proofs.FiniteType.JacobiSpace
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Invariance

/-!
# The conditions on components and the relations between Jacobi diagrams

All terms of one relation have a boundary on every component or none has, so maps out of a space
of diagrams may be given on all diagrams.
-/

namespace Canon.FiniteType

open JacobiDiagram

variable {X : Skeleton} {C : Type*}

namespace JacobiDiagram

theorem hasNoClosedComponent_swapPoints (D : JacobiDiagram X C) (x : X.Component) (p : ℕ)
    (hp : p + 1 < D.numPoints x) :
    (D.swapPoints x p hp).HasNoClosedComponent ↔ D.HasNoClosedComponent := by
  have hinl : ∀ a, Equiv.swap (pointEnd x ⟨p, by omega⟩ : D.Ends)
      (pointEnd x ⟨p + 1, hp⟩) (.inl a) = .inl a :=
    fun a => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  refine ⟨fun h w => ?_, fun h w => (h.reachesBoundary (vertexEnd w 0)).rewire hinl⟩
  refine ReachesBoundary.induction (D := D.swapPoints x p hp)
    (P := fun a => D.ReachesBoundary a) (h.reachesBoundary _)
    (fun b => reachesBoundary_inr (D := D) b) (fun a ha => ?_)
    (fun w i j hj => hj.of_reach (reach_vertexEnd (D := D) w i j))
  rcases a with u | b
  · rcases hc : D.mate (.inl u) with u' | b'
    · have key : (D.swapPoints x p hp).mate (.inl u) = .inl u' := by
        have := rewire_mate D (Equiv.swap (pointEnd x ⟨p, by omega⟩)
          (pointEnd x ⟨p + 1, hp⟩)) (.inl u)
        erw [hinl u, hc, hinl] at this
        exact this
      rw [key] at ha
      exact ha.of_reach (Relation.ReflTransGen.single (Or.inl hc))
    · exact ⟨b', Relation.ReflTransGen.single (Or.inl hc)⟩
  · exact reachesBoundary_inr (D := D) b

/-- Adding one internal vertex on the edges at univalent vertices, with an edge from it to a
univalent vertex, keeps the conditions on components. -/
theorem hasNoClosedComponent_extend {Y : Skeleton} {C' : Type*} {D : JacobiDiagram X C}
    {D' : JacobiDiagram Y C'} (hn : D'.numVertices = D.numVertices + 1)
        (f : D.Ends ⊕ Fin 2 → D'.Ends)
    (hf : Function.Surjective f) (hm : ∀ e, D'.mate (f e) = f (Sum.map D.mate Fin.rev e))
    (hv : ∀ w i, f (.inl (vertexEnd w i)) = vertexEnd (Fin.cast hn.symm w.castSucc) i)
    (hb : ∀ b, (∃ b', f (.inl (.inr b)) = .inr b') ∨
      ∃ i, f (.inl (.inr b)) = vertexEnd (Fin.cast hn.symm (Fin.last _)) i)
    (hs : ∃ (e : Fin 2) (i : Fin 3) (b' : _), f (.inr e) = .inr b' ∧
      f (.inr (Fin.rev e)) = vertexEnd (Fin.cast hn.symm (Fin.last _)) i) :
    D'.HasNoClosedComponent ↔ D.HasNoClosedComponent := by
  obtain ⟨e, i₀, b', he, he'⟩ := hs
  have hnew : ∀ i, D'.ReachesBoundary (vertexEnd (Fin.cast hn.symm (Fin.last _)) i) := by
    intro i
    refine (ReachesBoundary.of_reach (reach_vertexEnd _ i i₀) ⟨b', Relation.ReflTransGen.single ?_⟩)
    exact Or.inl (by rw [← he', ← he, hm]; simp)
  constructor
  · intro h w
    suffices ∀ b, D'.ReachesBoundary b → ∀ a, f (.inl a) = b → D.ReachesBoundary a from
      this _ (h.reachesBoundary _) (vertexEnd w 0) rfl
    intro b hb'
    refine hb'.induction (P := fun b => ∀ a, f (.inl a) = b → D.ReachesBoundary a) ?_ ?_ ?_
    · rintro b (⟨w, i⟩ | c) hab
      · rw [hv] at hab; simp at hab
      · exact reachesBoundary_inr c
    · intro b ih a hab
      exact (ih (D.mate a) (by rw [← hab, hm]; rfl)).of_reach (reach_mate a)
    · rintro w i j ih (⟨w₀, i'⟩ | c) hab
      · rw [hv] at hab
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hab
        exact (ih (vertexEnd w₀ j) (by rw [hv, hab.1])).of_reach (reach_vertexEnd w₀ i' j)
      · exact reachesBoundary_inr c
  · intro h
    have key : ∀ a, D'.ReachesBoundary (f (.inl a)) := by
      intro a
      refine (h.reachesBoundary a).induction (P := fun a => D'.ReachesBoundary (f (.inl a)))
        (fun b => ?_) (fun a ih => ?_) (fun w i j ih => ?_)
      · rcases hb b with ⟨c, hc⟩ | ⟨i, hc⟩ <;> rw [hc]
        · exact reachesBoundary_inr c
        · exact hnew i
      · exact ih.of_reach (Relation.ReflTransGen.single (Or.inl (hm _)))
      · rw [hv] at ih ⊢
        exact ih.of_reach (reach_vertexEnd _ i j)
    refine hasNoClosedComponent_iff.2 fun c => ?_
    obtain ⟨a | c, rfl⟩ := hf c
    · exact key a
    · rcases (show ∀ e c : Fin 2, c = e ∨ c = Fin.rev e by decide) e c with rfl | rfl
      · rw [he]; exact reachesBoundary_inr b'
      · rw [he']; exact hnew i₀

theorem mate_mergePoints (D : JacobiDiagram X C) (x : X.Component) (p : ℕ)
    (hp : p + 1 < D.numPoints x) (e : D.Ends ⊕ Fin 2) :
    (D.mergePoints x p hp).mate (D.mergeEnd x p hp e) =
      D.mergeEnd x p hp (Sum.map D.mate Fin.rev e) :=
  mate_ofBijection ..

theorem mate_graft (D : JacobiDiagram X C) (a b : Fin D.numLegs) (hab : b ≠ a)
    (e : D.Ends ⊕ Fin 2) :
    (D.graft a b hab).mate (D.graftEnd a b hab e) =
      D.graftEnd a b hab (Sum.map D.mate Fin.rev e) :=
  mate_ofBijection ..

theorem hasNoClosedComponent_mergePoints (D : JacobiDiagram X C) (x : X.Component) (p : ℕ)
    (hp : p + 1 < D.numPoints x) :
    (D.mergePoints x p hp).HasNoClosedComponent ↔ D.HasNoClosedComponent := by
  refine hasNoClosedComponent_extend (D' := D.mergePoints x p hp) rfl (D.mergeEnd x p hp)
    (D.mergeEnd_bijective x p hp).2 (D.mate_mergePoints x p hp) (fun _ _ => rfl) ?_
    ⟨1, 0, _, rfl, rfl⟩
  rintro (⟨y, j⟩ | j)
  · simp only [mergeEnd]
    split
    · exact Or.inr ⟨2, rfl⟩
    split
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

theorem hasNoClosedComponent_graft (D : JacobiDiagram X C) (a b : Fin D.numLegs) (hab : b ≠ a) :
    (D.graft a b hab).HasNoClosedComponent ↔ D.HasNoClosedComponent := by
  refine hasNoClosedComponent_extend (D' := D.graft a b hab) rfl (D.graftEnd a b hab)
    (D.graftEnd_bijective a b hab).2 (D.mate_graft a b hab) (fun _ _ => rfl) ?_
    ⟨1, 1, _, rfl, rfl⟩
  rintro (q | c)
  · exact Or.inl ⟨_, rfl⟩
  · simp only [graftEnd]
    split
    · exact Or.inr ⟨0, rfl⟩
    split
    · exact Or.inr ⟨2, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

end JacobiDiagram

namespace JacobiModule

variable {R : Type*} [CommRing R] {P : JacobiDiagram X C → Prop}

open Classical in
/-- The class of a diagram satisfying `P`, and zero for the others. -/
noncomputable def classOrZero (R : Type*) [CommRing R] (P : JacobiDiagram X C → Prop)
    (D : JacobiDiagram X C) : JacobiModule R P :=
  if h : P D then mk D h else 0

theorem classOrZero_of {D : JacobiDiagram X C} (h : P D) :
    classOrZero R P D = mk D h :=
  dif_pos h

end JacobiModule

namespace JacobiSpace

variable {R : Type*} [CommRing R]

/-- The class of a diagram in `StarredSpace R X C`, zero if it has a closed component. -/
noncomputable def classMap (R : Type*) [CommRing R] (X : Skeleton) (C : Type*) :
    (JacobiDiagram X C →₀ R) →ₗ[R] StarredSpace R X C :=
  Finsupp.linearCombination R (JacobiModule.classOrZero R _)

theorem classMap_single {D : JacobiDiagram X C} (h : D.HasNoClosedComponent) :
    classMap R X C (Finsupp.single D 1) = JacobiModule.mk D h := by
  simp [classMap, JacobiModule.classOrZero_of h]

theorem classMap_single_of_not {D : JacobiDiagram X C} (h : ¬ D.HasNoClosedComponent) :
    classMap R X C (Finsupp.single D 1) = 0 := by
  simp [classMap, JacobiModule.classOrZero, dif_neg h]

/-- The relations go to zero. -/
theorem span_le_ker_classMap :
    Submodule.span R (jacobiRelations R) ≤ LinearMap.ker (classMap R X C) := by
  rw [Submodule.span_le]
  rintro r hr
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  have hr' := hr
  rcases hr' with ((⟨D, D', ⟨e⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, i, w, j, huw, h, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩
  · by_cases hD : D.HasNoClosedComponent
    · rw [map_sub, classMap_single hD, classMap_single (e.hasNoClosedComponent_iff.2 hD)]
      exact JacobiModule.mk_sub_mk_eq_zero _ _ e
    · rw [map_sub, classMap_single_of_not hD,
        classMap_single_of_not (mt e.hasNoClosedComponent_iff.1 hD), sub_zero]
  · by_cases hD : D.HasNoClosedComponent
    · have hD' := (D.hasNoClosedComponent_flipVertex w).2 hD
      rw [map_add, classMap_single hD, classMap_single hD', JacobiModule.mk, JacobiModule.mk,
        ← map_add]
      exact JacobiModule.ofCombination_eq_zero (by simpa [Finsupp.mapDomain_add] using hr)
    · rw [map_add, classMap_single_of_not hD,
        classMap_single_of_not (mt (D.hasNoClosedComponent_flipVertex w).1 hD), add_zero]
  · have hi : ((D.rewire (D.ihxCycle u i w j)).HasNoClosedComponent ↔ D.HasNoClosedComponent) ∧
        ((D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)).HasNoClosedComponent ↔
          D.HasNoClosedComponent) :=
      ⟨by simpa using D.hasNoClosedComponent_ihxCycle_pow huw h 1,
        by simpa [pow_two] using D.hasNoClosedComponent_ihxCycle_pow huw h 2⟩
    by_cases hD : D.HasNoClosedComponent
    · rw [map_add, map_add, classMap_single hD, classMap_single (hi.1.2 hD),
        classMap_single (hi.2.2 hD), JacobiModule.mk, JacobiModule.mk, JacobiModule.mk,
        ← map_add, ← map_add]
      exact JacobiModule.ofCombination_eq_zero (by simpa [Finsupp.mapDomain_add] using hr)
    · rw [map_add, map_add, classMap_single_of_not hD, classMap_single_of_not (mt hi.1.1 hD),
        classMap_single_of_not (mt hi.2.1 hD), add_zero, add_zero]
  · have hs := T.hasNoClosedComponent_swapPoints x p hp
    have hm := T.hasNoClosedComponent_mergePoints x p hp
    by_cases hT : T.HasNoClosedComponent
    · rw [map_add, map_sub, classMap_single hT, classMap_single (hs.2 hT),
        classMap_single (hm.2 hT), JacobiModule.mk, JacobiModule.mk, JacobiModule.mk,
        ← map_sub, ← map_add]
      exact JacobiModule.ofCombination_eq_zero
        (by simpa [Finsupp.mapDomain_add, Finsupp.mapDomain_sub] using hr)
    · rw [map_add, map_sub, classMap_single_of_not hT, classMap_single_of_not (mt hs.1 hT),
        classMap_single_of_not (mt hm.1 hT), sub_zero, add_zero]

theorem classMap_eq_zero {r : JacobiDiagram X C →₀ R}
    (h : r ∈ Submodule.span R (jacobiRelations R)) : classMap R X C r = 0 :=
  LinearMap.mem_ker.1 (span_le_ker_classMap h)

end JacobiSpace

end Canon.FiniteType
