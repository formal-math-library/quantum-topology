import Canon.Other.Proofs.FiniteType.JacobiDiagram

/-!
# Lemmas on Jacobi diagrams

How the pairing of a diagram given by a bijection is computed, how isomorphisms are built from a
common parametrisation of the ends, and how paths behave under rewiring.
-/

namespace Canon.FiniteType.JacobiDiagram

variable {X : Skeleton} {C : Type*}

theorem mate_ofBijection {v l : ℕ} {k : X.Component → ℕ} (colour : Fin l → C) {E : Type}
    [Fintype E] (m : E → E) (hm : Function.Involutive m) (hne : ∀ e, m e ≠ e)
    (f : E → End v k l) (hf : Function.Bijective f) (e : E) :
    (ofBijection colour m hm hne f hf).mate (f e) = f (m e) :=
  congrArg (f ∘ m) (Fintype.leftInverse_bijInv hf e)

theorem rewire_mate (D : JacobiDiagram X C) (g : Equiv.Perm D.Ends) (a : D.Ends) :
    (D.rewire g).mate (g a) = g (D.mate a) := by
  simp [rewire]

/-- Two diagrams with the same numbers and colours and the same pairing are equal. -/
theorem ext_of_mate {v l : ℕ} {k : X.Component → ℕ} {colour colour' : Fin l → C}
    {mate mate' : End v k l → End v k l} {hi hn hi' hn'} (hc : colour = colour')
    (hm : mate = mate') :
    (⟨v, k, l, colour, mate, hi, hn⟩ : JacobiDiagram X C) =
      ⟨v, k, l, colour', mate', hi', hn'⟩ := by
  subst hc hm
  rfl

theorem _root_.Canon.FiniteType.Skeleton.isRenumbering_one (X : Skeleton)
    {k : X.Component → ℕ} : X.IsRenumbering (fun c => (1 : Equiv.Perm (Fin (k c)))) :=
  ⟨fun _ => ⟨0, by simp⟩, fun _ => rfl⟩

section relabelEnd

variable {v v' l l' : ℕ} {ι : Type} {k k' : ι → ℕ} (σ : Fin v → Fin v') (r : Fin v → Fin 3)
  (hk : k = k') (π : ∀ x, Fin (k x) → Fin (k x)) (τ : Fin l → Fin l')

@[simp]
theorem relabelEnd_vertexEnd (w : Fin v) (i : Fin 3) :
    relabelEnd σ r hk π τ (vertexEnd w i) = vertexEnd (σ w) (i + r w) := rfl

@[simp]
theorem relabelEnd_pointEnd (x : ι) (p : Fin (k x)) :
    relabelEnd σ r hk π τ (pointEnd x p) = pointEnd x (Fin.cast (congrFun hk x) (π x p)) := rfl

@[simp]
theorem relabelEnd_legEnd (j : Fin l) :
    relabelEnd σ r hk π τ (legEnd j) = legEnd (τ j) := rfl

end relabelEnd

/-- An end, with all numbers read as natural numbers. -/
def endVal {v l : ℕ} {ι : Type} {k : ι → ℕ} : End v k l → (ℕ × Fin 3) ⊕ (ι × ℕ) ⊕ ℕ :=
  Sum.map (fun w => ((w.1 : ℕ), w.2)) (Sum.map (fun q => (q.1, (q.2 : ℕ))) Fin.val)

theorem endVal_injective {v l : ℕ} {ι : Type} {k : ι → ℕ} :
    Function.Injective (endVal : End v k l → _) := by
  refine Function.Injective.sumMap (fun a b h => ?_) (Function.Injective.sumMap ?_
      Fin.val_injective)
  · exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · rintro ⟨c, a⟩ ⟨c', b⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    dsimp only at h1
    subst h1
    exact congrArg (Sigma.mk c) (Fin.ext h2)

@[simp]
theorem endVal_vertexEnd {v l : ℕ} {ι : Type} {k : ι → ℕ} (w : Fin v) (i : Fin 3) :
    endVal (vertexEnd w i : End v k l) = .inl ((w : ℕ), i) := rfl

@[simp]
theorem endVal_pointEnd {v l : ℕ} {ι : Type} {k : ι → ℕ} (c : ι) (p : Fin (k c)) :
    endVal (pointEnd c p : End v k l) = .inr (.inl (c, (p : ℕ))) := rfl

@[simp]
theorem endVal_legEnd {v l : ℕ} {ι : Type} {k : ι → ℕ} (j : Fin l) :
    endVal (legEnd j : End v k l) = .inr (.inr (j : ℕ)) := rfl

/-- The identity isomorphism. -/
def Iso.refl (D : JacobiDiagram X C) : D.Iso D where
  vertexEquiv := Equiv.refl _
  rotation _ := 0
  numPoints_eq := rfl
  pointPerm _ := 1
  isRenumbering := X.isRenumbering_one
  legEquiv := Equiv.refl _
  colour_comp _ := rfl
  mate_comm a := by
    have h : ∀ b : D.Ends, relabelEnd (Equiv.refl (Fin D.numVertices)) (fun _ => 0) rfl
        (fun x => (1 : Equiv.Perm (Fin (D.numPoints x)))) (Equiv.refl (Fin D.numLegs)) b = b := by
      rintro (⟨w, i⟩ | ⟨x, p⟩ | j) <;> simp [relabelEnd]
    exact (h _).trans (congrArg D.mate (h a).symm)

/-- Two diagrams are isomorphic if their ends are parametrised by one type with one pairing and a
bijection of vertices and legs, with no rotations, carries one parametrisation to the other. -/
def Iso.ofParam {D D' : JacobiDiagram X C} (σ : Fin D.numVertices ≃ Fin D'.numVertices)
    (hk : D.numPoints = D'.numPoints) (τ : Fin D.numLegs ≃ Fin D'.numLegs)
    (hc : ∀ j, D'.colour (τ j) = D.colour j) {E : Type} (m : E → E)
    (f : E → D.Ends) (hf : Function.Surjective f) (f' : E → D'.Ends)
    (h : ∀ e, D.mate (f e) = f (m e)) (h' : ∀ e, D'.mate (f' e) = f' (m e))
    (hff : ∀ e, relabelEnd σ (fun _ => 0) hk (fun x => (1 : Equiv.Perm (Fin (D.numPoints x)))) τ
      (f e) = f' e) : D.Iso D' where
  vertexEquiv := σ
  rotation _ := 0
  numPoints_eq := hk
  pointPerm _ := 1
  isRenumbering := X.isRenumbering_one
  legEquiv := τ
  colour_comp := hc
  mate_comm a := by
    obtain ⟨e, rfl⟩ := hf a
    rw [h, hff, hff, h']

section Paths

variable {D : JacobiDiagram X C}

theorem Adj.symm {a b : D.Ends} (h : D.Adj a b) : D.Adj b a := by
  rcases h with h | ⟨w, i, j, rfl, rfl⟩
  · exact Or.inl (by rw [← h, D.mate_mate])
  · exact Or.inr ⟨w, j, i, rfl, rfl⟩

theorem Reach.symm {a b : D.Ends} (h : D.Reach a b) : D.Reach b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.head h.symm ih

theorem Reach.trans {a b c : D.Ends} (h : D.Reach a b) (h' : D.Reach b c) : D.Reach a c :=
  Relation.ReflTransGen.trans h h'

theorem reach_mate (a : D.Ends) : D.Reach a (D.mate a) :=
  Relation.ReflTransGen.single (Or.inl rfl)

theorem reach_vertexEnd (w : Fin D.numVertices) (i j : Fin 3) :
    D.Reach (vertexEnd w i) (vertexEnd w j) :=
  Relation.ReflTransGen.single (Or.inr ⟨w, i, j, rfl, rfl⟩)

/-- The component of the end `a` has a vertex on the skeleton or a leg. -/
def ReachesBoundary (D : JacobiDiagram X C) (a : D.Ends) : Prop :=
  ∃ b, D.Reach a (.inr b)

theorem ReachesBoundary.of_reach {a b : D.Ends} (h : D.Reach a b) (hb : D.ReachesBoundary b) :
    D.ReachesBoundary a :=
  hb.imp fun _ => h.trans

theorem reachesBoundary_inr (b : (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs) :
    D.ReachesBoundary (.inr b) :=
  ⟨b, Relation.ReflTransGen.refl⟩

theorem HasNoClosedComponent.reachesBoundary (h : D.HasNoClosedComponent) (a : D.Ends) :
    D.ReachesBoundary a := by
  rcases a with ⟨w, i⟩ | b
  · exact ReachesBoundary.of_reach (reach_vertexEnd w i 0) (h w)
  · exact reachesBoundary_inr b

theorem hasNoClosedComponent_iff :
    D.HasNoClosedComponent ↔ ∀ a, D.ReachesBoundary a :=
  ⟨fun h => h.reachesBoundary, fun h _ => h _⟩

/-- To prove a property of ends whose component has a boundary, it suffices to prove it on the
boundary, across an edge and at an internal vertex. -/
theorem ReachesBoundary.induction {P : D.Ends → Prop} {a : D.Ends} (h : D.ReachesBoundary a)
    (hb : ∀ b, P (.inr b)) (hm : ∀ a, P (D.mate a) → P a)
    (hv : ∀ w i j, P (vertexEnd w j) → P (vertexEnd w i)) : P a := by
  obtain ⟨b, hab⟩ := h
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact hb b
  | head h _ ih =>
    rcases h with h | ⟨w, i, j, rfl, rfl⟩
    · exact hm _ (h ▸ ih)
    · exact hv w i j ih

/-- A rewiring that moves each end inside its new component keeps paths. -/
theorem Reach.rewire {g : Equiv.Perm D.Ends} (hg : ∀ a, (D.rewire g).Reach a (g a)) {a b : D.Ends}
    (h : D.Reach a b) : (D.rewire g).Reach a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Reach.trans ih ?_
    rcases hbc with h | ⟨w, i, j, rfl, rfl⟩
    · refine (hg b).trans (Relation.ReflTransGen.head ?_ (hg c).symm)
      exact Or.inl (by rw [← h, rewire_mate])
    · exact reach_vertexEnd (D := D.rewire g) w i j

/-- A rewiring that fixes the ends at internal vertices keeps components with a boundary. -/
theorem ReachesBoundary.rewire {g : Equiv.Perm D.Ends} (hg : ∀ w, g (.inl w) = .inl w)
    {a : D.Ends} (h : D.ReachesBoundary a) : (D.rewire g).ReachesBoundary a := by
  refine h.induction (fun b => reachesBoundary_inr (D := D.rewire g) b) ?_
    (fun w i j hj => hj.of_reach (reach_vertexEnd (D := D.rewire g) w i j))
  intro a ha
  rcases a with w | b
  · have key := rewire_mate D g (.inl w)
    rw [hg w] at key
    rcases hc : D.mate (.inl w) with w' | b'
    · rw [hc] at ha key
      rw [hg] at key
      exact ha.of_reach (Relation.ReflTransGen.single (Or.inl key))
    · rw [hc] at key
      rcases hgb : g (.inr b') with w' | b''
      · exact absurd (g.injective ((hg w').trans hgb.symm)) (by simp)
      · rw [hgb] at key
        exact ⟨b'', Relation.ReflTransGen.single (Or.inl key)⟩
  · exact reachesBoundary_inr (D := D.rewire g) b

end Paths

end Canon.FiniteType.JacobiDiagram
