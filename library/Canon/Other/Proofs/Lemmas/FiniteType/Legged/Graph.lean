import Canon.Other.Proofs.FiniteType.LeggedGraph
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Connected
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin

/-!
# Jacobi diagrams without skeleton, legs in bijection with a finite type

A diagram without skeleton whose colouring of the legs is a bijection onto `L` is the same as a
pairing of the ends `V × Fin 3 ⊕ L` for a finite type `V` of vertices. In this form isomorphisms,
AS and IHX are all transports along permutations of the internal ends, which is what proofs about
gluing need.
-/

namespace Canon.FiniteType

open JacobiDiagram

namespace LeggedGraph

variable {V W L L' : Type}

/-- Transport along a bijection of ends. -/
def map (g : LeggedPort V L ≃ LeggedPort W L') (D : LeggedGraph V L) : LeggedGraph W L' where
  mate := g.permCongr D.mate
  mate_mate p := by simp [Equiv.permCongr_apply, D.mate_mate]
  mate_ne p h := D.mate_ne (g.symm p) (g.injective (by simpa [Equiv.permCongr_apply] using h))

/-- In a transported pairing the image of an end is joined to the image of its partner. -/
lemma map_mate (g : LeggedPort V L ≃ LeggedPort W L') (D : LeggedGraph V L) (p : LeggedPort V L) :
    (D.map g).mate (g p) = g (D.mate p) := by
  simp [map, Equiv.permCongr_apply]

/-- The partner of an end in a transported pairing, found through the inverse bijection. -/
lemma map_mate_apply (g : LeggedPort V L ≃ LeggedPort W L') (D : LeggedGraph V L)
    (p : LeggedPort W L') : (D.map g).mate p = g (D.mate (g.symm p)) := rfl

/-- Pairings with the same partner at every end are equal. -/
lemma eq_of_mate {D D' : LeggedGraph V L} (h : ∀ p, D'.mate p = D.mate p) : D' = D :=
  LeggedGraph.ext (Equiv.ext h)

/-- Transport along the identity changes nothing. -/
@[simp]
lemma map_refl (D : LeggedGraph V L) : D.map (Equiv.refl _) = D := by
  refine eq_of_mate fun p ↦ ?_
  simp [map_mate_apply]

/-- Transporting twice is transporting along the composite. -/
lemma map_map {U K : Type} (g : LeggedPort V L ≃ LeggedPort W L')
    (h : LeggedPort W L' ≃ LeggedPort U K) (D : LeggedGraph V L) :
    (D.map g).map h = D.map (g.trans h) := by
  refine eq_of_mate fun p ↦ ?_
  simp [map_mate_apply]

/-- Transport of the internal ends, legs being kept. -/
def rewire (e : V × Fin 3 ≃ W × Fin 3) (D : LeggedGraph V L) : LeggedGraph W L :=
  D.map (e.sumCongr (Equiv.refl L))

/-- Relabelling of the legs. -/
def mapLegs (e : L ≃ L') (D : LeggedGraph V L) : LeggedGraph V L' :=
  D.map ((Equiv.refl _).sumCongr e)

/-- Relabelling of the vertices. -/
def mapVertices (e : V ≃ W) (D : LeggedGraph V L) : LeggedGraph W L :=
  D.rewire (e.prodCongr (Equiv.refl _))

/-- Transporting the internal ends twice is transporting along the composite. -/
lemma rewire_rewire {U : Type} (e : V × Fin 3 ≃ W × Fin 3) (f : W × Fin 3 ≃ U × Fin 3)
    (D : LeggedGraph V L) : (D.rewire e).rewire f = D.rewire (e.trans f) := by
  rw [rewire, rewire, rewire, map_map]
  congr 1
  ext (p | p) <;> rfl

/-- Transporting the internal ends by the identity changes nothing. -/
@[simp]
lemma rewire_refl (D : LeggedGraph V L) : D.rewire (Equiv.refl _) = D := by
  refine eq_of_mate fun p ↦ ?_
  rcases p with p | p <;> simp [rewire]

/-- Relabelling the vertices twice is relabelling along the composite. -/
lemma mapVertices_mapVertices {U : Type} (e : V ≃ W) (f : W ≃ U) (D : LeggedGraph V L) :
    (D.mapVertices e).mapVertices f = D.mapVertices (e.trans f) :=
  rewire_rewire _ _ D

/-- The permutation of ends which permutes those at `v` by `π`. -/
def atVertex [DecidableEq V] (v : V) (π : Equiv.Perm (Fin 3)) : Equiv.Perm (V × Fin 3) :=
  Equiv.prodCongrRight fun x ↦ if x = v then π else 1

/-- The cycle of three of the four outer ends at the edge from `(v, 2)` to `(w, 0)` which carries
an IHX relation. -/
def ihxPerm [DecidableEq V] (v w : V) : Equiv.Perm (V × Fin 3) :=
  Equiv.swap (v, 0) (v, 1) * Equiv.swap (v, 1) (w, 1)

/-- A rotation at every vertex, followed by a relabelling of the vertices. -/
def rotateVertices (σ : V ≃ W) (r : V → Fin 3) : V × Fin 3 ≃ W × Fin 3 :=
  (Equiv.prodCongrRight fun v ↦ Equiv.addRight (r v)).trans (σ.prodCongr (Equiv.refl _))

/-- A rotation followed by a relabelling, on one end at a vertex. -/
@[simp]
lemma rotateVertices_apply (σ : V ≃ W) (r : V → Fin 3) (p : V × Fin 3) :
    rotateVertices σ r p = (σ p.1, p.2 + r p.1) := rfl

section Translation

/-- The ends of a diagram with bijective colouring, as ports. -/
noncomputable def portEquiv (D : JacobiDiagram (Skeleton.circles 0) L)
    (h : Function.Bijective D.colour) : D.Ends ≃ LeggedPort (Fin D.numVertices) L :=
  (Equiv.refl _).sumCongr
    ((Equiv.emptySum (Σ x, Fin (D.numPoints x)) (Fin D.numLegs)).trans (Equiv.ofBijective _ h))

/-- A diagram with bijective colouring, as a pairing of ports. -/
noncomputable def ofDiagram (D : JacobiDiagram (Skeleton.circles 0) L)
    (h : Function.Bijective D.colour) : LeggedGraph (Fin D.numVertices) L where
  mate := (portEquiv D h).permCongr ⟨D.mate, D.mate, D.mate_mate, D.mate_mate⟩
  mate_mate p := by simp [Equiv.permCongr_apply]
  mate_ne p hp := D.mate_ne ((portEquiv D h).symm p)
    ((portEquiv D h).injective (by simpa [Equiv.permCongr_apply] using hp))

/-- The pairing of a diagram joins the ports of ends that the diagram joins. -/
lemma ofDiagram_mate (D : JacobiDiagram (Skeleton.circles 0) L)
    (h : Function.Bijective D.colour) (a : D.Ends) :
    (ofDiagram D h).mate (portEquiv D h a) = portEquiv D h (D.mate a) := by
  simp [ofDiagram, Equiv.permCongr_apply]

/-- An end at a vertex is its own port. -/
@[simp]
lemma portEquiv_vertexEnd (D : JacobiDiagram (Skeleton.circles 0) L)
    (h : Function.Bijective D.colour) (q : Fin D.numVertices × Fin 3) :
    portEquiv D h (.inl q) = .inl q := rfl

/-- The port of a leg is its colour. -/
lemma portEquiv_legEnd (D : JacobiDiagram (Skeleton.circles 0) L)
    (h : Function.Bijective D.colour) (j : Fin D.numLegs) :
    portEquiv D h (legEnd j) = .inr (D.colour j) := rfl

/-- On ports a relabelling of ends that keeps the colours is a rotation and relabelling of the
vertices. -/
lemma portEquiv_relabelEnd {D D' : JacobiDiagram (Skeleton.circles 0) L}
    (h : Function.Bijective D.colour) (h' : Function.Bijective D'.colour)
    (σ : Fin D.numVertices ≃ Fin D'.numVertices) (r : Fin D.numVertices → Fin 3)
    (hk : D.numPoints = D'.numPoints) (π : ∀ x, Fin (D.numPoints x) → Fin (D.numPoints x))
    (τ : Fin D.numLegs → Fin D'.numLegs) (hτ : ∀ j, D'.colour (τ j) = D.colour j) (a : D.Ends) :
    portEquiv D' h' (relabelEnd σ r hk π τ a) =
      (rotateVertices σ r).sumCongr (Equiv.refl L) (portEquiv D h a) := by
  rcases a with q | ⟨x, p⟩ | j
  · rfl
  · exact x.elim Fin.elim0 Fin.elim0
  · exact congrArg Sum.inr (hτ j)

/-- Two diagrams are isomorphic if their pairings differ by relabelling and rotating vertices. -/
noncomputable def isoOfRewireEq {D D' : JacobiDiagram (Skeleton.circles 0) L}
    (h : Function.Bijective D.colour) (h' : Function.Bijective D'.colour)
    (σ : Fin D.numVertices ≃ Fin D'.numVertices) (r : Fin D.numVertices → Fin 3)
    (e : (ofDiagram D h).rewire (rotateVertices σ r) = ofDiagram D' h') : D.Iso D' where
  vertexEquiv := σ
  rotation := r
  numPoints_eq := funext fun x ↦ x.elim Fin.elim0 Fin.elim0
  pointPerm _ := 1
  isRenumbering := ⟨fun c ↦ c.elim0, fun _ ↦ rfl⟩
  legEquiv := (Equiv.ofBijective _ h).trans (Equiv.ofBijective _ h').symm
  colour_comp _ := (Equiv.ofBijective _ h').apply_symm_apply _
  mate_comm a := by
    have hτ : ∀ j, D'.colour (((Equiv.ofBijective _ h).trans (Equiv.ofBijective _ h').symm) j) =
        D.colour j := fun _ ↦ (Equiv.ofBijective _ h').apply_symm_apply _
    apply (portEquiv D' h').injective
    rw [portEquiv_relabelEnd h h' σ r _ _ _ hτ, ← ofDiagram_mate D' h',
      portEquiv_relabelEnd h h' σ r _ _ _ hτ, ← e, rewire, map_mate, ofDiagram_mate]

/-- The pairings of isomorphic diagrams differ by rotating and relabelling the vertices. -/
lemma ofDiagram_eq_of_iso {D D' : JacobiDiagram (Skeleton.circles 0) L}
    (h : Function.Bijective D.colour) (h' : Function.Bijective D'.colour) (e : D.Iso D') :
    (ofDiagram D h).rewire (rotateVertices e.vertexEquiv e.rotation) = ofDiagram D' h' := by
  refine eq_of_mate fun p ↦ ?_
  obtain ⟨q, rfl⟩ := ((rotateVertices e.vertexEquiv e.rotation).sumCongr
    (Equiv.refl L)).surjective p
  obtain ⟨a, rfl⟩ := (portEquiv D h).surjective q
  rw [rewire, map_mate, ofDiagram_mate,
    ← portEquiv_relabelEnd h h' _ _ e.numPoints_eq (fun x ↦ e.pointPerm x) _ e.colour_comp,
    ← portEquiv_relabelEnd h h' _ _ e.numPoints_eq (fun x ↦ e.pointPerm x) _ e.colour_comp,
    ofDiagram_mate, e.mate_comm]

/-- A permutation of the internal ends of a diagram transports its pairing. -/
lemma ofDiagram_rewire (D : JacobiDiagram (Skeleton.circles 0) L)
    (h : Function.Bijective D.colour) (g : Equiv.Perm D.Ends)
    (g₀ : Equiv.Perm (Fin D.numVertices × Fin 3)) (hg : ∀ q, g (.inl q) = .inl (g₀ q))
    (hg' : ∀ x, g (.inr x) = .inr x) :
    ofDiagram (D.rewire g) h = (ofDiagram D h).rewire g₀ := by
  have key : ∀ a, portEquiv (D.rewire g) h (g a) =
      g₀.sumCongr (Equiv.refl L) (portEquiv D h a) := by
    rintro (q | x)
    · rw [hg]; rfl
    · rw [hg']; rfl
  refine eq_of_mate fun p ↦ ?_
  obtain ⟨q, rfl⟩ := (g₀.sumCongr (Equiv.refl L)).surjective p
  obtain ⟨a, rfl⟩ := (portEquiv D h).surjective q
  refine Eq.trans ?_ (map_mate (g₀.sumCongr (Equiv.refl L)) (ofDiagram D h) _).symm
  refine Eq.trans (congrArg _ (key a).symm) ?_
  refine (ofDiagram_mate (D.rewire g) h (g a)).trans ?_
  rw [ofDiagram_mate, ← key]
  simp [JacobiDiagram.rewire]

variable [Fintype V] [Fintype L]

/-- A pairing of ports, as a diagram; the numberings do not matter up to isomorphism. -/
@[reducible]
noncomputable def toDiagram (G : LeggedGraph V L) : JacobiDiagram (Skeleton.circles 0) L where
  numVertices := Fintype.card V
  numPoints := fun _ ↦ 0
  numLegs := Fintype.card L
  colour := (Fintype.equivFin L).symm
  mate := (((Fintype.equivFin V).prodCongr (Equiv.refl _)).sumCongr ((Fintype.equivFin L).trans
    (Equiv.emptySum (Σ _ : (Skeleton.circles 0).Component, Fin 0) _).symm)).permCongr G.mate
  mate_involutive p := by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, G.mate_mate,
      Equiv.apply_symm_apply]
  mate_ne p hp := by
    rw [Equiv.permCongr_apply] at hp
    exact G.mate_ne _ ((Equiv.injective _) (hp.trans (Equiv.apply_symm_apply _ p).symm))

/-- The diagram of a pairing has bijective colouring. -/
lemma toDiagram_colour (G : LeggedGraph V L) : Function.Bijective G.toDiagram.colour :=
  (Fintype.equivFin L).symm.bijective

/-- The pairing of the diagram of a pairing is that pairing with its vertices numbered. -/
lemma ofDiagram_toDiagram (G : LeggedGraph V L) :
    ofDiagram G.toDiagram G.toDiagram_colour = G.mapVertices (Fintype.equivFin V) := by
  refine eq_of_mate fun p ↦ ?_
  have key : ∀ q, portEquiv G.toDiagram G.toDiagram_colour
      ((((Fintype.equivFin V).prodCongr (Equiv.refl (Fin 3))).sumCongr ((Fintype.equivFin L).trans
        (Equiv.emptySum (Σ _ : (Skeleton.circles 0).Component, Fin 0) _).symm)) q) =
      ((Fintype.equivFin V).prodCongr (Equiv.refl (Fin 3))).sumCongr (Equiv.refl L) q := by
    rintro (q | l)
    · rfl
    · exact congrArg Sum.inr ((Fintype.equivFin L).symm_apply_apply l)
  obtain ⟨q, rfl⟩ := (((Fintype.equivFin V).prodCongr (Equiv.refl (Fin 3))).sumCongr
    (Equiv.refl L)).surjective p
  refine Eq.trans ?_ (map_mate _ G q).symm
  refine (congrArg _ (key q).symm).trans ((ofDiagram_mate _ _ _).trans ?_)
  refine Eq.trans ?_ (key (G.mate q))
  exact congrArg _ (by simp only [toDiagram, Equiv.permCongr_apply, Equiv.symm_apply_apply])

end Translation

end LeggedGraph

variable (R : Type*) [CommRing R] (L : Type)

/-- Diagrams without skeleton with legs in bijection with `L`, modulo AS and IHX. -/
abbrev LeggedSpace : Type _ :=
  JacobiModule R fun D : JacobiDiagram (Skeleton.circles 0) L ↦ Function.Bijective D.colour

variable {R L}

/-- Bijective colouring of the legs is kept by isomorphisms and by the moves in AS and IHX. -/
theorem isStablePredicate_bijective :
    IsStablePredicate fun D : JacobiDiagram (Skeleton.circles 0) L ↦
      Function.Bijective D.colour := by
  refine ⟨?_, fun D w ↦ Iff.rfl, fun D u i w j _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩⟩
  rintro D D' ⟨e⟩
  dsimp only
  rw [← (funext e.colour_comp : D'.colour ∘ e.legEquiv = D.colour)]
  exact e.legEquiv.bijective.of_comp_iff _

namespace LeggedGraph

variable [Fintype L] {V W : Type} [Fintype V] [Fintype W]

variable (R) in
/-- The class of a pairing of ports. -/
noncomputable def cls (G : LeggedGraph V L) : LeggedSpace R L :=
  JacobiModule.mk G.toDiagram G.toDiagram_colour

/-- Rotating and relabelling vertices keeps the class. -/
lemma cls_rotateVertices (G : LeggedGraph V L) (σ : V ≃ W) (r : V → Fin 3) :
    cls R (G.rewire (rotateVertices σ r)) = cls R G := by
  refine (JacobiModule.mk_eq_of_iso _ _ (isoOfRewireEq G.toDiagram_colour
    (toDiagram_colour _) ((Fintype.equivFin V).symm.trans (σ.trans (Fintype.equivFin W)))
    (fun x ↦ r ((Fintype.equivFin V).symm x)) ?_)).symm
  rw [ofDiagram_toDiagram, ofDiagram_toDiagram, mapVertices, mapVertices]
  refine (rewire_rewire _ _ G).trans (Eq.trans ?_ (rewire_rewire _ _ G).symm)
  congr 1
  refine Equiv.ext fun ⟨v, i⟩ ↦ ?_
  simp

/-- Relabelling the vertices keeps the class. -/
lemma cls_mapVertices (G : LeggedGraph V L) (σ : V ≃ W) :
    cls R (G.mapVertices σ) = cls R G := by
  rw [← cls_rotateVertices (R := R) G σ (fun _ ↦ 0), mapVertices]
  congr 2
  ext ⟨v, i⟩ <;> simp

/-- The class of the pairing of a diagram is the class of the diagram. -/
lemma cls_ofDiagram (D : JacobiDiagram (Skeleton.circles 0) L) (h : Function.Bijective D.colour) :
    cls R (ofDiagram D h) = JacobiModule.mk D h := by
  refine (JacobiModule.mk_eq_of_iso _ _ (isoOfRewireEq h (toDiagram_colour _)
    (Fintype.equivFin _) (fun _ ↦ 0) ?_)).symm
  rw [ofDiagram_toDiagram, mapVertices]
  congr 1
  refine Equiv.ext fun ⟨v, i⟩ ↦ ?_
  simp

omit [Fintype L] in
/-- Reversing the order at a vertex exchanges its last two ports. -/
lemma flipVertex_eq (D : JacobiDiagram (Skeleton.circles 0) L)
    (h : Function.Bijective D.colour) (w : Fin D.numVertices) :
    ofDiagram (D.flipVertex w) h = (ofDiagram D h).rewire (atVertex w (Equiv.swap 1 2)) := by
  refine ofDiagram_rewire D h _ _ (fun q ↦ ?_)
    (fun x ↦ Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl)
  obtain ⟨v, i⟩ := q
  by_cases hv : v = w
  · subst hv
    simp only [atVertex, Equiv.prodCongrRight_apply, if_true]
    exact Function.Injective.swap_apply (f := fun i ↦ (.inl (v, i) : D.Ends))
      (fun a b e ↦ congrArg Prod.snd (Sum.inl.inj e)) 1 2 i
  · simp [atVertex, hv, Equiv.swap_apply_of_ne_of_ne]

/-- The AS relation on classes of pairings. -/
lemma cls_flip [DecidableEq V] (G : LeggedGraph V L) (v : V) :
    cls R (G.rewire (atVertex v (Equiv.swap 1 2))) = -cls R G := by
  have h := flipVertex_eq G.toDiagram G.toDiagram_colour (Fintype.equivFin V v)
  have e : (G.rewire (atVertex v (Equiv.swap 1 2))).mapVertices (Fintype.equivFin V) =
      ofDiagram (G.toDiagram.flipVertex (Fintype.equivFin V v)) G.toDiagram_colour := by
    rw [h, ofDiagram_toDiagram, mapVertices, mapVertices, rewire_rewire, rewire_rewire]
    congr 1
    ext ⟨x, i⟩ <;> by_cases hx : x = v <;> simp [atVertex, hx]
  rw [← cls_mapVertices (G.rewire _) (Fintype.equivFin V), e]
  refine (cls_ofDiagram (G.toDiagram.flipVertex _) G.toDiagram_colour).trans ?_
  simp only [cls, eq_neg_iff_add_eq_zero, JacobiModule.mk]
  rw [← map_add]
  refine JacobiModule.ofCombination_eq_zero ?_
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  exact Or.inl (Or.inl (Or.inr ⟨G.toDiagram, Fintype.equivFin V v, add_comm _ _⟩))

/-- Every permutation of three ends is a rotation, possibly after one transposition. -/
lemma exists_rotation (π : Equiv.Perm (Fin 3)) : ∃ k : Fin 3, π = Equiv.addRight k ∧
    Equiv.Perm.sign π = 1 ∨ π = (Equiv.swap 1 2).trans (Equiv.addRight k) ∧
      Equiv.Perm.sign π = -1 := by
  revert π
  decide

/-- A permutation of the ends at one vertex multiplies the class by its sign. -/
lemma cls_atVertex [DecidableEq V] (G : LeggedGraph V L) (v : V) (π : Equiv.Perm (Fin 3)) :
    cls R (G.rewire (atVertex v π)) = ((Equiv.Perm.sign π : ℤ) : R) • cls R G := by
  have hrot : ∀ (G : LeggedGraph V L) k,
      cls R (G.rewire (atVertex v (Equiv.addRight k))) = cls R G := fun G k ↦ by
    rw [← cls_rotateVertices (R := R) G (Equiv.refl V) (fun x ↦ if x = v then k else 0)]
    congr 2
    ext ⟨x, i⟩ <;> by_cases hx : x = v <;> simp [atVertex, hx]
  obtain ⟨k, ⟨rfl, hs⟩ | ⟨rfl, hs⟩⟩ := exists_rotation π
  · rw [hrot, hs]
    simp
  · have : G.rewire (atVertex v ((Equiv.swap 1 2).trans (Equiv.addRight k))) =
        (G.rewire (atVertex v (Equiv.swap 1 2))).rewire (atVertex v (Equiv.addRight k)) := by
      rw [rewire_rewire]
      congr 1
      ext ⟨x, i⟩ <;> by_cases hx : x = v <;> simp [atVertex, hx]
    rw [this, hrot, cls_flip, hs]
    simp

omit [Fintype L] in
/-- The cycle of ends in an IHX relation of a diagram is `ihxPerm` on ports. -/
lemma ihxCycle_eq (D : JacobiDiagram (Skeleton.circles 0) L) (v w : Fin D.numVertices) :
    (∀ q, D.ihxCycle v 2 w 0 (.inl q) = .inl (ihxPerm v w q)) ∧
      ∀ x, D.ihxCycle v 2 w 0 (.inr x) = .inr x := by
  refine ⟨fun q ↦ ?_, fun x ↦ ?_⟩
  · simp only [ihxCycle, ihxPerm, Equiv.Perm.mul_apply]
    rw [← Sum.inl_injective.swap_apply, ← Sum.inl_injective.swap_apply]
    rfl
  · simp [ihxCycle, Equiv.swap_apply_of_ne_of_ne]

omit [Fintype L] [Fintype V] [Fintype W] in
/-- Relabelling the vertices carries IHX transforms to IHX transforms. -/
lemma mapVertices_ihxPerm [DecidableEq V] [DecidableEq W] (e : V ≃ W) (v w : V)
    (G : LeggedGraph V L) :
    (G.rewire (ihxPerm v w)).mapVertices e =
      (G.mapVertices e).rewire (ihxPerm (e v) (e w)) := by
  rw [mapVertices, mapVertices, rewire_rewire, rewire_rewire]
  congr 1
  refine Equiv.ext fun x ↦ ?_
  simp only [ihxPerm, Equiv.trans_apply, Equiv.Perm.mul_apply]
  rw [← Function.Injective.swap_apply (Equiv.injective _),
    ← Function.Injective.swap_apply (Equiv.injective _)]
  rfl

/-- The IHX relation on classes of pairings, at an edge from an end `2` to an end `0`. -/
lemma cls_ihx [DecidableEq V] (G : LeggedGraph V L) (v w : V) (hne : v ≠ w)
    (he : G.mate (.inl (v, 2)) = .inl (w, 0)) :
    cls R G + cls R (G.rewire (ihxPerm v w)) +
      cls R ((G.rewire (ihxPerm v w)).rewire (ihxPerm v w)) = 0 := by
  set e := Fintype.equivFin V
  set D := G.toDiagram
  set c := D.ihxCycle (e v) 2 (e w) 0
  have hD : ofDiagram D G.toDiagram_colour = G.mapVertices e := ofDiagram_toDiagram G
  obtain ⟨hc, hc'⟩ := ihxCycle_eq D (e v) (e w)
  have h₁ : ofDiagram (D.rewire c) G.toDiagram_colour =
      (G.rewire (ihxPerm v w)).mapVertices e := by
    rw [ofDiagram_rewire D G.toDiagram_colour c _ hc hc', hD, mapVertices_ihxPerm]
  have h₂ : ofDiagram (D.rewire (c * c)) G.toDiagram_colour =
      ((G.rewire (ihxPerm v w)).rewire (ihxPerm v w)).mapVertices e := by
    rw [mapVertices_ihxPerm, ← h₁]
    exact ofDiagram_rewire (D.rewire c) G.toDiagram_colour c _ hc hc'
  rw [← cls_mapVertices (G.rewire (ihxPerm v w)) e,
    ← cls_mapVertices ((G.rewire (ihxPerm v w)).rewire (ihxPerm v w)) e, ← h₁, ← h₂]
  refine (congrArg₂ (fun a b ↦ cls R G + a + b) (cls_ofDiagram (D.rewire c) G.toDiagram_colour)
    (cls_ofDiagram (D.rewire (c * c)) G.toDiagram_colour)).trans ?_
  simp only [cls, JacobiModule.mk]
  rw [← map_add, ← map_add]
  refine JacobiModule.ofCombination_eq_zero ?_
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  refine Or.inl (Or.inr ⟨D, e v, 2, e w, 0, fun h ↦ hne (e.injective h), ?_, rfl⟩)
  apply (portEquiv D G.toDiagram_colour).injective
  rw [← ofDiagram_mate, hD]
  refine (map_mate _ G (.inl (v, 2))).trans ?_
  rw [he]
  rfl

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Rotations of three ends are even. -/
lemma sign_addRight : ∀ k : Fin 3,
    Equiv.Perm.sign (Equiv.addRight k : Equiv.Perm (Fin 3)) = 1 := by
  decide

omit [Fintype L] in
/-- An IHX relation at any pair of ends, reduced to the one at the ends `2` and `0`. -/
lemma ihx_rotate {U : Type} [DecidableEq U] (f : LeggedGraph (U) L → M)
    (has : ∀ D v (π : Equiv.Perm (Fin 3)),
      f (rewire (atVertex v π) D) = ((Equiv.Perm.sign π : ℤ) : R) • f D)
    (hihx : ∀ D v w, v ≠ w → D.mate (.inl (v, 2)) = .inl (w, 0) →
      f D + f (D.rewire (ihxPerm v w)) +
        f ((D.rewire (ihxPerm v w)).rewire (ihxPerm v w)) = 0)
    (D : LeggedGraph (U) L) (v : U) (i : Fin 3) (w : U) (j : Fin 3) (hne : v ≠ w)
    (he : D.mate (.inl (v, i)) = .inl (w, j)) :
    let c : Equiv.Perm (U × Fin 3) :=
      Equiv.swap (v, i + 1) (v, i + 2) * Equiv.swap (v, i + 2) (w, j + 1)
    f D + f (D.rewire c) + f ((D.rewire c).rewire c) = 0 := by
  intro c
  let ρ : Equiv.Perm (U × Fin 3) :=
    atVertex v (Equiv.addRight (2 - i)) * atVertex w (Equiv.addRight (-j))
  have hρ : ∀ D, f (rewire ρ D) = f D := fun D ↦ by
    have : rewire ρ D = (rewire (atVertex w (Equiv.addRight (-j))) D).rewire
        (atVertex v (Equiv.addRight (2 - i))) := by
      rw [rewire_rewire]
      rfl
    rw [this, has, has, sign_addRight, sign_addRight]
    simp
  have hv : ∀ k, ρ (v, k) = (v, k + (2 - i)) := fun k ↦ by simp [ρ, atVertex, hne]
  have hw : ∀ k, ρ (w, k) = (w, k + -j) := fun k ↦ by simp [ρ, atVertex, hne.symm]
  have hc : ρ * c = ihxPerm v w * ρ := by
    refine Equiv.ext fun p ↦ ?_
    simp only [Equiv.Perm.mul_apply, c, ihxPerm]
    rw [← Function.Injective.swap_apply ρ.injective, ← Function.Injective.swap_apply ρ.injective,
      hv, hv, hw]
    have h₁ : ∀ i j : Fin 3, i + 1 + (2 - i) = 0 ∧ i + 2 + (2 - i) = 1 ∧ j + 1 + -j = 1 := by
      decide
    rw [(h₁ i j).1, (h₁ i j).2.1, (h₁ i j).2.2]
  have h₁ : (D.rewire c).rewire ρ = (D.rewire ρ).rewire (ihxPerm v w) := by
    rw [rewire_rewire, rewire_rewire]
    exact congrArg (fun g ↦ D.rewire g) hc
  have h₂ : ((D.rewire c).rewire c).rewire ρ =
      ((D.rewire ρ).rewire (ihxPerm v w)).rewire (ihxPerm v w) := by
    rw [← h₁]
    exact (rewire_rewire _ _ (D.rewire c)).trans ((congrArg
        (fun g ↦ (D.rewire c).rewire g) hc).trans
      (rewire_rewire _ _ (D.rewire c)).symm)
  rw [← hρ D, ← hρ (D.rewire c), ← hρ ((D.rewire c).rewire c), h₁, h₂]
  refine hihx _ v w hne ?_
  have := map_mate (ρ.sumCongr (Equiv.refl L)) D (.inl (v, i))
  rw [he] at this
  simpa [rewire, hv, hw] using this

/-- The IHX relation at an edge between any two ends, on classes. -/
lemma cls_ihx_at [DecidableEq V] (G : LeggedGraph V L) (v : V) (i : Fin 3) (w : V) (j : Fin 3)
    (hne : v ≠ w) (he : G.mate (.inl (v, i)) = .inl (w, j)) :
    let c : Equiv.Perm (V × Fin 3) :=
      Equiv.swap (v, i + 1) (v, i + 2) * Equiv.swap (v, i + 2) (w, j + 1)
    cls R G + cls R (G.rewire c) + cls R ((G.rewire c).rewire c) = 0 :=
  ihx_rotate (cls R) (fun G v π ↦ cls_atVertex G v π) (fun G v w h h' ↦ cls_ihx G v w h h')
    G v i w j hne he

variable (R) in
/-- Descent to `LeggedSpace` of a function of pairings of ports which respects the relations. -/
noncomputable def liftSpace (f : ∀ n : ℕ, LeggedGraph (Fin n) L → M)
    (hiso : ∀ n m (D : LeggedGraph (Fin n) L) (σ : Fin n ≃ Fin m),
      f m (D.mapVertices σ) = f n D)
    (has : ∀ n (D : LeggedGraph (Fin n) L) v (π : Equiv.Perm (Fin 3)),
      f n (rewire (atVertex v π) D) = ((Equiv.Perm.sign π : ℤ) : R) • f n D)
    (hihx : ∀ n (D : LeggedGraph (Fin n) L) v w, v ≠ w → D.mate (.inl (v, 2)) = .inl (w, 0) →
      f n D + f n (D.rewire (ihxPerm v w)) +
        f n ((D.rewire (ihxPerm v w)).rewire (ihxPerm v w)) = 0) :
    LeggedSpace R L →ₗ[R] M :=
  JacobiModule.lift (fun D ↦ f _ (ofDiagram D.1 D.2)) <|
    linearCombination_relation_eq_zero isStablePredicate_bijective _
      (by
        rintro ⟨D, h⟩ ⟨D', h'⟩ e
        have hrot : ∀ (r : Fin D.numVertices → Fin 3) (s : Finset (Fin D.numVertices)),
            f _ ((ofDiagram D h).rewire (rotateVertices (Equiv.refl _)
              fun x ↦ if x ∈ s then r x else 0)) = f _ (ofDiagram D h) := by
          intro r s
          induction s using Finset.induction_on with
          | empty =>
            congr 1
            refine Eq.trans ?_ (rewire_refl (ofDiagram D h))
            congr 1
            ext ⟨x, i⟩ <;> simp
          | insert a s ha ih =>
            have : (ofDiagram D h).rewire (rotateVertices (Equiv.refl _)
                fun x ↦ if x ∈ insert a s then r x else 0) =
              rewire (atVertex a (Equiv.addRight (r a))) ((ofDiagram D h).rewire
                (rotateVertices (Equiv.refl _) fun x ↦ if x ∈ s then r x else 0)) := by
              rw [rewire_rewire]
              congr 1
              ext ⟨x, i⟩ <;> by_cases hx : x = a <;> simp [atVertex, hx, ha]
            rw [this, has, ih, sign_addRight]
            simp
        have he : ofDiagram D' h' =
            ((ofDiagram D h).rewire (rotateVertices (Equiv.refl _) e.rotation)).mapVertices
              e.vertexEquiv := by
          rw [← ofDiagram_eq_of_iso h h' e, mapVertices, rewire_rewire]
          congr 1
        have := hrot e.rotation Finset.univ
        simp only [Finset.mem_univ, if_true] at this
        rw [he, hiso, this])
      (by
        rintro ⟨D, h⟩ ⟨_, h'⟩ w rfl
        have hs : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
        have hf : f _ (ofDiagram (D.flipVertex w) h) = -f _ (ofDiagram D h) := by
          refine (congrArg (f _) (flipVertex_eq D h w)).trans ((has D.numVertices _ w _).trans ?_)
          simp [hs]
        exact (add_comm _ _).trans (eq_neg_iff_add_eq_zero.1 hf))
      (by
        rintro ⟨D, h⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ u i w j huw he rfl rfl
        let c : Equiv.Perm (Fin D.numVertices × Fin 3) :=
          Equiv.swap (u, i + 1) (u, i + 2) * Equiv.swap (u, i + 2) (w, j + 1)
        have hc : ∀ q, D.ihxCycle u i w j (.inl q) = .inl (c q) := fun q ↦ by
          simp only [ihxCycle, c, Equiv.Perm.mul_apply]
          rw [← Sum.inl_injective.swap_apply, ← Sum.inl_injective.swap_apply]
        have hc' : ∀ x, D.ihxCycle u i w j (.inr x) = .inr x := fun x ↦ by
          simp [ihxCycle, Equiv.swap_apply_of_ne_of_ne]
        have e₁ := ofDiagram_rewire D h _ c hc hc'
        have e₂ : ofDiagram (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)) h₂ =
            ((ofDiagram D h).rewire c).rewire c := by
          rw [← e₁]
          exact ofDiagram_rewire (D.rewire (D.ihxCycle u i w j)) h _ c hc hc'
        refine (congrArg₂ (fun a b ↦ f _ (ofDiagram D h) + f _ a + f _ b) e₁ e₂).trans ?_
        refine ihx_rotate (f _) (has _) (hihx _) (ofDiagram D h) u i w j huw ?_
        rw [← portEquiv_vertexEnd D h, ofDiagram_mate, he, portEquiv_vertexEnd])

/-- The descended map on a class, computed with any numbering of the vertices. -/
lemma liftSpace_cls (f : ∀ n : ℕ, LeggedGraph (Fin n) L → M) (h₁ h₂ h₃) (G : LeggedGraph V L)
    {n : ℕ} (σ : V ≃ Fin n) :
    liftSpace R f h₁ h₂ h₃ (cls R G) = f n (G.mapVertices σ) := by
  rw [liftSpace, cls, JacobiModule.lift_mk]
  refine (congrArg (f _) (ofDiagram_toDiagram G)).trans ?_
  rw [← h₁ _ _ (G.mapVertices σ) (σ.symm.trans (Fintype.equivFin V)), mapVertices_mapVertices]
  congr 3
  ext x
  simp

/-- A linear map on the space of legged graphs is fixed by its values on classes of pairings. -/
lemma hom_ext {f g : LeggedSpace R L →ₗ[R] M}
    (h : ∀ n (D : LeggedGraph (Fin n) L), f (cls R D) = g (cls R D)) : f = g :=
  JacobiModule.linearMap_ext fun D hD ↦ by rw [← cls_ofDiagram D hD]; exact h _ _

end LeggedGraph

end Canon.FiniteType
