import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Graph
import Mathlib.Logic.Equiv.Prod

/-!
# Gluing legged graphs, and the Kirchhoff law

Gluing replaces legs by the edges they lead to. The Kirchhoff law says that the sum over all legs of
a diagram with an extra leg attached next to that leg vanishes modulo AS and IHX.
-/

namespace Canon.FiniteType.LeggedGraph

variable {V V' W W' J J' L L' : Type}

/-- A bijection of the ends at two families of vertices, from one bijection for each family. -/
def sumPorts (eV : V × Fin 3 ≃ V' × Fin 3) (eW : W × Fin 3 ≃ W' × Fin 3) :
    (V ⊕ W) × Fin 3 ≃ (V' ⊕ W') × Fin 3 :=
  (Equiv.sumProdDistrib V W (Fin 3)).trans
    ((eV.sumCongr eW).trans (Equiv.sumProdDistrib V' W' (Fin 3)).symm)

/-- The combined bijection on the first family of vertices. -/
@[simp]
lemma sumPorts_inl (eV : V × Fin 3 ≃ V' × Fin 3) (eW : W × Fin 3 ≃ W' × Fin 3) (v : V) (i : Fin 3) :
    sumPorts eV eW (.inl v, i) = (.inl (eV (v, i)).1, (eV (v, i)).2) := rfl

/-- The combined bijection on the second family of vertices. -/
@[simp]
lemma sumPorts_inr (eV : V × Fin 3 ≃ V' × Fin 3) (eW : W × Fin 3 ≃ W' × Fin 3) (w : W) (i : Fin 3) :
    sumPorts eV eW (.inr w, i) = (.inr (eW (w, i)).1, (eW (w, i)).2) := rfl

/-- A permutation at a vertex of the second family is one at that vertex of both. -/
lemma sumPorts_atVertex_right [DecidableEq V] [DecidableEq W] (w : W) (π : Equiv.Perm (Fin 3)) :
    sumPorts (Equiv.refl (V × Fin 3)) (atVertex w π) = atVertex (Sum.inr w) π := by
  refine Equiv.ext fun ⟨x, i⟩ ↦ ?_
  rcases x with x | x
  · simp [atVertex]
  · by_cases hx : x = w <;> simp [atVertex, hx]

/-- An IHX transform in the second family is one in both. -/
lemma sumPorts_ihxPerm_right [DecidableEq V] [DecidableEq W] (v w : W) :
    sumPorts (Equiv.refl (V × Fin 3)) (ihxPerm v w) = ihxPerm (Sum.inr v) (Sum.inr w) := by
  let incl : W × Fin 3 → (V ⊕ W) × Fin 3 := fun p ↦ (.inr p.1, p.2)
  have hinj : Function.Injective incl :=
    fun a b h ↦ Prod.ext (Sum.inr_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  refine Equiv.ext fun ⟨x, i⟩ ↦ ?_
  rcases x with x | x
  · simp [ihxPerm, Equiv.swap_apply_of_ne_of_ne]
  · change incl (Equiv.swap (v, 0) (v, 1) (Equiv.swap (v, 1) (w, 1) (x, i))) =
      Equiv.swap (incl (v, 0)) (incl (v, 1)) (Equiv.swap (incl (v, 1)) (incl (w, 1)) (incl (x, i)))
    rw [hinj.swap_apply, hinj.swap_apply]

/-- Every leg ends at a trivalent vertex. -/
def LegsInternal (P : LeggedGraph W J) : Prop :=
  ∀ j, (P.mate (.inr j)).isLeft

/-- Transport keeps all legs ending at vertices. -/
lemma LegsInternal.map {P : LeggedGraph W J} (hP : LegsInternal P)
    (e : W × Fin 3 ≃ W' × Fin 3) (π : J ≃ J') : LegsInternal (P.map (e.sumCongr π)) := fun j ↦ by
  obtain ⟨j, rfl⟩ := π.surjective j
  obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 (hP j)
  rw [show (.inr (π j) : LeggedPort W' J') = e.sumCongr π (.inr j) from rfl, map_mate, hq]
  rfl

/-- Whether all legs end at vertices is unchanged by transport. -/
lemma legsInternal_map_iff (P : LeggedGraph W J) (e : W × Fin 3 ≃ W' × Fin 3) (π : J ≃ J') :
    LegsInternal (P.map (e.sumCongr π)) ↔ LegsInternal P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e π⟩
  have := h.map e.symm π.symm
  rwa [map_map, ← Equiv.sumCongr_symm, Equiv.self_trans_symm, map_refl] at this

/-- Transport of the internal ends keeps all legs ending at vertices. -/
lemma LegsInternal.rewire {P : LeggedGraph W J} (hP : LegsInternal P)
    (e : W × Fin 3 ≃ W' × Fin 3) : LegsInternal (P.rewire e) :=
  hP.map e (Equiv.refl J)

/-- Whether all legs end at vertices is unchanged by transporting the internal ends. -/
lemma legsInternal_rewire_iff (P : LeggedGraph W J) (e : W × Fin 3 ≃ W' × Fin 3) :
    LegsInternal (P.rewire e) ↔ LegsInternal P :=
  legsInternal_map_iff P e (Equiv.refl J)

section Glue

variable (G : LeggedGraph V (J ⊕ L)) (P : LeggedGraph W J) (hP : LegsInternal P)

/-- An end of the outer diagram seen after gluing. -/
def gluedOuter : LeggedPort V (J ⊕ L) → LeggedPort (V ⊕ W) L
  | .inl (v, i) => .inl (.inl v, i)
  | .inr (.inl j) => .inl (.inr ((P.mate (.inr j)).getLeft (hP j)).1,
      ((P.mate (.inr j)).getLeft (hP j)).2)
  | .inr (.inr l) => .inr l

/-- The edges after gluing. -/
def gluedMate : LeggedPort (V ⊕ W) L → LeggedPort (V ⊕ W) L
  | .inl (.inl v, i) => gluedOuter P hP (G.mate (.inl (v, i)))
  | .inl (.inr w, i) =>
    match P.mate (.inl (w, i)) with
    | .inl q => .inl (.inr q.1, q.2)
    | .inr j => gluedOuter P hP (G.mate (.inr (.inl j)))
  | .inr l => gluedOuter P hP (G.mate (.inr (.inr l)))

/-- After gluing, ends of the outer diagram are joined as before. -/
lemma gluedMate_outer (x : LeggedPort V (J ⊕ L)) :
    gluedMate G P hP (gluedOuter P hP x) = gluedOuter P hP (G.mate x) := by
  rcases x with ⟨v, i⟩ | j | l
  · rfl
  · obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 (hP j)
    have : P.mate (.inl q) = .inr j := by rw [← hq, P.mate_mate]
    simp [gluedOuter, gluedMate, hq, this]
  · rfl

/-- An inner end next to a leg is the glued place of that leg in the outer diagram. -/
lemma gluedMate_inner (q : W × Fin 3) (j : J) (h : P.mate (.inl q) = .inr j) :
    (.inl (.inr q.1, q.2) : LeggedPort (V ⊕ W) L) = gluedOuter P hP (.inr (.inl j)) := by
  have : P.mate (.inr j) = .inl q := by rw [← h, P.mate_mate]
  simp [gluedOuter, this]

/-- Distinct ends of the outer diagram stay distinct after gluing. -/
lemma gluedOuter_injective :
    Function.Injective (gluedOuter (V := V) (L := L) P hP) := by
  rintro (⟨v, i⟩ | j | l) (⟨v', i'⟩ | j' | l') h <;>
    simp only [gluedOuter, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
      false_and] at h
  · rw [h.1, h.2]
  · obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 (hP j)
    obtain ⟨q', hq'⟩ := Sum.isLeft_iff.1 (hP j')
    simp only [hq, hq', Sum.getLeft_inl] at h
    have : P.mate (.inr j) = P.mate (.inr j') := by rw [hq, hq', Prod.ext h.1 h.2]
    rw [Sum.inr.inj (P.mate.injective this)]
  · rw [h]

/-- The edges after gluing pair the ends. -/
lemma gluedMate_involutive : Function.Involutive (gluedMate G P hP) := by
  have ho : ∀ x, gluedMate G P hP (gluedMate G P hP (gluedOuter P hP x)) =
      gluedOuter P hP x := fun x ↦ by rw [gluedMate_outer, gluedMate_outer, G.mate_mate]
  rintro (⟨v | w, i⟩ | l)
  · exact ho (.inl (v, i))
  · rcases hm : P.mate (.inl (w, i)) with q | j
    · have h1 : gluedMate G P hP (.inl (.inr w, i)) = .inl (.inr q.1, q.2) := by
        simp [gluedMate, hm]
      have h2 : P.mate (.inl q) = .inl (w, i) := by rw [← hm, P.mate_mate]
      rw [h1]
      simp [gluedMate, h2]
    · rw [gluedMate_inner P hP (w, i) j hm]
      exact ho _
  · exact ho (.inr (.inr l))

/-- The diagram with each leg `j : J` of `G` replaced by the end next to the leg `j` of `P`. -/
def glue : LeggedGraph (V ⊕ W) L where
  mate := (gluedMate_involutive G P hP).toPerm
  mate_mate := gluedMate_involutive G P hP
  mate_ne p hp := by
    have ho : ∀ x, gluedMate G P hP (gluedOuter P hP x) ≠ gluedOuter P hP x := fun x h ↦
      G.mate_ne x (gluedOuter_injective P hP ((gluedMate_outer G P hP x).symm.trans h))
    rcases p with ⟨v | w, i⟩ | l
    · exact ho (.inl (v, i)) hp
    · rcases hm : P.mate (.inl (w, i)) with q | j
      · have : gluedMate G P hP (.inl (.inr w, i)) = .inl (.inr q.1, q.2) := by
          simp [gluedMate, hm]
        have hq : q = (w, i) := by
          have := this.symm.trans hp
          simpa [Prod.ext_iff] using this
        exact P.mate_ne _ (hq ▸ hm)
      · rw [gluedMate_inner P hP (w, i) j hm] at hp
        exact ho (.inr (.inl j)) hp
    · exact ho (.inr (.inr l)) hp

/-- The edges of a glued diagram. -/
lemma glue_mate (p : LeggedPort (V ⊕ W) L) : (glue G P hP).mate p = gluedMate G P hP p := rfl

variable (eV : V × Fin 3 ≃ V' × Fin 3) (eW : W × Fin 3 ≃ W' × Fin 3) (π : J ≃ J') (ρ : L ≃ L')

/-- Gluing commutes with transports of both diagrams. -/
lemma glue_map :
    glue (G.map (eV.sumCongr (π.sumCongr ρ))) (P.map (eW.sumCongr π)) (hP.map eW π) =
      (glue G P hP).map ((sumPorts eV eW).sumCongr ρ) := by
  set g := (sumPorts eV eW).sumCongr ρ
  have hout : ∀ x, g (gluedOuter P hP x) = gluedOuter (P.map (eW.sumCongr π)) (hP.map eW π)
      (eV.sumCongr (π.sumCongr ρ) x) := by
    rintro (⟨v, i⟩ | j | l)
    · rfl
    · obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 (hP j)
      have := map_mate (eW.sumCongr π) P (.inr j)
      simp only [Equiv.sumCongr_apply, Sum.map_inr, hq, Sum.map_inl] at this
      simp [g, gluedOuter, hq, this]
    · rfl
  refine eq_of_mate fun p ↦ ?_
  obtain ⟨p, rfl⟩ := g.surjective p
  rw [map_mate, glue_mate, glue_mate]
  have ho : ∀ x, gluedMate (G.map (eV.sumCongr (π.sumCongr ρ))) (P.map (eW.sumCongr π))
      (hP.map eW π) (g (gluedOuter P hP x)) = g (gluedMate G P hP (gluedOuter P hP x)) := fun x ↦ by
    rw [hout, gluedMate_outer, gluedMate_outer, map_mate, hout]
  rcases p with ⟨v | w, i⟩ | l
  · exact ho (.inl (v, i))
  · rcases hm : P.mate (.inl (w, i)) with q | j
    · have := map_mate (eW.sumCongr π) P (.inl (w, i))
      simp only [Equiv.sumCongr_apply, Sum.map_inl, hm] at this
      simp [g, gluedMate, hm, this]
    · rw [gluedMate_inner P hP (w, i) j hm]
      exact ho _
  · exact ho (.inr (.inr l))

end Glue

section GlueCls

variable {R : Type*} [CommRing R] [Fintype V] [Fintype W] [Fintype W'] [Fintype J] [Fintype L]

open Classical in
/-- Gluing as a map of diagrams: zero when some leg of the inner diagram ends at a leg. -/
noncomputable def glueValue (G : LeggedGraph V (J ⊕ L)) (P : LeggedGraph W J) : LeggedSpace R L :=
  if h : LegsInternal P then cls R (glue G P h) else 0

omit [Fintype J] in
/-- With all legs at vertices the value of gluing is the class of the glued diagram. -/
lemma glueValue_of_internal (G : LeggedGraph V (J ⊕ L)) (P : LeggedGraph W J)
    (h : LegsInternal P) : glueValue (R := R) G P = cls R (glue G P h) :=
  dif_pos h

omit [Fintype J] in
/-- With a leg ending at a leg the value of gluing is zero. -/
lemma glueValue_of_not_internal (G : LeggedGraph V (J ⊕ L)) (P : LeggedGraph W J)
    (h : ¬LegsInternal P) : glueValue (R := R) G P = 0 :=
  dif_neg h

omit [Fintype W] [Fintype J] in
/-- The value of gluing a transported diagram. -/
lemma glueValue_rewire (G : LeggedGraph V (J ⊕ L)) (P : LeggedGraph W J)
    (h : LegsInternal P) (e : W × Fin 3 ≃ W' × Fin 3) :
    glueValue (R := R) G (P.rewire e) =
      cls R ((glue G P h).rewire (sumPorts (Equiv.refl _) e)) := by
  rw [glueValue_of_internal G _ (h.rewire e)]
  have := glue_map G P h (Equiv.refl _) e (Equiv.refl J) (Equiv.refl L)
  simp only [Equiv.sumCongr_refl, map_refl] at this
  exact congrArg (cls R) this

omit [Fintype J] in
/-- The value of gluing does not see the names of the inner vertices. -/
lemma glueValue_mapVertices (G : LeggedGraph V (J ⊕ L)) (P : LeggedGraph W J) (σ : W ≃ W') :
    glueValue (R := R) G (P.mapVertices σ) = glueValue G P := by
  by_cases h : LegsInternal P
  · rw [mapVertices, glueValue_rewire G P h, glueValue_of_internal G P h]
    refine Eq.trans ?_ (cls_mapVertices (glue G P h) ((Equiv.refl V).sumCongr σ))
    rw [mapVertices]
    congr 2
    refine Equiv.ext fun ⟨x, i⟩ ↦ ?_
    rcases x with x | x <;> simp
  · rw [glueValue_of_not_internal G P h,
      glueValue_of_not_internal G (P.mapVertices σ) (mt (legsInternal_rewire_iff P _).1 h)]

omit [Fintype J] in
/-- A permutation at an inner vertex multiplies the value of gluing by its sign. -/
lemma glueValue_atVertex [DecidableEq W] (G : LeggedGraph V (J ⊕ L)) (P : LeggedGraph W J)
    (w : W) (π : Equiv.Perm (Fin 3)) :
    glueValue (R := R) G (P.rewire (atVertex w π)) =
      ((Equiv.Perm.sign π : ℤ) : R) • glueValue G P := by
  classical
  by_cases h : LegsInternal P
  · rw [glueValue_rewire G P h, glueValue_of_internal G P h, sumPorts_atVertex_right,
      cls_atVertex]
  · rw [glueValue_of_not_internal G P h,
      glueValue_of_not_internal G _ (mt (legsInternal_rewire_iff P _).1 h), smul_zero]

variable (R) in
/-- Gluing into `G`, as a linear map on `LeggedSpace R J`. -/
noncomputable def glueCls (G : LeggedGraph V (J ⊕ L)) : LeggedSpace R J →ₗ[R] LeggedSpace R L :=
  liftSpace R (fun _ P ↦ glueValue G P) (fun _ _ P σ ↦ glueValue_mapVertices G P σ)
    (fun _ P w π ↦ glueValue_atVertex G P w π)
    (fun n P v w hne he ↦ by
      classical
      by_cases h : LegsInternal P
      · have h₁ : LegsInternal (P.rewire (ihxPerm v w)) := h.rewire _
        have e₁ : glue G (P.rewire (ihxPerm v w)) h₁ =
            (glue G P h).rewire (ihxPerm (Sum.inr v) (Sum.inr w)) := by
          have := glue_map G P h (Equiv.refl _) (ihxPerm v w) (Equiv.refl J) (Equiv.refl L)
          rw [sumPorts_ihxPerm_right] at this
          simp only [Equiv.sumCongr_refl, map_refl] at this
          exact this
        rw [glueValue_of_internal G P h, glueValue_of_internal G _ h₁,
          glueValue_rewire G _ h₁, e₁, sumPorts_ihxPerm_right]
        exact cls_ihx _ _ _ (fun h ↦ hne (Sum.inr_injective h)) (by simp [glue_mate, gluedMate, he])
      · have h₁ : ¬LegsInternal (P.rewire (ihxPerm v w)) := mt (legsInternal_rewire_iff P _).1 h
        rw [glueValue_of_not_internal G P h, glueValue_of_not_internal G _ h₁,
          glueValue_of_not_internal G _ (mt (legsInternal_rewire_iff _ _).1 h₁)]
        simp)

/-- Gluing on classes is the value of gluing. -/
lemma glueCls_cls (G : LeggedGraph V (J ⊕ L)) (P : LeggedGraph W J) :
    glueCls R G (cls R P) = glueValue G P := by
  rw [glueCls, liftSpace_cls _ _ _ _ P (Fintype.equivFin W), glueValue_mapVertices]

end GlueCls

end Canon.FiniteType.LeggedGraph
