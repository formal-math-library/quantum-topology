import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Insertion

/-!
# The sliding lemma

An antisymmetric combination inserted at one end of an edge equals the same combination inserted
at the other end.
-/

namespace Canon.FiniteType.LeggedGraph

variable {V W U L J : Type}

/-- The bijection of ports behind the removal of a vertex `v`: its three ends become legs. -/
def cutPorts [DecidableEq V] (v : V) :
    LeggedPort V L ≃ LeggedPort {x : V // x ≠ v} (Fin 3 ⊕ L) where
  toFun
    | .inl (x, i) => if h : x = v then .inr (.inl i) else .inl (⟨x, h⟩, i)
    | .inr l => .inr (.inr l)
  invFun
    | .inl (x, i) => .inl (x.1, i)
    | .inr (.inl i) => .inl (v, i)
    | .inr (.inr l) => .inr l
  left_inv := by
    rintro (⟨x, i⟩ | l)
    · by_cases h : x = v <;> simp [h]
    · rfl
  right_inv := by
    rintro (⟨⟨x, hx⟩, i⟩ | i | l)
    · simp [hx]
    · simp
    · rfl

/-- The diagram with the vertex `v` removed, its ends becoming legs `0`, `1`, `2`. -/
def cutVertex [DecidableEq V] (G : LeggedGraph V L) (v : V) :
    LeggedGraph {x : V // x ≠ v} (Fin 3 ⊕ L) :=
  G.map (cutPorts v)

lemma gluedOuter_leg (P : LeggedGraph W J) (hP : LegsInternal P) {j : J} {q : W × Fin 3}
    (h : P.mate (.inr j) = .inl q) :
    gluedOuter (V := V) (L := L) P hP (.inr (.inl j)) = .inl (.inr q.1, q.2) := by
  simp [gluedOuter, h]

lemma eq_of_glue (G : LeggedGraph V (J ⊕ L)) (P : LeggedGraph W J) (hP : LegsInternal P)
    (H : LeggedGraph U L) (φ : LeggedPort (V ⊕ W) L ≃ LeggedPort U L)
    (houter : ∀ x, H.mate (φ (gluedOuter P hP x)) = φ (gluedOuter P hP (G.mate x)))
    (hinner : ∀ q q', P.mate (.inl q) = .inl q' →
      H.mate (φ (.inl (.inr q.1, q.2))) = φ (.inl (.inr q'.1, q'.2))) :
    (glue G P hP).map φ = H := by
  refine (eq_of_mate fun p ↦ ?_).symm
  obtain ⟨p, rfl⟩ := φ.surjective p
  rw [map_mate, glue_mate]
  rcases p with ⟨v | w, i⟩ | l
  · exact houter (.inl (v, i))
  · rcases hm : P.mate (.inl (w, i)) with q | j
    · have := hinner (w, i) q hm
      simpa [gluedMate, hm] using this
    · rw [gluedMate_inner P hP (w, i) j hm, gluedMate_outer]
      exact houter _
  · exact houter (.inr (.inr l))

section Rest

variable [DecidableEq V]

/-- The four outer ends at the edge from `(v, 2)` to `(w, 0)`. -/
def edgeEnd (v w : V) : Fin 4 → V × Fin 3 :=
  ![(v, 0), (v, 1), (w, 1), (w, 2)]

/-- The ports of a diagram without the two vertices of an edge, inside the ports of the whole. -/
def restPort (v w : V) :
    LeggedPort {x : V // x ≠ v ∧ x ≠ w} (Fin 4 ⊕ L) → LeggedPort V L
  | .inl (x, i) => .inl (x.1, i)
  | .inr (.inl j) => .inl (edgeEnd v w j)
  | .inr (.inr l) => .inr l

omit [DecidableEq V] in
lemma restPort_injective {v w : V} (hne : v ≠ w) :
    Function.Injective (restPort (L := L) v w) := by
  rintro (⟨⟨x, hx⟩, i⟩ | j | l) (⟨⟨x', hx'⟩, i'⟩ | j' | l') h <;>
    simp only [restPort, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · fin_cases j' <;> simp [edgeEnd] at h <;> grind
  · fin_cases j <;> simp [edgeEnd] at h <;> grind
  · fin_cases j <;> fin_cases j' <;> simp [edgeEnd, hne, hne.symm] at h ⊢
  · rw [h]

lemma restPort_surjective {v w : V} (p : LeggedPort V L) :
    p = .inl (v, 2) ∨ p = .inl (w, 0) ∨ ∃ x, restPort v w x = p := by
  rcases p with ⟨x, i⟩ | l
  · by_cases hv : x = v
    · subst hv
      fin_cases i
      · exact Or.inr (Or.inr ⟨.inr (.inl 0), rfl⟩)
      · exact Or.inr (Or.inr ⟨.inr (.inl 1), rfl⟩)
      · exact Or.inl rfl
    · by_cases hw : x = w
      · subst hw
        fin_cases i
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨.inr (.inl 2), rfl⟩)
        · exact Or.inr (Or.inr ⟨.inr (.inl 3), rfl⟩)
      · exact Or.inr (Or.inr ⟨.inl (⟨x, hv, hw⟩, i), rfl⟩)
  · exact Or.inr (Or.inr ⟨.inr (.inr l), rfl⟩)

omit [DecidableEq V] in
lemma restPort_ne {v w : V} (hne : v ≠ w)
    (x : LeggedPort {x : V // x ≠ v ∧ x ≠ w} (Fin 4 ⊕ L)) :
    restPort v w x ≠ .inl (v, 2) ∧ restPort v w x ≠ .inl (w, 0) := by
  rcases x with ⟨⟨x, hx⟩, i⟩ | j | l
  · simp [restPort, hx.1, hx.2]
  · fin_cases j <;> simp [restPort, edgeEnd, hne, hne.symm]
  · simp [restPort]

lemma exists_rest {v w : V} (hne : v ≠ w) (G : LeggedGraph V L)
    (he : G.mate (.inl (v, 2)) = .inl (w, 0)) :
    ∃ T : LeggedGraph {x : V // x ≠ v ∧ x ≠ w} (Fin 4 ⊕ L),
      ∀ x, restPort v w (T.mate x) = G.mate (restPort v w x) := by
  have he' : G.mate (.inl (w, 0)) = .inl (v, 2) := by rw [← he, G.mate_mate]
  have hex : ∀ x, ∃ y, restPort v w y = G.mate (restPort v w x) := by
    intro x
    rcases restPort_surjective (v := v) (w := w) (G.mate (restPort v w x)) with h | h | h
    · have := congrArg G.mate h
      rw [G.mate_mate, he] at this
      exact absurd this (restPort_ne hne x).2
    · have := congrArg G.mate h
      rw [G.mate_mate, he'] at this
      exact absurd this (restPort_ne hne x).1
    · exact h
  choose f hf using hex
  have hinv : Function.Involutive f := fun x ↦
    restPort_injective hne (by rw [hf, hf, G.mate_mate])
  exact ⟨⟨hinv.toPerm, hinv, fun x h ↦ G.mate_ne (restPort v w x)
    ((hf x).symm.trans (congrArg _ h))⟩, hf⟩

variable {R : Type} [CommRing R] [Fintype V] [Fintype L] [Fintype W]

variable (R) in
/-- Insertion at the vertex `v`, on classes. -/
noncomputable def insertCls (G : LeggedGraph V L) (v : V) :
    LeggedSpace R (Fin 3) →ₗ[R] LeggedSpace R L :=
  glueCls R (cutVertex G v)

/-- The span of the diagrams all whose legs end at vertices. -/
noncomputable def internalSpan (R : Type) [CommRing R] (L : Type) [Fintype L] :
    Submodule R (LeggedSpace R L) :=
  Submodule.span R {u | ∃ (n : ℕ) (P : LeggedGraph (Fin n) L), LegsInternal P ∧ cls R P = u}

/-- The vertices of the two descriptions of an insertion next to an edge. -/
def splitVertices {v w : V} (hne : v ≠ w) :
    {x : V // x ≠ v ∧ x ≠ w} ⊕ (W ⊕ Fin 1) ≃ {x : V // x ≠ v} ⊕ W where
  toFun
    | .inl x => .inl ⟨x.1, x.2.1⟩
    | .inr (.inl a) => .inr a
    | .inr (.inr _) => .inl ⟨w, hne.symm⟩
  invFun
    | .inl x => if h : x.1 = w then .inr (.inr 0) else .inl ⟨x.1, x.2, h⟩
    | .inr a => .inr (.inl a)
  left_inv := by
    rintro (⟨x, hx⟩ | a | z)
    · simp [hx.2]
    · rfl
    · simp [Subsingleton.elim z 0]
  right_inv := by
    rintro (⟨x, hx⟩ | a)
    · by_cases h : x = w <;> simp [h]
    · rfl

lemma insertCls_eq_glueCls {v w : V} (hne : v ≠ w) (G : LeggedGraph V L)
    (he : G.mate (.inl (v, 2)) = .inl (w, 0))
    (T : LeggedGraph {x : V // x ≠ v ∧ x ≠ w} (Fin 4 ⊕ L))
    (hT : ∀ x, restPort v w (T.mate x) = G.mate (restPort v w x))
    (u : LeggedSpace R (Fin 3)) (hu : u ∈ internalSpan R (Fin 3)) :
    insertCls R G v u = glueCls R T (bracket R u) := by
  classical
  refine LinearMap.eqOn_span (f := insertCls R G v) (g := glueCls R T ∘ₗ bracket R) ?_ hu
  rintro _ ⟨n, P, hP, rfl⟩
  rw [LinearMap.comp_apply, insertCls, glueCls_cls, bracket, LinearMap.comp_apply, attachCls_cls,
    attachValue, mapLegsCls_cls, glueCls_cls]
  set fin : Fin 3 ⊕ Fin 1 ≃ Fin 4 := finSumFinEquiv with hfin
  set A := attach P (.inr (2 : Fin 3)) with hA
  have hAn := attach_mate_neighbour P (2 : Fin 3)
  have hA' : ∀ p, (A.mapLegs fin).mate ((Equiv.refl _).sumCongr fin p) =
      (Equiv.refl _).sumCongr fin (A.mate p) := fun p ↦ map_mate _ A p
  obtain ⟨b, hb⟩ := Sum.isLeft_iff.1 (hP 2)
  have hb' : P.mate (.inl b) = .inr (2 : Fin 3) := by rw [← hb, P.mate_mate]
  have hA2 : A.mate (.inr (.inl (2 : Fin 3))) = newEnd 1 := by
    have := congrArg A.mate hAn.2.1
    rw [A.mate_mate] at this
    exact this.symm
  have hA3 : A.mate (.inr (.inr 0)) = newEnd 2 := by
    have := congrArg A.mate hAn.2.2
    rw [A.mate_mate] at this
    exact this.symm
  have hA01 : ∀ (i : Fin 3) q, i ≠ 2 → P.mate (.inr i) = .inl q →
      A.mate (.inr (.inl i)) = oldEnd (.inl q) := fun i q hi hq ↦ by
    rw [← hq]
    exact attach_mate_old P 2 (.inr i) (fun e ↦ hi (Sum.inr.inj e))
        (by rw [hq]; exact Sum.inl_ne_inr)
  have hQ : LegsInternal (A.mapLegs fin) := by
    refine LegsInternal.map ?_ (Equiv.refl _) fin
    rintro (i | z)
    · by_cases hi : i = 2
      · subst hi
        rw [hA2]
        rfl
      · obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 (hP i)
        rw [hA01 i q hi hq]
        rfl
    · rw [Subsingleton.elim z 0, hA3]
      rfl
  rw [glueValue_of_internal _ _ hP, glueValue_of_internal _ _ hQ]
  set H := glue (cutVertex G v) P hP with hH
  set Θ : LeggedPort V L → LeggedPort ({x : V // x ≠ v} ⊕ Fin n) L :=
    fun p ↦ gluedOuter P hP (cutPorts v p)
  have hΘ : ∀ p, H.mate (Θ p) = Θ (G.mate p) := fun p ↦ by
    rw [hH, glue_mate, gluedMate_outer, cutVertex, map_mate]
  set φ := (splitVertices (W := Fin n) hne).prodCongr (Equiv.refl (Fin 3))
  have hφ : ∀ x, φ.sumCongr (Equiv.refl L) (gluedOuter (A.mapLegs fin) hQ x) =
      Θ (restPort v w x) := by
    rintro (⟨⟨x, hx⟩, i⟩ | j | l)
    · simp [Θ, φ, gluedOuter, restPort, cutPorts, hx.1, splitVertices]
    · obtain ⟨j, rfl⟩ := fin.surjective j
      have hj := hA' (.inr j)
      obtain i | z := j
      · by_cases hi : i = 2
        · subst hi
          rw [hA2] at hj
          change φ.sumCongr (Equiv.refl L)
            (gluedOuter (A.mapLegs fin) hQ (.inr (.inl (fin (.inl (2 : Fin 3)))))) = _
          rw [gluedOuter_leg (V := {x : V // x ≠ v ∧ x ≠ w}) (L := L) _ hQ
            (q := ((Sum.inr 0, 1) : (Fin n ⊕ Fin 1) × Fin 3)) hj]
          simp [Θ, φ, restPort, cutPorts, edgeEnd, gluedOuter, splitVertices, hne.symm,
            show fin (Sum.inl 2) = 2 from rfl]
        · obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 (hP i)
          rw [hA01 i q hi hq] at hj
          have he : edgeEnd v w (fin (.inl i)) = (v, i) := by
            fin_cases i
            · rfl
            · rfl
            · exact absurd rfl hi
          change φ.sumCongr (Equiv.refl L)
            (gluedOuter (A.mapLegs fin) hQ (.inr (.inl (fin (.inl i))))) = _
          rw [gluedOuter_leg (V := {x : V // x ≠ v ∧ x ≠ w}) (L := L) _ hQ
            (q := ((Sum.inl q.1, q.2) : (Fin n ⊕ Fin 1) × Fin 3)) hj]
          simp [Θ, φ, restPort, cutPorts, he, gluedOuter, splitVertices, hq]
      · obtain rfl : z = 0 := Subsingleton.elim _ _
        rw [hA3] at hj
        change φ.sumCongr (Equiv.refl L)
            (gluedOuter (A.mapLegs fin) hQ (.inr (.inl (fin (.inr 0))))) = _
        rw [gluedOuter_leg (V := {x : V // x ≠ v ∧ x ≠ w}) (L := L) _ hQ
          (q := ((Sum.inr 0, 2) : (Fin n ⊕ Fin 1) × Fin 3)) hj]
        simp [Θ, φ, restPort, cutPorts, edgeEnd, gluedOuter, splitVertices, hne.symm,
          show fin (Sum.inr 0) = 3 from rfl]
    · rfl
  refine Eq.trans (congrArg (cls R) ?_)
    (cls_mapVertices (glue T (A.mapLegs fin) hQ) (splitVertices hne))
  symm
  refine eq_of_glue T _ hQ H (φ.sumCongr (Equiv.refl L)) (fun x ↦ ?_) fun q q' hqq ↦ ?_
  · rw [hφ, hφ, hΘ, hT]
  · have hAq : A.mate (.inl q) = .inl q' := by
      have := hA' (.inl q)
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, hqq] at this
      rcases hm : A.mate (.inl q) with a | a <;> rw [hm] at this <;> simp at this
      rw [this]
    obtain ⟨a | z, i⟩ := q
    · by_cases hb2 : P.mate (.inl (a, i)) = .inr (2 : Fin 3)
      · have hab : (a, i) = b := by
          have := congrArg P.mate hb2
          rw [P.mate_mate, hb] at this
          exact Sum.inl.inj this
        have h0 := hAn.1
        rw [hb, ← hab, ← hA] at h0
        have h0' : A.mate (oldEnd (.inl (a, i))) = .inl q' := hAq
        rw [h0] at h0'
        obtain rfl := Sum.inl.inj h0'
        have hv2 : gluedOuter P hP (cutPorts v (.inl (v, (2 : Fin 3)) : LeggedPort V L)) =
            .inl (.inr a, i) := by
          rw [← hab] at hb
          simp [cutPorts, gluedOuter, hb]
        have := hΘ (.inl (v, 2))
        rw [he] at this
        simp only [Θ, hv2] at this
        exact this.trans (by simp [φ, cutPorts, gluedOuter, splitVertices, hne.symm])
      · have := attach_mate_old P 2 (.inl (a, i)) Sum.inl_ne_inr hb2
        have h0' : A.mate (oldEnd (.inl (a, i))) = .inl q' := hAq
        rw [hA, this] at h0'
        rcases hm : P.mate (.inl (a, i)) with c | c <;> rw [hm] at h0'
        · obtain rfl := Sum.inl.inj h0'
          simp [φ, hH, glue_mate, gluedMate, splitVertices, hm]
        · simp [oldEnd, unionPorts] at h0'
    · obtain rfl : z = 0 := Subsingleton.elim _ _
      fin_cases i
      · have h0 : A.mate (newEnd 0) = oldEnd (.inl b) := by
          have := congrArg A.mate hAn.1
          rw [A.mate_mate, hb] at this
          exact this.symm
        have h0' : A.mate (newEnd 0) = .inl q' := hAq
        rw [h0] at h0'
        obtain rfl := Sum.inl.inj h0'
        have := hΘ (.inl (w, 0))
        rw [show G.mate (.inl (w, 0)) = .inl (v, 2) by rw [← he, G.mate_mate]] at this
        simp [Θ, cutPorts, gluedOuter, hb, hne.symm] at this
        simpa [φ, splitVertices] using this
      · have : oldEnd (.inr (2 : Fin 3)) = Sum.inl q' := hAn.2.1.symm.trans hAq
        simp [oldEnd, unionPorts] at this
      · have := hAn.2.2.symm.trans hAq
        simp at this

variable [DecidableEq W]

lemma cutVertex_rewire [Fintype U] [DecidableEq U] (σ : V ≃ U) (r : V → Fin 3) (G : LeggedGraph V L)
    (x : V) (u : LeggedSpace R (Fin 3)) (hu : IsAntisymmetric u) :
    insertCls R (G.rewire (rotateVertices σ r)) (σ x) u = insertCls R G x u := by
  classical
  set r' : {y : V // y ≠ x} → Fin 3 := fun y ↦ r y.1
  set σ' : {y : V // y ≠ x} ≃ {y : U // y ≠ σ x} :=
    σ.subtypeEquiv fun y ↦ by simp
  set τ : Equiv.Perm (Fin 3) := Equiv.addRight (r x)
  have hcut : cutVertex (G.rewire (rotateVertices σ r)) (σ x) =
      (cutVertex G x).map ((rotateVertices σ' r').sumCongr (τ.sumCongr (Equiv.refl L))) := by
    rw [cutVertex, cutVertex, rewire, map_map, map_map]
    congr 1
    refine Equiv.ext fun p ↦ ?_
    rcases p with ⟨y, i⟩ | l
    · by_cases hy : y = x
      · subst hy
        simp [cutPorts, τ, Equiv.addRight]
      · simp [cutPorts, hy, σ', r']
    · rfl
  have hins : insertCls R (G.rewire (rotateVertices σ r)) (σ x) (mapLegsCls R τ u) =
      insertCls R G x u := by
    refine LinearMap.congr_fun
      (f := insertCls R (G.rewire (rotateVertices σ r)) (σ x) ∘ₗ mapLegsCls R τ)
      (g := insertCls R G x) (hom_ext fun n P ↦ ?_) u
    rw [LinearMap.comp_apply, mapLegsCls_cls, insertCls, insertCls, glueCls_cls, glueCls_cls, hcut]
    by_cases hP : LegsInternal P
    · have hP' : LegsInternal (P.mapLegs τ) := hP.map (Equiv.refl _) τ
      rw [glueValue_of_internal _ _ hP', glueValue_of_internal _ _ hP]
      refine (congrArg (cls R) (glue_map (cutVertex G x) P hP (rotateVertices σ' r')
        (Equiv.refl _) τ (Equiv.refl L))).trans ?_
      refine Eq.trans ?_ (cls_rotateVertices (glue (cutVertex G x) P hP)
        (σ'.sumCongr (Equiv.refl (Fin n))) (Sum.elim r' fun _ ↦ 0))
      rw [rewire]
      congr 2
      congr 1
      refine Equiv.ext fun ⟨y, i⟩ ↦ ?_
      rcases y with y | y <;> simp
    · rw [glueValue_of_not_internal _ _ hP, glueValue_of_not_internal _ (P.mapLegs τ)
        (mt (legsInternal_map_iff P (Equiv.refl _) τ).1 hP)]
  rw [hu τ, sign_addRight] at hins
  simpa using hins

/-- An antisymmetric combination inserted at either end of an edge gives the same class. -/
theorem insertCls_adjacent [Invertible (2 : R)] {v w : V} (hne : v ≠ w) (G : LeggedGraph V L)
    (he : G.mate (.inl (v, 2)) = .inl (w, 0)) (u : LeggedSpace R (Fin 3))
    (hu : u ∈ internalSpan R (Fin 3)) (ha : IsAntisymmetric u) :
    insertCls R G v u = insertCls R G w u := by
  obtain ⟨T, hT⟩ := exists_rest hne G he
  set r : V → Fin 3 := fun x ↦ if x = v then 1 else if x = w then 2 else 0
  set σ : V ≃ V := Equiv.swap v w
  set ex := rotateVertices σ r
  have hex : ∀ j, ex (edgeEnd v w j) = edgeEnd v w (exchangeLegs j) := by
    intro j
    fin_cases j <;>
      simp [ex, σ, r, edgeEnd, exchangeLegs, hne.symm, Equiv.swap_apply_def]
  have h20 : ex (v, 2) = (w, 0) := by simp [ex, σ, r]
  have h02 : ex (w, 0) = (v, 2) := by simp [ex, σ, r, hne.symm]
  have he' : (G.rewire ex).mate (.inl (v, 2)) = .inl (w, 0) := by
    have := map_mate (ex.sumCongr (Equiv.refl L)) G (.inl (w, 0))
    rw [show G.mate (.inl (w, 0)) = .inl (v, 2) by rw [← he, G.mate_mate]] at this
    simpa [rewire, h20, h02] using this
  set g := (Equiv.refl ({x : V // x ≠ v ∧ x ≠ w} × Fin 3)).sumCongr
    (exchangeLegs.sumCongr (Equiv.refl L))
  have hport : ∀ x, restPort v w (g x) =
      ex.sumCongr (Equiv.refl L) (restPort v w x) := by
    rintro (⟨⟨x, hx⟩, i⟩ | j | l)
    · simp [g, restPort, ex, σ, r, hx.1, hx.2, Equiv.swap_apply_of_ne_of_ne]
    · simp [g, restPort, hex]
    · rfl
  have hT' : ∀ x, restPort v w ((T.map g).mate x) = (G.rewire ex).mate (restPort v w x) := by
    intro x
    obtain ⟨x, rfl⟩ := g.surjective x
    rw [map_mate, hport, hT, hport, rewire, map_mate]
  have hw := cutVertex_rewire σ r G w u ha
  rw [Equiv.swap_apply_right] at hw
  rw [← hw, insertCls_eq_glueCls hne G he T hT u hu,
    insertCls_eq_glueCls hne (G.rewire ex) he' (T.map g) hT' u hu]
  -- gluing the exchanged bracket
  have hperm : glueCls R (T.map g) ∘ₗ mapLegsCls R exchangeLegs = glueCls R T := by
    refine hom_ext fun n P ↦ ?_
    rw [LinearMap.comp_apply, mapLegsCls_cls, glueCls_cls, glueCls_cls]
    by_cases hP : LegsInternal P
    · rw [glueValue_of_internal _ (P.mapLegs exchangeLegs) (hP.map (Equiv.refl _) exchangeLegs),
        glueValue_of_internal _ _ hP]
      refine (congrArg (cls R) (glue_map T P hP (Equiv.refl _) (Equiv.refl _) exchangeLegs
        (Equiv.refl L))).trans ?_
      congr 1
      refine Eq.trans ?_ (map_refl (glue T P hP))
      congr 1
      refine Equiv.ext fun p ↦ ?_
      rcases p with ⟨y | y, i⟩ | l <;> rfl
    · rw [glueValue_of_not_internal _ _ hP,
        glueValue_of_not_internal _ (P.mapLegs exchangeLegs)
          (mt (legsInternal_map_iff P (Equiv.refl _) exchangeLegs).1 hP)]
  conv_rhs => rw [← mapLegsCls_exchangeLegs u ha]
  rw [← LinearMap.comp_apply (glueCls R (T.map g)), hperm]

end Rest

end Canon.FiniteType.LeggedGraph
