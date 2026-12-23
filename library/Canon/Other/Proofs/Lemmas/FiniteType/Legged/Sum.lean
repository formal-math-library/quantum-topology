import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Slide

/-!
# Connected sums with closed trivalent graphs

Joining a closed graph into an edge gives, modulo AS and IHX, the same result at all edges at one
vertex and for both ways of joining. This is the Kirchhoff law for two legs.
-/

namespace Canon.FiniteType.LeggedGraph

variable {V V' W W' L : Type}

/-- The other end of the edge at an end of a closed graph. -/
def closedMate (G : LeggedGraph W Empty) (p : W × Fin 3) : W × Fin 3 :=
  (G.mate (.inl p)).elim id fun x ↦ x.elim

lemma mate_inl_closed (G : LeggedGraph W Empty) (p : W × Fin 3) :
    G.mate (.inl p) = .inl (closedMate G p) := by
  unfold closedMate
  rcases G.mate (.inl p) with q | x
  · rfl
  · exact x.elim

@[simp]
lemma closedMate_closedMate (G : LeggedGraph W Empty) (p : W × Fin 3) :
    closedMate G (closedMate G p) = p := by
  have h := G.mate_mate (.inl p)
  rwa [mate_inl_closed, mate_inl_closed, Sum.inl.injEq] at h

lemma closedMate_ne (G : LeggedGraph W Empty) (p : W × Fin 3) : closedMate G p ≠ p := fun h ↦
  G.mate_ne (.inl p) (by rw [mate_inl_closed, h])

/-- An end of the first summand. -/
def leftEnd : LeggedPort V L → LeggedPort (V ⊕ W) L
  | .inl (v, i) => .inl (.inl v, i)
  | .inr l => .inr l

/-- An end of the second summand. -/
def rightEnd (p : W × Fin 3) : LeggedPort (V ⊕ W) L :=
  .inl (.inr p.1, p.2)

lemma leftEnd_injective : Function.Injective (leftEnd : LeggedPort V L → LeggedPort (V ⊕ W) L) := by
  rintro (⟨v, i⟩ | l) (⟨v', i'⟩ | l') h <;> simp_all [leftEnd]

lemma rightEnd_injective :
    Function.Injective (rightEnd : W × Fin 3 → LeggedPort (V ⊕ W) L) := by
  rintro ⟨w, i⟩ ⟨w', i'⟩ h
  simpa [rightEnd] using h

lemma leftEnd_ne_rightEnd (p : LeggedPort V L) (q : W × Fin 3) :
    leftEnd p ≠ (rightEnd q : LeggedPort (V ⊕ W) L) := by
  rcases p with ⟨v, i⟩ | l <;> simp [leftEnd, rightEnd]

/-- Disjoint union with a closed graph. -/
def addClosed (G₁ : LeggedGraph V L) (G₂ : LeggedGraph W Empty) : LeggedGraph (V ⊕ W) L :=
  (G₁.union G₂).mapLegs (Equiv.sumEmpty L Empty)

lemma addClosed_mate_left (G₁ : LeggedGraph V L) (G₂ : LeggedGraph W Empty)
    (p : LeggedPort V L) : (addClosed G₁ G₂).mate (leftEnd p) = leftEnd (G₁.mate p) := by
  have h : ∀ p : LeggedPort V L, (Equiv.refl _).sumCongr (Equiv.sumEmpty L Empty)
      (unionPorts (W := W) (M := Empty) (.inl p)) = leftEnd p := by
    rintro (⟨v, i⟩ | l) <;> rfl
  rw [addClosed, mapLegs, ← h, ← h, map_mate, union_mate_inl]

lemma addClosed_mate_right (G₁ : LeggedGraph V L) (G₂ : LeggedGraph W Empty) (q : W × Fin 3) :
    (addClosed G₁ G₂).mate (rightEnd q) = rightEnd (closedMate G₂ q) := by
  have h : ∀ q : W × Fin 3, (Equiv.refl _).sumCongr (Equiv.sumEmpty L Empty)
      (unionPorts (V := V) (L := L) (M := Empty) (.inr (.inl q))) = rightEnd q := fun _ ↦ rfl
  rw [addClosed, mapLegs, ← h, ← h, map_mate, union_mate_inr, mate_inl_closed]

section ConnectSum

variable [DecidableEq V] [DecidableEq W] [DecidableEq L]

/-- The connected sum: the edge at `a` and the edge at `b` are cut, `a` is joined to `b` and the
other two ends to each other. -/
def connectSum (G₁ : LeggedGraph V L) (a : LeggedPort V L) (G₂ : LeggedGraph W Empty)
    (b : W × Fin 3) : LeggedGraph (V ⊕ W) L :=
  (addClosed G₁ G₂).map (Equiv.swap (leftEnd (G₁.mate a)) (rightEnd b))

variable (G₁ : LeggedGraph V L) (a : LeggedPort V L) (G₂ : LeggedGraph W Empty) (b : W × Fin 3)

lemma connectSum_mate_left (p : LeggedPort V L) (hp : p ≠ a) (hp' : p ≠ G₁.mate a) :
    (connectSum G₁ a G₂ b).mate (leftEnd p) = leftEnd (G₁.mate p) := by
  have h : G₁.mate p ≠ G₁.mate a := G₁.mate.injective.ne hp
  rw [connectSum, map_mate_apply, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne (leftEnd_injective.ne hp') (leftEnd_ne_rightEnd _ _),
    addClosed_mate_left,
    Equiv.swap_apply_of_ne_of_ne (leftEnd_injective.ne h) (leftEnd_ne_rightEnd _ _)]

lemma connectSum_mate_right (q : W × Fin 3) (hq : q ≠ b) (hq' : q ≠ closedMate G₂ b) :
    (connectSum G₁ a G₂ b).mate (rightEnd q) = rightEnd (closedMate G₂ q) := by
  have h : closedMate G₂ q ≠ b := fun h ↦ hq' (by rw [← h, closedMate_closedMate])
  rw [connectSum, map_mate_apply, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne (leftEnd_ne_rightEnd _ _).symm (rightEnd_injective.ne hq),
    addClosed_mate_right,
    Equiv.swap_apply_of_ne_of_ne (leftEnd_ne_rightEnd _ _).symm (rightEnd_injective.ne h)]

lemma connectSum_mate_a : (connectSum G₁ a G₂ b).mate (leftEnd a) = rightEnd b := by
  rw [connectSum, map_mate_apply, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne (leftEnd_injective.ne (G₁.mate_ne a).symm)
      (leftEnd_ne_rightEnd _ _), addClosed_mate_left, Equiv.swap_apply_left]

lemma connectSum_mate_other :
    (connectSum G₁ a G₂ b).mate (leftEnd (G₁.mate a)) = rightEnd (closedMate G₂ b) := by
  rw [connectSum, map_mate_apply, Equiv.symm_swap, Equiv.swap_apply_left, addClosed_mate_right,
    Equiv.swap_apply_of_ne_of_ne (leftEnd_ne_rightEnd _ _).symm
      (rightEnd_injective.ne (closedMate_ne G₂ b))]

lemma connectSum_mate_b : (connectSum G₁ a G₂ b).mate (rightEnd b) = leftEnd a := by
  rw [← connectSum_mate_a G₁ a G₂ b, (connectSum G₁ a G₂ b).mate_mate]

lemma connectSum_mate_other' :
    (connectSum G₁ a G₂ b).mate (rightEnd (closedMate G₂ b)) = leftEnd (G₁.mate a) := by
  rw [← connectSum_mate_other G₁ a G₂ b, (connectSum G₁ a G₂ b).mate_mate]

/-- Transport of a connected sum along bijections of the ends. -/
lemma connectSum_rewire [DecidableEq V'] [DecidableEq W'] (e₁ : V × Fin 3 ≃ V' × Fin 3)
    (e₂ : W × Fin 3 ≃ W' × Fin 3) :
    connectSum (G₁.rewire e₁) (e₁.sumCongr (Equiv.refl L) a) (G₂.rewire e₂) (e₂ b) =
      (connectSum G₁ a G₂ b).rewire (sumPorts e₁ e₂) := by
  set g := (sumPorts e₁ e₂).sumCongr (Equiv.refl L)
  have hl : ∀ p, g (leftEnd p) = leftEnd (e₁.sumCongr (Equiv.refl L) p) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have hr : ∀ q, g (rightEnd q) = rightEnd (e₂ q) := fun _ ↦ rfl
  have hadd : addClosed (G₁.rewire e₁) (G₂.rewire e₂) = (addClosed G₁ G₂).map g := by
    refine eq_of_mate fun p ↦ ?_
    obtain ⟨p, rfl⟩ := g.surjective p
    rw [map_mate]
    rcases p with ⟨v | w, i⟩ | l
    · change (addClosed (G₁.rewire e₁) (G₂.rewire e₂)).mate (g (leftEnd (.inl (v, i)))) =
        g ((addClosed G₁ G₂).mate (leftEnd (.inl (v, i))))
      rw [hl, addClosed_mate_left, addClosed_mate_left, hl, rewire, map_mate]
    · change (addClosed (G₁.rewire e₁) (G₂.rewire e₂)).mate (g (rightEnd (w, i))) =
        g ((addClosed G₁ G₂).mate (rightEnd (w, i)))
      rw [hr, addClosed_mate_right, addClosed_mate_right, hr]
      congr 1
      have := map_mate (e₂.sumCongr (Equiv.refl Empty)) G₂ (.inl (w, i))
      rw [mate_inl_closed G₂] at this
      exact Sum.inl_injective ((mate_inl_closed _ _).symm.trans this)
    · change (addClosed (G₁.rewire e₁) (G₂.rewire e₂)).mate (g (leftEnd (.inr l))) =
        g ((addClosed G₁ G₂).mate (leftEnd (.inr l)))
      rw [hl, addClosed_mate_left, addClosed_mate_left, hl, rewire, map_mate]
  rw [connectSum, connectSum, hadd, rewire, rewire, map_map, map_map]
  congr 1
  refine Equiv.ext fun p ↦ ?_
  simp only [Equiv.trans_apply]
  rw [map_mate, ← hl, ← hr]
  exact g.injective.swap_apply _ _ p

end ConnectSum

section Slide

variable [DecidableEq V] [DecidableEq W] [DecidableEq L]

/-- A strut. -/
def strut : LeggedGraph Empty (Fin 2) where
  mate := Equiv.swap (.inr 0) (.inr 1)
  mate_mate := by decide
  mate_ne := by decide

/-- A closed graph cut at the edge of `b`: the leg `1` leads to `b`, the leg `0` to its mate. -/
def cutEdge (G : LeggedGraph W Empty) (b : W × Fin 3) : LeggedGraph W (Fin 2) :=
  ((G.union strut).map (Equiv.swap (unionPorts (.inl (.inl (closedMate G b))))
    (unionPorts (.inr (.inr 1))))).map
    (((Equiv.sumEmpty W Empty).prodCongr (Equiv.refl (Fin 3))).sumCongr
      (Equiv.emptySum Empty (Fin 2)))

omit [DecidableEq V] [DecidableEq L] in
lemma cutEdge_mate (G : LeggedGraph W Empty) (b : W × Fin 3) :
    (cutEdge G b).mate (.inl b) = .inr 1 ∧
      (cutEdge G b).mate (.inl (closedMate G b)) = .inr 0 ∧
      ∀ q, q ≠ b → q ≠ closedMate G b →
        (cutEdge G b).mate (.inl q) = .inl (closedMate G q) := by
  set e := ((Equiv.sumEmpty W Empty).prodCongr (Equiv.refl (Fin 3))).sumCongr
    (Equiv.emptySum Empty (Fin 2))
  have hw : ∀ q : W × Fin 3,
      e (unionPorts (W := Empty) (M := Fin 2) (.inl (.inl q : LeggedPort W Empty))) = .inl q :=
    fun _ ↦ rfl
  have hj : ∀ j : Fin 2, e (unionPorts (V := W) (L := Empty) (.inr (.inr j : LeggedPort Empty _))) =
      .inr j := fun _ ↦ rfl
  have hinj : Function.Injective fun q : W × Fin 3 ↦
      unionPorts (W := Empty) (M := Fin 2) (.inl (.inl q : LeggedPort W Empty)) :=
    fun a b h ↦ Sum.inl_injective (Sum.inl_injective (unionPorts.injective h))
  have hne : ∀ (q : W × Fin 3) (j : Fin 2),
      unionPorts (W := Empty) (M := Fin 2) (.inl (.inl q : LeggedPort W Empty)) ≠
        unionPorts (.inr (.inr j)) := fun q j h ↦ Sum.inl_ne_inr (unionPorts.injective h)
  have hu : ∀ q : W × Fin 3, (G.union strut).mate (unionPorts (.inl (.inl q))) =
      unionPorts (.inl (.inl (closedMate G q))) := fun q ↦ by
    rw [union_mate_inl, mate_inl_closed]
  have hs : (G.union strut).mate (unionPorts (.inr (.inr 1))) = unionPorts (.inr (.inr 0)) :=
    (union_mate_inr G strut _).trans (by rfl)
  refine ⟨?_, ?_, fun q hq hq' ↦ ?_⟩ <;> rw [cutEdge, ← hw, map_mate, map_mate_apply,
    Equiv.symm_swap]
  · rw [Equiv.swap_apply_of_ne_of_ne (hinj.ne (closedMate_ne G b).symm) (hne _ _), hu,
      Equiv.swap_apply_left, hj]
  · rw [Equiv.swap_apply_left, hs,
      Equiv.swap_apply_of_ne_of_ne (hne _ _).symm (unionPorts.injective.ne (by simp)), hj]
  · have h : closedMate G q ≠ closedMate G b := fun h ↦ hq (by
      simpa using congrArg (closedMate G) h)
    rw [Equiv.swap_apply_of_ne_of_ne (hinj.ne hq') (hne _ _), hu,
      Equiv.swap_apply_of_ne_of_ne (hinj.ne h) (hne _ _), hw]

omit [DecidableEq V] [DecidableEq L] in
lemma cutEdge_mate_leg (G : LeggedGraph W Empty) (b : W × Fin 3) (j : Fin 2) :
    (cutEdge G b).mate (.inr j) = .inl (if j = 1 then b else closedMate G b) := by
  obtain ⟨h1, h0, -⟩ := cutEdge_mate G b
  fin_cases j
  · rw [show (.inr (⟨0, by omega⟩ : Fin 2) : LeggedPort W (Fin 2)) = .inr 0 from rfl, ← h0,
      (cutEdge G b).mate_mate]
    rfl
  · rw [show (.inr (⟨1, by omega⟩ : Fin 2) : LeggedPort W (Fin 2)) = .inr 1 from rfl, ← h1,
      (cutEdge G b).mate_mate]
    rfl

/-- The vertices of the two descriptions of a connected sum at the edges of a vertex `v`. -/
def sumSplit (v : V) : {x : V // x ≠ v} ⊕ (W ⊕ Fin 1) ≃ V ⊕ W where
  toFun
    | .inl x => .inl x.1
    | .inr (.inl w) => .inr w
    | .inr (.inr _) => .inl v
  invFun
    | .inl x => if h : x = v then .inr (.inr 0) else .inl ⟨x, h⟩
    | .inr w => .inr (.inl w)
  left_inv := by
    rintro (⟨x, hx⟩ | w | z)
    · simp [hx]
    · rfl
    · simp [Subsingleton.elim z 0]
  right_inv := by
    rintro (x | w)
    · by_cases h : x = v <;> simp [h]
    · rfl

/-- The place of a leg of the cut graph among the three ends of a vertex. -/
def slot (j : Fin 2) : Fin 3 :=
  Fin.castSucc j

variable {R : Type} [CommRing R] [Fintype V] [Fintype W] [Fintype L]

lemma fin2_eq {i j k : Fin 2} (hk : k ≠ j) (hi : i ≠ j) : i = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hk hi ⊢

lemma glue_attach_cutEdge (G₁ : LeggedGraph V L) (v : V) (G₂ : LeggedGraph W Empty)
    (b : W × Fin 3) (j k : Fin 2) (hjk : k ≠ j) :
    glueCls R (cutVertex G₁ v) (mapLegsCls R (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3)
        (attachCls R j (cls R (cutEdge G₂ b)))) =
      ((Equiv.Perm.sign (if j = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 0 1) : ℤ) : R) •
        cls R (connectSum G₁ (.inl (v, slot k)) G₂ (if j = 1 then b else closedMate G₂ b)) := by
  set fin : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv
  set P := cutEdge G₂ b
  set A := attach P (.inr j) with hA
  set τ : Equiv.Perm (Fin 3) := if j = 1 then 1 else Equiv.swap 0 1 with hτdef
  set qj : W × Fin 3 := if j = 1 then b else closedMate G₂ b with hqj
  set H := connectSum G₁ (.inl (v, slot k)) G₂ qj
  have hj : P.mate (.inr j) = .inl qj := cutEdge_mate_leg G₂ b j
  have hk : P.mate (.inr k) = .inl (closedMate G₂ qj) := by
    rw [cutEdge_mate_leg, hqj]
    fin_cases j <;> fin_cases k <;> simp at hjk ⊢
  have hτ : τ 0 = slot k ∧ τ 1 = slot j ∧ τ 2 = 2 := by
    rw [hτdef]
    fin_cases j <;> fin_cases k <;> simp +decide at hjk ⊢
  rw [attachCls_cls, attachValue, mapLegsCls_cls, glueCls_cls]
  have hAn := attach_mate_neighbour P j
  have hold : ∀ p, p ≠ .inr j → P.mate p ≠ .inr j → A.mate (oldEnd p) = oldEnd (P.mate p) :=
    fun p h h' ↦ attach_mate_old P j p h h'
  have hA' : ∀ p, (A.mapLegs fin).mate ((Equiv.refl _).sumCongr fin p) =
      (Equiv.refl _).sumCongr fin (A.mate p) := fun p ↦ map_mate _ A p
  have hAj : A.mate (oldEnd (.inr j)) = newEnd 1 := by
    rw [← hAn.2.1, A.mate_mate]
  have hA2 : A.mate (.inr (.inr 0)) = newEnd 2 := by
    rw [← hAn.2.2, A.mate_mate]
  have hA0 : A.mate (newEnd 0) = oldEnd (.inl qj) := by
    rw [← hAn.1, A.mate_mate, hj]
  have hAk : A.mate (oldEnd (.inr k)) = oldEnd (.inl (closedMate G₂ qj)) := by
    rw [hold (.inr k) (fun e ↦ hjk (Sum.inr.inj e)) (by rw [hk]; exact Sum.inl_ne_inr), hk]
  have hQ : LegsInternal (A.mapLegs fin) := by
    refine LegsInternal.map ?_ (Equiv.refl _) fin
    rintro (i | z)
    · change (A.mate (oldEnd (.inr i))).isLeft
      by_cases hi : i = j
      · rw [hi, hAj]; rfl
      · obtain rfl : i = k := fin2_eq hjk hi
        rw [hAk]; rfl
    · rw [Subsingleton.elim z 0, hA2]; rfl
  rw [glueValue_of_internal _ _ hQ]
  have hfin : fin (.inl j) = slot j ∧ fin (.inl k) = slot k ∧ fin (.inr 0) = 2 := ⟨rfl, rfl, rfl⟩
  set φ := ((sumSplit (W := W) v).prodCongr (Equiv.refl (Fin 3))).trans (atVertex (Sum.inl v) τ)
  have hmain : (glue (cutVertex G₁ v) (A.mapLegs fin) hQ).map (φ.sumCongr (Equiv.refl L)) = H := by
    have hφv : ∀ i, φ.sumCongr (Equiv.refl L)
        (.inl (.inr (.inr (0 : Fin 1)), i) : LeggedPort ({x : V // x ≠ v} ⊕ (W ⊕ Fin 1)) L) =
          leftEnd (.inl (v, τ i)) := fun i ↦ by simp [φ, sumSplit, atVertex, leftEnd]
    have hφw : ∀ q : W × Fin 3, φ.sumCongr (Equiv.refl L)
        (.inl (.inr (.inl q.1), q.2) : LeggedPort ({x : V // x ≠ v} ⊕ (W ⊕ Fin 1)) L) =
          rightEnd q := fun q ↦ by simp [φ, sumSplit, atVertex, rightEnd]
    have houter : ∀ p, φ.sumCongr (Equiv.refl L) (gluedOuter (A.mapLegs fin) hQ (cutPorts v p)) =
        if p = .inl (v, slot k) then rightEnd (closedMate G₂ qj) else leftEnd p := by
      rintro (⟨x, i⟩ | l)
      · by_cases hx : x = v
        · subst hx
          rw [show cutPorts x (.inl (x, i) : LeggedPort V L) = .inr (.inl i) by simp [cutPorts]]
          obtain ⟨z, rfl⟩ := fin.surjective i
          have hz := hA' (.inr z)
          rcases z with z | z
          · by_cases hzj : z = j
            · subst hzj
              rw [show A.mate (.inr (.inl z)) = newEnd 1 from hAj] at hz
              have hne : slot z ≠ slot k := (Fin.castSucc_injective _).ne hjk.symm
              rw [gluedOuter_leg _ _ (q := ((Sum.inr 0, 1) : (W ⊕ Fin 1) × Fin 3)) hz, hφv,
                hfin.1, if_neg (by simp [hne]), hτ.2.1]
            · obtain rfl : z = k := fin2_eq hjk hzj
              rw [show A.mate (.inr (.inl z)) = oldEnd (.inl (closedMate G₂ qj)) from hAk] at hz
              rw [gluedOuter_leg _ _ (q := ((Sum.inl (closedMate G₂ qj).1, (closedMate G₂ qj).2) :
                (W ⊕ Fin 1) × Fin 3)) hz, hφw, hfin.2.1, if_pos rfl]
          · obtain rfl : z = 0 := Subsingleton.elim _ _
            rw [hA2] at hz
            have hne : (2 : Fin 3) ≠ slot k := (Fin.castSucc_lt_last k).ne'
            rw [gluedOuter_leg _ _ (q := ((Sum.inr 0, 2) : (W ⊕ Fin 1) × Fin 3)) hz, hφv,
              hfin.2.2, if_neg (by simp [hne]), hτ.2.2]
        · simp [φ, cutPorts, gluedOuter, hx, sumSplit, atVertex, leftEnd]
      · simp [cutPorts, gluedOuter, leftEnd]
    refine eq_of_glue _ _ _ H (φ.sumCongr (Equiv.refl L)) (fun y ↦ ?_) fun q q' hq ↦ ?_
    · obtain ⟨p, rfl⟩ := (cutPorts v).surjective y
      rw [cutVertex, map_mate, houter, houter]
      by_cases h : p = .inl (v, slot k)
      · subst h
        rw [if_pos rfl, if_neg (G₁.mate_ne _), connectSum_mate_other']
      · rw [if_neg h]
        by_cases h' : G₁.mate p = .inl (v, slot k)
        · rw [if_pos h', show p = G₁.mate (.inl (v, slot k)) by rw [← h', G₁.mate_mate]]
          exact connectSum_mate_other _ _ _ _
        · rw [if_neg h']
          exact connectSum_mate_left _ _ _ _ p h (fun e ↦ h' (by rw [e, G₁.mate_mate]))
    · have hq' : A.mate (.inl q) = .inl q' := by
        have := hA' (.inl q)
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply] at this
        rw [hq] at this
        rcases hm : A.mate (.inl q) with a | a <;> rw [hm] at this <;> simp at this
        rw [this]
      rcases q with ⟨w | z, i⟩
      · by_cases hwj : (w, i) = qj
        · have : A.mate (oldEnd (.inl (w, i))) = newEnd 0 := by
            rw [hwj, ← hA0, A.mate_mate]
          obtain rfl := Sum.inl.inj (hq'.symm.trans this)
          rw [hφw (w, i), hφv, hτ.1, hwj]
          exact connectSum_mate_b _ _ _ _
        · have hne : P.mate (.inl (w, i)) ≠ .inr j := fun h ↦ by
            have := congrArg P.mate h
            rw [P.mate_mate, hj] at this
            exact hwj (Sum.inl.inj this)
          have h1 := hold (.inl (w, i)) Sum.inl_ne_inr hne
          rw [show A.mate (oldEnd (.inl (w, i))) = .inl q' from hq'] at h1
          rcases hm : P.mate (.inl (w, i)) with c | c <;> rw [hm] at h1
          · obtain rfl := Sum.inl.inj h1
            have hwk : (w, i) ≠ closedMate G₂ qj := fun h ↦ by
              rw [h, ← hk, P.mate_mate] at hm
              exact Sum.inr_ne_inl hm
            rw [hφw (w, i), connectSum_mate_right _ _ _ _ _ hwj hwk]
            have h3 : (w, i) ≠ b ∧ (w, i) ≠ closedMate G₂ b := by
              rw [hqj] at hwj hwk
              split_ifs at hwj hwk
              · exact ⟨hwj, hwk⟩
              · exact ⟨by simpa using hwk, hwj⟩
            obtain rfl : c = closedMate G₂ (w, i) :=
              Sum.inl.inj (hm.symm.trans ((cutEdge_mate G₂ b).2.2 (w, i) h3.1 h3.2))
            exact (hφw _).symm
          · exact (Sum.inl_ne_inr (h1.trans rfl)).elim
      · obtain rfl : z = 0 := Subsingleton.elim _ _
        fin_cases i
        · obtain rfl := Sum.inl.inj (hq'.symm.trans hA0)
          rw [hφv]
          refine Eq.trans ?_ (hφw qj).symm
          change H.mate (leftEnd (.inl (v, τ 0))) = _
          rw [hτ.1]
          exact connectSum_mate_a _ _ _ _
        · exact (Sum.inl_ne_inr (hq'.symm.trans hAn.2.1)).elim
        · exact (Sum.inl_ne_inr (hq'.symm.trans hAn.2.2)).elim
  rw [← hmain, show φ.sumCongr (Equiv.refl L) = (((sumSplit (W := W) v).prodCongr
    (Equiv.refl (Fin 3))).sumCongr (Equiv.refl L)).trans
      ((atVertex (Sum.inl v) τ).sumCongr (Equiv.refl L)) by ext (p | p) <;> rfl, ← map_map]
  refine Eq.trans ?_ (congrArg _ (cls_atVertex _ _ _).symm)
  rw [smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one,
    one_smul]
  exact (cls_mapVertices _ _).symm

end Slide

section Symmetry

variable [DecidableEq V] [DecidableEq W] [DecidableEq L]

/-- Joining the other end of each edge gives the same pairing. -/
lemma connectSum_mate (G₁ : LeggedGraph V L) (a : LeggedPort V L) (G₂ : LeggedGraph W Empty)
    (b : W × Fin 3) :
    connectSum G₁ (G₁.mate a) G₂ (closedMate G₂ b) = connectSum G₁ a G₂ b := by
  refine eq_of_mate fun p ↦ ?_
  have hl : ∀ q, (connectSum G₁ (G₁.mate a) G₂ (closedMate G₂ b)).mate (leftEnd q) =
      (connectSum G₁ a G₂ b).mate (leftEnd q) := fun q ↦ by
    by_cases h : q = a
    · subst h
      have := connectSum_mate_other G₁ (G₁.mate q) G₂ (closedMate G₂ b)
      rw [closedMate_closedMate, G₁.mate_mate] at this
      rw [connectSum_mate_a, this]
    · by_cases h' : q = G₁.mate a
      · rw [h', connectSum_mate_a, connectSum_mate_other]
      · rw [connectSum_mate_left _ _ _ _ q h' (by rwa [G₁.mate_mate]),
          connectSum_mate_left _ _ _ _ q h h']
  have hr : ∀ q, (connectSum G₁ (G₁.mate a) G₂ (closedMate G₂ b)).mate (rightEnd q) =
      (connectSum G₁ a G₂ b).mate (rightEnd q) := fun q ↦ by
    by_cases h : q = b
    · subst h
      have := connectSum_mate_other' G₁ (G₁.mate a) G₂ (closedMate G₂ q)
      rw [closedMate_closedMate, G₁.mate_mate] at this
      rw [connectSum_mate_b, this]
    · by_cases h' : q = closedMate G₂ b
      · rw [h', connectSum_mate_b, connectSum_mate_other']
      · rw [connectSum_mate_right _ _ _ _ q h' (by rwa [closedMate_closedMate]),
          connectSum_mate_right _ _ _ _ q h h']
  rcases p with ⟨v | w, i⟩ | l
  · exact hl (.inl (v, i))
  · exact hr (w, i)
  · exact hl (.inr l)

/-- The connected sum of two closed graphs does not see their order. -/
lemma connectSum_comm (G₁ : LeggedGraph V Empty) (a : V × Fin 3) (G₂ : LeggedGraph W Empty)
    (b : W × Fin 3) :
    (connectSum G₂ (.inl b) G₁ a).mapVertices (Equiv.sumComm W V) =
      connectSum G₁ (.inl a) G₂ b := by
  set H := connectSum G₁ (.inl a) G₂ b
  set H' := connectSum G₂ (.inl b) G₁ a
  set g := ((Equiv.sumComm W V).prodCongr (Equiv.refl (Fin 3))).sumCongr (Equiv.refl Empty)
  have ha : G₁.mate (.inl a) = .inl (closedMate G₁ a) := mate_inl_closed G₁ a
  have hb : G₂.mate (.inl b) = .inl (closedMate G₂ b) := mate_inl_closed G₂ b
  have gl : ∀ q : W × Fin 3, g (leftEnd (.inl q)) = rightEnd q := fun q ↦ rfl
  have gr : ∀ q : V × Fin 3, g (rightEnd q) = leftEnd (.inl q) := fun q ↦ rfl
  refine eq_of_mate fun p ↦ ?_
  obtain ⟨p, rfl⟩ := g.surjective p
  rw [mapVertices, rewire, map_mate]
  rcases p with ⟨w | v, i⟩ | l
  · change g (H'.mate (leftEnd (.inl (w, i)))) = H.mate (g (leftEnd (.inl (w, i))))
    rw [gl]
    generalize (w, i) = q
    by_cases h : q = b
    · rw [h, connectSum_mate_a, gr, connectSum_mate_b]
    · by_cases h' : q = closedMate G₂ b
      · rw [h', ← hb, connectSum_mate_other, gr, connectSum_mate_other', ha]
      · rw [connectSum_mate_left _ _ _ _ _ (by simpa using h) (by rw [hb]; simpa using h'),
          mate_inl_closed, gl, connectSum_mate_right _ _ _ _ _ h h']
  · change g (H'.mate (rightEnd (v, i))) = H.mate (g (rightEnd (v, i)))
    rw [gr]
    generalize (v, i) = q
    by_cases h : q = a
    · rw [h, connectSum_mate_b, gl, connectSum_mate_a]
    · by_cases h' : q = closedMate G₁ a
      · rw [h', connectSum_mate_other', ← ha, connectSum_mate_other, hb, gl]
      · rw [connectSum_mate_right _ _ _ _ _ h h', gr,
          connectSum_mate_left _ _ _ _ _ (by simpa using h) (by rw [ha]; simpa using h'),
          mate_inl_closed]
  · exact l.elim

variable {R : Type} [CommRing R] [Fintype V] [Fintype W] [Fintype L]

/-- The connected sums at two edges at a vertex agree. -/
lemma cls_connectSum_slide (G₁ : LeggedGraph V L) (v : V) (G₂ : LeggedGraph W Empty)
    (b : W × Fin 3) :
    cls R (connectSum G₁ (.inl (v, 0)) G₂ b) =
      cls R (connectSum G₁ (.inl (v, 1)) G₂ (closedMate G₂ b)) := by
  have h := congrArg (fun u ↦ glueCls R (cutVertex G₁ v)
    (mapLegsCls R (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3) u))
    (sum_attachCls (R := R) (cls R (cutEdge G₂ b)))
  simp only [Fin.sum_univ_two, map_add, map_zero] at h
  rw [glue_attach_cutEdge G₁ v G₂ b 0 1 (by decide),
    glue_attach_cutEdge G₁ v G₂ b 1 0 (by decide)] at h
  simp [slot] at h
  exact (neg_add_eq_zero.1 h).symm

lemma cls_connectSum_next (G₁ : LeggedGraph V L) (v : V) (i : Fin 3) (G₂ : LeggedGraph W Empty)
    (b : W × Fin 3) :
    cls R (connectSum G₁ (.inl (v, i)) G₂ b) =
      cls R (connectSum G₁ (.inl (v, i + 1)) G₂ (closedMate G₂ b)) := by
  set e := rotateVertices (Equiv.refl V) fun x ↦ if x = v then -i else 0
  have key : ∀ k c, cls R (connectSum (G₁.rewire e) (.inl (v, k + -i)) G₂ c) =
      cls R (connectSum G₁ (.inl (v, k)) G₂ c) := fun k c ↦ by
    have h := connectSum_rewire G₁ (.inl (v, k)) G₂ c e (Equiv.refl (W × Fin 3))
    rw [rewire_refl, show e.sumCongr (Equiv.refl L) (.inl (v, k)) = .inl (v, k + -i) by simp [e],
      Equiv.refl_apply] at h
    rw [h, show sumPorts e (Equiv.refl (W × Fin 3)) = rotateVertices (Equiv.refl (V ⊕ W))
        (Sum.elim (fun x ↦ if x = v then -i else 0) fun _ ↦ 0) by
      ext ⟨x | x, j⟩ <;> simp [e], cls_rotateVertices]
  rw [← key, ← key (i + 1), show i + -i = 0 by abel, show i + 1 + -i = 1 by abel]
  exact cls_connectSum_slide _ _ _ _

lemma cls_connectSum_vertex (G₁ : LeggedGraph V L) (v : V) (i j : Fin 3)
    (G₂ : LeggedGraph W Empty) (b : W × Fin 3) :
    cls R (connectSum G₁ (.inl (v, i)) G₂ b) = cls R (connectSum G₁ (.inl (v, j)) G₂ b) := by
  have step : ∀ i b, cls R (connectSum G₁ (.inl (v, i)) G₂ b) =
      cls R (connectSum G₁ (.inl (v, i + 1)) G₂ b) := fun i b ↦ by
    rw [cls_connectSum_next (R := R) G₁ v i G₂ b,
      cls_connectSum_next (R := R) G₁ v (i + 1) G₂ (closedMate G₂ b), closedMate_closedMate,
      cls_connectSum_next (R := R) G₁ v (i + 1 + 1) G₂ b,
      show i + 1 + 1 + 1 = i by revert i; decide]
    have := cls_connectSum_next (R := R) G₁ v i G₂ (closedMate G₂ b)
    rwa [closedMate_closedMate] at this
  have h : j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by revert i j; decide
  rcases h with rfl | rfl | rfl
  · rfl
  · exact step i b
  · exact (step i b).trans (step _ b)

lemma cls_connectSum_mate_vertex (G₁ : LeggedGraph V L) (v : V) (i : Fin 3)
    (G₂ : LeggedGraph W Empty) (b : W × Fin 3) :
    cls R (connectSum G₁ (.inl (v, i)) G₂ (closedMate G₂ b)) =
      cls R (connectSum G₁ (.inl (v, i)) G₂ b) := by
  rw [cls_connectSum_vertex G₁ v i (i + 1) G₂ (closedMate G₂ b), ← cls_connectSum_next]

end Symmetry

end Canon.FiniteType.LeggedGraph
