import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Symmetry

/-!
# Cables of corresponding diagrams

A symmetry of two diagrams matches their components, and the cables with matching numbers of
parallels correspond by the same kind of symmetry: when the order of travel is reversed, the
parallels and the strands that they cross are numbered backwards.
-/

namespace Canon.LinkDiagram

section FirstReturn

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Conjugate permutations have conjugate first returns. -/
theorem firstReturn_conj (f : α ≃ β) {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (hσ : ∀ x, f (σ x) = τ (f x)) {p : α → Prop} [DecidablePred p] {q : β → Prop}
    [DecidablePred q] (hpq : ∀ x, q (f x) ↔ p x) (x : {x // p x}) :
    (firstReturn τ q ⟨f x, (hpq x).2 x.2⟩ : β) = f (firstReturn σ p x) := by
  have hk : ∀ k y, f (σ^[k] y) = τ^[k] (f y) := fun k => Function.Semiconj.iterate_right hσ k
  have ht : returnTime τ q (f x.1) = returnTime σ p x.1 := by
    simp only [returnTime, ← hk, hpq, Fintype.card_congr f]
  show τ^[returnTime τ q (f x.1) + 1] (f x.1) = f (σ^[returnTime σ p x.1 + 1] x.1)
  rw [ht, hk]

end FirstReturn

/-- The visit through a crossing of the cable in a given layer. -/
theorem cableVisitEquiv_val (D : LinkDiagram) (j : D.Component → ℕ) (c : Fin D.numCrossings)
    (a : Fin (D.strandCopies j (c, false))) (a' : Fin (D.strandCopies j (c, true))) (b : Bool) :
    (D.cableVisitEquiv j (⟨c, a, a'⟩, b)).1 = (c, b) ∧
      ((D.cableVisitEquiv j (⟨c, a, a'⟩, b)).2.1 : ℕ) = (if b then (a' : ℕ) else a) ∧
      ((D.cableVisitEquiv j (⟨c, a, a'⟩, b)).2.2 : ℕ) =
        if D.isPositive c = b then (if b then (a : ℕ) else a')
        else (if b then (a.rev : ℕ) else a'.rev) := by
  cases b <;> refine ⟨rfl, rfl, ?_⟩
  · show ((D.crossingOrder c false a' : Fin _) : ℕ) = _
    cases h : D.isPositive c <;> simp [crossingOrder, h, Fin.val_rev]
  · show ((D.crossingOrder c true a : Fin _) : ℕ) = _
    cases h : D.isPositive c <;> simp [crossingOrder, h, Fin.val_rev]

/-- Conjugating two permutations of visits by corresponding numberings keeps their correspondence. -/
theorem conjSuccessor_eq {X X' Y Y' N N' : Type*} {u : X → Bool} {r : Bool} (n : X ≃ N)
    (n' : X' ≃ N')
    (V : X × Bool ≃ Y) (V' : X' × Bool ≃ Y') (G : X ≃ X') (F : Y ≃ Y')
    (hV : ∀ z, F (V z) = V' (G z.1, xor z.2 (u z.1))) {S : Equiv.Perm Y} {S' : Equiv.Perm Y'}
    (hS : ∀ y, F (S y) = (if r then S'.symm else S') (F y)) (w : N × Bool) :
    let σ := (n.symm.prodCongr (Equiv.refl Bool)).trans
      (V.trans (S.trans (V.symm.trans (n.prodCongr (Equiv.refl Bool)))))
    let σ' := (n'.symm.prodCongr (Equiv.refl Bool)).trans
      (V'.trans (S'.trans (V'.symm.trans (n'.prodCongr (Equiv.refl Bool)))))
    ((n.symm.trans (G.trans n')) (σ w).1, xor (σ w).2 (u (n.symm (σ w).1))) =
      (if r then σ'.symm else σ')
        ((n.symm.trans (G.trans n')) w.1, xor w.2 (u (n.symm w.1))) := by
  obtain ⟨x, b⟩ := w
  have h := hS (V (n.symm x, b))
  rw [hV] at h
  have hz := hV (V.symm (S (V (n.symm x, b))))
  rw [V.apply_symm_apply, h] at hz
  cases r <;> simp only [Bool.false_eq_true, if_false, if_true] at hz ⊢ <;>
    simp [hz, Prod.map]

namespace Symmetry

variable {D D' : LinkDiagram} {u : Fin D.numCrossings → Bool} {r : Bool} (h : Symmetry D D' u r)

theorem componentOf_slotMap_iff (x y : Fin D.numCrossings × Fin 4) :
    D'.componentOf (h.slotMap x) = D'.componentOf (h.slotMap y) ↔
      D.componentOf x = D.componentOf y := by
  rw [D'.componentOf_eq_iff, D.componentOf_eq_iff]
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · suffices key : ∀ a b, generatedSetoid D'.edge D'.opposite a b →
        generatedSetoid D.edge D.opposite (h.slotMap.symm a) (h.slotMap.symm b) by
      simpa using key _ _ hxy
    intro a b hab
    induction hab with
    | rel a b hab =>
      refine .rel _ _ (hab.imp ?_ ?_) <;> rintro rfl <;> refine h.slotMap.injective ?_
      · rw [h.slotMap_edge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · rw [h.slotMap_opposite, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ i j => exact .trans _ _ _ i j
  · induction hxy with
    | rel a b hab =>
      refine .rel _ _ (hab.imp ?_ ?_) <;> rintro rfl
      · exact (h.slotMap_edge _).symm
      · exact (h.slotMap_opposite _).symm
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ i j => exact .trans _ _ _ i j

/-- A symmetry of two diagrams matches their components. -/
theorem exists_componentEquiv :
    ∃ κ : D.Component ≃ D'.Component, ∀ v, κ (D.componentAt v) = D'.componentAt (h.visitMap v) := by
  classical
  -- the slot of a component on which it is computed
  have hrep : ∀ S : {S // S ∈ Finset.univ.image D.componentSlots},
      ∃ x, D.componentOf x = .inl S := fun ⟨S, hS⟩ => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
    exact ⟨x, rfl⟩
  choose rep hrep using hrep
  let κ : D.Component → D'.Component :=
    Sum.elim (fun S => D'.componentOf (h.slotMap (rep S)))
      fun i => .inr (Fin.cast h.numFreeCircles_eq i)
  have hκ : ∀ x, κ (D.componentOf x) = D'.componentOf (h.slotMap x) := fun x =>
    (h.componentOf_slotMap_iff _ _).2 (hrep _)
  have hinj : Function.Injective κ := by
    rintro (S | i) (S' | i') hSS
    · rw [← hrep S, ← hrep S']
      exact (h.componentOf_slotMap_iff _ _).1 hSS
    · cases hSS
    · cases hSS
    · exact congrArg Sum.inr (Fin.cast_injective _ (Sum.inr_injective hSS))
  have hsurj : Function.Surjective κ := by
    rintro (⟨S, hS⟩ | i)
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hS
      exact ⟨D.componentOf (h.slotMap.symm y), (hκ _).trans (by rw [Equiv.apply_symm_apply]; rfl)⟩
    · exact ⟨.inr (Fin.cast h.numFreeCircles_eq.symm i), rfl⟩
  exact ⟨Equiv.ofBijective κ ⟨hinj, hsurj⟩, fun v =>
    (hκ _).trans (h.componentOf_slotMap_inSlot v)⟩

variable (j : D.Component → ℕ) (j' : D'.Component → ℕ)
  (hj : ∀ v, j' (D'.componentAt (h.visitMap v)) = j (D.componentAt v))

include hj

theorem strandCopies_visitMap (v : Fin D.numCrossings × Bool) :
    D'.strandCopies j' (h.visitMap v) = D.strandCopies j v := hj v

theorem crossedCopies_visitMap (v : Fin D.numCrossings × Bool) :
    D'.crossedCopies j' (h.visitMap v) = D.crossedCopies j v := by
  refine Eq.trans ?_ (hj (v.1, !v.2))
  show j' _ = j' _
  congr 2
  simp only [visitMap_apply]
  cases v.2 <;> cases u v.1 <;> rfl

theorem nextCrossed_visitMap (v : {v // 0 < D.crossedCopies j v})
    (hv : 0 < D'.crossedCopies j' (h.visitMap v)) :
    (if r then (D'.nextCrossed j').symm else D'.nextCrossed j') ⟨h.visitMap v, hv⟩ =
      ⟨h.visitMap (D.nextCrossed j v), by
        rw [h.crossedCopies_visitMap j j' hj]; exact (D.nextCrossed j v).2⟩ := by
  have key := firstReturn_conj h.visitMap h.visitMap_nextVisit
    (p := fun v => 0 < D.crossedCopies j v) (q := fun v => 0 < D'.crossedCopies j' v)
    (fun v => by rw [h.crossedCopies_visitMap j j' hj]) v
  refine Subtype.ext (Eq.trans ?_ key)
  cases r <;> rfl

omit hj in
/-- The reversal of a numbering when `r` holds. -/
def revPermIf (r : Bool) (n : ℕ) : Equiv.Perm (Fin n) := if r then Fin.revPerm else Equiv.refl _

omit hj in
theorem revPermIf_val (r : Bool) {n : ℕ} (x : Fin n) :
    (revPermIf r n x : ℕ) = if r then n - (x + 1) else (x : ℕ) := by
  cases r <;> simp [revPermIf, Fin.val_rev]

/-- The visit of the cable that corresponds to a visit. -/
def cableVisitMap : D.CableVisit j ≃ D'.CableVisit j' :=
  Equiv.sigmaCongr h.visitMap fun v =>
    ((revPermIf r _).trans (finCongr (h.strandCopies_visitMap j j' hj v).symm)).prodCongr
      ((revPermIf r _).trans (finCongr (h.crossedCopies_visitMap j j' hj v).symm))

theorem cableVisitMap_val (a : D.CableVisit j) :
    (h.cableVisitMap j j' hj a).1 = h.visitMap a.1 ∧
      ((h.cableVisitMap j j' hj a).2.1 : ℕ) = revPermIf r _ a.2.1 ∧
      ((h.cableVisitMap j j' hj a).2.2 : ℕ) = revPermIf r _ a.2.2 := by
  obtain ⟨v, k, p⟩ := a
  exact ⟨rfl, rfl, rfl⟩

theorem cableVisitMap_successor (a : D.CableVisit j) :
    h.cableVisitMap j j' hj (D.cableSuccessor j a) =
      (if r then (D'.cableSuccessor j').symm else D'.cableSuccessor j')
        (h.cableVisitMap j j' hj a) := by
  obtain ⟨v, k, p⟩ := a
  have hp := p.isLt
  have hv : 0 < D.crossedCopies j v := p.pos
  have hv' : 0 < D'.crossedCopies j' (h.visitMap v) := by
    rwa [h.crossedCopies_visitMap j j' hj]
  have hnext := h.nextCrossed_visitMap j j' hj ⟨v, hv⟩ hv'
  have hc := h.crossedCopies_visitMap j j' hj v
  have hw := h.crossedCopies_visitMap j j' hj (D.nextCrossed j ⟨v, hv⟩)
  have hw0 : 0 < D.crossedCopies j (D.nextCrossed j ⟨v, hv⟩) := (D.nextCrossed j ⟨v, hv⟩).2
  obtain ⟨v1, k1, p1⟩ := h.cableVisitMap_val j j' hj ⟨v, k, p⟩
  generalize h.cableVisitMap j j' hj ⟨v, k, p⟩ = A at v1 k1 p1 ⊢
  obtain ⟨A, A₁, A₂⟩ := A
  obtain rfl : A = h.visitMap v := v1
  by_cases hlast : (p : ℕ) + 1 < D.crossedCopies j v
  · rw [show D.cableSuccessor j ⟨v, k, p⟩ = ⟨v, k, ⟨p + 1, hlast⟩⟩ from dif_pos hlast]
    obtain ⟨v2, k2, p2⟩ := h.cableVisitMap_val j j' hj ⟨v, k, ⟨p + 1, hlast⟩⟩
    generalize h.cableVisitMap j j' hj ⟨v, k, ⟨p + 1, hlast⟩⟩ = B at v2 k2 p2 ⊢
    obtain ⟨B, B₁, B₂⟩ := B
    obtain rfl : B = h.visitMap v := v2
    cases r <;> simp only [Bool.false_eq_true, if_false, if_true, revPermIf, Equiv.refl_apply,
      Fin.revPerm_apply, Fin.val_rev] at k1 p1 k2 p2 ⊢
    · rw [show D'.cableSuccessor j' ⟨h.visitMap v, A₁, A₂⟩ =
        ⟨h.visitMap v, A₁, ⟨A₂ + 1, by omega⟩⟩ from dif_pos (by simp only; omega)]
      exact D'.cableVisit_ext j' rfl (k2.trans k1.symm) (p2.trans (by simp only [p1]))
    · rw [Equiv.eq_symm_apply, show D'.cableSuccessor j' ⟨h.visitMap v, B₁, B₂⟩ =
        ⟨h.visitMap v, B₁, ⟨B₂ + 1, by omega⟩⟩ from dif_pos (by simp only; omega)]
      exact D'.cableVisit_ext j' rfl (k2.trans k1.symm) (by simp only; omega)
  · rw [show D.cableSuccessor j ⟨v, k, p⟩ =
      ⟨(D.nextCrossed j ⟨v, hv⟩).1, Fin.cast (D.strandCopies_nextCrossed j _).symm k,
        ⟨0, hw0⟩⟩ from dif_neg hlast]
    have hk : D.strandCopies j (D.nextCrossed j ⟨v, hv⟩) = D.strandCopies j v :=
      D.strandCopies_nextCrossed j ⟨v, hv⟩
    obtain ⟨v2, k2, p2⟩ := h.cableVisitMap_val j j' hj
      ⟨(D.nextCrossed j ⟨v, hv⟩).1, Fin.cast hk.symm k, ⟨0, hw0⟩⟩
    generalize h.cableVisitMap j j' hj
      ⟨(D.nextCrossed j ⟨v, hv⟩).1, Fin.cast hk.symm k, ⟨0, hw0⟩⟩ = B at v2 k2 p2 ⊢
    obtain ⟨B, B₁, B₂⟩ := B
    obtain rfl : B = h.visitMap (D.nextCrossed j ⟨v, hv⟩).1 := v2
    cases r <;> simp only [Bool.false_eq_true, if_false, if_true, revPermIf, Equiv.refl_apply,
      Fin.revPerm_apply, Fin.val_rev, Fin.val_cast] at k1 p1 k2 p2 hnext ⊢
    · rw [show D'.cableSuccessor j' ⟨h.visitMap v, A₁, A₂⟩ = _ from dif_neg (by simp only; omega)]
      exact D'.cableVisit_ext j' (congrArg Subtype.val hnext).symm (by simp only [Fin.val_cast]; omega) p2
    · rw [Equiv.symm_apply_eq] at hnext
      rw [Equiv.eq_symm_apply]
      rw [show D'.cableSuccessor j' ⟨_, B₁, B₂⟩ = _ from dif_neg (by simp only; omega)]
      exact D'.cableVisit_ext j' (congrArg Subtype.val hnext).symm
        (by simp only [Fin.val_cast]; omega) (by simp only; omega)

omit hj in
/-- Bijections of the two layers, which exchange them when `e` holds, as one of the pairs. -/
def layerPairEquiv {α β : Bool → Type} : (e : Bool) → (∀ b, α b ≃ β (xor b e)) →
    α false × α true ≃ β false × β true
  | false, f => (f false).prodCongr (f true)
  | true, f => (Equiv.prodComm _ _).trans ((f true).prodCongr (f false))

omit hj in
/-- The values of a bijection of pairs that comes from bijections of the two layers. -/
theorem layerPairEquiv_val {m m' : Bool → ℕ} (e : Bool) (f : ∀ b, Fin (m b) ≃ Fin (m' (xor b e)))
    (x : Fin (m false) × Fin (m true)) :
    ((layerPairEquiv (α := fun b => Fin (m b)) (β := fun b => Fin (m' b)) e f x).1 : ℕ) =
        (if e then (f true x.2 : ℕ) else f false x.1) ∧
      ((layerPairEquiv (α := fun b => Fin (m b)) (β := fun b => Fin (m' b)) e f x).2 : ℕ) =
        if e then (f false x.1 : ℕ) else f true x.2 := by
  cases e <;> exact ⟨rfl, rfl⟩

/-- The crossing of the cable that corresponds to a crossing. -/
def cableCrossingMap : D.CableCrossing j ≃ D'.CableCrossing j' :=
  Equiv.sigmaCongr h.crossingEquiv fun c =>
    layerPairEquiv (α := fun b => Fin (D.strandCopies j (c, b)))
      (β := fun b => Fin (D'.strandCopies j' (h.crossingEquiv c, b))) (u c)
      fun b => (revPermIf r _).trans (finCongr (h.strandCopies_visitMap j j' hj (c, b)).symm)

/-- The parallels through the crossing that corresponds to a crossing. -/
theorem cableCrossingMap_val (c : Fin D.numCrossings) (a : Fin (D.strandCopies j (c, false)))
    (a' : Fin (D.strandCopies j (c, true))) :
    (h.cableCrossingMap j j' hj ⟨c, a, a'⟩).1 = h.crossingEquiv c ∧
      ((h.cableCrossingMap j j' hj ⟨c, a, a'⟩).2.1 : ℕ) =
        (if u c then (revPermIf r _ a' : ℕ) else revPermIf r _ a) ∧
      ((h.cableCrossingMap j j' hj ⟨c, a, a'⟩).2.2 : ℕ) =
        (if u c then (revPermIf r _ a : ℕ) else revPermIf r _ a') :=
  ⟨rfl, layerPairEquiv_val (m := fun b => D.strandCopies j (c, b))
    (m' := fun b => D'.strandCopies j' (h.crossingEquiv c, b)) (u c)
    (fun b => (revPermIf r _).trans (finCongr (h.strandCopies_visitMap j j' hj (c, b)).symm))
    (a, a')⟩

/-- A crossing of the cable and its image give corresponding visits in the two layers. -/
theorem cableVisitEquiv_cableCrossingMap (g : D.CableCrossing j) (b : Bool) :
    h.cableVisitMap j j' hj (D.cableVisitEquiv j (g, b)) =
      D'.cableVisitEquiv j' (h.cableCrossingMap j j' hj g, xor b (u g.1)) := by
  obtain ⟨c, a, a'⟩ := g
  have hp := h.isPositive_eq c
  have hs : ∀ b, D'.strandCopies j' (h.crossingEquiv c, xor b (u c)) = D.strandCopies j (c, b) :=
    fun b => h.strandCopies_visitMap j j' hj (c, b)
  have hsf := hs false
  have hst := hs true
  obtain ⟨v1, k1, p1⟩ := h.cableVisitMap_val j j' hj (D.cableVisitEquiv j (⟨c, a, a'⟩, b))
  obtain ⟨e1, e2, e3⟩ := cableVisitEquiv_val D j c a a' b
  generalize h.cableVisitMap j j' hj (D.cableVisitEquiv j (⟨c, a, a'⟩, b)) = A at v1 k1 p1 ⊢
  generalize D.cableVisitEquiv j (⟨c, a, a'⟩, b) = V at v1 k1 p1 e1 e2 e3
  obtain ⟨V, V₁, V₂⟩ := V
  obtain rfl : V = (c, b) := e1
  obtain ⟨g1, g2, g3⟩ := h.cableCrossingMap_val j j' hj c a a'
  generalize h.cableCrossingMap j j' hj ⟨c, a, a'⟩ = G at g1 g2 g3 ⊢
  obtain ⟨G, G₁, G₂⟩ := G
  obtain rfl : G = h.crossingEquiv c := g1
  obtain ⟨f1, f2, f3⟩ := cableVisitEquiv_val D' j' _ G₁ G₂ (xor b (u c))
  refine D'.cableVisit_ext j' (v1.trans f1.symm) (k1.trans ?_) (p1.trans ?_) <;>
    [rw [f2]; rw [f3]] <;> simp only [revPermIf_val, Fin.val_rev, hp] at g2 g3 e2 e3 ⊢
  · rw [e2, g2, g3]
    cases b <;> cases u c <;> cases r <;>
      simp only [Bool.false_eq_true, Bool.xor_true, Bool.xor_false, Bool.not_true,
        Bool.not_false, if_true, if_false]
  · rw [e3, g2, g3, show D.crossedCopies j (c, b) = D.strandCopies j (c, !b) from rfl]
    have := a.isLt
    have := a'.isLt
    generalize u c = e at hsf hst ⊢
    cases b <;> cases e <;> cases r <;> cases hq : D.isPositive c <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.xor_true, Bool.xor_false,
        Bool.not_true, Bool.not_false, if_true, if_false] at hsf hst ⊢ <;> omega

/-- The symmetry of the cables of two diagrams that a symmetry of the diagrams gives, when the
numbers of parallels and of free parallels match. -/
def cable (hfree : (D.cable j).numFreeCircles = (D'.cable j').numFreeCircles) :
    Symmetry (D.cable j) (D'.cable j') (fun x => u ((D.cableNumbering j).symm x).1) r where
  crossingEquiv := (D.cableNumbering j).symm.trans
    ((h.cableCrossingMap j j' hj).trans (D'.cableNumbering j'))
  numFreeCircles_eq := hfree
  isPositive_eq x := by
    show D'.isPositive ((D'.cableNumbering j').symm
      (D'.cableNumbering j' (h.cableCrossingMap j j' hj ((D.cableNumbering j).symm x)))).1 =
      xor (D.isPositive ((D.cableNumbering j).symm x).1) (u ((D.cableNumbering j).symm x).1)
    rw [Equiv.symm_apply_apply]
    exact h.isPositive_eq _
  nextVisit_eq w := by
    have hσ : ∀ (E : LinkDiagram) (i : E.Component → ℕ), (E.cable i).nextVisit = _ := fun E i =>
      nextVisit_ofSuccessor _ _ _
    rw [hσ, hσ]
    exact conjSuccessor_eq (D.cableNumbering j) (D'.cableNumbering j') (D.cableVisitEquiv j)
      (D'.cableVisitEquiv j') (h.cableCrossingMap j j' hj) (h.cableVisitMap j j' hj)
      (u := fun g => u g.1) (fun z => h.cableVisitEquiv_cableCrossingMap j j' hj z.1 z.2)
      (h.cableVisitMap_successor j j' hj) w

omit hj in
/-- A matching of the components that follows the visits gives symmetries of the cables with
matching numbers of parallels. -/
theorem nonempty_cable (h : Symmetry D D' u r) {κ : D.Component ≃ D'.Component}
    (hκ : ∀ v, κ (D.componentAt v) = D'.componentAt (h.visitMap v)) (i : D.Component → ℕ) :
    Nonempty (Symmetry (D.cable i) (D'.cable (i ∘ κ.symm))
      (fun x => u ((D.cableNumbering i).symm x).1) r) := by
  have hi : ∀ v, (i ∘ κ.symm) (D'.componentAt (h.visitMap v)) = i (D.componentAt v) := fun v => by
    rw [← hκ, Function.comp_apply, κ.symm_apply_apply]
  refine ⟨h.cable i _ hi ?_⟩
  refine Finset.sum_equiv κ (fun a => ?_) fun a _ => by simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine (h.visitMap.forall_congr fun {v} => ?_)
  rw [← hκ, κ.apply_eq_iff_eq, h.crossedCopies_visitMap i _ hi]

omit hj in
/-- A symmetry of two diagrams matches their components in such a way that cables with matching
numbers of parallels have a symmetry of the same kind, exchanging the layers in the grids of the
crossings where the diagrams exchange them. -/
theorem exists_cable (h : Symmetry D D' u r) : ∃ κ : D.Component ≃ D'.Component,
    ∀ i : D.Component → ℕ, Nonempty (Symmetry (D.cable i) (D'.cable (i ∘ κ.symm))
      (fun x => u ((D.cableNumbering i).symm x).1) r) :=
  let ⟨κ, hκ⟩ := h.exists_componentEquiv
  ⟨κ, h.nonempty_cable hκ⟩

end Symmetry

end Canon.LinkDiagram
