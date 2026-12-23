import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.VerticalEdges
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Homology

/-!
# The surfaces of a second move and the old edges

Into a state over an old one in which exactly one of the two new crossings has the `1`-smoothing,
the seams of a map of a second move are determined: straight up at the old crossings, and joining
the two new crossings, which are disoriented there or not together. These surfaces change at an old
crossing as vertical surfaces do, so they commute with the old edges, whose signs the new
crossings keep where both are oriented.

## Main definitions

* `ClarkMorrisonWalker.bigonMate`, `ClarkMorrisonWalker.bigonHom`.

## Main results

* `ClarkMorrisonWalker.eq_bigonMate`, `ClarkMorrisonWalker.isBigonEntry_bigonHom`;
* `ClarkMorrisonWalker.bigonHom_comp_edgeMap`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology Function Sum

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

/-- The negative one of the new crossings, the one with the `1`-smoothing where both are
oriented. -/
def orientedCrossing : Fin D'.numCrossings :=
  if D'.isPositive M.crossingA = true then M.crossingB else M.crossingA

theorem isPositive_crossingB : D'.isPositive M.crossingB = !D'.isPositive M.crossingA :=
  D'.isPositive_of_isBigon M.isBigon

theorem orientedCrossing_eq_or :
    orientedCrossing M = M.crossingA ∨ orientedCrossing M = M.crossingB := by
  unfold orientedCrossing; split <;> simp

theorem isPositive_orientedCrossing : D'.isPositive (orientedCrossing M) = false := by
  unfold orientedCrossing
  cases h : D'.isPositive M.crossingA <;> simp [h, isPositive_crossingB M]

section states

variable {B : Finset (Fin D.numCrossings)} {x : Fin D'.numCrossings}
  (hx : x = M.crossingA ∨ x = M.crossingB)
include hx

theorem old_mem_bigonState_iff (c : Fin D.numCrossings) :
    M.old c ∈ insert x (B.image M.old) ↔ c ∈ B := by
  rcases hx with rfl | rfl <;>
    simp [M.old_ne_crossingA, M.old_ne_crossingB, M.old_injective.eq_iff]

theorem isDisorientedAt_bigonState_old (c : Fin D.numCrossings) :
    IsDisorientedAt D' (insert x (B.image M.old)) (M.old c) ↔ IsDisorientedAt D B c := by
  simp only [IsDisorientedAt, old_mem_bigonState_iff M hx,
    show D'.isPositive (M.old c) = D.isPositive c from (M.isPositive_eq c).symm]

/-- The new crossings are disoriented if the one with the `1`-smoothing is positive. -/
theorem isDisorientedAt_bigonState_new {y : Fin D'.numCrossings}
    (hy : y = M.crossingA ∨ y = M.crossingB) :
    IsDisorientedAt D' (insert x (B.image M.old)) y ↔ D'.isPositive x = true := by
  have hab := isPositive_crossingB M
  have hne := M.crossingA_ne_crossingB
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    cases h : D'.isPositive M.crossingA <;>
    simp [IsDisorientedAt, h, hab, hne, hne.symm, M.old_ne_crossingA, M.old_ne_crossingB]

/-- The height is kept. -/
theorem stateHeight_bigonState (B : Finset (Fin D.numCrossings)) :
    stateHeight D' (insert x (B.image M.old)) = stateHeight D B := by
  have hn : D'.numNegative = D.numNegative + 1 := M.numCrossings_signs.2
  have hnot : x ∉ B.image M.old := by
    rcases hx with rfl | rfl <;> simp [M.old_ne_crossingA, M.old_ne_crossingB]
  rw [stateHeight, stateHeight, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ M.old_injective, hn]
  push_cast
  ring

end states

theorem bigonState_injective {x x' : Fin D'.numCrossings} (hx : x = M.crossingA ∨ x = M.crossingB)
    (hx' : x' = M.crossingA ∨ x' = M.crossingB) {B C : Finset (Fin D.numCrossings)}
    (h : insert x (B.image M.old) = insert x' (C.image M.old)) : x = x' ∧ B = C := by
  refine ⟨?_, Finset.ext fun c => ?_⟩
  · have hnot : x ∉ C.image M.old := by
      rcases hx with rfl | rfl <;> simp [M.old_ne_crossingA, M.old_ne_crossingB]
    exact (Finset.mem_insert.1 (h ▸ Finset.mem_insert_self x _)).resolve_right hnot
  · rw [← old_mem_bigonState_iff M hx c, h, old_mem_bigonState_iff M hx']

theorem eq_old_or_new (c : Fin D'.numCrossings) :
    (∃ d, M.old d = c) ∨ c = M.crossingA ∨ c = M.crossingB := by
  by_cases ha : c = M.crossingA
  · exact .inr (.inl ha)
  by_cases hb : c = M.crossingB
  · exact .inr (.inr hb)
  exact .inl (M.exists_old_of_ne ha hb)

variable (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))

/-- The seams of a second move: vertical at the old crossings, and between the new ones, each sink
to the other's source; a crossing without a partner keeps its own. -/
def bigonMate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B' :=
  Sum.elim
    (fun m => if h : IsDisorientedAt D' B' (M.old m.1.1) then inr (⟨M.old m.1.1, h⟩, m.2)
      else inl (m.1, !m.2))
    fun m => if hd : ∃ d, M.old d = m.1.1 then
        if h : IsDisorientedAt D B hd.choose then inl (⟨hd.choose, h⟩, m.2) else inr (m.1, !m.2)
      else if h : IsDisorientedAt D' B' (Equiv.swap M.crossingA M.crossingB m.1.1) then
        inr (⟨_, h⟩, !m.2)
      else inr (m.1, !m.2)

variable {M B B'}

theorem bigonMate_inr_old {d : Fin D.numCrossings} (hd : IsDisorientedAt D' B' (M.old d))
    (t : Bool) :
    bigonMate M B B' (inr (⟨M.old d, hd⟩, t)) = if h : IsDisorientedAt D B d then
      inl (⟨d, h⟩, t) else inr (⟨M.old d, hd⟩, !t) := by
  have he : ∃ d', M.old d' = M.old d := ⟨d, rfl⟩
  have hc := M.old_injective he.choose_spec
  show dite _ _ _ = _
  rw [dif_pos he]
  by_cases h : IsDisorientedAt D B d
  · rw [dif_pos h, dif_pos (show IsDisorientedAt D B he.choose by rwa [hc])]
    simp [hc]
  · rw [dif_neg h, dif_neg (show ¬IsDisorientedAt D B he.choose by rwa [hc])]

theorem bigonMate_inr_new {c : Fin D'.numCrossings} (hd : IsDisorientedAt D' B' c)
    (hc : c = M.crossingA ∨ c = M.crossingB) (t : Bool) :
    bigonMate M B B' (inr (⟨c, hd⟩, t)) =
      if h : IsDisorientedAt D' B' (Equiv.swap M.crossingA M.crossingB c) then inr (⟨_, h⟩, !t)
      else inr (⟨c, hd⟩, !t) := by
  refine dif_neg ?_
  rintro ⟨d, e⟩
  exact hc.elim (fun h => M.old_ne_crossingA d (e.trans h))
    fun h => M.old_ne_crossingB d (e.trans h)

variable (M B B')

/-- The seams of a second move pair entries with exits. -/
theorem isSeamPairing_bigonMate :
    IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B')
      (bigonMate M B B') := by
  have hswap : ∀ c, c = M.crossingA ∨ c = M.crossingB →
      Equiv.swap M.crossingA M.crossingB c = M.crossingA ∨
        Equiv.swap M.crossingA M.crossingB c = M.crossingB := by
    rintro c (rfl | rfl) <;> simp
  have inv : ∀ o, bigonMate M B B' (bigonMate M B B' o) = o := by
    rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩)
    · by_cases h : IsDisorientedAt D' B' (M.old c)
      · simp [bigonMate, h, M.old_injective.eq_iff, hc]
      · simp [bigonMate, h]
    · rcases eq_old_or_new M c with ⟨d, rfl⟩ | hn
      · rw [bigonMate_inr_old hc]
        by_cases h : IsDisorientedAt D B d
        · rw [dif_pos h]
          simp [bigonMate, hc]
        · rw [dif_neg h, bigonMate_inr_old hc, dif_neg h, Bool.not_not]
      · rw [bigonMate_inr_new hc hn]
        by_cases h : IsDisorientedAt D' B' (Equiv.swap M.crossingA M.crossingB c)
        · rw [dif_pos h, bigonMate_inr_new h (hswap c hn),
            dif_pos (by simpa only [Equiv.swap_apply_self] using hc)]
          simp
        · rw [dif_neg h, bigonMate_inr_new hc hn, dif_neg h, Bool.not_not]
  have entry : ∀ o : StateMark D B ⊕ StateMark D' B',
      Sum.elim (fun m => m.2) (fun m => !m.2) (bigonMate M B B' o) =
        !Sum.elim (fun m => m.2) (fun m => !m.2) o := by
    rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩)
    · by_cases h : IsDisorientedAt D' B' (M.old c) <;> simp [bigonMate, h]
    · rcases eq_old_or_new M c with ⟨d, rfl⟩ | hn
      · rw [bigonMate_inr_old hc]
        split <;> simp
      · rw [bigonMate_inr_new hc hn]
        split <;> simp
  exact ⟨inv, entry⟩

variable (x : Fin D'.numCrossings) (R : Type) [CommRing R] (ω : Rˣ)

/-- The surface of a second move into the state with the `1`-smoothing at `x` over an old one. -/
def bigonHom : StateHom R ω B (insert x (B.image M.old)) :=
  stateHom R ω (isSeamPairing_bigonMate M B _) (bigonJoin M)

variable {x}

/-- The seams are those of a map of a second move. -/
theorem isVerticalOn_bigonMate (hx : x = M.crossingA ∨ x = M.crossingB) :
    IsVerticalOn M.old Set.univ (bigonMate M B (insert x (B.image M.old))) ∧
      IsBigonCap M.crossingA M.crossingB (bigonMate M B (insert x (B.image M.old))) := by
  constructor
  · intro m _
    have h := (isDisorientedAt_bigonState_old M hx m.1.1).2 m.1.2
    exact ⟨(⟨_, h⟩, m.2), dif_pos h, rfl, rfl⟩
  · rintro ⟨⟨c, hc⟩, t⟩ ⟨⟨c', hc'⟩, t'⟩ rfl rfl rfl
    rw [bigonMate_inr_new hc (.inl rfl),
      dif_pos (by simpa only [Equiv.swap_apply_left] using hc')]
    simp

/-- The seams of a map of a second move are these. -/
theorem eq_bigonMate (hx : x = M.crossingA ∨ x = M.crossingB)
    {mate : StateMark D B ⊕ StateMark D' (insert x (B.image M.old)) →
      StateMark D B ⊕ StateMark D' (insert x (B.image M.old))}
    (hm : IsSeamPairing (S := disorientedSmoothing D B)
      (T := disorientedSmoothing D' (insert x (B.image M.old))) mate)
    (hv : IsVerticalOn M.old Set.univ mate) (hcap : IsBigonCap M.crossingA M.crossingB mate) :
    mate = bigonMate M B (insert x (B.image M.old)) := by
  obtain ⟨hv', hcap'⟩ := isVerticalOn_bigonMate M B hx
  have hm' := isSeamPairing_bigonMate M B (insert x (B.image M.old))
  have hl : ∀ m, mate (inl m) = bigonMate M B _ (inl m) := fun m => by
    obtain ⟨n, hn, hc, ht⟩ := hv m trivial
    obtain ⟨n', hn', hc', ht'⟩ := hv' m trivial
    rw [hn, hn']
    exact congrArg inr (Prod.ext (Subtype.ext (hc.trans hc'.symm)) (ht.trans ht'.symm))
  funext o
  rcases o with m | ⟨⟨c, hc⟩, t⟩
  · exact hl m
  rcases eq_old_or_new M c with ⟨d, rfl⟩ | hn
  · have hd := (isDisorientedAt_bigonState_old M hx d).1 hc
    obtain ⟨n, hn, hc', ht⟩ := hv' (⟨d, hd⟩, t) trivial
    have e : n = (⟨M.old d, hc⟩, t) := Prod.ext (Subtype.ext hc') ht
    subst e
    rw [← hn]
    exact ((congrArg mate (hl _).symm).trans (hm.1 _)).trans (hm'.1 _).symm
  · have hab : ∀ {y}, y = M.crossingA ∨ y = M.crossingB →
        IsDisorientedAt D' (insert x (B.image M.old)) y := fun hy =>
      (isDisorientedAt_bigonState_new M hx hy).2 ((isDisorientedAt_bigonState_new M hx hn).1 hc)
    rcases hn with rfl | rfl
    · exact (hcap _ (⟨_, hab (.inr rfl)⟩, !t) rfl rfl rfl).trans
        (hcap' _ (⟨_, hab (.inr rfl)⟩, !t) rfl rfl rfl).symm
    · have e := hcap (⟨_, hab (.inl rfl)⟩, !t) (⟨_, hc⟩, t) rfl rfl (Bool.not_not t).symm
      have e' := hcap' (⟨_, hab (.inl rfl)⟩, !t) (⟨_, hc⟩, t) rfl rfl (Bool.not_not t).symm
      exact ((congrArg mate e.symm).trans (hm.1 _)).trans
        ((congrArg (bigonMate M B _) e'.symm).trans (hm'.1 _)).symm

/-- A unit times the surface of the move is an entry of it, the unit being one where both new
crossings are oriented. -/
theorem isBigonEntry_bigonHom (hx : x = M.crossingA ∨ x = M.crossingB) {u : R} (hu : IsUnit u)
    (h1 : D'.isPositive x = false → u = 1) :
    IsBigonEntry R ω M B (insert x (B.image M.old)) (u • bigonHom M B x R ω) := by
  obtain ⟨hv, hcap⟩ := isVerticalOn_bigonMate M B hx
  rw [IsBigonEntry, if_pos]
  · refine ⟨u, hu, _, isSeamPairing_bigonMate M B _, hv, hcap, fun h => h1 ?_, rfl⟩
    rw [isDisorientedAt_bigonState_new M hx (.inl rfl)] at h
    simpa using h
  · rcases hx with rfl | rfl
    exacts [.inr rfl, .inl rfl]

variable {R ω}

/-- Entries of the move are units times these surfaces, one where both new crossings are
oriented. -/
theorem exists_unit_of_isBigonEntry (hx : x = M.crossingA ∨ x = M.crossingB)
    {φ : StateHom R ω B (insert x (B.image M.old))}
    (h : IsBigonEntry R ω M B (insert x (B.image M.old)) φ) :
    ∃ u : Rˣ, φ = (u : R) • bigonHom M B x R ω ∧ (D'.isPositive x = false → u = 1) := by
  rw [IsBigonEntry, if_pos (by rcases hx with rfl | rfl; exacts [.inr rfl, .inl rfl])] at h
  obtain ⟨u, hu, mate, hm, hv, hcap, h1, rfl⟩ := h
  obtain rfl := eq_bigonMate M B hx hm hv hcap
  exact ⟨hu.unit, rfl, fun hp => Units.ext (h1 (by
    rw [isDisorientedAt_bigonState_new M hx (.inl rfl), hp]; decide))⟩

omit B
variable {B C : Finset (Fin D.numCrossings)}

/-- The seams at two states that differ at an old crossing form a vertical change. -/
theorem isVerticalChange_bigonMate (hx : x = M.crossingA ∨ x = M.crossingB)
    {c : Fin D.numCrossings} (h₀ : ¬IsDisorientedAt D B c) (h₁ : IsDisorientedAt D C c)
    (hiff : ∀ d, d ≠ c → (d ∈ B ↔ d ∈ C)) :
    IsVerticalChange c (M.old c) (bigonJoin M) (bigonMate M B (insert x (B.image M.old)))
      (bigonMate M C (insert x (C.image M.old))) := by
  have hold := fun (A : Finset (Fin D.numCrossings)) d =>
    isDisorientedAt_bigonState_old M (B := A) hx d
  have hl : ∀ d, d ≠ c → (IsDisorientedAt D B d ↔ IsDisorientedAt D C d) := fun d hd => by
    simp only [IsDisorientedAt, hiff d hd]
  have hu : ∀ y, y ≠ M.old c → (IsDisorientedAt D' (insert x (B.image M.old)) y ↔
      IsDisorientedAt D' (insert x (C.image M.old)) y) := fun y hy => by
    rcases eq_old_or_new M y with ⟨d, rfl⟩ | hn
    · rw [hold, hold, hl d fun e => hy (congrArg _ e)]
    · rw [isDisorientedAt_bigonState_new M hx hn, isDisorientedAt_bigonState_new M hx hn]
  refine ⟨isSeamPairing_bigonMate M B _, isSeamPairing_bigonMate M C _,
    (M.isPositive_eq c).symm, h₀, fun e => h₀ ((hold B c).1 e), h₁, (hold C c).2 h₁, hl, hu,
    fun k => .inl rfl, fun t => dif_pos ((hold C c).2 h₁), fun o o₁ e => ?_⟩
  rcases o with ⟨⟨d, hd⟩, t⟩ | ⟨⟨d, hd⟩, t⟩ <;>
    rcases o₁ with ⟨⟨d₁, hd₁⟩, t₁⟩ | ⟨⟨d₁, hd₁⟩, t₁⟩ <;>
    simp only [markKey, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, false_and] at e <;> obtain ⟨rfl, rfl⟩ := e
  · have hdc : M.old d ≠ M.old c := fun e => h₀ (M.old_injective e ▸ hd)
    by_cases h : IsDisorientedAt D' (insert x (B.image M.old)) (M.old d)
    · simp [bigonMate, h, (hu _ hdc).1 h, markKey]
    · simp [bigonMate, h, mt (hu _ hdc).2 h, markKey]
  · rcases eq_old_or_new M d with ⟨d, rfl⟩ | hn
    · have hdc : d ≠ c := fun e => h₀ ((hold B c).1 (e ▸ hd))
      rw [bigonMate_inr_old hd, bigonMate_inr_old hd₁]
      by_cases h : IsDisorientedAt D B d
      · simp [h, (hl _ hdc).1 h, markKey]
      · simp [h, mt (hl _ hdc).2 h, markKey]
    · have hne : Equiv.swap M.crossingA M.crossingB d ≠ M.old c := by
        rcases hn with rfl | rfl
        exacts [by simpa using (M.old_ne_crossingB c).symm,
          by simpa using (M.old_ne_crossingA c).symm]
      rw [bigonMate_inr_new hd hn, bigonMate_inr_new hd₁ hn]
      by_cases h : IsDisorientedAt D' (insert x (B.image M.old))
          (Equiv.swap M.crossingA M.crossingB d)
      · simp [h, (hu _ hne).1 h, markKey]
      · simp [h, mt (hu _ hne).2 h, markKey]

/-- An old edge has its old sign where both new crossings are oriented. -/
theorem edgeSign_bigonState {c : Fin D.numCrossings} (hc : c ∉ B) :
    edgeSign D' (insert (orientedCrossing M) (B.image M.old))
        (insert (orientedCrossing M) ((insert c B).image M.old)) =
      edgeSign D B (insert c B) := by
  have hx := orientedCrossing_eq_or M
  have hdiff : insert (orientedCrossing M) ((insert c B).image M.old) \
      insert (orientedCrossing M) (B.image M.old) = {M.old c} := by
    rw [Finset.image_insert, Finset.insert_comm]
    refine Finset.insert_sdiff_cancel fun h => hc ?_
    exact (old_mem_bigonState_iff M hx c).1 h
  rw [edgeSign, edgeSign, laterDisoriented, laterDisoriented, hdiff,
    Finset.insert_sdiff_cancel hc, Finset.sum_singleton, Finset.sum_singleton]
  refine congrArg ((-1 : ℤ) ^ ·)
    (Eq.trans ?_ (Finset.card_image_of_injective _ M.old_injective))
  refine congrArg Finset.card (Finset.ext fun y => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hlt, hy⟩
    rcases eq_old_or_new M y with ⟨d, rfl⟩ | hn
    · exact ⟨d, ⟨hlt, (isDisorientedAt_bigonState_old M hx d).1 hy⟩, rfl⟩
    · rw [isDisorientedAt_bigonState_new M hx hn, isPositive_orientedCrossing] at hy
      exact absurd hy (by decide)
  · rintro ⟨d, ⟨hlt, hd⟩, rfl⟩
    exact ⟨hlt, (isDisorientedAt_bigonState_old M hx d).2 hd⟩

/-- Into the oriented resolution of the new crossings the surfaces commute with the old edges, if
their Euler characteristics at the two ends agree. -/
theorem bigonHom_comp_edgeMap {c : Fin D.numCrossings} (hc : c ∉ B)
    (hchi : (stateSurface (isSeamPairing_bigonMate M B
        (insert (orientedCrossing M) (B.image M.old))) (bigonJoin M)).eulerChar =
      (stateSurface (isSeamPairing_bigonMate M (insert c B)
        (insert (orientedCrossing M) ((insert c B).image M.old))) (bigonJoin M)).eulerChar) :
    bigonHom M B (orientedCrossing M) R ω ≫ edgeMap ω D'
        (insert (orientedCrossing M) (B.image M.old))
        (insert (orientedCrossing M) ((insert c B).image M.old)) =
      edgeMap ω D B (insert c B) ≫ bigonHom M (insert c B) (orientedCrossing M) R ω := by
  have hx := orientedCrossing_eq_or M
  have he : IsEdge B (insert c B) :=
    ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hc⟩
  have he' : IsEdge (insert (orientedCrossing M) (B.image M.old))
      (insert (orientedCrossing M) ((insert c B).image M.old)) := by
    have hnot : M.old c ∉ insert (orientedCrossing M) (B.image M.old) := fun h =>
      hc ((old_mem_bigonState_iff M hx c).1 h)
    rw [Finset.image_insert, Finset.insert_comm]
    exact ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hnot⟩
  rw [edgeMap, edgeMap, if_pos he, if_pos he', edgeSign_bigonState M hc, Linear.smul_comp,
    Linear.comp_smul]
  refine congrArg (_ • ·) ?_
  unfold bigonHom
  cases hs : D.isPositive c
  · exact (isVerticalChange_bigonMate M hx (B := insert c B) (C := B) (c := c)
      (by simp [IsDisorientedAt, hs]) (by simp [IsDisorientedAt, hs, hc])
      fun d hd => by simp [hd]).stateHom_comp_edge_symm hchi.symm
  · exact (isVerticalChange_bigonMate M hx (B := B) (C := insert c B) (c := c)
      (by simp [IsDisorientedAt, hs, hc]) (by simp [IsDisorientedAt, hs])
      fun d hd => by simp [hd]).stateHom_comp_edge hchi

end Canon.ClarkMorrisonWalker

end
