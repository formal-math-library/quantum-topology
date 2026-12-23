import Canon.Other.Proofs.Knot.Families.RationalTangle
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SmoothingSum.Basic
import Mathlib.Data.Finset.Sum

/-!
# The state sum of a rational tangle

The ends of a tangle are capped off by a pairing. The state sums of a rational tangle, one for each
pairing, are one linear combination of those of the tangles `0` and `∞`: adding tangles multiplies
these pairs of coefficients and a quarter turn exchanges them. So any set of pairs that both
operations keep bounds the state sums of all two-bridge diagrams.
-/

open Finset

namespace Canon.UnorientedVirtualTangleDiagram

variable {n m : ℕ} {R : Type*} [CommRing R] (a b d : R)

/-- A pairing of the ends: an involution without fixed points. -/
def IsPairing (π : Fin n → Fin n) : Prop := π.Involutive ∧ ∀ i, π i ≠ i

/-- The smoothing of a state together with a pairing of the ends. -/
def capPartner (T : UnorientedVirtualTangleDiagram n) (B : Finset (Fin T.numCrossings))
    (π : Fin n → Fin n) :
    (Fin T.numCrossings × Fin 4) ⊕ Fin n → (Fin T.numCrossings × Fin 4) ⊕ Fin n
  | .inl x => T.smoothPartner B (.inl x)
  | .inr i => .inr (π i)

/-- The circles of a state whose ends are capped off by a pairing. -/
def capCircles (T : UnorientedVirtualTangleDiagram n) (B : Finset (Fin T.numCrossings))
    (π : Fin n → Fin n) : ℕ :=
  numClassesUnder T.edge (T.capPartner B π) + T.numFreeCircles

/-- The state sum of a tangle whose ends are capped off by a pairing. -/
def capSum (T : UnorientedVirtualTangleDiagram n) (π : Fin n → Fin n) : R :=
  ∑ B : Finset (Fin T.numCrossings),
    a ^ (T.numCrossings - B.card) * b ^ B.card * d ^ T.capCircles B π

variable {π : Fin n → Fin n} (T : UnorientedVirtualTangleDiagram n)

theorem exists_smoothPartner_inl (B : Finset (Fin T.numCrossings))
    (x : Fin T.numCrossings × Fin 4) :
    ∃ y, T.smoothPartner B (.inl x) = .inl y ∧ T.smoothPartner B (.inl y) = .inl x ∧ y ≠ x := by
  obtain ⟨c, s⟩ := x
  refine ⟨_, rfl, ?_⟩
  simp only [smoothPartner, Sum.inl.injEq, Prod.mk.injEq, true_and, ne_eq]
  by_cases hc : c ∈ B <;> simp only [hc, if_true, if_false] <;> revert s <;> decide

theorem capPartner_involutive (hπ : IsPairing π) (B : Finset (Fin T.numCrossings)) :
    (T.capPartner B π).Involutive := by
  rintro (x | i)
  · obtain ⟨y, h₁, h₂, -⟩ := T.exists_smoothPartner_inl B x
    show T.capPartner B π (T.smoothPartner B (.inl x)) = _
    rw [h₁]
    exact h₂
  · exact congrArg Sum.inr (hπ.1 i)

theorem capPartner_ne (hπ : IsPairing π) (B : Finset (Fin T.numCrossings))
    (x : (Fin T.numCrossings × Fin 4) ⊕ Fin n) : T.capPartner B π x ≠ x := by
  obtain x | i := x
  · obtain ⟨y, h₁, -, h₃⟩ := T.exists_smoothPartner_inl B x
    show T.smoothPartner B (.inl x) ≠ _
    rw [h₁]
    exact fun e => h₃ (Sum.inl_injective e)
  · exact fun h => hπ.2 i (Sum.inr_injective h)

theorem smoothingSum_toUnorientedDiagram (D : UnorientedVirtualTangleDiagram 0) :
    D.toUnorientedDiagram.smoothingSum a b d = D.capSum a b d id := by
  refine sum_congr rfl fun B _ => ?_
  congr 2
  refine congrArg (· + _) (numClassesUnder_congr (Equiv.sumEmpty _ (Fin 0)).symm ?_ ?_)
  · intro x
    exact Equiv.symm_apply_apply _ _
  · intro x
    rfl

/-- Renumbering the ends conjugates the pairing. -/
theorem capSum_renumberEnds (e : Fin n ≃ Fin m) (π : Fin m → Fin m) :
    (T.renumberEnds e).capSum a b d π = T.capSum a b d (e.symm ∘ π ∘ e) := by
  refine sum_congr rfl fun B _ => ?_
  congr 2
  refine congrArg (· + _)
    (numClassesUnder_congr (Equiv.sumCongr (Equiv.refl _) e) (fun x => ?_) fun x => ?_).symm
  · exact ((Equiv.permCongr_apply _ _ _).trans
      (congrArg (fun z => Equiv.sumCongr (Equiv.refl _) e (T.edge z))
        (Equiv.symm_apply_apply _ x))).symm
  · obtain y | i := x
    · rfl
    · exact congrArg Sum.inr (e.apply_symm_apply _)

/-- The pairing of `n + 2` ends that joins the last two and pairs the others by `π`. -/
def extendPairing (π : Fin n → Fin n) : Fin (n + 2) → Fin (n + 2) :=
  Fin.addCases (fun i => Fin.castAdd 2 (π i)) fun j => Fin.natAdd n (j + 1)

theorem IsPairing.extend (hπ : IsPairing π) : IsPairing (extendPairing π) := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [extendPairing, hπ.1 i]
  · simp [extendPairing, add_assoc]
  · simpa [extendPairing] using hπ.2 i
  · simp [extendPairing]

theorem IsPairing.conj (hπ : IsPairing π) (e : Fin m ≃ Fin n) :
    IsPairing (e.symm ∘ π ∘ e) :=
  ⟨fun i => by simp [hπ.1 (e i)], fun i h => hπ.2 (e i) (by
    simpa using congrArg e h)⟩

/-- Joining the last two ends is capping them off by an arc. -/
theorem capSum_joinLastEnds (D : UnorientedVirtualTangleDiagram (n + 2)) (hπ : IsPairing π) :
    D.joinLastEnds.capSum a b d π = D.capSum a b d (extendPairing π) := by
  classical
  refine sum_congr rfl fun B _ => ?_
  congr 2
  set A := (Fin D.numCrossings × Fin 4) ⊕ Fin (n + 2)
  let p : A := .inr (Fin.natAdd n 0)
  let q : A := .inr (Fin.natAdd n 1)
  have hp : p = .inr ⟨n, by omega⟩ := congrArg Sum.inr (Fin.ext (by simp))
  have hq : q = .inr ⟨n + 1, by omega⟩ := congrArg Sum.inr (Fin.ext (by simp))
  let ι : (Fin D.numCrossings × Fin 4) ⊕ Fin n → A := keepEnds D.numCrossings
  let g : A → A := D.capPartner B (extendPairing π)
  let h : A → A := Sum.elim Sum.inl (Fin.addCases (fun i => Sum.inr (Fin.castAdd 2 i))
    fun j => Sum.inr (Fin.natAdd n (j + 1)))
  have hι : ι.Injective := fun x y e =>
    (dropEnds_keepEnds x x).symm.trans ((congrArg (dropEnds x) e).trans (dropEnds_keepEnds x y))
  have out : ∀ x : A, x ∈ Set.range ι ∨ x = p ∨ x = q := by
    rintro (x | i)
    · exact .inl ⟨.inl x, rfl⟩
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · exact .inl ⟨.inr i, rfl⟩
      · fin_cases j
        exacts [.inr (.inl rfl), .inr (.inr rfl)]
  have hpn : p ∉ Set.range ι := fun ⟨y, hy⟩ => keepEnds_ne y _ (by simp) hy
  have hqn : q ∉ Set.range ι := fun ⟨y, hy⟩ => keepEnds_ne y _ (by simp) hy
  have hhp : h p = q := by simp [h, p, q]
  have hhq : h q = p := by simp [h, p, q]
  have H : IsStopAt g h ι := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (x | i) <;> simp [h, ι, keepEnds]
    · intro x hx
      rcases out x with hx' | rfl | rfl
      · exact absurd hx' hx
      · simp [h, g, p, capPartner, extendPairing]
      · simp [h, g, q, capPartner, extendPairing]
    · rintro (x | i)
      · exact ⟨.inl _, rfl⟩
      · exact ⟨.inr (π i), by simp [ι, keepEnds, g, capPartner, extendPairing]⟩
  have hlost : H.numLost D.edge = if D.edge p = q then 1 else 0 := by
    have step : ∀ x : A, x = p ∨ x = q → D.edge p ≠ q →
        ∃ y, generatedSetoid D.edge h x (ι y) := by
      intro x hx hne
      have : D.edge x ∈ Set.range ι := by
        rcases out (D.edge x) with h' | h' | h'
        · exact h'
        all_goals
          rcases hx with rfl | rfl
          all_goals first
            | exact absurd h' (D.edge_ne _)
            | exact absurd h' hne
            | exact absurd ((congrArg D.edge h').symm.trans (D.edge_edge _)) hne
      obtain ⟨y, hy⟩ := this
      exact ⟨y, .rel _ _ (.inl hy.symm)⟩
    unfold IsStopAt.numLost
    split_ifs with hpq
    · have hqp : D.edge q = p := by rw [← hpq, D.edge_edge]
      have inv : ∀ x y, generatedSetoid D.edge h x y → ((x = p ∨ x = q) ↔ (y = p ∨ y = q)) := by
        intro x y hxy
        induction hxy with
        | rel x y r =>
          have hh : h.Involutive := by
            rintro (z | i)
            · rfl
            · refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [h, add_assoc]
          rcases r with rfl | rfl
          · constructor
            · rintro (rfl | rfl) <;> simp [hpq, hqp]
            · rintro (e | e) <;> [right; left] <;>
                exact (D.edge_edge x).symm.trans ((congrArg D.edge e).trans (by assumption))
          · constructor
            · rintro (rfl | rfl) <;> simp [hhp, hhq]
            · rintro (e | e) <;> [right; left] <;>
                exact (hh x).symm.trans ((congrArg h e).trans (by assumption))
        | refl x => exact Iff.rfl
        | symm x y _ ih => exact ih.symm
        | trans x y z _ _ i₁ i₂ => exact i₁.trans i₂
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨⟨Quotient.mk _ p, fun y hy => ?_⟩⟩⟩
      · rintro ⟨x, hx⟩ ⟨y, hy⟩
        refine Subtype.ext ?_
        induction x using Quotient.inductionOn with | _ x => ?_
        induction y using Quotient.inductionOn with | _ y => ?_
        have key : ∀ z, (∀ w, Quotient.mk (generatedSetoid D.edge h) z ≠ Quotient.mk _ (ι w)) →
            generatedSetoid D.edge h p z := by
          intro z hz
          rcases out z with ⟨w, rfl⟩ | rfl | rfl
          · exact absurd rfl (hz w)
          · exact .refl _
          · exact .rel _ _ (.inr hhp)
        exact Quotient.sound (.trans _ _ _ (.symm _ _ (key x hx)) (key y hy))
      · rcases (inv _ _ (Quotient.exact hy)).1 (.inl rfl) with e | e
        exacts [hpn ⟨y, e⟩, hqn ⟨y, e⟩]
    · refine Nat.card_eq_zero.2 (.inl ⟨fun ⟨x, hx⟩ => ?_⟩)
      induction x using Quotient.inductionOn with | _ x => ?_
      rcases out x with ⟨w, rfl⟩ | h' | h'
      · exact hx w rfl
      · obtain ⟨y, hy⟩ := step x (.inl h') hpq
        exact hx y (Quotient.sound hy)
      · obtain ⟨y, hy⟩ := step x (.inr h') hpq
        exact hx y (Quotient.sound hy)
  have key := H.card_quotient_eq (f := D.edge) (g := g) (f' := D.joinLastEnds.edge)
    (g' := D.joinLastEnds.capPartner B π) hι D.edge_edge D.edge_ne
    (capPartner_involutive D hπ.extend B) (capPartner_ne D hπ.extend B) ?_
    D.joinLastEnds.edge_ne ?_
  · rw [hlost] at key
    show numClassesUnder D.joinLastEnds.edge (D.joinLastEnds.capPartner B π) + (D.numFreeCircles +
      if D.edge (.inr ⟨n, _⟩) = .inr ⟨n + 1, _⟩ then 1 else 0) =
        numClassesUnder D.edge (D.capPartner B (extendPairing π)) + D.numFreeCircles
    rw [numClassesUnder_eq_card_quotient D.joinLastEnds.edge.injective
      (capPartner_involutive _ hπ B).injective,
      numClassesUnder_eq_card_quotient D.edge.injective
      (capPartner_involutive D hπ.extend B).injective, key, ← hp, ← hq]
    exact (by omega : ∀ p f l : ℕ, p + (f + l) = p + l + f) _ _ _
  · intro y
    show generatedSetoid D.edge h (ι y) (keepEnds _ (dropEnds y (D.throughJoin y)))
    rw [(D.throughJoin_spec y).1]
    unfold throughJoin
    simp only
    split_ifs with h₁ h₂
    · refine .trans _ _ _ (.rel _ _ (.inl rfl)) (.trans _ _ _ (.rel _ _ (.inr rfl))
        (.rel _ _ (.inl ?_)))
      show D.edge (h (D.edge (ι y))) = _
      rw [show D.edge (ι y) = p from h₁.trans hp.symm, hhp, hq]
    · refine .trans _ _ _ (.rel _ _ (.inl rfl)) (.trans _ _ _ (.rel _ _ (.inr rfl))
        (.rel _ _ (.inl ?_)))
      show D.edge (h (D.edge (ι y))) = _
      rw [show D.edge (ι y) = q from h₂.trans hq.symm, hhq, hp]
    · exact .rel _ _ (.inl rfl)
  · rintro (x | i)
    · rfl
    · simp [ι, keepEnds, g, capPartner, extendPairing]

/-- The pairing of the ends of two tangles drawn apart, on slots and ends kept apart. -/
def apartPartner (T : UnorientedVirtualTangleDiagram n) (S : UnorientedVirtualTangleDiagram m)
    (B : Finset (Fin T.numCrossings)) (B' : Finset (Fin S.numCrossings))
    (π : Fin (n + m) → Fin (n + m)) :
    ((Fin T.numCrossings × Fin 4) ⊕ Fin n) ⊕ ((Fin S.numCrossings × Fin 4) ⊕ Fin m) →
      ((Fin T.numCrossings × Fin 4) ⊕ Fin n) ⊕ ((Fin S.numCrossings × Fin 4) ⊕ Fin m)
  | .inl (.inl x) => .inl (T.smoothPartner B (.inl x))
  | .inr (.inl x) => .inr (S.smoothPartner B' (.inl x))
  | .inl (.inr i) => Fin.addCases (fun k => .inl (.inr k)) (fun k => .inr (.inr k))
      (π (Fin.castAdd m i))
  | .inr (.inr i) => Fin.addCases (fun k => .inl (.inr k)) (fun k => .inr (.inr k))
      (π (Fin.natAdd n i))

/-- The states of two tangles drawn apart are pairs of states. -/
theorem capSum_juxtapose (S : UnorientedVirtualTangleDiagram m) (π : Fin (n + m) → Fin (n + m)) :
    (T.juxtapose S).capSum a b d π =
      ∑ B : Finset (Fin T.numCrossings), ∑ B' : Finset (Fin S.numCrossings),
        a ^ (T.numCrossings - B.card) * b ^ B.card *
          (a ^ (S.numCrossings - B'.card) * b ^ B'.card) *
        d ^ (numClassesUnder (Sum.map T.edge S.edge) (apartPartner T S B B' π) +
          (T.numFreeCircles + S.numFreeCircles)) := by
  rw [← Fintype.sum_prod_type']
  let e : Finset (Fin T.numCrossings) × Finset (Fin S.numCrossings) ≃
      Finset (Fin (T.numCrossings + S.numCrossings)) :=
    Finset.sumEquiv.toEquiv.symm.trans finSumFinEquiv.finsetCongr
  refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
  obtain ⟨B, B'⟩ := p
  have he : e (B, B') = (B.disjSum B').map finSumFinEquiv.toEmbedding := rfl
  have hcard : (e (B, B')).card = B.card + B'.card := by rw [he, card_map, card_disjSum]
  have hl : ∀ c, finSumFinEquiv (Sum.inl c) ∈ e (B, B') ↔ c ∈ B := fun c => by simp [he]
  have hr : ∀ c, finSumFinEquiv (Sum.inr c) ∈ e (B, B') ↔ c ∈ B' := fun c => by simp [he]
  have hB : B.card ≤ T.numCrossings := (card_le_univ B).trans_eq (Fintype.card_fin _)
  have hB' : B'.card ≤ S.numCrossings := (card_le_univ B').trans_eq (Fintype.card_fin _)
  show _ = a ^ (T.numCrossings + S.numCrossings - (e (B, B')).card) * b ^ (e (B, B')).card *
    d ^ (numClassesUnder (T.juxtapose S).edge ((T.juxtapose S).capPartner (e (B, B')) π) +
      (T.numFreeCircles + S.numFreeCircles))
  rw [numClassesUnder_congr (juxtaposeEquiv T.numCrossings S.numCrossings n m)
    (f' := (T.juxtapose S).edge) (g' := (T.juxtapose S).capPartner (e (B, B')) π)
    (f := Sum.map T.edge S.edge) (g := apartPartner T S B B' π) ?_ ?_, hcard,
    show T.numCrossings + S.numCrossings - (B.card + B'.card) =
      (T.numCrossings - B.card) + (S.numCrossings - B'.card) by omega, pow_add, pow_add]
  · simp only [pow_add]; ac_rfl
  · intro x
    exact ((Equiv.permCongr_apply _ _ _).trans
      (congrArg (fun z => juxtaposeEquiv _ _ n m (Equiv.sumCongr T.edge S.edge z))
        (Equiv.symm_apply_apply _ x))).symm
  · have hends : ∀ k, juxtaposeEquiv T.numCrossings S.numCrossings n m
        (Fin.addCases (fun k => Sum.inl (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) k) =
          Sum.inr k := fun k =>
      Fin.addCases (fun i => by simp [juxtaposeEquiv]) (fun i => by simp [juxtaposeEquiv]) k
    rintro ((⟨c, s⟩ | i) | (⟨c, s⟩ | i))
    · simp [apartPartner, juxtaposeEquiv, capPartner, smoothPartner, ← hl c]
      rfl
    · exact (hends _).trans (by simp [capPartner, juxtaposeEquiv]; rfl)
    · simp [apartPartner, juxtaposeEquiv, capPartner, smoothPartner, ← hr c]
      rfl
    · exact (hends _).trans (by simp [capPartner, juxtaposeEquiv]; rfl)

/-- Two tangles drawn apart may be numbered in either order. -/
theorem capSum_juxtapose_comm (S : UnorientedVirtualTangleDiagram m) (π : Fin (n + m)
    → Fin (n + m)) :
    (T.juxtapose S).capSum a b d π =
      (S.juxtapose T).capSum a b d (finAddFlip ∘ π ∘ finAddFlip) := by
  rw [capSum_juxtapose, capSum_juxtapose, sum_comm]
  refine sum_congr rfl fun B' _ => sum_congr rfl fun B _ => ?_
  rw [numClassesUnder_congr (Equiv.sumComm _ _) (f := Sum.map T.edge S.edge)
    (g := apartPartner T S B B' π) (f' := Sum.map S.edge T.edge)
    (g' := apartPartner S T B' B (finAddFlip ∘ π ∘ finAddFlip)), add_comm T.numFreeCircles]
  · ring
  · rintro (x | x) <;> rfl
  · rintro ((x | i) | (x | i)) <;> try rfl
    all_goals
      simp only [apartPartner, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
        Function.comp_apply, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) (π _) <;> simp

variable {T}

/-- A tangle drawn beside `S` enters linearly, through pairings that do not depend on it. -/
theorem exists_capSum_juxtapose (S : UnorientedVirtualTangleDiagram m) {π : Fin (4 + m)
    → Fin (4 + m)}
    (hπ : IsPairing π) :
    ∃ (w : Finset (Fin S.numCrossings) → R) (ρ : Finset (Fin S.numCrossings) → Fin 4 → Fin 4),
      (∀ B', IsPairing (ρ B')) ∧ ∀ T : UnorientedVirtualTangleDiagram 4,
        (T.juxtapose S).capSum a b d π = ∑ B', w B' * T.capSum a b d (ρ B') := by
  classical
  let C := (Fin S.numCrossings × Fin 4) ⊕ Fin m
  let un : Fin (4 + m) → Fin 4 ⊕ C := Fin.addCases Sum.inl fun k => Sum.inr (Sum.inr k)
  let back : Fin 4 ⊕ C → Option (Fin (4 + m)) := Sum.elim (fun i => some (Fin.castAdd m i))
    (Sum.elim (fun _ => none) fun k => some (Fin.natAdd 4 k))
  let f : Finset (Fin S.numCrossings) → Fin 4 ⊕ C → Fin 4 ⊕ C := fun B' =>
    Sum.elim (fun i => un (π (Fin.castAdd m i))) (Sum.elim
      (fun x => Sum.inr (S.smoothPartner B' (.inl x))) fun k => un (π (Fin.natAdd 4 k)))
  have hun : ∀ B' k, f B' (un k) = un (π k) := fun B' k =>
    Fin.addCases (fun i => by simp [un, f]) (fun i => by simp [un, f]) k
  have hun' : Function.Injective un := by
    refine Function.LeftInverse.injective (g := fun z => (back z).getD (Fin.castAdd m 0)) ?_
    exact fun k => Fin.addCases (fun i => by simp [un, back]) (fun i => by simp [un, back]) k
  have cases' : ∀ z : Fin 4 ⊕ C, (∃ k, z = un k) ∨ ∃ x, z = .inr (.inl x) := by
    rintro (i | x | k)
    exacts [.inl ⟨Fin.castAdd m i, by simp [un]⟩, .inr ⟨x, rfl⟩,
      .inl ⟨Fin.natAdd 4 k, by simp [un]⟩]
  have hf : ∀ B', (f B').Involutive := fun B' z => by
    rcases cases' z with ⟨k, rfl⟩ | ⟨⟨c, s⟩, rfl⟩
    · rw [hun, hun, hπ.1]
    · obtain ⟨y, h₁, h₂, -⟩ := S.exists_smoothPartner_inl B' (c, s)
      show f B' (.inr (S.smoothPartner B' (.inl (c, s)))) = _
      rw [h₁]
      exact congrArg Sum.inr h₂
  have hf₀ : ∀ B' z, f B' z ≠ z := fun B' z => by
    rcases cases' z with ⟨k, rfl⟩ | ⟨⟨c, s⟩, rfl⟩
    · rw [hun]
      exact fun e => hπ.2 k (hun' e)
    · obtain ⟨y, h₁, -, h₃⟩ := S.exists_smoothPartner_inl B' (c, s)
      show Sum.inr (S.smoothPartner B' (.inl (c, s))) ≠ _
      rw [h₁]
      exact fun e => h₃ (Sum.inl_injective (Sum.inr_injective e))
  let g : Fin 4 ⊕ C → Fin 4 ⊕ C := Sum.map ![1, 0, 3, 2] S.edge
  let h : Fin 4 ⊕ C → Fin 4 ⊕ C := Sum.map id S.edge
  have hg : g.Involutive := by
    rintro (i | x)
    · exact congrArg Sum.inl (by fin_cases i <;> rfl)
    · exact congrArg Sum.inr (S.edge_edge x)
  have hg₀ : ∀ z, g z ≠ z := by
    rintro (i | x) e
    · exact (by decide : ∀ j : Fin 4, ![1, 0, 3, 2] j ≠ j) i (Sum.inl_injective e)
    · exact S.edge_ne x (Sum.inr_injective e)
  have H : IsStopAt g h (Sum.inl : Fin 4 → Fin 4 ⊕ C) :=
    ⟨fun _ => rfl, fun z hz => by
      obtain i | x := z
      · exact absurd ⟨i, rfl⟩ hz
      · rfl, fun i => ⟨_, rfl⟩⟩
  have exit : ∀ B' i, ∃! j, j ≠ i ∧ generatedSetoid (f B') h (.inl i) (.inl j) := fun B' i =>
    H.existsUnique_exit Sum.inl_injective (hf B') (hf₀ B') hg hg₀ i
  choose ρ hρ using fun B' i => (exit B' i).exists
  have hρp : ∀ B', IsPairing (ρ B') := fun B' => ⟨fun i =>
    ((exit B' (ρ B' i)).unique (hρ B' (ρ B' i)) ⟨(hρ B' i).1.symm, .symm _ _ (hρ B' i).2⟩),
    fun i => (hρ B' i).1⟩
  refine ⟨fun B' => a ^ (S.numCrossings - B'.card) * b ^ B'.card *
    d ^ (H.numLost (f B') + S.numFreeCircles), ρ, hρp, fun T => ?_⟩
  rw [capSum_juxtapose, sum_comm]
  refine sum_congr rfl fun B' _ => ?_
  rw [capSum, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  let A := ((Fin T.numCrossings × Fin 4) ⊕ Fin 4) ⊕ C
  let G : A → A := Sum.map T.edge S.edge
  let h' : A → A := Sum.map id S.edge
  let lift : Fin 4 ⊕ C → A := Sum.map Sum.inr id
  let ret : A → Fin 4 ⊕ C := Sum.elim (Sum.elim (fun _ => .inl 0) Sum.inl) Sum.inr
  have hunl : ∀ k : Fin (4 + m), lift (un k) =
      (Fin.addCases (fun i => .inl (.inr i)) (fun i => .inr (.inr i)) k : A) :=
    fun k => Fin.addCases (fun i => by simp [lift, un]) (fun i => by simp [lift, un]) k
  have hlift : ∀ z, lift (f B' z) = apartPartner T S B B' π (lift z) := by
    rintro (i | x | k)
    exacts [hunl _, rfl, hunl _]
  have hret : ∀ z, ret (lift z) = z := by rintro (i | z) <;> rfl
  have hA : IsStopAt G h' (Sum.inl : (Fin T.numCrossings × Fin 4) ⊕ Fin 4 → A) :=
    ⟨fun _ => rfl, fun z hz => by
      obtain i | x := z
      · exact absurd ⟨i, rfl⟩ hz
      · rfl, fun i => ⟨_, rfl⟩⟩
  have hP : ∀ z : A, (∃ y, z = .inl (.inl y)) ∨ ∃ u, z = lift u := by
    rintro ((y | i) | x)
    exacts [.inl ⟨y, rfl⟩, .inr ⟨.inl i, rfl⟩, .inr ⟨.inr x, rfl⟩]
  have hinv : (apartPartner T S B B' π).Involutive := fun z => by
    rcases hP z with ⟨⟨c, s⟩, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨y, h₁, h₂, -⟩ := T.exists_smoothPartner_inl B (c, s)
      show apartPartner T S B B' π (.inl (T.smoothPartner B (.inl (c, s)))) = _
      rw [h₁]
      exact congrArg Sum.inl h₂
    · rw [← hlift, ← hlift, hf]
  have hne : ∀ z, apartPartner T S B B' π z ≠ z := fun z => by
    rcases hP z with ⟨⟨c, s⟩, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨y, h₁, -, h₃⟩ := T.exists_smoothPartner_inl B (c, s)
      show Sum.inl (T.smoothPartner B (.inl (c, s))) ≠ _
      rw [h₁]
      exact fun e => h₃ (Sum.inl_injective (Sum.inl_injective e))
    · exact fun e => hf₀ B' u ((hret _).symm.trans ((congrArg ret ((hlift u).trans e)).trans
        (hret u)))
  have toA : ∀ u v, generatedSetoid (f B') h u v →
      generatedSetoid (apartPartner T S B B' π) h' (lift u) (lift v) := fun u v huv =>
    generatedSetoid_map lift (fun z => .rel _ _ (.inl (hlift z).symm))
      (fun z => .rel _ _ (.inr (by obtain i | x := z <;> rfl))) huv
  have ofA : ∀ x y, generatedSetoid (apartPartner T S B B' π) h' x y →
      generatedSetoid (f B') h (ret x) (ret y) := fun x y hxy => by
    refine generatedSetoid_map ret (fun z => ?_) (fun z => ?_) hxy
    · rcases hP z with ⟨y, rfl⟩ | ⟨u, rfl⟩
      · exact .refl _
      · rw [← hlift, hret, hret]
        exact .rel _ _ (.inl rfl)
    · obtain y | x := z
      · exact .refl _
      · exact .rel _ _ (.inr rfl)
  have key := hA.card_quotient_eq (f := apartPartner T S B B' π) (g := G)
    (f' := T.capPartner B (ρ B')) (g' := T.edge) Sum.inl_injective hinv hne
    (by rintro (x | x) <;> simp [G, T.edge_edge, S.edge_edge])
    (by rintro (x | x) <;> simp [G, T.edge_ne, S.edge_ne])
    (by
      rintro (x | i)
      · exact .rel _ _ (.inl rfl)
      · exact toA _ _ (hρ B' i).2)
    (capPartner_ne T (hρp B') B) fun _ => rfl
  have hlost : hA.numLost (apartPartner T S B B' π) = H.numLost (f B') := by
    let F : {q : Quotient (generatedSetoid (f B') h) // ∀ i, q ≠ Quotient.mk _ (.inl i)} →
        {q : Quotient (generatedSetoid (apartPartner T S B B' π) h') //
          ∀ y, q ≠ Quotient.mk _ (.inl y)} := fun q =>
      ⟨Quotient.map' lift toA q.1, fun y e => by
        obtain ⟨q, hq⟩ := q
        induction q using Quotient.inductionOn with | _ u => ?_
        have := ofA _ _ (Quotient.exact e)
        rw [hret] at this
        obtain x | i := y
        exacts [hq 0 (Quotient.sound this), hq i (Quotient.sound this)]⟩
    refine (Nat.card_eq_of_bijective F ⟨?_, ?_⟩).symm
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ e
      refine Subtype.ext ?_
      induction p using Quotient.inductionOn with | _ u => ?_
      induction q using Quotient.inductionOn with | _ v => ?_
      have := ofA _ _ (Quotient.exact (congrArg Subtype.val e))
      rw [hret, hret] at this
      exact Quotient.sound this
    · rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn with | _ z => ?_
      obtain y | x := z
      · exact absurd rfl (hq y)
      · refine ⟨⟨Quotient.mk _ (.inr x), fun i e => hq (.inr i) ?_⟩, rfl⟩
        exact Quotient.sound (toA _ _ (Quotient.exact e))
  have swap : ∀ {α : Type} (p q : α → α), generatedSetoid p q = generatedSetoid q p :=
    fun p q => le_antisymm
      (fun _ _ e => generatedSetoid_map (f' := q) (g' := p) id
        (fun z => .rel _ _ (.inr rfl)) (fun z => .rel _ _ (.inl rfl)) e)
      (fun _ _ e => generatedSetoid_map (f' := p) (g' := q) id
        (fun z => .rel _ _ (.inr rfl)) (fun z => .rel _ _ (.inl rfl)) e)
  rw [numClassesUnder_eq_card_quotient (Sum.map_injective.2 ⟨T.edge.injective, S.edge.injective⟩)
      hinv.injective, capCircles,
    numClassesUnder_eq_card_quotient T.edge.injective (capPartner_involutive T (hρp B')
      B).injective,
    swap (Sum.map T.edge S.edge), key, hlost, swap T.edge]
  simp only [pow_add]
  ring

variable (T)

theorem capSum_of_numCrossings_eq_zero (h : T.numCrossings = 0) (π : Fin n → Fin n) :
    T.capSum a b d π = d ^ T.capCircles ∅ π := by
  have : IsEmpty (Fin T.numCrossings) := by rw [h]; infer_instance
  rw [capSum, Fintype.sum_unique]
  simp [Subsingleton.elim default (∅ : Finset (Fin T.numCrossings)), h]

/-- The state sums of a tangle are `v.1` times those of `0` plus `v.2` times those of `∞`. -/
def IsCombination (T : UnorientedVirtualTangleDiagram 4) (v : R × R) : Prop :=
  ∀ π : Fin 4 → Fin 4, IsPairing π → T.capSum a b d π =
    v.1 * zeroTangle.capSum a b d π + v.2 * inftyTangle.capSum a b d π

/-- The product of pairs of coefficients that adding tangles gives. -/
def combMul (v w : R × R) : R × R :=
  (v.1 * w.1, v.1 * w.2 + v.2 * w.1 + d * v.2 * w.2)

variable {T}

theorem pairing_cases : ∀ π : Fin 4 → Fin 4, IsPairing π →
    π = ![1, 0, 3, 2] ∨ π = ![3, 2, 1, 0] ∨ π = ![2, 3, 0, 1] := by
  unfold IsPairing Function.Involutive; decide +kernel

theorem trivialTangle_sums : ∀ π : Fin 4 → Fin 4, IsPairing π →
    (zeroTangle.sum zeroTangle).capSum a b d π = zeroTangle.capSum a b d π ∧
    (zeroTangle.sum inftyTangle).capSum a b d π = inftyTangle.capSum a b d π ∧
    (inftyTangle.sum zeroTangle).capSum a b d π = inftyTangle.capSum a b d π ∧
    (inftyTangle.sum inftyTangle).capSum a b d π = d * inftyTangle.capSum a b d π := by
  intro π hπ
  simp only [capSum_of_numCrossings_eq_zero a b d zeroTangle rfl,
    capSum_of_numCrossings_eq_zero a b d inftyTangle rfl,
    capSum_of_numCrossings_eq_zero a b d (zeroTangle.sum zeroTangle) rfl,
    capSum_of_numCrossings_eq_zero a b d (zeroTangle.sum inftyTangle) rfl,
    capSum_of_numCrossings_eq_zero a b d (inftyTangle.sum zeroTangle) rfl,
    capSum_of_numCrossings_eq_zero a b d (inftyTangle.sum inftyTangle) rfl, ← pow_succ']
  rcases pairing_cases π hπ with rfl | rfl | rfl <;>
    refine ⟨congrArg _ ?_, congrArg _ ?_, congrArg _ ?_, congrArg _ ?_⟩ <;> decide +kernel

theorem trivialTangle_turns : ∀ π : Fin 4 → Fin 4, IsPairing π →
    zeroTangle.quarterTurn.capSum a b d π = inftyTangle.capSum a b d π ∧
    inftyTangle.quarterTurn.capSum a b d π = zeroTangle.capSum a b d π ∧
    zeroTangle.quarterTurnBack.capSum a b d π = inftyTangle.capSum a b d π ∧
    inftyTangle.quarterTurnBack.capSum a b d π = zeroTangle.capSum a b d π := by
  intro π hπ
  simp only [capSum_of_numCrossings_eq_zero a b d zeroTangle rfl,
    capSum_of_numCrossings_eq_zero a b d inftyTangle rfl,
    capSum_of_numCrossings_eq_zero a b d zeroTangle.quarterTurn rfl,
    capSum_of_numCrossings_eq_zero a b d inftyTangle.quarterTurn rfl,
    capSum_of_numCrossings_eq_zero a b d zeroTangle.quarterTurnBack rfl,
    capSum_of_numCrossings_eq_zero a b d inftyTangle.quarterTurnBack rfl]
  rcases pairing_cases π hπ with rfl | rfl | rfl <;>
    refine ⟨congrArg _ ?_, congrArg _ ?_, congrArg _ ?_, congrArg _ ?_⟩ <;> decide +kernel

theorem isCombination_zeroTangle : IsCombination a b d zeroTangle (1, 0) :=
  fun π _ => by simp

theorem isCombination_inftyTangle : IsCombination a b d inftyTangle (0, 1) :=
  fun π _ => by simp

theorem isCombination_singleCrossing (positive : Bool) :
    IsCombination a b d (singleCrossing positive) (if positive then (b, a) else (a, b)) := by
  intro π hπ
  have hu : (univ : Finset (Finset (Fin 1))) = {∅, univ} := by decide
  have h : (singleCrossing positive).capSum a b d π =
      a * d ^ (singleCrossing positive).capCircles (∅ : Finset (Fin 1)) π +
        b * d ^ (singleCrossing positive).capCircles (univ : Finset (Fin 1)) π := by
    show ∑ B : Finset (Fin 1), a ^ (1 - B.card) * b ^ B.card * d ^ _ = _
    rw [hu, sum_pair (by decide)]
    simp
  rw [h, capSum_of_numCrossings_eq_zero _ _ _ _ rfl, capSum_of_numCrossings_eq_zero _ _ _ _ rfl]
  cases positive
  · refine congrArg₂ (fun i j => a * d ^ i + b * d ^ j) ?_ ?_ <;>
      rcases pairing_cases π hπ with rfl | rfl | rfl <;> decide +kernel
  · rw [add_comm]
    refine congrArg₂ (fun i j => b * d ^ i + a * d ^ j) ?_ ?_ <;>
      rcases pairing_cases π hπ with rfl | rfl | rfl <;> decide +kernel

variable {a b d} {v w : R × R} {T S : UnorientedVirtualTangleDiagram 4}

theorem capSum_sum (T S : UnorientedVirtualTangleDiagram 4) {π : Fin 4 → Fin 4}
    (hπ : IsPairing π) :
    (T.sum S).capSum a b d π = (T.juxtapose S).capSum a b d
      (sumOrder.symm ∘ extendPairing (extendPairing π) ∘ sumOrder) := by
  rw [sum, capSum_joinLastEnds _ _ _ _ hπ, capSum_joinLastEnds _ _ _ _ hπ.extend,
    capSum_renumberEnds]

theorem IsCombination.juxtapose_left (hT : IsCombination a b d T v)
    (S : UnorientedVirtualTangleDiagram 4) {π : Fin (4 + 4) → Fin (4 + 4)} (hπ : IsPairing π) :
    (T.juxtapose S).capSum a b d π = v.1 * (zeroTangle.juxtapose S).capSum a b d π +
      v.2 * (inftyTangle.juxtapose S).capSum a b d π := by
  obtain ⟨w, ρ, hρ, h⟩ := exists_capSum_juxtapose a b d S hπ
  rw [h, h, h, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun B _ => by rw [hT _ (hρ B)]; ring

theorem IsCombination.juxtapose_right (hS : IsCombination a b d S w)
    (T : UnorientedVirtualTangleDiagram 4) {π : Fin (4 + 4) → Fin (4 + 4)} (hπ : IsPairing π) :
    (T.juxtapose S).capSum a b d π = w.1 * (T.juxtapose zeroTangle).capSum a b d π +
      w.2 * (T.juxtapose inftyTangle).capSum a b d π := by
  have hflip : IsPairing (finAddFlip ∘ π ∘ finAddFlip) := by
    refine ⟨fun i => ?_, fun i e => hπ.2 (finAddFlip i) ?_⟩
    · have : ∀ j : Fin (4 + 4), (finAddFlip (finAddFlip j) : Fin (4 + 4)) = j := by decide
      simp [this, hπ.1 (finAddFlip i)]
    · have : ∀ j : Fin (4 + 4), (finAddFlip (finAddFlip j) : Fin (4 + 4)) = j := by decide
      rw [← this (π (finAddFlip i))]
      exact congrArg _ e
  rw [capSum_juxtapose_comm, capSum_juxtapose_comm a b d T, capSum_juxtapose_comm a b d T]
  exact hS.juxtapose_left T hflip

/-- Adding tangles multiplies the pairs of coefficients. -/
theorem IsCombination.sum (hT : IsCombination a b d T v) (hS : IsCombination a b d S w) :
    IsCombination a b d (T.sum S) (combMul d v w) := by
  intro π hπ
  have hτ := (hπ.extend.extend).conj sumOrder
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := trivialTangle_sums a b d π hπ
  rw [capSum_sum _ _ hπ, hT.juxtapose_left S hτ, hS.juxtapose_right _ hτ,
    hS.juxtapose_right _ hτ, ← capSum_sum _ _ hπ, ← capSum_sum _ _ hπ,
    ← capSum_sum _ _ hπ, ← capSum_sum _ _ hπ, h₀₀, h₀₁, h₁₀, h₁₁]
  simp only [combMul]
  ring

/-- A quarter turn exchanges the coefficients. -/
theorem IsCombination.quarterTurn (hT : IsCombination a b d T v) :
    IsCombination a b d T.quarterTurn v.swap ∧ IsCombination a b d T.quarterTurnBack v.swap := by
  refine ⟨fun π hπ => ?_, fun π hπ => ?_⟩ <;>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := trivialTangle_turns a b d π hπ
  · rw [UnorientedVirtualTangleDiagram.quarterTurn, capSum_renumberEnds, hT _ (hπ.conj _),
      ← capSum_renumberEnds, ← capSum_renumberEnds]
    rw [UnorientedVirtualTangleDiagram.quarterTurn] at h₁ h₂
    rw [h₁, h₂]
    simp [add_comm]
  · rw [quarterTurnBack, capSum_renumberEnds, hT _ (hπ.conj _), ← capSum_renumberEnds,
      ← capSum_renumberEnds]
    rw [quarterTurnBack] at h₃ h₄
    rw [h₃, h₄]
    simp [add_comm]

/-- If a set of pairs holds the unit and is kept by the exchange and by multiplying with a single
crossing, then every rational tangle has its coefficients there. -/
theorem exists_isCombination_rationalTangle {P : R × R → Prop} (h₀ : P (1, 0))
    (hswap : ∀ v, P v → P v.swap)
    (hmul : ∀ v, P v → P (combMul d v (a, b)) ∧ P (combMul d v (b, a))) (l : List ℤ) :
    ∃ v, P v ∧ IsCombination a b d (rationalTangle l) v := by
  have band : ∀ (z : ℤ), ∃ w, IsCombination a b d (integerTangle z) w ∧
      ∀ v, P v → P (combMul d v w) := by
    intro z
    suffices ∀ k : ℕ, ∃ w, IsCombination a b d ((fun T : UnorientedVirtualTangleDiagram 4 =>
        T.sum (singleCrossing (decide (0 < z))))^[k] zeroTangle) w ∧
        ∀ v, P v → P (combMul d v w) from this _
    intro k
    induction k with
    | zero => exact ⟨(1, 0), isCombination_zeroTangle a b d, fun v hv => by simpa [combMul]⟩
    | succ k ih =>
      obtain ⟨w, hw, hP⟩ := ih
      set c := decide (0 < z) with hc
      refine ⟨combMul d w (if c then (b, a) else (a, b)), ?_, fun v hv => ?_⟩
      · rw [Function.iterate_succ_apply']
        exact hw.sum (isCombination_singleCrossing a b d c)
      · have assoc : ∀ u : R × R, combMul d v (combMul d w u) = combMul d (combMul d v w) u :=
          fun u => Prod.ext (by simp [combMul]; ring) (by simp [combMul]; ring)
        rw [assoc]
        cases c
        exacts [(hmul _ (hP v hv)).1, (hmul _ (hP v hv)).2]
  suffices ∀ e, ∃ v, P v ∧ IsCombination a b d (rationalTangleAux e l) v from this true
  induction l with
  | nil =>
    intro e
    cases e
    exacts [⟨(1, 0), h₀, isCombination_zeroTangle a b d⟩,
      ⟨(0, 1), hswap _ h₀, isCombination_inftyTangle a b d⟩]
  | cons z l ih =>
    intro e
    cases e
    · obtain ⟨v, hv, hT⟩ := ih true
      obtain ⟨w, hw, hP⟩ := band (-z)
      exact ⟨_, hswap _ (hP _ (hswap _ hv)), ((hT.quarterTurn.2).sum hw).quarterTurn.1⟩
    · obtain ⟨v, hv, hT⟩ := ih false
      obtain ⟨w, hw, hP⟩ := band z
      exact ⟨_, hP _ hv, hT.sum hw⟩

/-- The state sum of a denominator closure, from the coefficients of the tangle. -/
theorem IsCombination.smoothingSum_denominatorClosure (hT : IsCombination a b d T v) :
    T.denominatorClosure.smoothingSum a b d = v.1 * d + v.2 * d ^ 2 := by
  have h0 : IsPairing (id : Fin 0 → Fin 0) := ⟨fun i => i.elim0, fun i => i.elim0⟩
  rw [denominatorClosure, smoothingSum_toUnorientedDiagram, capSum_joinLastEnds _ _ _ _ h0,
    capSum_joinLastEnds _ _ _ _ h0.extend, capSum_renumberEnds, hT _ (h0.extend.extend.conj _),
    capSum_of_numCrossings_eq_zero _ _ _ _ rfl, capSum_of_numCrossings_eq_zero _ _ _ _ rfl]
  refine congrArg₂ (fun i j => v.1 * i + v.2 * j) ?_ (congrArg _ ?_)
  · rw [show (zeroTangle.capCircles ∅ _) = 1 by decide +kernel, pow_one]
  · decide +kernel

/-- The state sum of a numerator closure, from the coefficients of the tangle. -/
theorem IsCombination.smoothingSum_numeratorClosure (hT : IsCombination a b d T v) :
    T.numeratorClosure.smoothingSum a b d = v.1 * d ^ 2 + v.2 * d := by
  have h0 : IsPairing (id : Fin 0 → Fin 0) := ⟨fun i => i.elim0, fun i => i.elim0⟩
  rw [numeratorClosure, smoothingSum_toUnorientedDiagram, capSum_joinLastEnds _ _ _ _ h0,
    capSum_joinLastEnds _ _ _ _ h0.extend, hT _ h0.extend.extend,
    capSum_of_numCrossings_eq_zero _ _ _ _ rfl, capSum_of_numCrossings_eq_zero _ _ _ _ rfl]
  refine congrArg₂ (fun i j => v.1 * i + v.2 * j) (congrArg _ ?_) ?_
  · decide +kernel
  · rw [show (inftyTangle.capCircles ∅ _) = 1 by decide +kernel, pow_one]

end Canon.UnorientedVirtualTangleDiagram
