import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Lift
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Moves
import Mathlib.Algebra.Group.Action.Prod

/-!
# Trails and their lifts

A trail is a sequence of diagrams with gauges of one system of labels, consecutive ones having
lifts that are joined by steps of no larger complexity. If one pairing fits all diagrams of a
trail, then lifting to the orbits of either end, and to both at once, joins the two ends below any
bound on their complexities.
-/

noncomputable section

open Function Relation

namespace Canon.PairedPoints

variable {P : Type} [DecidableEq P] (τ : Equiv.Perm P) {Γ : Type} [Group Γ] (ℓ : P → Γ)

/-- Two diagrams joined by steps, all the diagrams on the way being below a complexity. -/
def JoinedBelow (m : ℕ ×ₗ ℕ) : PairedPoints P → PairedPoints P → Prop :=
  ReflTransGen fun A B => A.Adjacent B τ ∧ A.complexity τ < m ∧ B.complexity τ < m

variable {τ} in
lemma Adjacent.symm {A B : PairedPoints P} (h : A.Adjacent B τ) : B.Adjacent A τ := Or.symm h

variable {τ} in
lemma JoinedBelow.symm {m : ℕ ×ₗ ℕ} {A B : PairedPoints P} (h : JoinedBelow τ m A B) :
    JoinedBelow τ m B A :=
  by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hr ih => exact ReflTransGen.head ⟨hr.1.symm, hr.2.2, hr.2.1⟩ ih

variable {τ} in
/-- A diagram with a gauge, lifted along elements over the points. -/
def liftAt (s : PairedPoints P × (P → Γ)) {Ω : Type} [MulAction Γ Ω] (w : P → Ω) :
    PairedPoints P :=
  s.1.liftKeep fun p => s.2 p • w p

/-- Two diagrams with gauges whose lifts are always joined no higher than they are. -/
def LiftStep (s t : PairedPoints P × (P → Γ)) : Prop :=
  ∀ (Ω : Type) [MulAction Γ Ω] (w : P → Ω), (∀ p, w (τ p) = ℓ p • w p) → ∀ m,
    (liftAt s w).complexity τ < m → (liftAt t w).complexity τ < m →
      JoinedBelow τ m (liftAt s w) (liftAt t w)

variable {τ ℓ} in
lemma LiftStep.symm {s t : PairedPoints P × (P → Γ)} (h : LiftStep τ ℓ s t) :
    LiftStep τ ℓ t s :=
  fun Ω _ w hw m ht hs => (h Ω w hw m hs ht).symm

/-- A sequence of lift steps inside a set of diagrams with gauges. -/
def Trail (S : Set (PairedPoints P × (P → Γ))) :
    PairedPoints P × (P → Γ) → PairedPoints P × (P → Γ) → Prop :=
  ReflTransGen fun s t => s ∈ S ∧ t ∈ S ∧ LiftStep τ ℓ s t

variable {τ ℓ} in
lemma Trail.symm {S : Set (PairedPoints P × (P → Γ))} {s t : PairedPoints P × (P → Γ)}
    (h : Trail τ ℓ S s t) : Trail τ ℓ S t s :=
  by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hr ih => exact ReflTransGen.head ⟨hr.2.1, hr.1, hr.2.2.symm⟩ ih

/-- The number of visits at crossings. -/
def numVisits (G : PairedPoints P) : ℕ := Nat.card {p // G.mate p ≠ p}

variable {τ ℓ}

/-- Lifting further erases visits unless it keeps all. -/
lemma liftKeep_eq_or_numVisits_lt [Finite P] (G : PairedPoints P) {Ω Ω' : Type} {w : P → Ω}
    {w' : P → Ω'} (h : ∀ p, w' (G.mate p) = w' p → w (G.mate p) = w p) :
    G.liftKeep w' = G.liftKeep w ∨ numVisits (G.liftKeep w') < numVisits (G.liftKeep w) := by
  classical
  by_cases hall : ∀ p, G.mate p ≠ p → w (G.mate p) = w p → w' (G.mate p) = w' p
  · refine Or.inl (G.liftKeep_congr fun p => ⟨h p, fun e => ?_⟩)
    by_cases hp : G.mate p = p
    · rw [hp]
    · exact hall p hp e
  · refine Or.inr ?_
    push Not at hall
    obtain ⟨p, hp, e, e'⟩ := hall
    have := Fintype.ofFinite P
    simp only [numVisits, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2
      ⟨p, by simp [G.liftKeep_mate_of_eq e, hp], by simp [G.liftKeep_mate_of_ne e']⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    by_cases hq' : w' (G.mate q) = w' q
    · rw [G.liftKeep_mate_of_eq hq'] at hq
      rwa [G.liftKeep_mate_of_eq (h q hq')]
    · exact absurd (G.liftKeep_mate_of_ne hq') hq

variable [Finite P] {S : Set (PairedPoints P × (P → Γ))}
  (hfit : ∀ (Ω : Type) [MulAction Γ Ω], ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A)
    (Φ : Γ → Ω → A) (B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ), IsActionCocycle Φ ∧
      ∀ t ∈ S, t.1.Fits τ (gaugeLabel τ ℓ t.2) Φ B)

include hfit

/-- Along a trail, the lifts to the orbits of its first diagram are joined below any bound on
that diagram's lift. -/
lemma Trail.joinedBelow_orbit {s e : PairedPoints P × (P → Γ)} (hs : s ∈ S)
    (h : Trail τ ℓ S s e) {Ω : Type} [MulAction Γ Ω] {w : P → Ω}
    (hw : ∀ p, w (τ p) = ℓ p • w p) {m : ℕ ×ₗ ℕ} (hm : (liftAt s w).complexity τ < m) :
    JoinedBelow τ m (liftAt s w) (liftAt e (s.1.orbitPoint τ ℓ s.2 w)) ∧
      (liftAt e (s.1.orbitPoint τ ℓ s.2 w)).complexity τ ≤ (liftAt s w).complexity τ := by
  set o := s.1.orbitPoint τ ℓ s.2 w
  obtain ⟨A, _, _, Φ, B, hΦ, hS⟩ := hfit (s.1.Orbit τ ℓ s.2 w)
  have hself : liftAt s o = liftAt s w := s.1.liftKeep_orbit_self τ hw
  have hle : ∀ t ∈ S, (liftAt t o).complexity τ ≤ (liftAt s w).complexity τ := fun t ht => by
    rw [← hself]
    exact s.1.complexity_liftKeep_le τ t.1 hΦ (hS s hs) (hS t ht)
  suffices JoinedBelow τ m (liftAt s o) (liftAt e o) ∧ e ∈ S from
    ⟨by rw [← hself]; exact this.1, hle e this.2⟩
  induction h with
  | refl => exact ⟨ReflTransGen.refl, hs⟩
  | @tail t u _ htu ih =>
    exact ⟨ih.1.trans (htu.2.2 _ o (s.1.orbitPoint_next τ ℓ s.2 w) m
      ((hle t htu.1).trans_lt hm) ((hle u htu.2.1).trans_lt hm)), htu.2.1⟩

/-- The lifts of the two ends of a trail are joined below any bound on their complexities. -/
theorem Trail.joinedBelow {s e : PairedPoints P × (P → Γ)} (hs : s ∈ S) (he : e ∈ S)
    (h : Trail τ ℓ S s e) {Ω : Type} [MulAction Γ Ω] {w : P → Ω}
    (hw : ∀ p, w (τ p) = ℓ p • w p) {m : ℕ ×ₗ ℕ} (hsm : (liftAt s w).complexity τ < m)
    (hem : (liftAt e w).complexity τ < m) : JoinedBelow τ m (liftAt s w) (liftAt e w) := by
  induction hn : numVisits (liftAt s w) + numVisits (liftAt e w) using Nat.strong_induction_on
    generalizing Ω w with
  | _ n ih =>
  subst hn
  set o := s.1.orbitPoint τ ℓ s.2 w
  set o' := e.1.orbitPoint τ ℓ e.2 w
  obtain ⟨p₁, c₁⟩ := h.joinedBelow_orbit hfit hs hw hsm
  obtain ⟨p₂, c₂⟩ := h.symm.joinedBelow_orbit hfit he hw hem
  have sub₁ : ∀ q, e.2 (e.1.mate q) • o (e.1.mate q) = e.2 q • o q →
      e.2 (e.1.mate q) • w (e.1.mate q) = e.2 q • w q := fun q => s.1.eq_of_orbit_eq τ hw
  have sub₂ : ∀ q, s.2 (s.1.mate q) • o' (s.1.mate q) = s.2 q • o' q →
      s.2 (s.1.mate q) • w (s.1.mate q) = s.2 q • w q := fun q => e.1.eq_of_orbit_eq τ hw
  rcases e.1.liftKeep_eq_or_numVisits_lt (w := fun q => e.2 q • w q)
    (w' := fun q => e.2 q • o q) sub₁ with heq | hlt
  · rwa [show liftAt e o = liftAt e w from heq] at p₁
  rcases s.1.liftKeep_eq_or_numVisits_lt (w := fun q => s.2 q • w q)
    (w' := fun q => s.2 q • o' q) sub₂ with heq | hlt'
  · rw [show liftAt s o' = liftAt s w from heq] at p₂
    exact p₂.symm
  let w' : P → s.1.Orbit τ ℓ s.2 w × e.1.Orbit τ ℓ e.2 w := fun q => (o q, o' q)
  have hw' : ∀ q, w' (τ q) = ℓ q • w' q := fun q =>
    Prod.ext (s.1.orbitPoint_next τ ℓ s.2 w q) (e.1.orbitPoint_next τ ℓ e.2 w q)
  have es : liftAt s w' = liftAt s o' := s.1.liftKeep_congr fun q => by
    simp only [w', Prod.smul_mk, Prod.mk.injEq]
    exact ⟨fun h => h.2, fun h => ⟨s.1.orbitPoint_mate τ ℓ s.2 w (sub₂ q h), h⟩⟩
  have ee : liftAt e w' = liftAt e o := e.1.liftKeep_congr fun q => by
    simp only [w', Prod.smul_mk, Prod.mk.injEq]
    exact ⟨fun h => h.1, fun h => ⟨h, e.1.orbitPoint_mate τ ℓ e.2 w (sub₁ q h)⟩⟩
  have hmid := ih _ (by rw [es, ee]; exact Nat.add_lt_add hlt' hlt) hw'
    (by rw [es]; exact c₂.trans_lt hem) (by rw [ee]; exact c₁.trans_lt hsm) rfl
  rw [es, ee] at hmid
  exact p₁.trans (hmid.symm.trans p₂.symm)

end Canon.PairedPoints
