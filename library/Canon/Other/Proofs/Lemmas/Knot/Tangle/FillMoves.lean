import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CloseUp
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FillingIso
import Canon.Other.Proofs.Lemmas.Knot.Tangle.GluedClasses

/-!
# Moves inside the holes of an arc diagram

An edge between two slots of a diagram in a hole is an edge of the filled diagram, an erasure in a
hole is an erasure in the filled diagram, and so is a renaming of slots. So Reidemeister moves in
the holes give Reidemeister moves of the filled diagram: the operation of an arc diagram descends
to classes of tangle diagrams under the moves.
-/

namespace Canon.ArcCode

open Function Sum UnorientedVirtualTangleDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

section Unoriented

variable (D : ArcCode k l) (T T' : ∀ i, UnorientedVirtualTangleDiagram (k i))

/-- An edge between slots of a diagram in a hole is an edge of the filled diagram. -/
theorem fill_edge_of_edge {i : Fin d} {a a' : Fin (T i).numCrossings × Fin 4}
    (h : (T i).edge (inl a) = inl a') :
    (D.fill T).edge (fillPlaceEquiv (fun i => (T i).numCrossings) l (inl ⟨i, a⟩)) =
      fillPlaceEquiv (fun i => (T i).numCrossings) l (inl ⟨i, a'⟩) := by
  refine (D.fillEdge_apply T _).trans (congrArg _ ((D.pathPartner_eq_iff _ _).2 ⟨fun e => ?_,
    (D.mem_glueClass_iff fun i => (T i).edge_edge).2 (.rel _ _ (.inl ?_))⟩))
  · obtain rfl : a = a' := eq_of_heq (Sigma.mk.inj (inl_injective e)).2
    exact (T i).edge_ne _ h
  · show glueArc D (fun i => (T i).edge) (inl ⟨i, inl a⟩) = _
    simp [glueArc, remainingIncl, h]

/-- The crossings in the holes as those of the filled diagram. -/
abbrev holeCrossing : (Σ i, Fin (T i).numCrossings) ≃ Fin (D.fill T).numCrossings :=
  finSigmaFinEquiv

/-- A straight passage through the crossings of the pieces. -/
abbrev oppositeStep : ∀ i, Fin (T i).numCrossings × Fin 4 → Fin (T i).numCrossings × Fin 4 :=
  fun _ y => (y.1, y.2 + 2)

theorem fill_opposite (a : Remaining l fun i => Fin (T i).numCrossings × Fin 4) :
    (D.fill T).opposite (fillPlaceEquiv _ l a) = fillPlaceEquiv _ l (innerStep (oppositeStep T) a) := by
  rcases a with ⟨i, c, s⟩ | o <;> rfl

/-- The steps that go straight through every crossing and across every glued boundary point. -/
def strandStep :
    GluePlace k l (fun i => Fin (T i).numCrossings × Fin 4) →
      GluePlace k l (fun i => Fin (T i).numCrossings × Fin 4)
  | inl ⟨i, inl y⟩ => inl ⟨i, inl (y.1, y.2 + 2)⟩
  | x => glueSwap x

/-- The components of a filled diagram are the classes of all points under the arcs and the
strands, and the free circles. -/
theorem numComponents_fill :
    (D.fill T).numComponents = D.numFreeCircles + ∑ i, (T i).numFreeCircles +
      Nat.card (Quotient (generatedSetoid (D.glueArc fun i => (T i).edge) (strandStep T))) := by
  classical
  let A := fun i => Fin (T i).numCrossings × Fin 4
  let q := fillPlaceEquiv (fun i => (T i).numCrossings) l
  have H : IsStopAt (strandStep T) (glueSwap (k := k) (l := l) (A := A)) (remainingIncl k) :=
    { kept := fun a => glueSwap_eq_self_iff.2 ⟨a, rfl⟩
      other := by
        rintro (⟨i, a | j⟩ | ⟨i, j⟩ | o) hx
        · exact absurd ⟨inl ⟨i, a⟩, rfl⟩ hx
        all_goals rfl
      map_kept := fun a => ⟨innerStep (oppositeStep T) a, by rcases a with a | o <;> rfl⟩ }
  have he : ∀ i x, (T i).edge ((T i).edge x) = x := fun i => (T i).edge_edge
  have hne : ∀ i x, (T i).edge x ≠ x := fun i => (T i).edge_ne
  have hcard := H.card_quotient_eq_of_exit (f := D.glueArc fun i => (T i).edge)
    remainingIncl_injective (f' := D.pathPartner he hne) (g' := innerStep (oppositeStep T))
    (fun a => D.glueSetoid_pathPartner he hne a)
    (fun a b h => D.eq_or_eq_pathPartner he hne h)
    (fun a => by rcases a with a | o <;> rfl)
  have hloops : H.numLost (D.glueArc fun i => (T i).edge) =
      (D.loops fun i => (T i).edge).card := by
    rw [D.card_loops_eq he]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => forall_congr' fun a => ne_comm)
  have hop : Injective (D.fill T).opposite := Involutive.injective
    (by rintro (⟨c, s⟩ | i) <;> simp [UnorientedVirtualTangleDiagram.opposite, add_assoc])
  have hquot : Nat.card (Quotient (generatedSetoid (D.fill T).edge (D.fill T).opposite)) =
      Nat.card (Quotient (generatedSetoid (D.pathPartner he hne) (innerStep (oppositeStep T)))) := by
    refine (Nat.card_congr (Quotient.congr q fun a b => ⟨fun h => ?_, fun h => ?_⟩)).symm
    · exact generatedSetoid_map q (fun x => .rel _ _ (.inl (D.fillEdge_apply T x)))
        (fun x => .rel _ _ (.inr (D.fill_opposite T x))) h
    · simpa using generatedSetoid_map q.symm
        (f' := D.pathPartner he hne) (g' := innerStep (oppositeStep T))
        (fun x => by
          obtain ⟨x, rfl⟩ := q.surjective x
          rw [show (D.fill T).edge (q x) = _ from D.fillEdge_apply T x, q.symm_apply_apply,
            q.symm_apply_apply]
          exact .rel _ _ (.inl rfl))
        (fun x => by
          obtain ⟨x, rfl⟩ := q.surjective x
          rw [D.fill_opposite T x, q.symm_apply_apply, q.symm_apply_apply]
          exact .rel _ _ (.inr rfl)) h
  rw [UnorientedVirtualTangleDiagram.numComponents,
    numClassesUnder_eq_card_quotient (D.fill T).edge.injective hop, hquot, hcard, hloops]
  show _ + (_ + _ + _) = _
  omega

end Unoriented

section Erasure

variable (D : ArcCode k l) {T T' : ∀ i, UnorientedVirtualTangleDiagram (k i)}
  {S : ∀ i, Finset (Fin (T i).numCrossings)}
  {e : ∀ i, Fin (T' i).numCrossings → Fin (T i).numCrossings}

/-- The crossings erased in the holes, as crossings of the filled diagram. -/
def fillErased (S : ∀ i, Finset (Fin (T i).numCrossings)) : Finset (Fin (D.fill T).numCrossings) :=
  (Finset.univ.sigma S).map (D.holeCrossing T).toEmbedding

theorem mem_fillErased (S : ∀ i, Finset (Fin (T i).numCrossings)) (i : Fin d)
    (c : Fin (T i).numCrossings) :
    D.holeCrossing T ⟨i, c⟩ ∈ D.fillErased S ↔ c ∈ S i := by
  unfold fillErased
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_sigma]
  exact and_iff_right (Finset.mem_univ i)

/-- The crossings of a filled diagram that survive erasures in the holes. -/
def fillKept (e : ∀ i, Fin (T' i).numCrossings → Fin (T i).numCrossings)
    (c : Fin (D.fill T').numCrossings) : Fin (D.fill T).numCrossings :=
  D.holeCrossing T (Sigma.map id e ((D.holeCrossing T').symm c))

theorem fillKept_apply (e : ∀ i, Fin (T' i).numCrossings → Fin (T i).numCrossings) (i : Fin d)
    (c : Fin (T' i).numCrossings) :
    D.fillKept e (D.holeCrossing T' ⟨i, c⟩) = D.holeCrossing T ⟨i, e i c⟩ := by
  unfold fillKept
  rw [Equiv.symm_apply_apply]
  rfl

/-- Erasing crossings in the holes erases them in the filled diagram. -/
theorem isErasure_fill (h : ∀ i, (T i).IsErasure (S i) (T' i) (e i)) :
    (D.fill T).IsErasure (D.fillErased S) (D.fill T') (D.fillKept e) := by
  classical
  choose hinj hrange hedge hcomp using h
  let A := fun i => Fin (T i).numCrossings × Fin 4
  let A' := fun i => Fin (T' i).numCrossings × Fin 4
  have he : ∀ i x, (T i).edge ((T i).edge x) = x := fun i => (T i).edge_edge
  have hne : ∀ i x, (T i).edge x ≠ x := fun i => (T i).edge_ne
  have he' : ∀ i x, (T' i).edge ((T' i).edge x) = x := fun i => (T' i).edge_edge
  have hne' : ∀ i x, (T' i).edge x ≠ x := fun i => (T' i).edge_ne
  let κp : ∀ i, A' i ⊕ Fin (k i) → A i ⊕ Fin (k i) := fun i => Sum.map (Prod.map (e i) id) id
  have hκp : ∀ i, Injective (κp i) := fun i =>
    ((hinj i).prodMap injective_id).sumMap injective_id
  have hpath : ∀ i x, generatedSetoid (T i).edge ((T i).passThrough (S i))
      (κp i x) (κp i ((T' i).edge x)) := fun i x =>
    (mem_closureUnder_iff (T i).edge.injective
      ((T i).passThrough_involutive (S i)).injective).1 (hedge i x)
  have hkept : ∀ i x, (T i).passThrough (S i) x = x ↔ x ∈ Set.range (κp i) := by
    rintro i (⟨c, s⟩ | o)
    · by_cases hc : c ∈ S i
      · refine iff_of_false (fun hx => ?_) ?_
        · simp [UnorientedVirtualTangleDiagram.passThrough, hc,
            UnorientedVirtualTangleDiagram.opposite] at hx
        · rintro ⟨y | y, hy⟩ <;> simp [κp] at hy
          exact (hrange i c).1 ⟨_, congrArg Prod.fst hy⟩ hc
      · obtain ⟨c', rfl⟩ := (hrange i c).2 hc
        exact iff_of_true (by simp [UnorientedVirtualTangleDiagram.passThrough, hc])
          ⟨inl (c', s), rfl⟩
    · exact iff_of_true rfl ⟨inr o, rfl⟩
  -- the steps in a hole
  have Hp : ∀ i, IsStopAt (T i).opposite ((T i).passThrough (S i)) (κp i) := fun i =>
    { kept := fun y => (hkept i _).2 ⟨y, rfl⟩
      other := by
        rintro (⟨c, s⟩ | o) hx
        · have : c ∈ S i := by_contra fun hc => hx <| by
            obtain ⟨c', rfl⟩ := (hrange i c).2 hc
            exact ⟨inl (c', s), rfl⟩
          simp [UnorientedVirtualTangleDiagram.passThrough, this]
        · rfl
      map_kept := by
        rintro (⟨c, s⟩ | o)
        exacts [⟨inl (c, s + 2), rfl⟩, ⟨inr o, rfl⟩] }
  have hfree : ∀ i, (T' i).numFreeCircles = (T i).numFreeCircles + (Hp i).numLost (T i).edge := by
    intro i
    have hop : ∀ U : UnorientedVirtualTangleDiagram (k i), Injective U.opposite := fun U =>
      Involutive.injective
        (by rintro (⟨c, s⟩ | j) <;> simp [UnorientedVirtualTangleDiagram.opposite, add_assoc])
    have hc := hcomp i
    rw [UnorientedVirtualTangleDiagram.numComponents, UnorientedVirtualTangleDiagram.numComponents,
      numClassesUnder_eq_card_quotient (T i).edge.injective (hop _),
      numClassesUnder_eq_card_quotient (T' i).edge.injective (hop _),
      (Hp i).card_quotient_eq_of_exit (hκp i) (f' := (T' i).edge) (g' := (T' i).opposite)
        (hpath i) (IsStopAt.eq_or_eq_of_run (hκp i) (he i) (hne i)
          ((T i).passThrough_involutive _) (hkept i) (hpath i) (hne' i))
        (by rintro (⟨c, s⟩ | o) <;> rfl)] at hc
    omega
  -- the steps on all points
  let κ : GluePlace k l A' → GluePlace k l A := Sum.map (Sigma.map id κp) id
  have hκ : Injective κ := (injective_id.sigma_map hκp).sumMap injective_id
  let h : GluePlace k l A → GluePlace k l A :=
    Sum.map (Sigma.map id fun i => (T i).passThrough (S i)) id
  have hh : Involutive h := by
    rintro (⟨i, x⟩ | x)
    · simp [h, Sigma.map, (T i).passThrough_involutive (S i) x]
    · rfl
  have hfix : ∀ x, h x = x ↔ x ∈ Set.range κ := by
    rintro (⟨i, x⟩ | x)
    · refine ⟨fun hx => ?_, ?_⟩
      · obtain ⟨y, rfl⟩ := (hkept i x).1 (eq_of_heq (Sigma.mk.inj (inl_injective hx)).2)
        exact ⟨inl ⟨i, y⟩, rfl⟩
      · rintro ⟨⟨i', y⟩ | y, hy⟩
        · cases inl_injective hy
          exact congrArg (fun z => (inl ⟨i', z⟩ : GluePlace k l A)) ((hkept i' _).2 ⟨y, rfl⟩)
        · cases hy
    · exact iff_of_true rfl ⟨inr x, rfl⟩
  have hrun : ∀ x, generatedSetoid (D.glueArc fun i => (T i).edge) h (κ x)
      (κ (D.glueArc (fun i => (T' i).edge) x)) := by
    rintro (⟨i, x⟩ | x)
    · exact generatedSetoid_map (fun z => (inl ⟨i, z⟩ : GluePlace k l A))
        (fun z => .rel _ _ (.inl rfl)) (fun z => .rel _ _ (.inr rfl)) (hpath i x)
    · exact .rel _ _ (.inl rfl)
  have H : IsStopAt (strandStep T) h κ :=
    { kept := fun y => (hfix _).2 ⟨y, rfl⟩
      other := by
        rintro (⟨i, ⟨c, s⟩ | o⟩ | x) hx
        · have hc : c ∈ S i := by_contra fun hc => hx <| by
            obtain ⟨c', rfl⟩ := (hrange i c).2 hc
            exact ⟨inl ⟨i, inl (c', s)⟩, rfl⟩
          simp [h, Sigma.map, strandStep, UnorientedVirtualTangleDiagram.passThrough, hc,
            UnorientedVirtualTangleDiagram.opposite]
        · exact absurd ⟨inl ⟨i, inr o⟩, rfl⟩ hx
        · exact absurd ⟨inr x, rfl⟩ hx
      map_kept := fun y => ⟨strandStep T' y, by
        rcases y with ⟨i, ⟨c, s⟩ | o⟩ | ⟨i, j⟩ | o <;> rfl⟩ }
  have hcard := H.card_quotient_eq_of_exit hκ (f := D.glueArc fun i => (T i).edge)
    (f' := D.glueArc fun i => (T' i).edge) (g' := strandStep T') hrun
    (IsStopAt.eq_or_eq_of_run hκ (D.glueArc_involutive he) (D.glueArc_ne hne) hh hfix hrun
      (D.glueArc_ne hne'))
    (by rintro (⟨i, ⟨c, s⟩ | o⟩ | ⟨i, j⟩ | o) <;> rfl)
  -- a class without a point that stays lies inside one hole
  have hlost : H.numLost (D.glueArc fun i => (T i).edge) = ∑ i, (Hp i).numLost (T i).edge := by
    unfold IsStopAt.numLost
    rw [← Nat.card_sigma]
    let up : ∀ i, Quotient (generatedSetoid (T i).edge ((T i).passThrough (S i))) →
        Quotient (generatedSetoid (D.glueArc fun i => (T i).edge) h) := fun i =>
      Quotient.map' (fun z => (inl ⟨i, z⟩ : GluePlace k l A)) fun a b hab =>
        generatedSetoid_map (fun z => (inl ⟨i, z⟩ : GluePlace k l A))
          (fun z => .rel _ _ (.inl rfl)) (fun z => .rel _ _ (.inr rfl)) hab
    let Lost := Σ i, {q : Quotient (generatedSetoid (T i).edge ((T i).passThrough (S i))) //
      ∀ y, q ≠ Quotient.mk _ (κp i y)}
    let back : GluePlace k l A → Option Lost := Sum.elim
      (fun z => if hz : ∀ y, (Quotient.mk _ z.2 :
          Quotient (generatedSetoid (T z.1).edge ((T z.1).passThrough (S z.1)))) ≠
          Quotient.mk _ (κp z.1 y)
        then some ⟨z.1, Quotient.mk _ z.2, hz⟩ else none)
      fun _ => none
    have hpiece : ∀ i a b, generatedSetoid (T i).edge ((T i).passThrough (S i)) a b →
        back (inl ⟨i, a⟩) = back (inl ⟨i, b⟩) := fun i a b hab => by
      have hq : (Quotient.mk _ a : Quotient (generatedSetoid (T i).edge
          ((T i).passThrough (S i)))) = Quotient.mk _ b := Quotient.sound hab
      simp only [back, Sum.elim_inl]
      simp only [hq]
    have hback : ∀ a b, generatedSetoid (D.glueArc fun i => (T i).edge) h a b →
        back a = back b := by
      intro a b hab
      induction hab with
      | rel a b r =>
        rcases r with rfl | rfl <;> rcases a with ⟨i, a⟩ | a
        · exact hpiece i a _ (.rel _ _ (.inl rfl))
        · rfl
        · exact hpiece i a _ (.rel _ _ (.inr rfl))
        · rfl
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    have hup : ∀ x : Lost, ∀ y, up x.1 x.2.1 ≠ Quotient.mk _ (κ y) := by
      rintro ⟨i, q, hq⟩
      induction q using Quotient.inductionOn with | _ z => ?_
      intro y hy
      have hb := hback _ _ (Quotient.exact hy)
      rcases y with ⟨i', y⟩ | y
      · simp only [back, κ, Sum.map_inl, Sum.elim_inl, Sigma.map, id, dif_pos hq] at hb
        rw [dif_neg fun hz => hz y rfl] at hb
        exact Option.some_ne_none _ hb
      · simp only [back, κ, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, dif_pos hq] at hb
        exact Option.some_ne_none _ hb
    refine (Nat.card_congr (Equiv.ofBijective (fun x : Lost => ⟨up x.1 x.2.1, hup x⟩)
      ⟨fun x x' hxx => ?_, fun q => ?_⟩)).symm
    · obtain ⟨i, q, hq⟩ := x
      obtain ⟨i', q', hq'⟩ := x'
      induction q using Quotient.inductionOn with | _ z => ?_
      induction q' using Quotient.inductionOn with | _ z' => ?_
      have hb := hback _ _ (Quotient.exact (congrArg Subtype.val hxx))
      simp only [back, Sum.elim_inl, dif_pos hq, dif_pos hq'] at hb
      exact Option.some.inj hb
    · obtain ⟨q, hq⟩ := q
      induction q using Quotient.inductionOn with | _ x => ?_
      rcases x with ⟨i, x⟩ | x
      · refine ⟨⟨i, Quotient.mk _ x, fun y hy => hq (inl ⟨i, y⟩) ?_⟩, rfl⟩
        exact congrArg (up i) hy
      · exact absurd rfl (hq (inr x))
  refine ⟨fun c c' hcc => ?_, fun c => ?_, fun x => ?_, ?_⟩
  · exact (D.holeCrossing T').symm.injective
      ((injective_id.sigma_map hinj) ((D.holeCrossing T).injective hcc))
  · obtain ⟨⟨i, c⟩, rfl⟩ := (D.holeCrossing T).surjective c
    rw [D.mem_fillErased, ← hrange]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨⟨i', c'⟩, rfl⟩ := (D.holeCrossing T').surjective z
      rw [fillKept_apply] at hz
      cases (D.holeCrossing T).injective hz
      exact ⟨c', rfl⟩
    · rintro ⟨c', rfl⟩
      exact ⟨_, D.fillKept_apply e i c'⟩
  · let q := fillPlaceEquiv (fun i => (T i).numCrossings) l
    obtain ⟨a, rfl⟩ := (fillPlaceEquiv (fun i => (T' i).numCrossings) l).surjective x
    rw [show (D.fill T').edge (fillPlaceEquiv _ l a) = _ from D.fillEdge_apply T' a]
    let R : Remaining l A' → Remaining l A := Sum.map (Sigma.map id fun i => Prod.map (e i) id) id
    have hR : ∀ a, Sum.map (Prod.map (D.fillKept e) id) id
        (fillPlaceEquiv (fun i => (T' i).numCrossings) l a) = q (R a) := by
      rintro (⟨i, c, s⟩ | o)
      · exact congrArg (fun c => (inl (c, s) : (Fin (D.fill T).numCrossings × Fin 4) ⊕ Fin l))
          (D.fillKept_apply e i c)
      · rfl
    rw [hR, hR]
    let pass : ∀ i, A i → A i := fun i y => if y.1 ∈ S i then (y.1, y.2 + 2) else y
    have hqpass : ∀ a, (D.fill T).passThrough (D.fillErased S) (q a) = q (innerStep pass a) := by
      rintro (⟨i, c, s⟩ | o)
      · show (if D.holeCrossing T ⟨i, c⟩ ∈ D.fillErased S then
            (D.fill T).opposite (inl (D.holeCrossing T ⟨i, c⟩, s))
          else inl (D.holeCrossing T ⟨i, c⟩, s)) = q (inl ⟨i, if c ∈ S i then (c, s + 2) else (c, s)⟩)
        simp only [D.mem_fillErased]
        split_ifs <;> rfl
      · rfl
    have hlift : ∀ {x y}, D.glueSetoid (fun i => (T' i).edge) x y →
        D.gluedClasses (fun i => (T i).edge) [pass] (κ x) (κ y) := fun {x y} hxy => by
      have hle : D.glueSetoid (fun i => (T' i).edge) ≤
          (D.gluedClasses (fun i => (T i).edge) [pass]).comap κ := by
        refine Setoid.eqvGen_le ?_
        rintro x y (rfl | rfl)
        · rcases x with ⟨i, x⟩ | x
          · have hup : ∀ {a b}, generatedSetoid (T i).edge ((T i).passThrough (S i)) a b →
                D.gluedClasses (fun i => (T i).edge) [pass] (inl ⟨i, a⟩) (inl ⟨i, b⟩) := by
              intro a b hab
              induction hab with
              | rel a b r =>
                rcases r with rfl | rfl
                · exact .rel _ _ (.inl (.inl rfl))
                · rcases a with ⟨c, s⟩ | o
                  · refine .rel _ _ (.inr ⟨pass, by simp, inl ⟨i, (c, s)⟩, rfl, ?_⟩)
                    by_cases hc : c ∈ S i <;>
                      simp [pass, hc, innerStep, remainingIncl,
                        UnorientedVirtualTangleDiagram.passThrough,
                        UnorientedVirtualTangleDiagram.opposite]
                  · exact .refl _
              | refl a => exact .refl _
              | symm _ _ _ ih => exact .symm _ _ ih
              | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
            exact hup (hpath i x)
          · exact .rel _ _ (.inl (.inl rfl))
        · rcases x with ⟨i, ⟨c, s⟩ | o⟩ | ⟨i, j⟩ | o <;> exact .rel _ _ (.inl (.inr rfl))
      exact hle hxy
    have hκR : ∀ a, κ (remainingIncl k a) = remainingIncl k (R a) := by
      rintro (⟨i, c, s⟩ | o) <;> rfl
    have hclasses : D.pathClasses [pass] he hne (R a) (R (D.pathPartner he' hne' a)) := by
      rw [← D.gluedClasses_remainingIncl_iff he hne, ← hκR, ← hκR]
      exact hlift (D.glueSetoid_pathPartner he' hne' a)
    refine (mem_closureUnder_iff (D.fill T).edge.injective
      ((D.fill T).passThrough_involutive _).injective).2 ?_
    generalize R (D.pathPartner he' hne' a) = b at hclasses ⊢
    generalize R a = a at hclasses ⊢
    induction hclasses with
    | rel a b r =>
      rcases r with rfl | ⟨σ, hσ, rfl⟩
      · exact .rel _ _ (.inl (D.fillEdge_apply T a))
      · obtain rfl := List.mem_singleton.1 hσ
        exact .rel _ _ (.inr (hqpass a))
    | refl a => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  · rw [D.numComponents_fill T', D.numComponents_fill T, hcard, hlost,
      Finset.sum_congr rfl fun i _ => hfree i, Finset.sum_add_distrib]
    omega

end Erasure

section Moves

variable (D : ArcCode k l) {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool} (hD : D.IsDirected s t)
  {T T' : ∀ i, VirtualTangleDiagram (k i)} (h : ∀ i, (T i).isInward = s i)
  (h' : ∀ i, (T' i).isInward = s i)

/-- The crossings in one hole, as crossings of the filled diagram. -/
def orientedHoleCrossing (i : Fin d) :
    Fin (T i).numCrossings ↪ Fin (D.orientedFill hD T h).numCrossings where
  toFun c := D.holeCrossing (fun j => (T j).toUnorientedVirtualTangleDiagram) ⟨i, c⟩
  inj' := (Equiv.injective _).comp sigma_mk_injective

/-- The slots of the crossings in one hole, as slots of the filled diagram. -/
def holeSlot (i : Fin d) (y : Fin (T i).numCrossings × Fin 4) :
    Fin (D.orientedFill hD T h).numCrossings × Fin 4 :=
  (D.orientedHoleCrossing hD h i y.1, y.2)

theorem exists_orientedHoleCrossing (x : Fin (D.orientedFill hD T h).numCrossings) :
    ∃ i c, D.orientedHoleCrossing hD h i c = x := by
  obtain ⟨⟨i, c⟩, hc⟩ := (D.holeCrossing fun j => (T j).toUnorientedVirtualTangleDiagram).surjective x
  exact ⟨i, c, hc⟩

theorem isPositive_orientedFill (i : Fin d) (c : Fin (T i).numCrossings) :
    (D.orientedFill hD T h).isPositive (D.orientedHoleCrossing hD h i c) = (T i).isPositive c :=
  congrArg (fun p : Σ j, Fin (T j).numCrossings => (T p.1).isPositive p.2)
    (finSigmaFinEquiv.symm_apply_apply (⟨i, c⟩ : Σ j, Fin (T j).numCrossings))

theorem edge_orientedFill {i : Fin d} {a a' : Fin (T i).numCrossings × Fin 4}
    (ha : (T i).edge (inl a) = inl a') :
    (D.orientedFill hD T h).edge (inl (D.holeSlot hD h i a)) = inl (D.holeSlot hD h i a') :=
  D.fill_edge_of_edge (fun j => (T j).toUnorientedVirtualTangleDiagram) ha

/-- Renaming the slots in the holes renames them in the filled diagram. -/
theorem orientedFill_relabel (σ : ∀ i, Equiv.Perm (Fin (T i).numCrossings × Fin 4))
    (f : ∀ i, Fin (T i).numCrossings ≃ Fin (T' i).numCrossings)
    (hfree : ∀ i, (T' i).numFreeCircles = (T i).numFreeCircles)
    (hedge : ∀ i x, (T' i).edge (Sum.map (Prod.map (f i) id ∘ σ i) id x) =
      Sum.map (Prod.map (f i) id ∘ σ i) id ((T i).edge x))
    (hsign : ∀ i c, (T' i).isPositive (f i c) = (T i).isPositive c) :
    ∃ F : Fin (D.orientedFill hD T h).numCrossings ≃ Fin (D.orientedFill hD T' h').numCrossings,
      (D.orientedFill hD T' h').numFreeCircles = (D.orientedFill hD T h).numFreeCircles ∧
      (∀ c, (D.orientedFill hD T' h').isPositive (F c) = (D.orientedFill hD T h).isPositive c) ∧
      (∀ i c, F (D.orientedHoleCrossing hD h i c) = D.orientedHoleCrossing hD h' i (f i c)) ∧
      ∀ (τ : Fin (D.orientedFill hD T h).numCrossings × Fin 4 →
          Fin (D.orientedFill hD T h).numCrossings × Fin 4),
        (∀ i y, τ (D.holeSlot hD h i y) = D.holeSlot hD h i (σ i y)) →
        ∀ x, (D.orientedFill hD T' h').edge (Sum.map (Prod.map F id ∘ τ) id x) =
          Sum.map (Prod.map F id ∘ τ) id ((D.orientedFill hD T h).edge x) := by
  let n := fun i => (T i).numCrossings
  let n' := fun i => (T' i).numCrossings
  let F : Fin (D.orientedFill hD T h).numCrossings ≃ Fin (D.orientedFill hD T' h').numCrossings :=
    finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight f).trans finSigmaFinEquiv)
  have hF : ∀ i c, F (D.orientedHoleCrossing hD h i c) = D.orientedHoleCrossing hD h' i (f i c) :=
    fun i c => congrArg (fun p => finSigmaFinEquiv (n := n') (Equiv.sigmaCongrRight f p))
      (finSigmaFinEquiv.symm_apply_apply (⟨i, c⟩ : Σ i, Fin (n i)))
  let g : ∀ i, Fin (n i) × Fin 4 ≃ Fin (n' i) × Fin 4 := fun i =>
    (σ i).trans ((f i).prodCongr (Equiv.refl _))
  have hg : ∀ i x, (g i).sumCongr (Equiv.refl (Fin (k i))) x =
      Sum.map (Prod.map (f i) id ∘ σ i) id x := fun i x => by rcases x with x | x <;> rfl
  have hge : ∀ i x, (T' i).edge ((g i).sumCongr (Equiv.refl _) x) =
      (g i).sumCongr (Equiv.refl _) ((T i).edge x) := fun i x => by
    rw [hg, hg]
    exact hedge i x
  refine ⟨F, ?_, fun c => ?_, hF, fun τ hτ x => ?_⟩
  · show D.numFreeCircles + ∑ i, (T' i).numFreeCircles + (D.loops fun i => (T' i).edge).card =
      D.numFreeCircles + ∑ i, (T i).numFreeCircles + (D.loops fun i => (T i).edge).card
    rw [D.card_loops_placeMap g (fun i => (T i).edge_edge) (fun i => (T' i).edge_edge) hge,
      Finset.sum_congr rfl fun i _ => hfree i]
  · obtain ⟨i, c, rfl⟩ := D.exists_orientedHoleCrossing hD h c
    exact (congrArg _ (hF i c)).trans <| (D.isPositive_orientedFill hD h' i _).trans <|
      (hsign i c).trans (D.isPositive_orientedFill hD h i c).symm
  · obtain ⟨a, rfl⟩ := (fillPlaceEquiv n l).surjective x
    have key : ∀ a, Sum.map (Prod.map F id ∘ τ) id (fillPlaceEquiv n l a) =
        fillPlaceEquiv n' l (remainingMap g l a) := by
      rintro (⟨i, y⟩ | o)
      · refine congrArg inl ((congrArg (Prod.map F id) (hτ i y)).trans ?_)
        exact Prod.ext (hF i _) rfl
      · rfl
    refine (congrArg _ (key a)).trans ((D.fillEdge_apply
      (fun i => (T' i).toUnorientedVirtualTangleDiagram) _).trans ?_)
    refine (congrArg _ (D.pathPartner_remainingMap g (fun i => (T i).edge_edge)
      (fun i => (T' i).edge_edge) hge (fun i => (T i).edge_ne) (fun i => (T' i).edge_ne) a)).trans
      ((key _).symm.trans ?_)
    exact congrArg _ (D.fillEdge_apply (fun i => (T i).toUnorientedVirtualTangleDiagram) a).symm

/-- Isomorphic diagrams in the holes give isomorphic filled diagrams. -/
theorem orientedFill_isIso (hT : ∀ i, (T i).IsIso (T' i)) :
    (D.orientedFill hD T h).IsIso (D.orientedFill hD T' h') := by
  choose hfree _ e hsign hedge using hT
  obtain ⟨F, hf, hs, -, he⟩ := D.orientedFill_relabel hD h h' (fun _ => Equiv.refl _) e
    (fun i => (hfree i).symm) (fun i x => (hedge i x).symm) hsign
  exact ⟨hf.symm, rfl, F, hs, fun x => (he id (fun _ _ => rfl) x).symm⟩

/-- An erasure in one hole is one in the filled diagram. -/
theorem exists_isErasure_orientedFill {i₀ : Fin d} (heq : ∀ j, j ≠ i₀ → T j = T' j)
    {S : Finset (Fin (T i₀).numCrossings)}
    {e : Fin (T' i₀).numCrossings → Fin (T i₀).numCrossings}
    (he : (T i₀).IsErasure S (T' i₀).toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, (T' i₀).isPositive x = (T i₀).isPositive (e x)) :
    ∃ E, (D.orientedFill hD T h).IsErasure (S.map (D.orientedHoleCrossing hD h i₀))
        (D.orientedFill hD T' h').toUnorientedVirtualTangleDiagram E ∧
      ∀ x, (D.orientedFill hD T' h').isPositive x = (D.orientedFill hD T h).isPositive (E x) := by
  classical
  let S' : ∀ j, Finset (Fin (T j).numCrossings) := fun j =>
    if hj : i₀ = j then hj ▸ S else ∅
  have hall : ∀ j, ∃ e : Fin (T' j).numCrossings → Fin (T j).numCrossings,
      (T j).IsErasure (S' j) (T' j).toUnorientedVirtualTangleDiagram e ∧
        ∀ x, (T' j).isPositive x = (T j).isPositive (e x) := by
    intro j
    by_cases hj : i₀ = j
    · subst hj
      simp only [S', dif_pos]
      exact ⟨e, he, hsign⟩
    · simp only [S', dif_neg hj]
      rw [← heq j fun e => hj e.symm]
      refine ⟨id, ⟨injective_id, fun c => by simp, fun x => ?_, rfl⟩, fun _ => rfl⟩
      refine (mem_closureUnder_iff (T j).edge.injective
        ((T j).passThrough_involutive ∅).injective).2 (.rel _ _ (.inl ?_))
      have : ∀ z : ((T j).toUnorientedVirtualTangleDiagram).Place,
          Sum.map (Prod.map id id) id z = z := by rintro (⟨c, r⟩ | o) <;> rfl
      rw [this, this]
  choose E hE hsE using hall
  have hS : (S.map (D.orientedHoleCrossing hD h i₀) : Finset _) =
      D.fillErased (T := fun j => (T j).toUnorientedVirtualTangleDiagram) S' := by
    ext z
    obtain ⟨j, c, rfl⟩ := D.exists_orientedHoleCrossing hD h z
    refine Finset.mem_map.trans (Iff.trans ?_
      (D.mem_fillErased (T := fun j => (T j).toUnorientedVirtualTangleDiagram) S' j c).symm)
    constructor
    · rintro ⟨c', hc', hz⟩
      cases (finSigmaFinEquiv (n := fun j => (T j).numCrossings)).injective hz
      simpa [S'] using hc'
    · intro hc
      by_cases hj : i₀ = j
      · subst hj
        exact ⟨c, by simpa [S'] using hc, rfl⟩
      · simp [S', hj] at hc
  refine ⟨D.fillKept (T := fun j => (T j).toUnorientedVirtualTangleDiagram)
    (T' := fun j => (T' j).toUnorientedVirtualTangleDiagram) E, ?_, fun x => ?_⟩
  · exact Eq.mpr (congrArg (fun Z => (D.orientedFill hD T h).IsErasure Z _ _) hS)
      (D.isErasure_fill hE)
  obtain ⟨j, c, rfl⟩ := D.exists_orientedHoleCrossing hD h' x
  exact (D.isPositive_orientedFill hD h' j c).trans ((hsE j c).trans
    ((D.isPositive_orientedFill hD h j (E j c)).symm.trans (congrArg _
      (D.fillKept_apply (T := fun j => (T j).toUnorientedVirtualTangleDiagram)
        (T' := fun j => (T' j).toUnorientedVirtualTangleDiagram) E j c).symm)))

/-- A first move in one hole is one in the filled diagram. -/
theorem isReidemeisterOne_orientedFill {i₀ : Fin d} (heq : ∀ j, j ≠ i₀ → T j = T' j)
    (hm : (T i₀).IsReidemeisterOne (T' i₀)) :
    (D.orientedFill hD T h).IsReidemeisterOne (D.orientedFill hD T' h') := by
  obtain ⟨-, c, r, e, hk, he, hsign⟩ := hm
  obtain ⟨E, hE, hsE⟩ := D.exists_isErasure_orientedFill hD h h' heq he hsign
  have hk' := D.edge_orientedFill hD h hk
  unfold holeSlot at hk'
  exact ⟨rfl, D.orientedHoleCrossing hD h i₀ c, r, E, hk',
    Finset.map_singleton (D.orientedHoleCrossing hD h i₀) c ▸ hE, hsE⟩

/-- A second move in one hole is one in the filled diagram. -/
theorem isReidemeisterTwo_orientedFill {i₀ : Fin d} (heq : ∀ j, j ≠ i₀ → T j = T' j)
    (hm : (T i₀).IsReidemeisterTwo (T' i₀)) :
    (D.orientedFill hD T h).IsReidemeisterTwo (D.orientedFill hD T' h') := by
  obtain ⟨-, c, c', r, r', e, ⟨hne, h₁, h₂, hpar⟩, he, hsign⟩ := hm
  obtain ⟨E, hE, hsE⟩ := D.exists_isErasure_orientedFill hD h h' heq he hsign
  have h₁' := D.edge_orientedFill hD h h₁
  have h₂' := D.edge_orientedFill hD h h₂
  unfold holeSlot at h₁' h₂'
  rw [Finset.map_insert, Finset.map_singleton] at hE
  exact ⟨rfl, D.orientedHoleCrossing hD h i₀ c, D.orientedHoleCrossing hD h i₀ c', r, r', E,
    ⟨fun hc => hne ((D.orientedHoleCrossing hD h i₀).injective hc), h₁', h₂', hpar⟩, hE, hsE⟩

/-- A third move in one hole is one in the filled diagram. -/
theorem isReidemeisterThree_orientedFill {i₀ : Fin d} (heq : ∀ j, j ≠ i₀ → T j = T' j)
    (hm : (T i₀).IsReidemeisterThree (T' i₀)) :
    (D.orientedFill hD T h).IsReidemeisterThree (D.orientedFill hD T' h') := by
  classical
  obtain ⟨hfree, -, a, d', c, r, r', r'', e, ⟨had, hdc, hca, h₁, h₂, h₃, hr, hr'⟩, hsign, hedge⟩ :=
    hm
  let slide : Equiv.Perm (Fin (T i₀).numCrossings × Fin 4) :=
    Equiv.swap (a, r + 2) (d', r') * Equiv.swap (a, r) (d', r' + 2) *
      (Equiv.swap (d', r' + 3) (c, r'') * Equiv.swap (d', r' + 1) (c, r'' + 2)) *
      (Equiv.swap (c, r'' + 3) (a, r + 3) * Equiv.swap (c, r'' + 1) (a, r + 1))
  have hall : ∀ j, ∃ (σ : Equiv.Perm (Fin (T j).numCrossings × Fin 4))
      (f : Fin (T j).numCrossings ≃ Fin (T' j).numCrossings),
      (T' j).numFreeCircles = (T j).numFreeCircles ∧
      (∀ x, (T' j).edge (Sum.map (Prod.map f id ∘ σ) id x) =
        Sum.map (Prod.map f id ∘ σ) id ((T j).edge x)) ∧
      (∀ z, (T' j).isPositive (f z) = (T j).isPositive z) ∧
      ((∀ hj : i₀ = j, σ = hj ▸ slide) ∧ (i₀ ≠ j → σ = 1)) := by
    intro j
    by_cases hj : i₀ = j
    · subst hj
      refine ⟨slide, e, hfree, fun x => ?_, hsign, fun _ => rfl, fun hn => absurd rfl hn⟩
      have key : ∀ z : (T i₀).toUnorientedVirtualTangleDiagram.Place,
          Sum.map (Prod.map e id ∘ slide) id z =
            Sum.map (Prod.map e id) id ((T i₀).triangleSlide a d' c r r' r'' z) := by
        rintro (z | z) <;>
          simp only [UnorientedVirtualTangleDiagram.triangleSlide, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, comp_apply, id_eq, Equiv.refl_apply, slide]
      rw [key, key]
      exact (hedge x).symm
    · rw [← heq j fun e => hj e.symm]
      refine ⟨1, Equiv.refl _, rfl, fun x => ?_, fun _ => rfl, fun hh => absurd hh hj, fun _ => rfl⟩
      have : ∀ z : (T j).toUnorientedVirtualTangleDiagram.Place,
          Sum.map (Prod.map (Equiv.refl (Fin (T j).numCrossings)) id ∘
            (1 : Equiv.Perm (Fin (T j).numCrossings × Fin 4))) id z = z := by
        rintro (⟨u, v⟩ | o) <;> rfl
      rw [this, this]
  choose σ f hfree' hedge' hsign' hσ hσ' using hall
  obtain ⟨F, hf, hs, -, hF⟩ := D.orientedFill_relabel hD h h' σ f hfree' hedge' hsign'
  let P := D.orientedHoleCrossing hD h i₀
  have h₁' := D.edge_orientedFill hD h h₁
  have h₂' := D.edge_orientedFill hD h h₂
  have h₃' := D.edge_orientedFill hD h h₃
  unfold holeSlot at h₁' h₂' h₃'
  refine ⟨hf, rfl, P a, P d', P c, r, r', r'', F,
    ⟨P.injective.ne had, P.injective.ne hdc, P.injective.ne hca, h₁', h₂', h₃', hr, hr'⟩, hs,
    fun x => ?_⟩
  let big : Equiv.Perm (Fin (D.orientedFill hD T h).numCrossings × Fin 4) :=
    Equiv.swap (P a, r + 2) (P d', r') * Equiv.swap (P a, r) (P d', r' + 2) *
      (Equiv.swap (P d', r' + 3) (P c, r'') * Equiv.swap (P d', r' + 1) (P c, r'' + 2)) *
      (Equiv.swap (P c, r'' + 3) (P a, r + 3) * Equiv.swap (P c, r'' + 1) (P a, r + 1))
  have hbig : ∀ j y, big (D.holeSlot hD h j y) = D.holeSlot hD h j (σ j y) := by
    intro j y
    have hQ : Injective (D.holeSlot hD h i₀) := fun u v huv =>
      Prod.ext (P.injective (congrArg Prod.fst huv :)) (congrArg Prod.snd huv :)
    have hswap : ∀ u v z, Equiv.swap (D.holeSlot hD h i₀ u) (D.holeSlot hD h i₀ v) (D.holeSlot hD h i₀ z) =
        D.holeSlot hD h i₀ (Equiv.swap u v z) := fun u v z => hQ.swap_apply u v z
    by_cases hj : i₀ = j
    · subst hj
      rw [hσ i₀ rfl]
      simp only [big, slide, Equiv.Perm.mul_apply]
      simp only [show ∀ z q, ((P z, q) : Fin (D.orientedFill hD T h).numCrossings × Fin 4) =
        D.holeSlot hD h i₀ (z, q) from fun _ _ => rfl, hswap]
    · rw [hσ' j hj, Equiv.Perm.one_apply]
      have hout : ∀ z : Fin (T i₀).numCrossings × Fin 4, D.holeSlot hD h j y ≠ D.holeSlot hD h i₀ z :=
        fun z he => hj (congrArg Sigma.fst
          (finSigmaFinEquiv.injective (congrArg Prod.fst he))).symm
      have hfix : ∀ u v, Equiv.swap (D.holeSlot hD h i₀ u) (D.holeSlot hD h i₀ v) (D.holeSlot hD h j y) =
          D.holeSlot hD h j y := fun u v => Equiv.swap_apply_of_ne_of_ne (hout u) (hout v)
      simp only [big, Equiv.Perm.mul_apply]
      simp only [show ∀ z q, ((P z, q) : Fin (D.orientedFill hD T h).numCrossings × Fin 4) =
        D.holeSlot hD h i₀ (z, q) from fun _ _ => rfl, hfix]
  have key : ∀ z : (D.orientedFill hD T h).toUnorientedVirtualTangleDiagram.Place,
      Sum.map (Prod.map F id ∘ big) id z = Sum.map (Prod.map F id) id
        ((D.orientedFill hD T h).triangleSlide (P a) (P d') (P c) r r' r'' z) := by
    rintro (z | z) <;>
      simp only [UnorientedVirtualTangleDiagram.triangleSlide, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, comp_apply, id_eq, Equiv.refl_apply, big]
  rw [← key, ← key]
  exact (hF big hbig x).symm

/-- Diagrams in one hole that differ by moves give filled diagrams that differ by moves, as soon
as the diagrams in the other holes are planar. -/
theorem orientedFill_moveEquiv_single {i₀ : Fin d} (heq : ∀ j, j ≠ i₀ → T j = T' j)
    (hp : ∀ j, j ≠ i₀ → (T j).IsPlanar) (hm : (T i₀).MoveEquiv (T' i₀)) :
    (D.orientedFill hD T h).MoveEquiv (D.orientedFill hD T' h') := by
  classical
  let fam := fun E : VirtualTangleDiagram (k i₀) => update T i₀ E
  have hfam : ∀ E, E.isInward = s i₀ → ∀ j, (fam E j).isInward = s j := fun E hE j => by
    by_cases hj : j = i₀
    · subst hj; simpa [fam] using hE
    · simpa [fam, hj] using h j
  have hfeq : ∀ E E' j, j ≠ i₀ → fam E j = fam E' j := fun E E' j hj => by simp [fam, hj]
  have hfp : ∀ E, E.IsPlanar → ∀ j, (fam E j).IsPlanar := fun E hE j => by
    by_cases hj : j = i₀
    · subst hj; simpa [fam] using hE
    · simpa [fam, hj] using hp j hj
  let r : VirtualTangleDiagram (k i₀) → VirtualTangleDiagram (k i₀) → Prop := fun E E' =>
    E.isInward = E'.isInward ∧ ∀ (hE : E.isInward = s i₀) (hE' : E'.isInward = s i₀),
      (D.orientedFill hD (fam E) (hfam E hE)).MoveEquiv (D.orientedFill hD (fam E') (hfam E' hE'))
  have hr : Equivalence r :=
    ⟨fun E => ⟨rfl, fun _ _ => .refl _⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, fun a b => .symm _ _ (h₂ b a)⟩,
      fun ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ => ⟨h₁.trans h₁', fun a b =>
        .trans _ _ _ (h₂ a (h₁.symm.trans a)) (h₂' (h₁.symm.trans a) b)⟩⟩
  have step : ∀ E E' (hE : E.isInward = s i₀) (hE' : E'.isInward = s i₀), E.IsPlanar → E'.IsPlanar →
      ((D.orientedFill hD (fam E) (hfam E hE)).IsReidemeisterOne
          (D.orientedFill hD (fam E') (hfam E' hE')) ∨
        (D.orientedFill hD (fam E) (hfam E hE)).IsReidemeisterTwo
          (D.orientedFill hD (fam E') (hfam E' hE')) ∨
        (D.orientedFill hD (fam E) (hfam E hE)).IsReidemeisterThree
          (D.orientedFill hD (fam E') (hfam E' hE'))) →
      (D.orientedFill hD (fam E) (hfam E hE)).MoveEquiv
        (D.orientedFill hD (fam E') (hfam E' hE')) := fun E E' hE hE' pE pE' hs =>
    .rel _ _ (.inr ⟨_, _, VirtualTangleDiagram.isIso_refl _, VirtualTangleDiagram.isIso_refl _,
      D.isPlanar_orientedFill hD _ _ (hfp E pE), D.isPlanar_orientedFill hD _ _ (hfp E' pE'),
      hs.imp id fun hs => hs.imp id fun hs => .inl hs⟩)
  have hself : ∀ E, fam E i₀ = E := fun E => update_self _ _ _
  have key := VirtualTangleDiagram.MoveEquiv.induction (r := r) hr
    (fun E E' hi => ⟨hi.2.1, fun hE hE' => .rel _ _ (.inl (D.orientedFill_isIso hD _ _ fun j => by
      by_cases hj : j = i₀
      · subst hj; simpa [fam] using hi
      · simpa [fam, hj] using VirtualTangleDiagram.isIso_refl (T j)))⟩)
    (fun E E' pE pE' hm => ⟨hm.1.symm, fun hE hE' => step E E' hE hE' pE pE' (.inl
      (D.isReidemeisterOne_orientedFill hD _ _ (hfeq E E') (by rw [hself, hself]; exact hm)))⟩)
    (fun E E' pE pE' hm => ⟨hm.1.symm, fun hE hE' => step E E' hE hE' pE pE' (.inr (.inl
      (D.isReidemeisterTwo_orientedFill hD _ _ (hfeq E E') (by rw [hself, hself]; exact hm))))⟩)
    (fun E E' pE pE' hm => ⟨hm.2.1.symm, fun hE hE' => step E E' hE hE' pE pE' (.inr (.inr
      (D.isReidemeisterThree_orientedFill hD _ _ (hfeq E E') (by rw [hself, hself]; exact hm))))⟩)
    hm
  have h₁ : fam (T i₀) = T := update_eq_self _ _
  have h₂ : fam (T' i₀) = T' := funext fun j => by
    by_cases hj : j = i₀
    · subst hj; simp [fam]
    · simp [fam, hj, heq j hj]
  simpa only [h₁, h₂] using key.2 (h i₀) (h' i₀)

include h h' in
/-- The operation of an arc diagram descends to planar diagrams under the moves. -/
theorem orientedFill_moveEquiv (hp : ∀ i, (T i).IsPlanar) (hp' : ∀ i, (T' i).IsPlanar)
    (hm : ∀ i, (T i).MoveEquiv (T' i)) :
    (D.orientedFill hD T h).MoveEquiv (D.orientedFill hD T' h') := by
  classical
  let fam := fun m : ℕ => fun j : Fin d => if (j : ℕ) < m then T' j else T j
  have hfam : ∀ m j, (fam m j).isInward = s j := fun m j => by
    simp only [fam]; split <;> [exact h' j; exact h j]
  have key : ∀ m, m ≤ d →
      (D.orientedFill hD T h).MoveEquiv (D.orientedFill hD (fam m) (hfam m)) := by
    intro m hmd
    induction m with
    | zero =>
      have : fam 0 = T := funext fun j => by simp [fam]
      simp only [this]
      exact .refl _
    | succ m ih =>
      refine .trans _ _ _ (ih (by omega)) (D.orientedFill_moveEquiv_single hD (hfam m)
        (hfam (m + 1)) (i₀ := ⟨m, by omega⟩) (fun j hj => ?_) (fun j _ => ?_) ?_)
      · have : (j : ℕ) ≠ m := fun hh => hj (Fin.ext hh)
        simp only [fam]
        split_ifs <;> first | rfl | omega
      · simp only [fam]; split <;> [exact hp' j; exact hp j]
      · simpa [fam] using hm ⟨m, by omega⟩
  have : fam d = T' := funext fun j => by simp [fam]
  simpa only [this] using key d le_rfl

end Moves

end Canon.ArcCode
