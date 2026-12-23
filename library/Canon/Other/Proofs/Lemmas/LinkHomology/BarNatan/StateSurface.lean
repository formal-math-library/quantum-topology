import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateSaddle
import Mathlib.Data.Finset.Grade

/-!
# The pieces between neighbouring states are surfaces

The piece through the crossing where two states of a planar code differ is a disc or a pair of
pants of degree minus one; every other piece is a cylinder or a curtain.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {B B' : Finset (Fin D.numCrossings)}
  {a : Fin D.numCrossings}

/-- The arcs of the smoothing at a state pair the boundary points as the state does. -/
theorem stateSmoothing_arc (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings)) (i : Fin b) :
    (stateSmoothing hD B).arc i = D.stateOtherEnd B i :=
  rfl

theorem mem_circleSet_iff {K : Finset D.Place} :
    K ∈ D.circleSet B ↔
      ∃ x, K = closureUnder D.edge (D.smoothPartner B) x ∧ ∀ i, ¬D.stateSetoid B x (inr i) := by
  simp only [circleSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, rfl⟩, h⟩
    exact ⟨x, rfl, fun i hi => h i ((D.mem_stateClass_iff B).2 hi)⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨⟨x, rfl⟩, fun i hi => h i ((D.mem_stateClass_iff B).1 hi)⟩

theorem closure_eq_of_stateSetoid {x y : D.Place} (h : D.stateSetoid B x y) :
    closureUnder D.edge (D.smoothPartner B) x = closureUnder D.edge (D.smoothPartner B) y := by
  ext z
  simp only [mem_stateClass_iff]
  exact ⟨fun hz => .trans _ _ _ (.symm _ _ h) hz, fun hz => .trans _ _ _ h hz⟩

theorem sweepSetoid_comm : D.sweepSetoid B B' = D.sweepSetoid B' B :=
  sup_comm _ _

open scoped Classical in
/-- The circles of a state that lie on the piece of a place between two states. -/
noncomputable def circlesIn (B B' S : Finset (Fin D.numCrossings)) (x : D.Place) :
    Finset (Finset D.Place) :=
  {K ∈ D.circleSet S | ∀ y ∈ K, D.sweepSetoid B B' x y}

theorem mem_circlesIn_iff {S : Finset (Fin D.numCrossings)} (hS : S = B ∨ S = B') {x : D.Place}
    {K : Finset D.Place} :
    K ∈ circlesIn B B' S x ↔
      ∃ y, K = closureUnder D.edge (D.smoothPartner S) y ∧ D.sweepSetoid B B' x y ∧
        ∀ i, ¬D.stateSetoid S y (inr i) := by
  classical
  rw [circlesIn, Finset.mem_filter, mem_circleSet_iff]
  constructor
  · rintro ⟨⟨y, rfl, hy⟩, h⟩
    exact ⟨y, rfl, h y ((D.mem_stateClass_iff S).2 (.refl _)), hy⟩
  · rintro ⟨y, rfl, hxy, hy⟩
    refine ⟨⟨y, rfl, hy⟩, fun z hz => (D.sweepSetoid B B').trans' hxy ?_⟩
    rcases hS with rfl | rfl
    · exact (le_sup_left : D.stateSetoid S ≤ _) ((D.mem_stateClass_iff S).1 hz)
    · exact (le_sup_right : D.stateSetoid S ≤ _) ((D.mem_stateClass_iff S).1 hz)

theorem circlesIn_swap (S : Finset (Fin D.numCrossings)) (x : D.Place) :
    circlesIn B B' S x = circlesIn B' B S x := by
  classical
  exact Finset.filter_congr fun K _ => by rw [sweepSetoid_comm]

open scoped Classical in
/-- The ends on the piece of a place between two states. -/
noncomputable def endsIn (B B' : Finset (Fin D.numCrossings)) (x : D.Place) : Finset (Fin b) :=
  {i | D.sweepSetoid B B' x (inr i)}

theorem mem_endsIn {x : D.Place} {i : Fin b} :
    i ∈ endsIn B B' x ↔ D.sweepSetoid B B' x (inr i) := by
  simp [endsIn]

theorem endsIn_swap (x : D.Place) : endsIn B B' x = endsIn B' B x := by
  ext i
  rw [mem_endsIn, mem_endsIn, sweepSetoid_comm]

/-- The piece through `x` is a disc or a pair of pants with saddle degree. -/
def SaddleCount (B B' : Finset (Fin D.numCrossings)) (x : D.Place) : Prop :=
  ((circlesIn B B' B x).card + (circlesIn B B' B' x).card + (endsIn B B' x).card = 3 ∧
      (endsIn B B' x).card ∈ ({0, 2} : Finset ℕ) ∨
    (circlesIn B B' B x).card + (circlesIn B B' B' x).card = 0 ∧ (endsIn B B' x).card = 4) ∧
  ∀ i ∈ endsIn B B' x, ∀ j ∈ endsIn B B' x,
    generatedSetoid (D.stateOtherEnd B) (D.stateOtherEnd B') i j

theorem SaddleCount.swap {x : D.Place} (h : SaddleCount B B' x) : SaddleCount B' B x := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [circlesIn_swap (B := B') (B' := B), endsIn_swap (B := B') (B' := B)]
    rw [Nat.add_comm (circlesIn B B' B' x).card]
    exact h₁
  · rw [endsIn_swap]
    intro i hi j hj
    exact (h₂ i hi j hj).mono fun _ _ => Or.symm

theorem saddleCount_of_rel {x y : D.Place} (hxy : D.sweepSetoid B B' x y)
    (h : SaddleCount B B' x) : SaddleCount B B' y := by
  have h₁ : ∀ S, circlesIn B B' S y = circlesIn B B' S x := fun S => by
    classical
    refine Finset.filter_congr fun K _ => forall₂_congr fun z _ =>
      ⟨(D.sweepSetoid B B').trans' hxy,
        (D.sweepSetoid B B').trans' ((D.sweepSetoid B B').symm' hxy)⟩
  have h₂ : endsIn B B' y = endsIn B B' x := by
    ext i
    simp only [mem_endsIn]
    exact ⟨(D.sweepSetoid B B').trans' hxy,
      (D.sweepSetoid B B').trans' ((D.sweepSetoid B B').symm' hxy)⟩
  simpa only [SaddleCount, h₁, h₂] using h

/-- The count when a stub closes up an arc of `B`. -/
theorem saddleCount_of_closed (h : DiffersAt B B' a) {s : Fin 4}
    (hp : D.smoothPartner B (inl (a, s)) = inl (a, s + 1))
    (hstub : D.stubSetoid B a (inl (a, s)) (inl (a, s + 1))) :
    SaddleCount B B' (inl (a, s)) := by
  classical
  set p : D.Place := inl (a, s)
  set r : D.Place := inl (a, s + 1 + 1)
  obtain ⟨hq₀, hq₁⟩ := smoothPartner_slots_symm h s hp
  have hB : ∀ x y, D.smoothPartner B x = y → D.stateSetoid B x y :=
    fun _ _ e => .rel _ _ (.inr e)
  have hB' : ∀ x y, D.smoothPartner B' x = y → D.stateSetoid B' x y :=
    fun _ _ e => .rel _ _ (.inr e)
  have hfix : ∀ t, D.offPartner B a (inl (a, t)) = inl (a, t) := fun t =>
    offPartner_eq_self_iff.2 (.inl ⟨t, rfl⟩)
  -- in `B'` all four slots are on one class
  have hpp' : D.stateSetoid B' p (inl (a, s + 1)) :=
    stubSetoid_le (B := B') (a := a) (by rwa [← stubSetoid_congr h])
  have hpr : D.stateSetoid B' p r := .trans _ _ _ hpp' (hB' _ _ hq₁)
  have hall : ∀ t, D.stateSetoid B' p (inl (a, t)) := by
    intro t
    rcases (smoothPartner_slots B a s t hp).2 with rfl | rfl | rfl | rfl
    exacts [.refl _, hpp', hpr, hB' _ _ hq₀]
  have hle : D.stateSetoid B ≤ D.stateSetoid B' := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact .rel _ _ (.inl rfl)
    · by_cases hx : ∃ t, x = inl (a, t)
      · obtain ⟨t, rfl⟩ := hx
        obtain ⟨u, hu⟩ := smoothPartner_slot B a t
        rw [hu]
        exact .trans _ _ _ (.symm _ _ (hall t)) (hall u)
      · exact .rel _ _ (.inr (h.smoothPartner_eq fun t e => hx ⟨t, e⟩).symm)
  have hJ : D.sweepSetoid B B' = D.stateSetoid B' := sup_eq_right.2 hle
  -- and it is the union of two classes of `B`
  have hunion : ∀ y, D.stateSetoid B' p y ↔ D.stateSetoid B p y ∨ D.stateSetoid B r y := by
    refine fun y => ⟨fun hy => ?_, fun hy => hy.elim (fun hy => hle hy)
      fun hy => .trans _ _ _ hpr (hle hy)⟩
    let U : D.Place → Prop := fun z => D.stateSetoid B p z ∨ D.stateSetoid B r z
    have hslot : ∀ t, U (inl (a, t)) := by
      intro t
      obtain ⟨h2, ht⟩ := smoothPartner_slots B a s t hp
      rcases ht with rfl | rfl | rfl | rfl
      exacts [.inl (.refl _), .inl (hB _ _ hp), .inr (.refl _), .inr (hB _ _ h2)]
    have hstep : ∀ z, U z → U (D.edge z) ∧ U (D.smoothPartner B' z) := by
      intro z hz
      refine ⟨hz.imp (fun hz => .trans _ _ _ hz (.rel _ _ (.inl rfl)))
        (fun hz => .trans _ _ _ hz (.rel _ _ (.inl rfl))), ?_⟩
      by_cases hx : ∃ t, z = inl (a, t)
      · obtain ⟨t, rfl⟩ := hx
        obtain ⟨u, hu⟩ := smoothPartner_slot B' a t
        rw [hu]
        exact hslot u
      · rw [← h.smoothPartner_eq fun t e => hx ⟨t, e⟩]
        exact hz.imp (fun hz => .trans _ _ _ hz (.rel _ _ (.inr rfl)))
          (fun hz => .trans _ _ _ hz (.rel _ _ (.inr rfl)))
    have key : ∀ u v, D.stateSetoid B' u v → (U u ↔ U v) := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · exact ⟨fun hu => (hstep u hu).1,
            fun hv => by simpa [D.edge_edge] using (hstep _ hv).1⟩
        · exact ⟨fun hu => (hstep u hu).2,
            fun hv => by simpa [D.smoothPartner_involutive B' u] using (hstep _ hv).2⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (key p y hy).1 (.inl (.refl _))
  -- the closed-up class has no end and is not the other one
  have hclosed : ∀ y, D.offPartner B a y = y → D.stateSetoid B p y →
      y = p ∨ y = inl (a, s + 1) := fun y hy hpy =>
    eq_of_stub (hfix s) (hfix (s + 1)) hy hstub
      ((stateSetoid_iff_stub_of_closed hp hstub).1 hpy) (by simp [p])
  have hno : ∀ i, ¬D.stateSetoid B p (inr i) := fun i hi => by
    simpa [p] using hclosed (inr i) (offPartner_eq_self_iff.2 (.inr ⟨i, rfl⟩)) hi
  have hsep : ¬D.stateSetoid B p r := fun hi => by
    have h4 : ∀ t : Fin 4, t + 1 + 1 ≠ t ∧ t + 1 + 1 ≠ t + 1 := by decide
    rcases hclosed r (hfix _) hi with e | e <;>
      simp only [p, r, inl.injEq, Prod.mk.injEq, true_and] at e
    exacts [(h4 s).1 e, (h4 s).2 e]
  have hends : ∀ i, i ∈ endsIn B B' p ↔ D.stateSetoid B r (inr i) := fun i => by
    rw [mem_endsIn, hJ, hunion]
    exact or_iff_right (hno i)
  have harc : ∀ i ∈ endsIn B B' p,
      D.stateOtherEnd B' i = D.stateOtherEnd B i := fun i hi => by
    refine (D.stateOtherEnd_eq_iff B').2 ((D.stateJoins_iff B').2
      ⟨(D.stateOtherEnd_ne B i).symm, hle ?_⟩)
    exact (D.stateSetoid_inr_iff B).2 (.inr rfl)
  have hcB : ∀ K, K ∈ circlesIn B B' B p ↔ K = closureUnder D.edge (D.smoothPartner B) p ∨
      (endsIn B B' p = ∅ ∧ K = closureUnder D.edge (D.smoothPartner B) r) := by
    intro K
    rw [mem_circlesIn_iff (.inl rfl), hJ]
    constructor
    · rintro ⟨y, rfl, hpy, hy⟩
      rcases (hunion y).1 hpy with hy' | hy'
      · exact .inl (closure_eq_of_stateSetoid (.symm _ _ hy'))
      · exact .inr ⟨Finset.eq_empty_iff_forall_notMem.2 fun i hi =>
          hy i (.trans _ _ _ (.symm _ _ hy') ((hends i).1 hi)),
          closure_eq_of_stateSetoid (.symm _ _ hy')⟩
    · rintro (rfl | ⟨he, rfl⟩)
      · exact ⟨p, rfl, .refl _, hno⟩
      · exact ⟨r, rfl, hpr, fun i hi => Finset.notMem_empty i (he ▸ (hends i).2 hi)⟩
  have hcB' : ∀ K, K ∈ circlesIn B B' B' p ↔
      endsIn B B' p = ∅ ∧ K = closureUnder D.edge (D.smoothPartner B') p := by
    intro K
    rw [mem_circlesIn_iff (.inr rfl), hJ]
    constructor
    · rintro ⟨y, rfl, hpy, hy⟩
      refine ⟨Finset.eq_empty_iff_forall_notMem.2 fun i hi => hy i ?_,
        closure_eq_of_stateSetoid (.symm _ _ hpy)⟩
      rw [mem_endsIn, hJ] at hi
      exact .trans _ _ _ (.symm _ _ hpy) hi
    · rintro ⟨he, rfl⟩
      exact ⟨p, rfl, .refl _, fun i hi =>
        Finset.notMem_empty i (he ▸ (mem_endsIn.2 (hJ ▸ hi) : i ∈ endsIn B B' p))⟩
  have hne : closureUnder D.edge (D.smoothPartner B) p ≠
      closureUnder D.edge (D.smoothPartner B) r := fun e =>
    hsep ((D.mem_stateClass_iff B).1 (e ▸ (D.mem_stateClass_iff B).2 (.refl r)))
  rcases Finset.eq_empty_or_nonempty (endsIn B B' p) with he | ⟨i, hi⟩
  · refine ⟨.inl ⟨?_, by simp [he]⟩, by simp [he]⟩
    rw [show circlesIn B B' B p = {closureUnder D.edge (D.smoothPartner B) p,
      closureUnder D.edge (D.smoothPartner B) r} by ext K; simp [hcB, he],
      show circlesIn B B' B' p = {closureUnder D.edge (D.smoothPartner B') p} by
        ext K; simp [hcB', he], Finset.card_pair hne, Finset.card_singleton, he]
    simp
  · have hne' : endsIn B B' p ≠ ∅ := Finset.ne_empty_of_mem hi
    have hW : endsIn B B' p = {i, D.stateOtherEnd B i} := by
      ext j
      rw [hends, Finset.mem_insert, Finset.mem_singleton, ← D.stateSetoid_inr_iff B]
      exact ⟨fun hj => .trans _ _ _ (.symm _ _ ((hends i).1 hi)) hj,
        fun hj => .trans _ _ _ ((hends i).1 hi) hj⟩
    refine ⟨.inl ⟨?_, by simp [hW, Finset.card_pair (D.stateOtherEnd_ne B i).symm]⟩, ?_⟩
    · rw [show circlesIn B B' B p = {closureUnder D.edge (D.smoothPartner B) p} by
        ext K; simp [hcB, hne'],
        show circlesIn B B' B' p = ∅ by ext K; simp [hcB', hne'],
        hW, Finset.card_pair (D.stateOtherEnd_ne B i).symm]
      simp
    · rw [hW]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro j (rfl | rfl) k (rfl | rfl)
      exacts [.refl _, .rel _ _ (.inl rfl), .symm _ _ (.rel _ _ (.inl rfl)), .refl _]

/-- The count when all stubs run to the boundary. -/
theorem saddleCount_of_open (h : DiffersAt B B' a)
    (hB : D.smoothPartner B (inl (a, 0)) = inl (a, 1))
    (hopen : ∀ t, ∃ i, D.stubSetoid B a (inl (a, t)) (inr i)) :
    SaddleCount B B' (inl (a, 0)) := by
  classical
  choose e he using hopen
  obtain ⟨hq₀, hq₁⟩ := smoothPartner_slots_symm h 0 hB
  obtain ⟨hB₂, -⟩ := smoothPartner_slots B a 0 0 hB
  have hfix : ∀ t, D.offPartner B a (inl (a, t)) = inl (a, t) := fun t =>
    offPartner_eq_self_iff.2 (.inl ⟨t, rfl⟩)
  have hinj : Function.Injective e := fun t u htu => by
    by_contra hne
    rcases eq_of_stub (offPartner_eq_self_iff.2 (.inr ⟨e t, rfl⟩)) (hfix t) (hfix u)
      (.symm _ _ (he t)) (.symm _ _ (by rw [htu]; exact he u)) (by simp) with e' | e' <;>
      simp at e'
    exact hne e'.symm
  have hJB : D.stateSetoid B ≤ D.sweepSetoid B B' := le_sup_left
  have hJB' : D.stateSetoid B' ≤ D.sweepSetoid B B' := le_sup_right
  set J := D.sweepSetoid B B'
  have hJ : ∀ t, J (inl (a, 0)) (inl (a, t)) := by
    intro t
    have h01 : J (inl (a, 0)) (inl (a, 1)) := hJB (.rel _ _ (.inr hB))
    have h12 : J (inl (a, 1)) (inl (a, 2)) := hJB' (.rel _ _ (.inr hq₁))
    have h03 : J (inl (a, 0)) (inl (a, 3)) := hJB' (.rel _ _ (.inr hq₀))
    fin_cases t
    exacts [J.refl' _, h01, J.trans' h01 h12, h03]
  -- the piece consists of the stubs at the four slots
  have hunion : ∀ y, J (inl (a, 0)) y → ∃ t, D.stubSetoid B a (inl (a, t)) y := by
    intro y hy
    let U : D.Place → Prop := fun z => ∃ t, D.stubSetoid B a (inl (a, t)) z
    have hstep : ∀ z, U z → U (D.edge z) ∧ U (D.smoothPartner B z) ∧
        U (D.smoothPartner B' z) := by
      rintro z ⟨t, ht⟩
      refine ⟨⟨t, .trans _ _ _ ht (.rel _ _ (.inl rfl))⟩, ?_⟩
      by_cases hx : ∃ u, z = inl (a, u)
      · obtain ⟨u, rfl⟩ := hx
        obtain ⟨v, hv⟩ := smoothPartner_slot B a u
        obtain ⟨v', hv'⟩ := smoothPartner_slot B' a u
        exact ⟨⟨v, hv ▸ .refl _⟩, ⟨v', hv' ▸ .refl _⟩⟩
      · rw [← h.smoothPartner_eq fun u e => hx ⟨u, e⟩]
        exact and_self_iff.2 ⟨t, .trans _ _ _ ht (.rel _ _ (.inr (if_neg hx)))⟩
    have hle : J ≤ Setoid.ker U := sup_le
      (Setoid.eqvGen_le (by
        rintro u v (rfl | rfl)
        · exact propext ⟨fun hu => (hstep u hu).1,
            fun hv => by simpa [D.edge_edge] using (hstep _ hv).1⟩
        · exact propext ⟨fun hu => (hstep u hu).2.1,
            fun hv => by simpa [D.smoothPartner_involutive B u] using (hstep _ hv).2.1⟩))
      (Setoid.eqvGen_le (by
        rintro u v (rfl | rfl)
        · exact propext ⟨fun hu => (hstep u hu).1,
            fun hv => by simpa [D.edge_edge] using (hstep _ hv).1⟩
        · exact propext ⟨fun hu => (hstep u hu).2.2,
            fun hv => by simpa [D.smoothPartner_involutive B' u] using (hstep _ hv).2.2⟩))
    exact (Setoid.ker_def.1 (hle hy)).mp ⟨0, .refl _⟩
  have hW : endsIn B B' (inl (a, 0)) = Finset.univ.image e := by
    ext i
    simp only [mem_endsIn, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hi => ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hunion _ hi
      refine ⟨t, ?_⟩
      rcases eq_of_stub (hfix t) (offPartner_eq_self_iff.2 (.inr ⟨_, rfl⟩))
        (offPartner_eq_self_iff.2 (.inr ⟨i, rfl⟩)) (he t) ht (by simp) with e' | e'
      · simp at e'
      · exact (inr_injective e').symm
    · rintro ⟨t, rfl⟩
      exact J.trans' (hJ t) (hJB (stubSetoid_le (he t)))
  have hcirc : ∀ S, S = B ∨ S = B' → circlesIn B B' S (inl (a, 0)) = ∅ := by
    intro S hS
    refine Finset.eq_empty_iff_forall_notMem.2 fun K hK => ?_
    obtain ⟨y, -, hy, hno⟩ := (mem_circlesIn_iff hS).1 hK
    obtain ⟨t, ht⟩ := hunion y hy
    refine hno (e t) (stubSetoid_le (a := a) ?_)
    have := (D.stubSetoid B a).trans' ((D.stubSetoid B a).symm' ht) (he t)
    rcases hS with rfl | rfl
    · exact this
    · rwa [← stubSetoid_congr h]
  have harc : ∀ S, S = B ∨ S = B' → ∀ t u, D.smoothPartner S (inl (a, t)) = inl (a, u) →
      t ≠ u → D.stateOtherEnd S (e t) = e u := by
    intro S hS t u htu hne
    have hst : ∀ v, D.stateSetoid S (inl (a, v)) (inr (e v)) := by
      intro v
      refine stubSetoid_le (a := a) ?_
      rcases hS with rfl | rfl
      · exact he v
      · rw [← stubSetoid_congr h]; exact he v
    exact (D.stateOtherEnd_eq_iff S).2 ((D.stateJoins_iff S).2 ⟨hinj.ne hne,
      .trans _ _ _ (.symm _ _ (hst t)) (.trans _ _ _ (.rel _ _ (.inr htu)) (hst u))⟩)
  refine ⟨.inr ⟨by simp [hcirc], ?_⟩, ?_⟩
  · rw [hW, Finset.card_image_of_injective _ hinj]
    rfl
  · have r := generatedSetoid (D.stateOtherEnd B) (D.stateOtherEnd B')
    have h01 : generatedSetoid (D.stateOtherEnd B) (D.stateOtherEnd B') (e 0) (e 1) :=
      .rel _ _ (.inl (harc B (.inl rfl) 0 1 hB (by decide)))
    have h12 : generatedSetoid (D.stateOtherEnd B) (D.stateOtherEnd B') (e 1) (e 2) :=
      .rel _ _ (.inr (harc B' (.inr rfl) 1 2 hq₁ (by decide)))
    have h03 : generatedSetoid (D.stateOtherEnd B) (D.stateOtherEnd B') (e 0) (e 3) :=
      .rel _ _ (.inr (harc B' (.inr rfl) 0 3 hq₀ (by decide)))
    have hto : ∀ t, generatedSetoid (D.stateOtherEnd B) (D.stateOtherEnd B') (e 0) (e t) := by
      intro t
      fin_cases t
      exacts [.refl _, h01, .trans _ _ _ h01 h12, h03]
    rw [hW]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
    exact .trans _ _ _ (.symm _ _ (hto t)) (hto u)

/-- At a crossing of a planar code the piece between neighbouring states is a saddle. -/
theorem IsPlanar.saddleCount (hD : D.IsPlanar) (h : DiffersAt B B' a) :
    SaddleCount B B' (inl (a, 0)) := by
  have hJ : ∀ t, D.sweepSetoid B B' (inl (a, 0)) (inl (a, t)) := by
    have hle : D.stateSetoid B ≤ D.sweepSetoid B B' := le_sup_left
    have hle' : D.stateSetoid B' ≤ D.sweepSetoid B B' := le_sup_right
    intro t
    rcases exists_pairing h 0 with hp | hp
    · obtain ⟨h0, h1⟩ := smoothPartner_slots_symm h 0 hp
      fin_cases t
      exacts [(D.sweepSetoid B B').refl' _, hle (.rel _ _ (.inr hp)),
        (D.sweepSetoid B B').trans' (hle (.rel _ _ (.inr hp))) (hle' (.rel _ _ (.inr h1))),
        hle' (.rel _ _ (.inr h0))]
    · obtain ⟨h0, h1⟩ := smoothPartner_slots_symm h.symm 0 hp
      fin_cases t
      exacts [(D.sweepSetoid B B').refl' _, hle' (.rel _ _ (.inr hp)),
        (D.sweepSetoid B B').trans' (hle' (.rel _ _ (.inr hp))) (hle (.rel _ _ (.inr h1))),
        hle (.rel _ _ (.inr h0))]
  rcases hD.stub_cases B a with ⟨s, hs⟩ | hopen
  · refine saddleCount_of_rel ((D.sweepSetoid B B').symm' (hJ s)) ?_
    rcases exists_pairing h s with hp | hp
    · exact saddleCount_of_closed h hp hs
    · exact (saddleCount_of_closed h.symm hp (by rwa [← stubSetoid_congr h])).swap
  · rcases exists_pairing h 0 with hp | hp
    · exact saddleCount_of_open h hp hopen
    · exact (saddleCount_of_open h.symm hp (by rwa [← stubSetoid_congr h])).swap

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {B B' : Finset (Fin D.numCrossings)}
  {a : Fin D.numCrossings}

theorem mem_sweepClass {K : Finset D.Place} {y : D.Place} :
    y ∈ D.sweepClass B B' K ↔ ∃ x ∈ K, D.sweepSetoid B B' x y := by
  classical
  simp [sweepClass]

theorem sweepClass_singleton_eq_iff {x y : D.Place} :
    D.sweepClass B B' {x} = D.sweepClass B B' {y} ↔ D.sweepSetoid B B' x y := by
  constructor
  · intro h
    have hy : y ∈ D.sweepClass B B' {x} := h ▸ mem_sweepClass.2 ⟨y, by simp, Setoid.refl' _ y⟩
    simpa [mem_sweepClass] using hy
  · intro h
    ext z
    simp only [mem_sweepClass, Finset.mem_singleton, exists_eq_left]
    exact ⟨(D.sweepSetoid B B').trans' ((D.sweepSetoid B B').symm' h),
      (D.sweepSetoid B B').trans' h⟩

theorem sweepClass_closureUnder {S : Finset (Fin D.numCrossings)} (hS : S = B ∨ S = B')
    (x : D.Place) :
    D.sweepClass B B' (closureUnder D.edge (D.smoothPartner S) x) = D.sweepClass B B' {x} := by
  ext z
  simp only [mem_sweepClass, mem_stateClass_iff, Finset.mem_singleton, exists_eq_left]
  refine ⟨fun ⟨w, hw, hwz⟩ => (D.sweepSetoid B B').trans' ?_ hwz, fun h => ⟨x, .refl _, h⟩⟩
  rcases hS with rfl | rfl
  · exact (le_sup_left : D.stateSetoid S ≤ _) hw
  · exact (le_sup_right : D.stateSetoid S ≤ _) hw

/-- The class of a set of places in a piece is read off at one of its members. -/
theorem sweepClass_eq_singleton_iff {S : Finset (Fin D.numCrossings)} (hS : S = B ∨ S = B')
    {K : Finset D.Place} (hK : K ∈ D.circleSet S) {x : D.Place} :
    D.sweepClass B B' K = D.sweepClass B B' {x} ↔ ∀ y ∈ K, D.sweepSetoid B B' x y := by
  obtain ⟨z, rfl, -⟩ := mem_circleSet_iff.1 hK
  constructor
  · intro h y hy
    have : y ∈ D.sweepClass B B' {x} := h ▸ mem_sweepClass.2 ⟨y, hy, Setoid.refl' _ y⟩
    simpa [mem_sweepClass] using this
  · intro h
    rw [sweepClass_closureUnder hS, sweepClass_singleton_eq_iff]
    exact (D.sweepSetoid B B').symm' (h z ((D.mem_stateClass_iff S).2 (.refl _)))

@[simp] theorem atomPiece_source (hD : D.IsPlanar) (K : {S // S ∈ D.circleSet B}) :
    atomPiece hD B B' (inl (inl K)) = inl (D.sweepClass B B' K.1) :=
  rfl

@[simp] theorem atomPiece_source_free (hD : D.IsPlanar) (k : Fin D.numFreeCircles) :
    atomPiece hD B B' (inl (inr k)) = inr k :=
  rfl

@[simp] theorem atomPiece_target (hD : D.IsPlanar) (K : {S // S ∈ D.circleSet B'}) :
    atomPiece hD B B' (inr (inl (inl K))) = inl (D.sweepClass B B' K.1) :=
  rfl

@[simp] theorem atomPiece_target_free (hD : D.IsPlanar) (k : Fin D.numFreeCircles) :
    atomPiece hD B B' (inr (inl (inr k))) = inr k :=
  rfl

@[simp] theorem atomPiece_end (hD : D.IsPlanar) (i : Fin b) :
    atomPiece hD B B' (inr (inr i)) = inl (D.sweepClass B B' {inr i}) :=
  rfl

theorem exists_eq_sweepClass (hD : D.IsPlanar)
    {p : Atom (stateSmoothing hD B) (stateSmoothing hD B')}
    {C : Finset D.Place} (h : atomPiece hD B B' p = inl C) :
    ∃ x, C = D.sweepClass B B' {x} := by
  rcases p with (⟨K, hK⟩ | k) | (⟨K, hK⟩ | k) | i <;>
    simp only [atomPiece_source, atomPiece_source_free, atomPiece_target, atomPiece_target_free,
      atomPiece_end, inl.injEq, reduceCtorEq] at h <;> subst h
  · obtain ⟨x, rfl, -⟩ := mem_circleSet_iff.1 hK
    exact ⟨x, sweepClass_closureUnder (.inl rfl) x⟩
  · obtain ⟨x, rfl, -⟩ := mem_circleSet_iff.1 hK
    exact ⟨x, sweepClass_closureUnder (.inr rfl) x⟩
  · exact ⟨inr i, rfl⟩

theorem closureUnder_eq_of_rel {f g : Fin b → Fin b} (hf : f.Injective) (hg : g.Injective)
    {i j : Fin b} (h : generatedSetoid f g i j) : closureUnder f g i = closureUnder f g j := by
  ext z
  simp only [mem_closureUnder_iff hf hg]
  exact ⟨fun hz => .trans _ _ _ (.symm _ _ h) hz, fun hz => .trans _ _ _ h hz⟩

/-- Away from the crossing where two neighbouring states differ, pieces are cylinders and
curtains. -/
theorem piece_count_of_not_rel (h : DiffersAt B B' a) {x : D.Place}
    (hx : ¬D.sweepSetoid B B' x (inl (a, 0))) :
    ((circlesIn B B' B x).card = 1 ∧ (circlesIn B B' B' x).card = 1 ∧ endsIn B B' x = ∅) ∨
      ((circlesIn B B' B x).card = 0 ∧ (circlesIn B B' B' x).card = 0 ∧
        ∃ i, endsIn B B' x = {i, D.stateOtherEnd B i}) := by
  classical
  have hslot : ∀ s, D.sweepSetoid B B' (inl (a, 0)) (inl (a, s)) := by
    intro s
    have hB : ∀ u v, D.smoothPartner B u = v → D.sweepSetoid B B' u v :=
      fun _ _ e => (le_sup_left : D.stateSetoid B ≤ _) (.rel _ _ (.inr e))
    have hB' : ∀ u v, D.smoothPartner B' u = v → D.sweepSetoid B B' u v :=
      fun _ _ e => (le_sup_right : D.stateSetoid B' ≤ _) (.rel _ _ (.inr e))
    rcases exists_pairing h 0 with hp | hp
    · obtain ⟨h0, h1⟩ := smoothPartner_slots_symm h 0 hp
      fin_cases s
      exacts [(D.sweepSetoid B B').refl' _, hB _ _ hp,
        (D.sweepSetoid B B').trans' (hB _ _ hp) (hB' _ _ h1), hB' _ _ h0]
    · obtain ⟨h0, h1⟩ := smoothPartner_slots_symm h.symm 0 hp
      fin_cases s
      exacts [(D.sweepSetoid B B').refl' _, hB' _ _ hp,
        (D.sweepSetoid B B').trans' (hB' _ _ hp) (hB _ _ h1), hB _ _ h0]
  have hstub : ∀ s, ¬D.stubSetoid B a x (inl (a, s)) := fun s hs =>
    hx ((D.sweepSetoid B B').trans' ((le_sup_left : D.stateSetoid B ≤ _) (stubSetoid_le hs))
      ((D.sweepSetoid B B').symm' (hslot s)))
  have hstub' : ∀ s, ¬D.stubSetoid B' a x (inl (a, s)) := by
    rwa [← stubSetoid_congr h]
  -- both states have the same class at `x`
  have hsame : ∀ y, D.stateSetoid B' x y ↔ D.stateSetoid B x y := fun y => by
    rw [stateSetoid_iff_stub hstub', stateSetoid_iff_stub hstub, stubSetoid_congr h]
  have hJ : ∀ y, D.sweepSetoid B B' x y ↔ D.stateSetoid B x y := by
    refine fun y => ⟨fun hy => ?_, fun hy => (le_sup_left : D.stateSetoid B ≤ _) hy⟩
    have hle : D.sweepSetoid B B' ≤ Setoid.ker fun z => D.stateSetoid B x z := sup_le
      (fun u v huv => propext ⟨fun hu => .trans _ _ _ hu huv,
        fun hv => .trans _ _ _ hv (.symm _ _ huv)⟩)
      (fun u v huv => propext ⟨fun hu => (hsame v).1 (.trans _ _ _ ((hsame u).2 hu) huv),
        fun hv => (hsame u).1 (.trans _ _ _ ((hsame v).2 hv) (.symm _ _ huv))⟩)
    exact (Setoid.ker_def.1 (hle hy)).mp (.refl _)
  have hends : ∀ i, i ∈ endsIn B B' x ↔ D.stateSetoid B x (inr i) := fun i => by
    rw [mem_endsIn, hJ]
  have hB : ∀ K, K ∈ circlesIn B B' B x ↔
      endsIn B B' x = ∅ ∧ K = closureUnder D.edge (D.smoothPartner B) x := by
    intro K
    rw [mem_circlesIn_iff (.inl rfl)]
    constructor
    · rintro ⟨y, rfl, hxy, hy⟩
      have hxy' := (hJ y).1 hxy
      exact ⟨Finset.eq_empty_iff_forall_notMem.2 fun i hi =>
        hy i (.trans _ _ _ (.symm _ _ hxy') ((hends i).1 hi)),
        closure_eq_of_stateSetoid (.symm _ _ hxy')⟩
    · rintro ⟨he, rfl⟩
      exact ⟨x, rfl, Setoid.refl' _ x, fun i hi =>
        Finset.notMem_empty i (he ▸ (hends i).2 hi)⟩
  have hB' : ∀ K, K ∈ circlesIn B B' B' x ↔
      endsIn B B' x = ∅ ∧ K = closureUnder D.edge (D.smoothPartner B') x := by
    intro K
    rw [mem_circlesIn_iff (.inr rfl)]
    constructor
    · rintro ⟨y, rfl, hxy, hy⟩
      have hxy' := (hsame y).2 ((hJ y).1 hxy)
      exact ⟨Finset.eq_empty_iff_forall_notMem.2 fun i hi =>
        hy i (.trans _ _ _ (.symm _ _ hxy') ((hsame _).2 ((hends i).1 hi))),
        closure_eq_of_stateSetoid (.symm _ _ hxy')⟩
    · rintro ⟨he, rfl⟩
      exact ⟨x, rfl, Setoid.refl' _ x, fun i hi =>
        Finset.notMem_empty i (he ▸ (hends i).2 ((hsame _).1 hi))⟩
  rcases Finset.eq_empty_or_nonempty (endsIn B B' x) with he | ⟨i, hi⟩
  · refine .inl ⟨?_, ?_, he⟩ <;> rw [Finset.card_eq_one]
    exacts [⟨closureUnder D.edge (D.smoothPartner B) x, by ext K; simp [hB, he]⟩,
      ⟨closureUnder D.edge (D.smoothPartner B') x, by ext K; simp [hB', he]⟩]
  · have hne : endsIn B B' x ≠ ∅ := Finset.ne_empty_of_mem hi
    refine .inr ⟨?_, ?_, i, ?_⟩
    · rw [Finset.card_eq_zero]; ext K; simp [hB, hne]
    · rw [Finset.card_eq_zero]; ext K; simp [hB', hne]
    · ext j
      rw [hends, Finset.mem_insert, Finset.mem_singleton, ← D.stateSetoid_inr_iff B]
      exact ⟨fun hj => .trans _ _ _ (.symm _ _ ((hends i).1 hi)) hj,
        fun hj => .trans _ _ _ ((hends i).1 hi) hj⟩

open scoped Classical in
/-- The pieces between neighbouring states of a planar code are surfaces of genus zero. -/
theorem IsPlanar.genus_zero_sweepComponents (hD : D.IsPlanar) (hcov : B ⋖ B')
    {p : ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B'))}
    (hp : p ∈ sweepComponents hD B B') :
    (∀ i ∈ ComponentData.walls p, (stateSmoothing hD B).arc i ∈ ComponentData.walls p ∧
      (stateSmoothing hD B').arc i ∈ ComponentData.walls p) ∧
      2 * p.degree + (ComponentData.walls p).card =
        2 * (2 - (ComponentData.boundaryCircles p : ℤ)) := by
  obtain ⟨a, ha, hins⟩ := Finset.covBy_iff_exists_insert.1 hcov
  simp only [sweepComponents, Multiset.mem_map, Finset.mem_val, Finset.mem_image,
    Finset.mem_univ, true_and] at hp
  obtain ⟨P, ⟨q, hq⟩, rfl⟩ := hp
  set p : ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B')) :=
    { boundary := {z | atomPiece hD B B' z = P}
      degree := Sum.elim (fun C => -(({c ∈ B' \ B | inl (c, 0) ∈ C}).card : ℤ)) (fun _ => 0) P
      dots := 0 } with hp
  have hdiffers : DiffersAt B B' a := hins ▸ differsAt_insert ha
  have hdiff : B' \ B = {a} := by
    rw [← hins]
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h, h ▸ ha⟩⟩
  have hmem : ∀ z, z ∈ p.boundary ↔ atomPiece hD B B' z = P := fun z => by simp [p]
  rcases P with C | k
  · obtain ⟨x, rfl⟩ := exists_eq_sweepClass hD hq
    have hw : ComponentData.walls p = endsIn B B' x := by
      ext i
      simp [p, ComponentData.walls, sweepClass_singleton_eq_iff, mem_endsIn,
        Setoid.comm']
    have hS : ∀ K (hK : K ∈ D.circleSet B),
        (inl (inl ⟨K, hK⟩) ∈ p.boundary ↔ ∀ y ∈ K, D.sweepSetoid B B' x y) := fun K hK => by
      refine (hmem _).trans ?_
      exact Iff.trans ⟨fun e => inl_injective e, fun e => congrArg inl e⟩
        (sweepClass_eq_singleton_iff (.inl rfl) hK)
    have hT : ∀ K (hK : K ∈ D.circleSet B'),
        (inr (inl (inl ⟨K, hK⟩)) ∈ p.boundary ↔ ∀ y ∈ K, D.sweepSetoid B B' x y) :=
      fun K hK => by
        refine (hmem _).trans ?_
        exact Iff.trans ⟨fun e => inl_injective e, fun e => congrArg inl e⟩
          (sweepClass_eq_singleton_iff (.inr rfl) hK)
    have hl : p.boundary.toLeft.card = (circlesIn B B' B x).card := by
      refine Finset.card_bij (fun c _ => Sum.elim Subtype.val (fun _ => ∅) c) ?_ ?_ ?_
      · rintro (⟨K, hK⟩ | k) hc
        · exact Finset.mem_filter.2 ⟨hK, (hS K hK).1 (Finset.mem_toLeft.1 hc)⟩
        · exact absurd ((hmem _).1 (Finset.mem_toLeft.1 hc)) (by simp)
      · rintro (⟨K, hK⟩ | k) hc (⟨K', hK'⟩ | k') hc' e
        · exact congrArg inl (Subtype.ext e)
        · exact absurd ((hmem _).1 (Finset.mem_toLeft.1 hc')) (by simp)
        all_goals exact absurd ((hmem _).1 (Finset.mem_toLeft.1 hc)) (by simp)
      · intro K hK
        obtain ⟨hK, hy⟩ := Finset.mem_filter.1 hK
        exact ⟨inl ⟨K, hK⟩, Finset.mem_toLeft.2 ((hS K hK).2 hy), rfl⟩
    have hr : p.boundary.toRight.toLeft.card = (circlesIn B B' B' x).card := by
      refine Finset.card_bij (fun c _ => Sum.elim Subtype.val (fun _ => ∅) c) ?_ ?_ ?_
      · rintro (⟨K, hK⟩ | k) hc
        · exact Finset.mem_filter.2 ⟨hK,
            (hT K hK).1 (Finset.mem_toRight.1 (Finset.mem_toLeft.1 hc))⟩
        · exact absurd ((hmem _).1 (Finset.mem_toRight.1 (Finset.mem_toLeft.1 hc))) (by simp)
      · rintro (⟨K, hK⟩ | k) hc (⟨K', hK'⟩ | k') hc' e
        · exact congrArg inl (Subtype.ext e)
        · exact absurd ((hmem _).1 (Finset.mem_toRight.1 (Finset.mem_toLeft.1 hc'))) (by simp)
        all_goals
          exact absurd ((hmem _).1 (Finset.mem_toRight.1 (Finset.mem_toLeft.1 hc))) (by simp)
      · intro K hK
        obtain ⟨hK, hy⟩ := Finset.mem_filter.1 hK
        exact ⟨inl ⟨K, hK⟩, Finset.mem_toLeft.2 (Finset.mem_toRight.2 ((hT K hK).2 hy)), rfl⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hw, mem_endsIn] at hi ⊢
      rw [mem_endsIn]
      constructor <;> refine (D.sweepSetoid B B').trans' hi ?_
      · exact (le_sup_left : D.stateSetoid B ≤ _) ((D.stateSetoid_inr_iff B).2 (.inr rfl))
      · exact (le_sup_right : D.stateSetoid B' ≤ _) ((D.stateSetoid_inr_iff B').2 (.inr rfl))
    have hcl : ∀ i j : Fin b, generatedSetoid (D.stateOtherEnd B) (D.stateOtherEnd B') i j →
        closureUnder (stateSmoothing hD B).arc (stateSmoothing hD B').arc i =
          closureUnder (stateSmoothing hD B).arc (stateSmoothing hD B').arc j := fun i j h =>
      closureUnder_eq_of_rel (stateSmoothing hD B).arc.injective
        (stateSmoothing hD B').arc.injective h
    have hone : ∀ W : Finset (Fin b),
        (∀ i ∈ W, ∀ j ∈ W, generatedSetoid (D.stateOtherEnd B) (D.stateOtherEnd B') i j) →
        W.Nonempty →
        (W.image (closureUnder (stateSmoothing hD B).arc (stateSmoothing hD B').arc)).card = 1 := by
      intro W hW hne
      obtain ⟨i, hi⟩ := hne
      refine Finset.card_eq_one.2 ⟨_, Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_image_of_mem _ hi, fun z hz => ?_⟩⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      exact hcl j i (hW j hj i hi)
    have hdeg : p.degree = if D.sweepSetoid B B' x (inl (a, 0)) then -1 else 0 := by
      simp only [p, Sum.elim_inl, hdiff, Finset.filter_singleton, mem_sweepClass,
        Finset.mem_singleton, exists_eq_left]
      split_ifs <;> simp
    simp only [ComponentData.boundaryCircles, hl, hr, hw, hdeg]
    split_ifs with hx
    · obtain ⟨hc, hW⟩ := saddleCount_of_rel ((D.sweepSetoid B B').symm' hx)
        (hD.saddleCount hdiffers)
      rcases hc with ⟨hc, hm⟩ | ⟨hc, h4⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm
        · rw [hm] at hc ⊢
          rw [Finset.card_eq_zero.1 hm]
          simp
          omega
        · rw [hm] at hc ⊢
          rw [hone _ hW (Finset.card_pos.1 (by omega))]
          push_cast
          omega
      · rw [h4, hone _ hW (Finset.card_pos.1 (by omega))]
        push_cast
        omega
    · rcases piece_count_of_not_rel hdiffers hx with
        ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, i, h₃⟩
      · simp [h₁, h₂, h₃]
      · rw [h₁, h₂, h₃, Finset.card_pair (D.stateOtherEnd_ne B i).symm, hone]
        · simp
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro j (rfl | rfl) l (rfl | rfl)
          exacts [.refl _, .rel _ _ (.inl rfl), .symm _ _ (.rel _ _ (.inl rfl)), .refl _]
        · exact ⟨i, Finset.mem_insert_self _ _⟩
  · have hb : ∀ z, z ∈ p.boundary ↔ z = inl (inr k) ∨ z = inr (inl (inr k)) := by
      intro z
      refine (hmem z).trans ?_
      rcases z with (⟨K, hK⟩ | l) | (⟨K, hK⟩ | l) | i
      · exact ⟨fun h => (inl_ne_inr h).elim,
          fun h => h.elim (fun h => nomatch h) fun h => nomatch h⟩
      · exact ⟨fun h => .inl (congrArg (inl ∘ inr) (inr_injective h)),
          fun h => congrArg inr (h.elim (fun h => inr_injective (inl_injective h))
            fun h => nomatch h)⟩
      · exact ⟨fun h => (inl_ne_inr h).elim,
          fun h => h.elim (fun h => nomatch h) fun h => nomatch h⟩
      · exact ⟨fun h => .inr (congrArg (inr ∘ inl ∘ inr) (inr_injective h)),
          fun h => congrArg inr (h.elim (fun h => nomatch h)
            fun h => inr_injective (inl_injective (inr_injective h)))⟩
      · exact ⟨fun h => (inl_ne_inr h).elim,
          fun h => h.elim (fun h => nomatch h) fun h => nomatch h⟩
    have hw : ComponentData.walls p = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi => by
      rcases (hb _).1 (Finset.mem_toRight.1 (Finset.mem_toRight.1 hi)) with h | h
      · exact nomatch h
      · exact nomatch h
    refine ⟨fun i hi => absurd (hw ▸ hi) (Finset.notMem_empty i), ?_⟩
    have h₁ : p.boundary.toLeft.card = 1 := Finset.card_eq_one.2 ⟨inr k,
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_toLeft.2 ((hb _).2 (.inl rfl)), fun c hc =>
        ((hb _).1 (Finset.mem_toLeft.1 hc)).elim (fun h => inl_injective h) fun h => nomatch h⟩⟩
    have h₂ : p.boundary.toRight.toLeft.card = 1 := Finset.card_eq_one.2 ⟨inr k,
      Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_toLeft.2 (Finset.mem_toRight.2 ((hb _).2 (.inr rfl))), fun c hc =>
        ((hb _).1 (Finset.mem_toRight.1 (Finset.mem_toLeft.1 hc))).elim (fun h => nomatch h)
          fun h => inl_injective (inr_injective h)⟩⟩
    rw [ComponentData.boundaryCircles, hw, h₁, h₂, Finset.image_empty, show p.degree = 0 from rfl]
    simp

/-- The pieces between neighbouring states of a planar code are surfaces. -/
theorem IsPlanar.isSurface_sweepComponents (hD : D.IsPlanar) (hcov : B ⋖ B')
    {p : ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B'))}
    (hp : p ∈ sweepComponents hD B B') : p.IsSurface :=
  ⟨(hD.genus_zero_sweepComponents hcov hp).1, 0, by
    simpa using (hD.genus_zero_sweepComponents hcov hp).2⟩

end Canon.UnorientedVirtualTangleDiagram
