import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.SmoothedContraction
import Canon.Other.Proofs.Lemmas.LinkHomology.ContractedCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Steps
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovFunctor

/-!
# Local models of the cube of resolutions

Above a state of a planar diagram the cube at a few crossings looks like that of a planar code
with these crossings only: the other crossings are contracted along their smoothings. Circles
through the kept slots correspond and the others do not change.
-/

namespace Canon

namespace LinkHomology

open UnorientedDiagram

variable {D : UnorientedDiagram}

/-- A planar code whose crossings stand for some crossings of `D` outside the state `B`, its
edges following the circles of `B` between them. -/
structure LocalModel (D : UnorientedDiagram) (B : Finset (Fin D.numCrossings)) where
  /-- The code. -/
  code : UnorientedDiagram
  /-- The crossing of `D` for which a crossing of the code stands. -/
  emb : Fin code.numCrossings → Fin D.numCrossings
  injective : Function.Injective emb
  isPlanar : code.IsPlanar
  notMem : ∀ c, emb c ∉ B
  run : ∀ y, generatedSetoid D.edge
    (fun x => if ∃ c, emb c = x.1 then x else D.smoothPartner B x)
    (Prod.map emb id y) (Prod.map emb id (code.edge y))

namespace LocalModel

theorem resolve_eq_smoothPartner (B : Finset (Fin D.numCrossings))
    (x : Fin D.numCrossings × Fin 4) :
    D.resolve (fun c => if c ∈ B then 1 else 0) x = D.smoothPartner B x := by
  by_cases h : x.1 ∈ B <;> simp [resolve, smoothPartner, pairing, h]

/-- Any crossings outside a state of a planar diagram are the crossings of a local model. -/
theorem nonempty_localModel (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings)) {n : ℕ}
    (e : Fin n → Fin D.numCrossings) (he : Function.Injective e) (hB : ∀ c, e c ∉ B) :
    ∃ (M : LocalModel D B) (h : M.code.numCrossings = n), ∀ c, M.emb c = e (Fin.cast h c) := by
  classical
  obtain ⟨E, f, hE, hf, hr⟩ := hD.exists_isContraction (Finset.univ \ Finset.univ.image e)
    (fun c => if c ∈ B then 1 else 0) fun c _ => by
      show (if c ∈ B then (1 : Fin 3) else 0) ≠ 2
      split_ifs <;> decide
  have hrange : ∀ x, x ∈ Set.range f ↔ x ∈ Set.range e := fun x => by simp [hr]
  choose s hs using fun i => (hrange (f i)).1 ⟨i, rfl⟩
  have hbij : Function.Bijective s :=
    ⟨fun i j h => hf.injective (by rw [← hs i, ← hs j, h]), fun c => by
      obtain ⟨i, hi⟩ := (hrange _).2 ⟨c, rfl⟩
      exact ⟨i, he ((hs i).trans hi)⟩⟩
  let σ := Equiv.ofBijective s hbij
  let ψ := σ.prodCongr (Equiv.refl (Fin 4))
  let E' : UnorientedDiagram :=
    { numCrossings := n
      numFreeCircles := E.numFreeCircles
      edge := (ψ.symm.trans E.edge).trans ψ
      edge_edge := fun x => by simp [E.edge_edge]
      edge_ne := fun x h => E.edge_ne (ψ.symm x) (ψ.injective (by simpa using h)) }
  have hiso : E.IsIso E' := ⟨rfl, σ, fun _ => false, fun x => by
    show (σ (E.edge x).1, (E.edge x).2 + _) = ψ (E.edge (ψ.symm (σ x.1, x.2 + _)))
    simp [ψ, Prod.ext_iff]⟩
  refine ⟨⟨E', e, he, (hiso.isPlanar_iff).1 hE, hB, fun y => ?_⟩, rfl, fun c => rfl⟩
  obtain ⟨y, rfl⟩ := ψ.surjective y
  have hpass : D.outsidePass f (fun c => if c ∈ B then 1 else 0) =
      fun x => if ∃ c, e c = x.1 then x else D.smoothPartner B x := funext fun x => by
    have hx : (∃ c, f c = x.1) ↔ ∃ c, e c = x.1 := hrange x.1
    simp only [outsidePass, hx, resolve_eq_smoothPartner]
  have hmap : ∀ z, Prod.map e id (ψ z) = turnedSlot f (fun _ => 0) z := fun z => by
    simp [ψ, σ, turnedSlot, Prod.ext_iff, hs]
  show generatedSetoid D.edge _ (Prod.map e id (ψ y))
    (Prod.map e id (ψ (E.edge (ψ.symm (ψ y)))))
  rw [Equiv.symm_apply_apply, hmap, hmap, ← hpass]
  exact hf.rel y

variable {B : Finset (Fin D.numCrossings)} (M : LocalModel D B)

/-- A slot of the model in the diagram. -/
def slot (y : Fin M.code.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 := Prod.map M.emb id y

/-- The runs of the state `B` between the kept slots. -/
def pass (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  if ∃ c, M.emb c = x.1 then x else D.smoothPartner B x

/-- The state of the diagram over a state of the model. -/
def state (T : Finset (Fin M.code.numCrossings)) : Finset (Fin D.numCrossings) := B ∪ T.image M.emb

theorem slot_injective : Function.Injective M.slot :=
  M.injective.prodMap Function.injective_id

theorem mem_state {T : Finset (Fin M.code.numCrossings)} {c : Fin M.code.numCrossings} :
    M.emb c ∈ M.state T ↔ c ∈ T := by
  simp [state, M.notMem, M.injective.eq_iff]

theorem state_insert (T : Finset (Fin M.code.numCrossings)) (c : Fin M.code.numCrossings) :
    M.state (insert c T) = insert (M.emb c) (M.state T) := by
  simp [state, Finset.image_insert]

theorem state_empty : M.state ∅ = B := by simp [state]

theorem mem_range_slot {x : Fin D.numCrossings × Fin 4} :
    x ∈ Set.range M.slot ↔ ∃ c, M.emb c = x.1 :=
  ⟨fun ⟨y, hy⟩ => ⟨y.1, hy ▸ rfl⟩, fun ⟨c, hc⟩ => ⟨(c, x.2), Prod.ext hc rfl⟩⟩

theorem slot_smoothPartner (T : Finset (Fin M.code.numCrossings))
    (y : Fin M.code.numCrossings × Fin 4) :
    M.slot (M.code.smoothPartner T y) = D.smoothPartner (M.state T) (M.slot y) := by
  simp [slot, smoothPartner, mem_state]

theorem isStopAt (T : Finset (Fin M.code.numCrossings)) :
    IsStopAt (D.smoothPartner (M.state T)) M.pass M.slot where
  kept y := if_pos ⟨y.1, rfl⟩
  other x hx := by
    rw [mem_range_slot] at hx
    rw [pass, if_neg hx]
    refine D.smoothPartner_of_iff ?_
    simp only [state, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inl, fun h => h.resolve_right fun ⟨c, _, hc⟩ => hx ⟨c, hc⟩⟩
  map_kept y := ⟨M.code.smoothPartner T y, M.slot_smoothPartner T y⟩

theorem stateSetoid_slot_iff (T : Finset (Fin M.code.numCrossings))
    {u v : Fin M.code.numCrossings × Fin 4} :
    D.stateSetoid (M.state T) (M.slot u) (M.slot v) ↔ M.code.stateSetoid T u v :=
  (M.isStopAt T).rel_kept_iff M.slot_injective D.edge_edge D.edge_ne
    (D.smoothPartner_involutive _) (D.smoothPartner_ne _) M.run M.code.edge_ne
    (M.slot_smoothPartner T)

/-- The slot is joined outside the kept crossings to a kept slot. -/
def Meets (x : Fin D.numCrossings × Fin 4) : Prop :=
  ∃ y, generatedSetoid D.edge M.pass x (M.slot y)

theorem stateSetoid_of_pass {T : Finset (Fin M.code.numCrossings)}
    {x x' : Fin D.numCrossings × Fin 4} (h : generatedSetoid D.edge M.pass x x') :
    D.stateSetoid (M.state T) x x' :=
  (M.isStopAt T).le h

theorem pass_of_not_meets {T : Finset (Fin M.code.numCrossings)}
    {x x' : Fin D.numCrossings × Fin 4} (hx : ¬ M.Meets x)
    (h : D.stateSetoid (M.state T) x x') : generatedSetoid D.edge M.pass x x' :=
  (M.isStopAt T).rel_of_lost (fun z hz => hx ⟨z, hz⟩) h

/-- The labels of a generator at the kept slots. -/
def restrict (g : KhovanovGenerator D) (y : Fin M.code.numCrossings × Fin 4) : KhovanovLabel :=
  g.label (D.circleThrough g.state (M.slot y))

variable {M}

theorem restrict_const {T : Finset (Fin M.code.numCrossings)} {g : KhovanovGenerator D}
    (hg : g.state = M.state T) {u v : Fin M.code.numCrossings × Fin 4}
    (h : M.code.stateSetoid T u v) : M.restrict g u = M.restrict g v :=
  congrArg g.label ((D.circleThrough_eq_iff _).2 (hg ▸ (M.stateSetoid_slot_iff T).2 h))

/-- Two generators agree on the circles and free circles away from the kept crossings. -/
def AgreeOutside (g h : KhovanovGenerator D) : Prop :=
  (∀ x, ¬ M.Meets x →
    g.label (D.circleThrough g.state x) = h.label (D.circleThrough h.state x)) ∧
    ∀ i, g.label (.inr i) = h.label (.inr i)

theorem AgreeOutside.trans {g h k : KhovanovGenerator D} (h₁ : M.AgreeOutside g h)
    (h₂ : M.AgreeOutside h k) : M.AgreeOutside g k :=
  ⟨fun x hx => (h₁.1 x hx).trans (h₂.1 x hx), fun i => (h₁.2 i).trans (h₂.2 i)⟩

theorem AgreeOutside.symm {g h : KhovanovGenerator D} (h₁ : M.AgreeOutside g h) :
    M.AgreeOutside h g :=
  ⟨fun x hx => (h₁.1 x hx).symm, fun i => (h₁.2 i).symm⟩

/-- Generators over one state of the model are determined by their labels at the kept slots and
outside. -/
theorem ext_of_agreeOutside {T : Finset (Fin M.code.numCrossings)} {g h : KhovanovGenerator D}
    (hg : g.state = M.state T) (hh : h.state = M.state T) (hres : M.restrict g = M.restrict h)
    (hout : M.AgreeOutside g h) : g = h := by
  obtain ⟨Bg, lg⟩ := g
  obtain ⟨Bh, lh⟩ := h
  obtain rfl : Bg = M.state T := hg
  obtain rfl : Bh = M.state T := hh
  refine congrArg (KhovanovGenerator.mk _) (funext fun C => ?_)
  obtain ⟨x | i, rfl⟩ := D.circleOf_surjective _ C
  · by_cases hx : M.Meets x
    · obtain ⟨y, hy⟩ := hx
      have e : D.circleThrough (M.state T) x = D.circleThrough (M.state T) (M.slot y) :=
        (D.circleThrough_eq_iff _).2 (M.stateSetoid_of_pass hy)
      show lg (D.circleThrough _ x) = lh (D.circleThrough _ x)
      rw [e]
      exact congrFun hres y
    · exact hout.1 x hx
  · exact hout.2 i

/-- A labelling of the kept slots and a generator extend to a generator over any state of the
model. -/
theorem exists_lift (T₀ T : Finset (Fin M.code.numCrossings)) {g : KhovanovGenerator D}
    (hg : g.state = M.state T₀) {L : Fin M.code.numCrossings × Fin 4 → KhovanovLabel}
    (hL : ∀ u v, M.code.stateSetoid T u v → L u = L v) :
    ∃ h : KhovanovGenerator D, h.state = M.state T ∧ M.restrict h = L ∧ M.AgreeOutside g h := by
  classical
  let lab : Fin D.numCrossings × Fin 4 → KhovanovLabel := fun x =>
    if hx : M.Meets x then L hx.choose else g.label (D.circleThrough g.state x)
  have hlab : ∀ x x', D.stateSetoid (M.state T) x x' → lab x = lab x' := by
    intro x x' h
    by_cases hx : M.Meets x
    · have hx' : M.Meets x' := by
        by_contra hx'
        obtain ⟨y, hy⟩ := hx
        exact hx' ⟨y, Setoid.trans' _ (M.pass_of_not_meets hx' (Setoid.symm' _ h)) hy⟩
      simp only [lab, dif_pos hx, dif_pos hx']
      refine hL _ _ ((M.stateSetoid_slot_iff T).1 ?_)
      exact Setoid.trans' _ (Setoid.symm' _ (M.stateSetoid_of_pass hx.choose_spec))
        (Setoid.trans' _ h (M.stateSetoid_of_pass hx'.choose_spec))
    · have hp := M.pass_of_not_meets hx h
      have hx' : ¬ M.Meets x' := fun ⟨y, hy⟩ => hx ⟨y, Setoid.trans' _ hp hy⟩
      simp only [lab, dif_neg hx, dif_neg hx']
      exact congrArg g.label ((D.circleThrough_eq_iff _).2 (hg ▸ M.stateSetoid_of_pass hp))
  let l : Labelling (D.circleSetoid (M.state T)) :=
    ⟨Sum.elim lab fun i => g.label (.inr i), fun z z' h => by
      rcases z with x | i <;> rcases z' with x' | i'
      · exact hlab x x' ((D.circleSetoid_inl_iff _).1 h)
      · exact absurd h (by simp [circleOf, circleThrough])
      · exact absurd h (by simp [circleOf, circleThrough])
      · obtain rfl : i = i' := by simpa [circleOf] using h
        rfl⟩
  have hl : ∀ z, (labellingEquiv (M.state T)).symm l (D.circleOf (M.state T) z) = l.1 z :=
    fun z => by
      rw [← labellingEquiv_apply (M.state T) ((labellingEquiv (M.state T)).symm l),
        Equiv.apply_symm_apply]
  refine ⟨⟨M.state T, (labellingEquiv (M.state T)).symm l⟩, rfl, funext fun y => ?_,
    fun x hx => ?_, fun i => (hl (.inr i)).symm⟩
  · refine (hl (.inl (M.slot y))).trans ?_
    have hy : M.Meets (M.slot y) := ⟨y, Setoid.refl' _ _⟩
    show lab (M.slot y) = L y
    simp only [lab, dif_pos hy]
    exact hL _ _ ((M.stateSetoid_slot_iff T).1
      (Setoid.symm' _ (M.stateSetoid_of_pass hy.choose_spec)))
  · refine Eq.trans ?_ (hl (.inl x)).symm
    show _ = lab x
    simp [lab, dif_neg hx]

open SquareModel in
/-- An edge of the cube at a kept crossing is an edge of the model that changes nothing
outside. -/
theorem edgeCoeff_ne_zero_iff {T : Finset (Fin M.code.numCrossings)}
    {i : Fin M.code.numCrossings} (hi : i ∉ T) {g h : KhovanovGenerator D}
    (hg : g.state = M.state T) (hh : h.state = M.state (insert i T)) :
    KhovanovGenerator.edgeCoeff (0 : ℤ) 0 (M.emb i) g h ≠ 0 ↔
      IsSlotStep M.code T i (M.restrict g) (M.restrict h) ∧ M.AgreeOutside g h := by
  classical
  have hR : ∀ u v, D.circleThrough g.state (M.slot u) = D.circleThrough g.state (M.slot v) ↔
      M.code.stateSetoid T u v := fun u v => by
    rw [hg, D.circleThrough_eq_iff, M.stateSetoid_slot_iff]
  have hR' : ∀ u v, D.circleThrough h.state (M.slot u) = D.circleThrough h.state (M.slot v) ↔
      M.code.stateSetoid (insert i T) u v := fun u v => by
    rw [hh, D.circleThrough_eq_iff, M.stateSetoid_slot_iff]
  have h02 : D.circleThrough g.state (M.emb i, 0) = D.circleThrough g.state (M.emb i, 2) ↔
      M.code.stateSetoid T (i, 0) (i, 2) := hR (i, 0) (i, 2)
  have h02' : D.circleThrough h.state (M.emb i, 0) = D.circleThrough h.state (M.emb i, 2) ↔
      M.code.stateSetoid (insert i T) (i, 0) (i, 2) := hR' (i, 0) (i, 2)
  have hcoeff : KhovanovGenerator.edgeCoeff (0 : ℤ) 0 (M.emb i) g h =
      if KhovanovGenerator.AgreeAwayFrom (M.emb i) g h then
        if ¬ M.code.stateSetoid T (i, 0) (i, 2) then
          frobeniusMul (0 : ℤ) 0 (M.restrict g (i, 0)) (M.restrict g (i, 2)) (M.restrict h (i, 0))
        else if ¬ M.code.stateSetoid (insert i T) (i, 0) (i, 2) then
          frobeniusComul (0 : ℤ) 0 (M.restrict g (i, 0)) (M.restrict h (i, 0))
            (M.restrict h (i, 2))
        else 0
      else 0 := by
    simp only [KhovanovGenerator.edgeCoeff, ne_eq, h02, h02']
    rfl
  have hagree : KhovanovGenerator.AgreeAwayFrom (M.emb i) g h ↔
      (∀ y, ¬ M.code.stateSetoid T y (i, 0) → ¬ M.code.stateSetoid T y (i, 2) →
        M.restrict g y = M.restrict h y) ∧ M.AgreeOutside g h := by
    constructor
    · refine fun ⟨h₁, h₂⟩ => ⟨fun y h0 h2 => h₁ (M.slot y) (fun e => h0 ((hR y (i, 0)).1 e))
        (fun e => h2 ((hR y (i, 2)).1 e)), fun x hx => h₁ x ?_ ?_, h₂⟩
      all_goals
        intro e
        rw [D.circleThrough_eq_iff, hg] at e
      · exact hx ⟨(i, 0), M.pass_of_not_meets hx e⟩
      · exact hx ⟨(i, 2), M.pass_of_not_meets hx e⟩
    · refine fun ⟨h₁, h₂, h₃⟩ => ⟨fun x h0 h2 => ?_, h₃⟩
      by_cases hx : M.Meets x
      · obtain ⟨y, hy⟩ := hx
        have e : D.circleThrough g.state x = D.circleThrough g.state (M.slot y) :=
          (D.circleThrough_eq_iff _).2 (hg ▸ M.stateSetoid_of_pass hy)
        have e' : D.circleThrough h.state x = D.circleThrough h.state (M.slot y) :=
          (D.circleThrough_eq_iff _).2 (hh ▸ M.stateSetoid_of_pass hy)
        rw [e, e']
        exact h₁ y (fun e0 => h0 (e.trans ((hR y (i, 0)).2 e0)))
          fun e2 => h2 (e.trans ((hR y (i, 2)).2 e2))
      · exact h₂ x hx
  rw [hcoeff]
  constructor
  · intro hne
    by_cases hA : KhovanovGenerator.AgreeAwayFrom (M.emb i) g h
    · rw [if_pos hA] at hne
      exact ⟨⟨hi, fun u v => restrict_const hg, fun u v => restrict_const hh, (hagree.1 hA).1, hne⟩,
        (hagree.1 hA).2⟩
    · exact absurd (if_neg hA) hne
  · rintro ⟨hs, ho⟩
    rw [if_pos (hagree.2 ⟨hs.agree, ho⟩)]
    exact hs.coeff

open SquareModel in
theorem isLadybug_iff {T : Finset (Fin M.code.numCrossings)} {i j : Fin M.code.numCrossings}
    (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) :
    IsLadybug D (M.state T) (M.emb i) (M.emb j) ↔ IsSlotLadybug M.code T i j := by
  have hR : ∀ T' u v, D.circleThrough (M.state T') (M.slot u) =
      D.circleThrough (M.state T') (M.slot v) ↔ M.code.stateSetoid T' u v := fun T' u v => by
    rw [D.circleThrough_eq_iff, M.stateSetoid_slot_iff]
  simp only [IsLadybug, IsSlotLadybug, ne_eq, M.mem_state, M.injective.eq_iff,
    hij, hi, hj, not_false_eq_true, true_and]
  exact and_congr (hR T (i, 2) (i, 0)) (and_congr (hR T (j, 0) (i, 0))
    (and_congr (hR T (j, 2) (i, 0))
      (M.state_insert T i ▸ not_congr (hR (insert i T) (j, 0) (j, 2)))))

end LocalModel

end LinkHomology

end Canon
