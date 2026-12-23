import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.FunctorIso
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovFunctorExistence

/-!
# Uniqueness of the Khovanov functor

A span element of a Khovanov functor spells edge paths in the cube of resolutions, one for each
order of the crossings. Square moves do not change the element spelled, so every Khovanov functor
is isomorphic to the functor of sorted paths and any two are isomorphic.
-/

noncomputable section

namespace Canon

namespace LinkHomology

open UnorientedDiagram ColouredSteps

theorem lt_of_vertexState_insert {n : ℕ} {u v : CubeVertex n} {i : Fin n}
    (hi : i ∉ vertexState v) (h : vertexState u = insert i (vertexState v)) : v < u := by
  refine lt_of_le_of_ne (fun j => Bool.le_iff_imp.2 fun hj => mem_vertexState.1
    (h ▸ Finset.mem_insert_of_mem (mem_vertexState.2 hj))) ?_
  rintro rfl
  exact hi (h ▸ Finset.mem_insert_self _ _)

/-- The vertex of the cube with a given state. -/
def vertexOfState {n : ℕ} (B : Finset (Fin n)) : CubeVertex n := fun i => decide (i ∈ B)

theorem vertexState_vertexOfState {n : ℕ} (B : Finset (Fin n)) :
    vertexState (vertexOfState B) = B := by
  ext i
  simp [mem_vertexState, vertexOfState]

variable {D : LinkDiagram} {J : Set ℤ} {F : BurnsideCubeFunctor D.numCrossings}
  (gen : ∀ v, F.obj v ≃ {g : KhovanovGenerator D.toUnorientedDiagram //
    g.state = vertexState v ∧ g.quantumDegree ∈ J})

/-- A span element spells a path from `g` when it is the composite of the edge elements along
the steps of the path. -/
def Spells : ∀ {u w : CubeVertex D.numCrossings} (h : w < u), F.hom u w h →
    KhovanovGenerator D.toUnorientedDiagram →
    List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram) → Prop
  | _, _, _, _, _, [] => False
  | u, w, _, a, g, [(i, x)] => vertexState u = insert i (vertexState w) ∧
      (gen w (F.tgt a)).1 = g ∧ (gen u (F.src a)).1 = x
  | u, w, _, a, g, (i, x) :: q :: l => ∃ (v : CubeVertex D.numCrossings) (huv : v < u)
      (hvw : w < v) (b : F.hom v w hvw) (c : F.hom u v huv) (e : F.src b = F.tgt c),
      F.comp huv hvw ⟨(b, c), e⟩ = a ∧ (vertexState v = insert i (vertexState w) ∧
        (gen w (F.tgt b)).1 = g ∧ (gen v (F.src b)).1 = x) ∧ Spells huv c x (q :: l)

/-- The requirement on edges of a Khovanov functor, for the names `gen` of its generators. -/
def EdgeCondition : Prop :=
  ∀ (u v : CubeVertex D.numCrossings) (h : v < u),
    (vertexState u).card = (vertexState v).card + 1 → ∀ (x : F.obj u) (y : F.obj v),
      Nat.card {a : F.hom _ _ h // F.src a = x ∧ F.tgt a = y} =
        if khovanovDifferential ℤ D (Pi.single (gen v y).1 1) (gen u x).1 ≠ 0 then 1 else 0

/-- The requirement on ladybug faces of a Khovanov functor with the right pair, for the names
`gen` of its generators. -/
def FaceCondition : Prop :=
  ∀ (u v v' w : CubeVertex D.numCrossings) (huv : v < u) (hvw : w < v) (huv' : v' < u)
    (hv'w : w < v') (i i' : Fin D.numCrossings),
    vertexState v = insert i (vertexState w) → vertexState v' = insert i' (vertexState w) →
    vertexState u = insert i (insert i' (vertexState w)) →
    IsLadybug D.toUnorientedDiagram (vertexState w) i i' →
    ∀ (p : {q : F.hom _ _ hvw × F.hom _ _ huv // F.src q.1 = F.tgt q.2})
      (q : {q : F.hom _ _ hv'w × F.hom _ _ huv' // F.src q.1 = F.tgt q.2}),
      F.comp huv hvw p = F.comp huv' hv'w q →
      ∀ s ∈ ladybugSlots false i,
        (gen v (F.tgt p.1.2)).1.label (D.circleThrough (gen v (F.tgt p.1.2)).1.state s) =
          (gen v' (F.tgt q.1.2)).1.label (D.circleThrough (gen v' (F.tgt q.1.2)).1.state s)

variable {gen} {u v w : CubeVertex D.numCrossings}
  {g x : KhovanovGenerator D.toUnorientedDiagram} {i : Fin D.numCrossings}

theorem notMem_of_insert (h : w < u) (hu : vertexState u = insert i (vertexState w)) :
    i ∉ vertexState w := fun hi => by
  rw [Finset.insert_eq_of_mem hi] at hu
  exact h.ne (vertexState_injective hu.symm)

theorem edge_step_iff (h : w < u) (hu : vertexState u = insert i (vertexState w)) (y : F.obj w)
    (z : F.obj u) : khovanovDifferential ℤ D (Pi.single (gen w y).1 1) (gen u z).1 ≠ 0 ↔
      (khovanovSteps D.toUnorientedDiagram).Step i (gen w y).1 (gen u z).1 := by
  have h₁ : i ∉ (gen w y).1.state := (gen w y).2.1.symm ▸ notMem_of_insert h hu
  have h₂ : (gen u z).1.state = insert i (gen w y).1.state := by
    rw [(gen u z).2.1, (gen w y).2.1, hu]
  rw [khovanovDifferential, bracketDifferential_single, differentialCoeff_of_insert h₁ h₂]
  simp [khovanovSteps, h₁, h₂]

theorem card_succ (h : w < u) (hu : vertexState u = insert i (vertexState w)) :
    (vertexState u).card = (vertexState w).card + 1 := by
  rw [hu, Finset.card_insert_of_notMem (notMem_of_insert h hu)]

theorem edge_step (hedge : EdgeCondition gen) (h : w < u)
    (hu : vertexState u = insert i (vertexState w)) (a : F.hom u w h) :
    (khovanovSteps D.toUnorientedDiagram).Step i (gen w (F.tgt a)).1 (gen u (F.src a)).1 := by
  refine (edge_step_iff h hu _ _).1 fun h0 => ?_
  have hc := hedge u w h (card_succ h hu) (F.src a) (F.tgt a)
  rw [if_neg (not_not.2 h0), Finite.card_eq_zero_iff] at hc
  exact hc.false ⟨a, rfl, rfl⟩

theorem edge_unique (hedge : EdgeCondition gen) (h : w < u)
    (hu : vertexState u = insert i (vertexState w)) {a b : F.hom u w h}
    (hs : F.src a = F.src b) (ht : F.tgt a = F.tgt b) : a = b := by
  have hc := hedge u w h (card_succ h hu) (F.src a) (F.tgt a)
  have hle : Nat.card {c : F.hom u w h // F.src c = F.src a ∧ F.tgt c = F.tgt a} ≤ 1 := by
    rw [hc]; split <;> simp
  have := Finite.card_le_one_iff_subsingleton.1 hle
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨a, rfl, rfl⟩ : {c : F.hom u w h // F.src c = F.src a ∧ F.tgt c = F.tgt a})
      ⟨b, hs.symm, ht.symm⟩)

theorem spells_cons {h : w < u} {a : F.hom u w h}
    {l : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)} (hl : l ≠ []) :
    Spells gen h a g ((i, x) :: l) ↔ ∃ (v : CubeVertex D.numCrossings) (huv : v < u)
      (hvw : w < v) (b : F.hom v w hvw) (c : F.hom u v huv) (e : F.src b = F.tgt c),
      F.comp huv hvw ⟨(b, c), e⟩ = a ∧ Spells gen hvw b g [(i, x)] ∧ Spells gen huv c x l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons q l => rfl

theorem spells_spec (hedge : EdgeCondition gen) :
    ∀ {l : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
      {u w : CubeVertex D.numCrossings} {h : w < u} {a : F.hom u w h}
      {g : KhovanovGenerator D.toUnorientedDiagram}, Spells gen h a g l →
      (gen w (F.tgt a)).1 = g ∧ endPoint g l = (gen u (F.src a)).1 ∧ (khovanovSteps
          D.toUnorientedDiagram).IsPath g l ∧
        vertexState u = vertexState w ∪ (l.map Prod.fst).toFinset
  | [], _, _, _, _, _, ha => ha.elim
  | [(i, x)], u, w, h, a, g, ⟨hu, hg, hx⟩ => by
    refine ⟨hg, hx.symm, ⟨hg ▸ hx ▸ edge_step hedge h hu a, trivial⟩, ?_⟩
    simp [hu, Finset.union_comm (vertexState w)]
  | (i, x) :: q :: l, u, w, h, a, g, ha => by
    obtain ⟨v, huv, hvw, b, c, e, rfl, ⟨hv, hg, hx⟩, hc⟩ := ha
    obtain ⟨-, he, hp, hs⟩ := spells_spec hedge hc
    refine ⟨by rw [F.tgt_comp]; exact hg, he.trans (by rw [F.src_comp]),
      ⟨hg ▸ hx ▸ edge_step hedge hvw hv b, hp⟩, ?_⟩
    rw [hs, hv]
    ext j
    simp
    tauto

theorem ne_nil_of_spells {h : w < u} {a : F.hom u w h}
    {l : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
    (ha : Spells gen h a g l) : l ≠ [] := by
  rintro rfl
  exact ha

theorem spells_unique_element (hedge : EdgeCondition gen) :
    ∀ {l : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
      {u w : CubeVertex D.numCrossings} {h : w < u} {a b : F.hom u w h}
      {g : KhovanovGenerator D.toUnorientedDiagram},
      Spells gen h a g l → Spells gen h b g l → a = b
  | [], _, _, _, _, _, _, ha, _ => ha.elim
  | [(i, x)], u, w, h, a, b, g, ⟨hu, hg, hx⟩, ⟨_, hg', hx'⟩ =>
    edge_unique hedge h hu ((gen u).injective (Subtype.ext (hx.trans hx'.symm)))
      ((gen w).injective (Subtype.ext (hg.trans hg'.symm)))
  | (i, x) :: q :: l, u, w, h, a, b, g, ha, hb => by
    obtain ⟨v, huv, hvw, a₁, a₂, e, rfl, ⟨hv, hg, hx⟩, hc⟩ := ha
    obtain ⟨v', huv', hvw', b₁, b₂, e', rfl, ⟨hv', hg', hx'⟩, hc'⟩ := hb
    obtain rfl : v = v' := vertexState_injective (hv.trans hv'.symm)
    obtain rfl := spells_unique_element hedge hc hc'
    obtain rfl := edge_unique hedge hvw hv ((gen v).injective (Subtype.ext (hx.trans hx'.symm)))
      ((gen w).injective (Subtype.ext (hg.trans hg'.symm)))
    rfl

theorem spells_unique_list (hedge : EdgeCondition gen) :
    ∀ {l l' : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
      {u w : CubeVertex D.numCrossings} {h : w < u} {a : F.hom u w h}
      {g g' : KhovanovGenerator D.toUnorientedDiagram}, Spells gen h a g l →
      Spells gen h a g' l' → l.map Prod.fst = l'.map Prod.fst → l = l'
  | [], _, _, _, _, _, _, _, ha, _, _ => ha.elim
  | [(i, x)], l', u, w, h, a, g, g', ha, hb, hm => by
    obtain ⟨⟨j, y⟩, rfl, hj⟩ := List.map_eq_singleton_iff.1 hm.symm
    simp only at hj
    subst hj
    rw [← ha.2.2, ← hb.2.2]
  | (i, x) :: q :: l, l', u, w, h, a, g, g', ha, hb, hm => by
    obtain ⟨v, huv, hvw, a₁, a₂, e, rfl, ⟨hv, hg, hx⟩, hc⟩ := ha
    rcases l' with _ | ⟨⟨j, y⟩, _ | ⟨q', m⟩⟩
    · simp at hm
    · simp at hm
    obtain ⟨v', huv', hvw', b₁, b₂, e', hab, ⟨hv', hg', hx'⟩, hc'⟩ := hb
    obtain ⟨rfl, hrest⟩ := List.cons.inj hm
    obtain rfl : v' = v := vertexState_injective (hv'.trans hv.symm)
    cases (F.comp huv hvw).injective hab
    rw [spells_unique_list hedge hc hc' hrest, ← hx, ← hx']

variable (hD : D.IsPlanar)
include hD

theorem degree_of_step (hs : (khovanovSteps D.toUnorientedDiagram).Step i g x) (hg :
    g.quantumDegree ∈ J) :
    x.quantumDegree ∈ J := by
  have h : (endPoint g [(i, x)]).quantumDegree = g.quantumDegree :=
    quantumDegree_endPoint hD (l := [(i, x)]) ⟨hs, trivial⟩
  exact h ▸ hg

theorem exists_spells_edge (hedge : EdgeCondition gen) (h : w < u) (hs : (khovanovSteps
    D.toUnorientedDiagram).Step i g x)
    (hg : g.state = vertexState w) (hq : g.quantumDegree ∈ J)
    (hu' : vertexState u = insert i (vertexState w)) : ∃ a, Spells gen h a g [(i, x)] := by
  have hxs : x.state = vertexState u := by rw [hs.2.1, hg, hu']
  let z := (gen u).symm ⟨x, hxs, degree_of_step hD hs hq⟩
  let y := (gen w).symm ⟨g, hg, hq⟩
  have hz : (gen u z).1 = x := by simp [z]
  have hy : (gen w y).1 = g := by simp [y]
  have hc := hedge u w h (card_succ h hu') z y
  rw [if_pos ((edge_step_iff h hu' y z).2 (by rw [hy, hz]; exact hs))] at hc
  obtain ⟨⟨a, ha₁, ha₂⟩⟩ := (Nat.card_pos_iff.1 (hc ▸ Nat.one_pos)).1
  exact ⟨a, hu', by rw [ha₂, hy], by rw [ha₁, hz]⟩

theorem exists_spells (hedge : EdgeCondition gen) :
    ∀ {l : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
      {u w : CubeVertex D.numCrossings} (h : w < u)
      {g : KhovanovGenerator D.toUnorientedDiagram}, l ≠ [] → (khovanovSteps
          D.toUnorientedDiagram).IsPath g l →
      g.state = vertexState w → g.quantumDegree ∈ J →
      vertexState u = vertexState w ∪ (l.map Prod.fst).toFinset → ∃ a, Spells gen h a g l
  | [], _, _, _, _, hl, _, _, _, _ => absurd rfl hl
  | [(i, x)], u, w, h, g, _, ⟨hs, _⟩, hg, hq, hu => by
    refine exists_spells_edge hD hedge h hs hg hq ?_
    rw [hu]
    simp [Finset.union_comm (vertexState w)]
  | (i, x) :: q :: l, u, w, h, g, _, ⟨hs, hp⟩, hg, hq, hu => by
    let v : CubeVertex D.numCrossings := vertexOfState (insert i (vertexState w))
    have hv : vertexState v = insert i (vertexState w) := vertexState_vertexOfState _
    have hiw : i ∉ vertexState w := hg ▸ hs.1
    have hvw : w < v := lt_of_vertexState_insert hiw hv
    have hu' : vertexState u = vertexState v ∪ ((q :: l).map Prod.fst).toFinset := by
      rw [hu, hv, List.map_cons, List.toFinset_cons, Finset.union_insert, Finset.insert_union]
    have hxs : x.state = vertexState v := by rw [hs.2.1, hg, hv]
    have hq1 : q.1 ∉ vertexState v := by
      obtain ⟨a, y⟩ := q
      exact hxs ▸ hp.1.1
    have huv : v < u := by
      refine lt_of_le_of_ne (fun j => Bool.le_iff_imp.2 fun hj => mem_vertexState.1
        (hu' ▸ Finset.mem_union_left _ (mem_vertexState.2 hj))) fun e => ?_
      exact hq1 (by
        rw [e, hu']
        exact Finset.mem_union_right _ (by simp))
    obtain ⟨c, hc⟩ := exists_spells hedge huv (List.cons_ne_nil q l) hp hxs
      (degree_of_step hD hs hq) hu'
    obtain ⟨b, hb⟩ := exists_spells_edge hD hedge hvw hs hg hq hv
    have e : F.src b = F.tgt c :=
      (gen v).injective (Subtype.ext (hb.2.2.trans (spells_spec hedge hc).1.symm))
    exact ⟨_, v, huv, hvw, b, c, e, rfl, hb, hc⟩

omit hD in
theorem spells_append (hedge : EdgeCondition gen) :
    ∀ {l : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
      {l' : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
      {u v w : CubeVertex D.numCrossings} {huv : v < u} {hvw : w < v} {b : F.hom v w hvw}
      {c : F.hom u v huv} (e : F.src b = F.tgt c)
      {g x : KhovanovGenerator D.toUnorientedDiagram}, Spells gen hvw b g l →
      Spells gen huv c x l' →
      Spells gen (hvw.trans huv) (F.comp huv hvw ⟨(b, c), e⟩) g (l ++ l')
  | [], _, _, _, _, _, _, _, _, _, _, _, hb, _ => hb.elim
  | [(i, y)], l', u, v, w, huv, hvw, b, c, e, g, x, hb, hc => by
    have hx : y = x := hb.2.2.symm.trans ((congrArg (fun o => (gen v o).1) e).trans
      (spells_spec hedge hc).1)
    subst hx
    exact (spells_cons (ne_nil_of_spells hc)).2 ⟨v, huv, hvw, b, c, e, rfl, hb, hc⟩
  | (i, y) :: q :: l, l', u, v, w, huv, hvw, b, c, e, g, x, hb, hc => by
    obtain ⟨v₁, hvv₁, hv₁w, b₁, b₂, e₁, rfl, h₁, h₂⟩ := hb
    have e₂ : F.src b₂ = F.tgt c := (F.src_comp hvv₁ hv₁w ⟨(b₁, b₂), e₁⟩).symm.trans e
    exact ⟨v₁, hvv₁.trans huv, hv₁w, b₁, F.comp huv hvv₁ ⟨(b₂, c), e₂⟩,
      e₁.trans (F.tgt_comp huv hvv₁ ⟨(b₂, c), e₂⟩).symm,
      (F.comp_assoc huv hvv₁ hv₁w c b₂ b₁ e₂ e₁).symm, h₁, spells_append hedge e₂ h₂ hc⟩

theorem spells_square (hedge : EdgeCondition gen) (hface : FaceCondition gen) {h : w < u}
    {z : F.hom u w h} {a b : Fin D.numCrossings}
    {y k : KhovanovGenerator D.toUnorientedDiagram}
    (hp : (khovanovSteps D.toUnorientedDiagram).Partner g a b x y k) (hz : Spells gen h z g [(a,
        x), (b, y)]) :
    Spells gen h z g [(b, k), (a, y)] := by
  obtain ⟨v, huv, hvw, p₁, p₂, e, rfl, ⟨hv, hg, hx⟩, hu, hx', hy⟩ := hz
  have hab : a ≠ b := fun e => hp.2.1.1 (hp.1.2.1 ▸ e ▸ Finset.mem_insert_self _ _)
  have hb : b ∉ vertexState w := fun hb =>
    notMem_of_insert huv hu (hv ▸ Finset.mem_insert_of_mem hb)
  have hu' : vertexState u = insert a (insert b (vertexState w)) := by
    rw [hu, hv, Finset.insert_comm]
  let v' : CubeVertex D.numCrossings := vertexOfState (insert b (vertexState w))
  have hv' : vertexState v' = insert b (vertexState w) := vertexState_vertexOfState _
  have hv'w : w < v' := lt_of_vertexState_insert hb hv'
  have huv' : v' < u := lt_of_vertexState_insert (i := a) (by
    rw [hv']; simp [hab, notMem_of_insert hvw hv]) (by rw [hu', hv'])
  let q := (F.comp huv' hv'w).symm (F.comp huv hvw ⟨(p₁, p₂), e⟩)
  have hq : F.comp huv' hv'w q = F.comp huv hvw ⟨(p₁, p₂), e⟩ := Equiv.apply_symm_apply _ _
  have hqs : F.src q.1.2 = F.src p₂ := by rw [← F.src_comp huv' hv'w q, hq, F.src_comp]
  have hqt : F.tgt q.1.1 = F.tgt p₁ := by rw [← F.tgt_comp huv' hv'w q, hq, F.tgt_comp]
  have hk : (khovanovSteps D.toUnorientedDiagram).Partner g a b x y (gen v' (F.src q.1.1)).1 := by
    refine ⟨hp.1, hp.2.1, ?_, ?_, fun hlad => ?_⟩
    · have := edge_step (gen := gen) hedge hv'w hv' q.1.1
      rwa [hqt, hg] at this
    · have := edge_step (gen := gen) hedge huv' (by rw [hu', hv']) q.1.2
      rwa [hqs, hy, ← q.2] at this
    · have hlad' : IsLadybug D.toUnorientedDiagram (vertexState w) a b := by
        have : x.state.erase a = vertexState w := by
          rw [← hx, (gen v (F.src p₁)).2.1, hv, Finset.erase_insert (notMem_of_insert hvw hv)]
        rwa [this] at hlad
      have hs := hface u v v' w huv hvw huv' hv'w a b hv hv' hu' hlad' ⟨(p₁, p₂), e⟩ q hq.symm
      have h₀ := hs (a, 0) (by simp [ladybugSlots])
      have h₂ := hs (a, 2) (by simp [ladybugSlots])
      rw [hx', ← q.2] at h₀ h₂
      exact ⟨h₀, h₂⟩
  have hkk : (gen v' (F.src q.1.1)).1 = k :=
    ((khovanovSteps_isCoherent hD).existsUnique_partner hp.1 hp.2.1).unique hk hp
  exact ⟨v', huv', hv'w, q.1.1, q.1.2, q.2, hq, ⟨hv', by rw [hqt, hg], hkk⟩,
    by rw [hu', hv'], by rw [← q.2, hkk], by rw [hqs, hy]⟩

theorem spells_move (hedge : EdgeCondition gen) (hface : FaceCondition gen)
    {l l' : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
    (hm : (khovanovSteps D.toUnorientedDiagram).Move g l l') : ∀ {u w : CubeVertex D.numCrossings}
        {h : w < u}
      {a : F.hom u w h}, Spells gen h a g l → Spells gen h a g l' := by
  induction hm with
  | @square g x y k a b t hp =>
    intro u w h z hz
    rcases t with _ | ⟨q, t⟩
    · exact spells_square hD hedge hface hp hz
    · obtain ⟨v₁, huv₁, hv₁w, p₁, r, e, rfl, h₁, v₂, huv₂, hv₂v₁, p₂, r', e', rfl, h₂, h₃⟩ := hz
      have e₀ : F.src p₁ = F.tgt p₂ := e.trans (F.tgt_comp huv₂ hv₂v₁ ⟨(p₂, r'), e'⟩)
      rw [← F.comp_assoc huv₂ hv₂v₁ hv₁w r' p₂ p₁ e' e₀]
      have hpair : Spells gen (hv₁w.trans hv₂v₁) (F.comp hv₂v₁ hv₁w ⟨(p₁, p₂), e₀⟩) g
          [(a, x), (b, y)] := ⟨v₁, hv₂v₁, hv₁w, p₁, p₂, e₀, rfl, h₁, h₂⟩
      exact spells_append hedge _ (spells_square hD hedge hface hp hpair) h₃
  | @tail g x w' v' a hm' ih =>
    intro u w h z hz
    have hne : ∀ {l l' : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
        {g}, (khovanovSteps D.toUnorientedDiagram).Move g l l' → l ≠ [] ∧ l' ≠ [] := fun hm => by
      cases hm <;> exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
    obtain ⟨v, huv, hvw, p₁, r, e, rfl, h₁, h₂⟩ := (spells_cons (hne hm').1).1 hz
    exact (spells_cons (hne hm').2).2 ⟨v, huv, hvw, p₁, r, e, rfl, h₁, ih h₂⟩

theorem spells_iff_of_related (hedge : EdgeCondition gen) (hface : FaceCondition gen)
    {l l' : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
    (hr : (khovanovSteps D.toUnorientedDiagram).Related g l l') {h : w < u} {a : F.hom u w h} :
    Spells gen h a g l ↔ Spells gen h a g l' := by
  induction hr with
  | rel l l' hm =>
    refine ⟨spells_move hD hedge hface hm, fun hb => ?_⟩
    obtain ⟨hg, -, hp, hs⟩ := spells_spec hedge hb
    have hl : l ≠ [] := by cases hm <;> exact List.cons_ne_nil _ _
    obtain ⟨a', ha'⟩ := exists_spells hD hedge h hl (hm.isPath_iff.1.2 hp)
      (hg ▸ (gen w _).2.1) (hg ▸ (gen w _).2.2)
      (by rw [hs, List.toFinset_eq_of_perm _ _ hm.perm])
    exact spells_unique_element hedge (spells_move hD hedge hface hm ha') hb ▸ ha'
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit hD in
theorem exists_insert (h : w < u) :
    ∃ i ∈ vertexState u, i ∉ vertexState w := by
  by_contra hn
  push Not at hn
  exact h.ne (vertexState_injective ((vertexState_mono h.le).antisymm hn))

omit hD in
/-- Every span element spells some path. -/
theorem exists_path (h : w < u) (a : F.hom u w h) :
    ∃ l, Spells gen h a (gen w (F.tgt a)).1 l := by
  suffices ∀ m, ∀ {u w : CubeVertex D.numCrossings} (h : w < u) (a : F.hom u w h),
      (vertexState u \ vertexState w).card ≤ m → ∃ l, Spells gen h a (gen w (F.tgt a)).1 l from
    this _ h a le_rfl
  intro m
  induction m with
  | zero =>
    intro u w h a hm
    obtain ⟨i, hi, hi'⟩ := exists_insert h
    exact absurd (Finset.card_pos.2 ⟨i, Finset.mem_sdiff.2 ⟨hi, hi'⟩⟩) (by omega)
  | succ m ih =>
    intro u w h a hm
    obtain ⟨i, hi, hi'⟩ := exists_insert h
    by_cases hu : vertexState u = insert i (vertexState w)
    · exact ⟨[(i, (gen u (F.src a)).1)], hu, rfl, rfl⟩
    let v : CubeVertex D.numCrossings := vertexOfState (insert i (vertexState w))
    have hv : vertexState v = insert i (vertexState w) := vertexState_vertexOfState _
    have hvw : w < v := lt_of_vertexState_insert hi' hv
    have huv : v < u := lt_of_le_of_ne (fun j => Bool.le_iff_imp.2 fun hj => by
      refine mem_vertexState.1 ?_
      rcases Finset.mem_insert.1 (hv ▸ mem_vertexState.2 hj) with rfl | hj
      · exact hi
      · exact vertexState_mono h.le hj) fun e => hu (e ▸ hv)
    let p := (F.comp huv hvw).symm a
    have hp : F.comp huv hvw ⟨(p.1.1, p.1.2), p.2⟩ = a := (F.comp huv hvw).apply_symm_apply a
    obtain ⟨l, hl⟩ := ih huv p.1.2 (by
      have hlt : (vertexState u \ vertexState v).card < (vertexState u \ vertexState w).card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset
          (Finset.sdiff_subset_sdiff le_rfl (vertexState_mono hvw.le)) |>.2
          ⟨i, Finset.mem_sdiff.2 ⟨hi, hi'⟩, fun hh => (Finset.mem_sdiff.1 hh).2
            (hv ▸ Finset.mem_insert_self _ _)⟩)
      omega)
    refine ⟨(i, (gen v (F.src p.1.1)).1) :: l, (spells_cons (ne_nil_of_spells hl)).2
      ⟨v, huv, hvw, p.1.1, p.1.2, p.2, hp, ⟨hv, ?_, rfl⟩, p.2 ▸ hl⟩⟩
    rw [← hp, F.tgt_comp]

theorem existsUnique_spells (hedge : EdgeCondition gen) (h : w < u)
    (p : SortedPath D J u w) : ∃! a, Spells gen h a p.start.1 p.steps := by
  have hl : p.steps ≠ [] := by
    intro e
    have hc := p.colours_eq
    rw [e, List.map_nil, crossingsBetween] at hc
    obtain ⟨i, hi, hi'⟩ := exists_insert h
    exact List.not_mem_nil (hc ▸ (Finset.mem_sort _).2 (Finset.mem_sdiff.2 ⟨hi, hi'⟩))
  obtain ⟨a, ha⟩ := exists_spells hD hedge h hl p.isPath p.start.2.1 p.start.2.2 (by
    rw [p.colours_eq, crossingsBetween, Finset.sort_toFinset,
      Finset.union_sdiff_of_subset (vertexState_mono h.le)])
  exact ⟨a, ha, fun b hb => spells_unique_element hedge hb ha⟩

theorem exists_iso_sortedPathFunctor (hF : IsKhovanovFunctor D J F) :
    Nonempty (BurnsideCubeFunctor.Iso (sortedPathFunctor hD J) F) := by
  obtain ⟨gen, hedge, hface⟩ := hF
  replace hedge : EdgeCondition gen := hedge
  replace hface : FaceCondition gen := hface
  let ψ : ∀ {u w : CubeVertex D.numCrossings} (h : w < u), SortedPath D J u w → F.hom u w h :=
    fun h p => (existsUnique_spells hD hedge h p).choose
  have hψ : ∀ {u w : CubeVertex D.numCrossings} (h : w < u) (p : SortedPath D J u w),
      Spells gen h (ψ h p) p.start.1 p.steps :=
    fun h p => (existsUnique_spells hD hedge h p).choose_spec.1
  have hbij : ∀ {u w : CubeVertex D.numCrossings} (h : w < u), Function.Bijective (ψ h) := by
    refine fun {u w} h => ⟨fun p q e => ?_, fun a => ?_⟩
    · have hp := hψ h p
      rw [e] at hp
      exact SortedPath.ext (Subtype.ext ((spells_spec hedge hp).1.symm.trans
        (spells_spec hedge (hψ h q)).1)) (spells_unique_list hedge hp (hψ h q)
          (p.colours_eq.trans q.colours_eq.symm))
    · obtain ⟨l, hl⟩ := exists_path (gen := gen) h a
      obtain ⟨-, -, hp, hs⟩ := spells_spec hedge hl
      have hnd : ∀ {l : List (Fin D.numCrossings × KhovanovGenerator D.toUnorientedDiagram)}
          {g : KhovanovGenerator D.toUnorientedDiagram}, (khovanovSteps
              D.toUnorientedDiagram).IsPath g l →
          (l.map Prod.fst).Nodup ∧ ∀ i ∈ l.map Prod.fst, i ∉ g.state := by
        intro l
        induction l with
        | nil => exact fun _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
        | cons q l ih =>
          obtain ⟨i, x⟩ := q
          rintro g ⟨hs, hp⟩
          refine ⟨List.nodup_cons.2 ⟨fun hi => (ih hp).2 i hi
            (hs.2.1 ▸ Finset.mem_insert_self _ _), (ih hp).1⟩, fun j hj => ?_⟩
          rcases List.mem_cons.1 hj with rfl | hj
          · exact hs.1
          · exact fun hg => (ih hp).2 j hj (hs.2.1 ▸ Finset.mem_insert_of_mem hg)
      have hperm : (l.map Prod.fst).Perm (crossingsBetween u w) := by
        refine (List.perm_ext_iff_of_nodup (hnd hp).1 (Finset.sort_nodup _ _)).2 fun i => ?_
        simp only [Finset.mem_sort, Finset.mem_sdiff, hs]
        have : i ∈ l.map Prod.fst → i ∉ vertexState w :=
          fun hi => (gen w (F.tgt a)).2.1 ▸ (hnd hp).2 i hi
        simp only [Finset.mem_union, List.mem_toFinset]
        tauto
      obtain ⟨p, hps, hr⟩ := SortedPath.exists_of_path hD (gen w (F.tgt a)) hp hperm
      refine ⟨p, spells_unique_element hedge (hψ h p) ?_⟩
      rw [hps]
      exact (spells_iff_of_related hD hedge hface hr).1 hl
  refine ⟨{
    obj := fun v => (gen v).symm
    hom := fun h => Equiv.ofBijective (ψ h) (hbij h)
    src_hom := fun {u w} h p => ?_
    tgt_hom := fun {u w} h p => ?_
    comp_hom := fun {u v w} huv hvw a b hab => ?_ }⟩
  · refine (gen u).eq_symm_apply.2 (Subtype.ext ?_)
    exact (spells_spec hedge (hψ h p)).2.1.symm
  · refine (gen w).eq_symm_apply.2 (Subtype.ext ?_)
    exact (spells_spec hedge (hψ h p)).1
  · show ψ (hvw.trans huv) (SortedPath.compose hD huv.le hvw.le ⟨(b, a), hab⟩) = _
    obtain ⟨hs, hr⟩ := SortedPath.compose_spec hD huv.le hvw.le ⟨(b, a), hab⟩
    refine spells_unique_element hedge (hψ (hvw.trans huv) _) ?_
    rw [hs]
    exact (spells_iff_of_related hD hedge hface hr).1
      (spells_append hedge _ (hψ hvw b) (hψ huv a))

/-- Any two Khovanov functors of a planar diagram on the same degrees, with the right pair, are
isomorphic. -/
theorem nonempty_iso_of_isKhovanovFunctor {F' : BurnsideCubeFunctor D.numCrossings}
    (hF : IsKhovanovFunctor D J F) (hF' : IsKhovanovFunctor D J F') :
    Nonempty (BurnsideCubeFunctor.Iso F F') :=
  let ⟨e⟩ := exists_iso_sortedPathFunctor hD hF
  let ⟨e'⟩ := exists_iso_sortedPathFunctor hD hF'
  ⟨e.symm.trans e'⟩

end LinkHomology

end Canon

end
