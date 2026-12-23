import Canon.Topology.Knot.FiniteType.ChordDiagram.Skeleton


noncomputable section

namespace JacobiGraphMoves

open TangleSkeleton UniTrivalentGraph

section Copies

variable {X : TangleSkeleton}

def copy : Bool → X.Point → X.Point ⊕ X.Point
  | false => Sum.inl
  | true => Sum.inr

def sel : Bool → X.Point ⊕ X.Point → Option X.Point
  | false => Sum.getLeft?
  | true => Sum.getRight?

theorem sel_eq_some {b : Bool} {x : X.Point ⊕ X.Point} {p : X.Point} :
    sel b x = some p ↔ x = copy b p := by
  cases b <;> rcases x with x | x <;> simp [sel, copy, eq_comm]

theorem sel_copy (b : Bool) (p : X.Point) : sel b (copy b p) = some p :=
  sel_eq_some.2 rfl

theorem exists_copy_of_isLeft (x : X.Point ⊕ X.Point) (b : Bool) (h : x.isLeft = !b) :
    ∃ p, x = copy b p := by
  cases b <;> rcases x with x | x <;> simp_all [copy]

theorem isLeft_copy (b : Bool) (p : X.Point) : (copy b p).isLeft = !b := by
  cases b <;> rfl

def idReparam (X : TangleSkeleton) : X.Reparam where
  circ _ := id
  arc _ := id
  circ_continuous _ := continuous_id
  circ_strictMono _ := strictMono_id
  circ_add _ _ := rfl
  arc_continuous _ := continuous_id
  arc_strictMono _ := strictMono_id
  arc_zero _ := rfl
  arc_one _ := rfl

theorem idReparam_toFun (p : X.Point) : (idReparam X).toFun p = p := by
  rcases p with ⟨i, z⟩ | ⟨j, t⟩
  · simp [Reparam.toFun, idReparam, Circle.exp_arg]
  · simp [Reparam.toFun, idReparam, Set.projIcc_val]

theorem isOnSkeleton_of_iso {G G' : UniTrivalentGraph X.Point} (e : G.HalfEdge ≃ G'.HalfEdge)
    (hr : ∀ h, G'.rot (e h) = e (G.rot h)) (hf : ∀ h, G'.foot (e h) = G.foot h)
    (hG : G.IsOnSkeleton X) : G'.IsOnSkeleton X := by
  refine ⟨fun x hx => ?_, fun x j => ?_⟩
  · obtain ⟨h, rfl⟩ := e.surjective x
    rw [hf]
    exact hG.1 h (e.injective ((hr h).symm.trans hx))
  · obtain ⟨h, rfl⟩ := e.surjective x
    rw [hf]
    exact hG.2 h j

end Copies

section Closed

variable {β γ : Type*}

theorem closed_compl (D : UniTrivalentGraph β) (S : Finset D.HalfEdge)
    (hS : ∀ h ∈ S, D.pair h ∈ S ∧ D.rot h ∈ S) : ∀ h ∈ Sᶜ, D.pair h ∈ Sᶜ ∧ D.rot h ∈ Sᶜ := by
  intro h hh
  simp only [Finset.mem_compl] at hh ⊢
  refine ⟨fun hp => hh ?_, fun hr => hh ?_⟩
  · simpa [D.pair_pair] using (hS _ hp).1
  · have := (hS _ (hS _ hr).2).2
    rwa [D.rot_rot_rot] at this

theorem closed_iff {D : UniTrivalentGraph β} {D' : UniTrivalentGraph γ}
    (e : D.HalfEdge ≃ D'.HalfEdge)
    (hp : ∀ h, D'.pair (e h) = e (D.pair h)) (hr : ∀ h, D'.rot (e h) = e (D.rot h))
    (S : Finset D.HalfEdge) (T : Finset D'.HalfEdge) (hST : ∀ h, h ∈ S ↔ e h ∈ T) :
    (∀ h ∈ S, D.pair h ∈ S ∧ D.rot h ∈ S) ↔ ∀ h ∈ T, D'.pair h ∈ T ∧ D'.rot h ∈ T := by
  constructor
  · intro hc x hx
    obtain ⟨h, rfl⟩ := e.surjective x
    rw [hp, hr, ← hST, ← hST]
    exact hc h ((hST h).2 hx)
  · intro hc h hh
    rw [hST, hST, ← hp, ← hr]
    exact hc (e h) ((hST h).1 hh)

theorem rot_mem_iff {D : UniTrivalentGraph β} {S : Finset D.HalfEdge}
    (hS : ∀ h ∈ S, D.pair h ∈ S ∧ D.rot h ∈ S) (y : D.HalfEdge) : D.rot y ∈ S ↔ y ∈ S :=
  ⟨fun a => by
    have := (hS _ (hS _ a).2).2
    rwa [D.rot_rot_rot] at this, fun a => (hS y a).2⟩

theorem pair_mem_iff {D : UniTrivalentGraph β} {S : Finset D.HalfEdge}
    (hS : ∀ h ∈ S, D.pair h ∈ S ∧ D.rot h ∈ S) (y : D.HalfEdge) : D.pair y ∈ S ↔ y ∈ S :=
  ⟨fun a => by
    have := (hS _ a).1
    rwa [D.pair_pair] at this, fun a => (hS y a).1⟩

theorem degree_congr {G : UniTrivalentGraph β} {G' : UniTrivalentGraph γ}
    (e : G.HalfEdge ≃ G'.HalfEdge) (hr : ∀ h, G'.rot (e h) = e (G.rot h)) :
    G'.degree = G.degree := by
  have key : ∀ x, G'.rot (e x) = e x ↔ G.rot x = x := fun x => by rw [hr, e.apply_eq_iff_eq]
  have h1 : (Finset.univ.filter fun h => G'.rot h = h).card =
      (Finset.univ.filter fun h => G.rot h = h).card :=
    Finset.card_equiv e.symm fun i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← key (e.symm i),
        Equiv.apply_symm_apply]
  have h2 : (Finset.univ.filter fun h => G'.rot h ≠ h).card =
      (Finset.univ.filter fun h => G.rot h ≠ h).card :=
    Finset.card_equiv e.symm fun i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ← key (e.symm i),
        Equiv.apply_symm_apply]
  simp only [UniTrivalentGraph.degree, h1, h2]

def unionEquiv {G : UniTrivalentGraph β} {D : UniTrivalentGraph γ}
    (e : G.HalfEdge → D.HalfEdge) (he : Function.Injective e) (S : Finset D.HalfEdge)
    (hS : Set.range e = ↑S) : G.HalfEdge ≃ {h // h ∈ S} :=
  Equiv.ofBijective (fun x => ⟨e x, by rw [← Finset.mem_coe, ← hS]; exact ⟨x, rfl⟩⟩)
    ⟨fun _ _ h => he (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ : y.1 ∈ Set.range e := by rw [hS]; exact y.2
      exact ⟨x, Subtype.ext hx⟩⟩

end Closed

section Moves

variable {β : Type*}

theorem swap_val [DecidableEq β] {S : Finset β} [DecidableEq {h // h ∈ S}]
    (a b x : {h // h ∈ S}) :
    (Equiv.swap a b x).1 = Equiv.swap a.1 b.1 x.1 := by
  rcases eq_or_ne x a with rfl | hxa
  · simp
  rcases eq_or_ne x b with rfl | hxb
  · simp
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne
    (fun e => hxa (Subtype.ext e)) (fun e => hxb (Subtype.ext e))]

theorem mem_swap_iff (G : UniTrivalentGraph β) (h : G.HalfEdge)
    (S : Finset G.HalfEdge) (hc : ∀ x ∈ S, G.rot x ∈ S) (x : G.HalfEdge) :
    Equiv.swap (G.rot h) (G.rot (G.rot h)) x ∈ S ↔ x ∈ S := by
  have key : G.rot h ∈ S ↔ G.rot (G.rot h) ∈ S := ⟨fun a => hc _ a, fun a => by
    have := hc _ a
    rw [G.rot_rot_rot] at this
    exact hc _ this⟩
  by_cases h1 : x = G.rot h
  · subst h1
    rw [Equiv.swap_apply_left]
    exact key.symm
  by_cases h2 : x = G.rot (G.rot h)
  · subst h2
    rw [Equiv.swap_apply_right]
    exact key
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem asMove_pair (G : UniTrivalentGraph β) (h x : G.HalfEdge) :
    (G.asMove h).pair x = Equiv.swap (G.rot h) (G.rot (G.rot h))
      (G.pair (Equiv.swap (G.rot h) (G.rot (G.rot h)) x)) := by
  simp [asMove, conjPair, Equiv.symm_swap]

theorem closed_asMove_iff (G : UniTrivalentGraph β) (h : G.HalfEdge)
    (S : Finset G.HalfEdge) :
    (∀ x ∈ S, (G.asMove h).pair x ∈ S ∧ (G.asMove h).rot x ∈ S) ↔
      ∀ x ∈ S, G.pair x ∈ S ∧ G.rot x ∈ S := by
  constructor
  · intro hc x hx
    have hr : ∀ y ∈ S, G.rot y ∈ S := fun y hy => (hc y hy).2
    refine ⟨?_, hr x hx⟩
    have := (hc _ ((mem_swap_iff G h S hr x).2 hx)).1
    rw [asMove_pair, Equiv.swap_apply_self] at this
    exact (mem_swap_iff G h S hr _).1 this
  · intro hc x hx
    have hr : ∀ y ∈ S, G.rot y ∈ S := fun y hy => (hc y hy).2
    refine ⟨?_, hr x hx⟩
    rw [asMove_pair]
    exact (mem_swap_iff G h S hr _).2 (hc _ ((mem_swap_iff G h S hr x).2 hx)).1

def ihxPerm (Q : UniTrivalentGraph β) (u : Q.HalfEdge) : Equiv.Perm Q.HalfEdge :=
  Equiv.swap (Q.rot u) (Q.rot (Q.rot u)) * Equiv.swap (Q.rot (Q.rot u)) (Q.rot (Q.pair u))

theorem ihxMove_pair' (Q : UniTrivalentGraph β) (u x : Q.HalfEdge) :
    (Q.ihxMove u).pair x = ihxPerm Q u (Q.pair ((ihxPerm Q u).symm x)) := rfl

def IhxHyps (G : UniTrivalentGraph β) (u : G.HalfEdge) : Prop :=
  G.rot u ≠ u ∧ G.rot (G.pair u) ≠ G.pair u ∧ G.pair u ≠ G.rot u ∧ G.pair u ≠ G.rot (G.rot u)

theorem ihxPerm_facts (G : UniTrivalentGraph β) (u : G.HalfEdge)
    (hu : IhxHyps G u) : ihxPerm G u u = u ∧ ihxPerm G u (G.pair u) = G.pair u := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hu
  have fix : ∀ x, x ≠ G.rot u → x ≠ G.rot (G.rot u) → x ≠ G.rot (G.pair u) →
      ihxPerm G u x = x := fun x ha hb hc => by
    simp only [ihxPerm, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hb hc, Equiv.swap_apply_of_ne_of_ne ha hb]
  refine ⟨fix u (fun e => h₁ e.symm) (fun e => h₁ ?_) (fun e => h₄ ?_),
    fix _ h₃ h₄ (fun e => h₂ e.symm)⟩
  · have := congrArg G.rot e
    rwa [G.rot_rot_rot] at this
  · have := congrArg (fun y => G.rot (G.rot y)) e
    simp only [G.rot_rot_rot] at this
    exact this.symm

theorem ihxMove_pair_u (G : UniTrivalentGraph β) (u : G.HalfEdge)
    (hu : IhxHyps G u) : (G.ihxMove u).pair u = G.pair u := by
  have hs : (ihxPerm G u).symm u = u := by
    rw [Equiv.symm_apply_eq]
    exact (ihxPerm_facts G u hu).1.symm
  rw [ihxMove_pair', hs, (ihxPerm_facts G u hu).2]

theorem ihxPerm_ihxMove (G : UniTrivalentGraph β) (u : G.HalfEdge)
    (hu : IhxHyps G u) : ihxPerm (G.ihxMove u) u = ihxPerm G u := by
  unfold ihxPerm
  rw [ihxMove_pair_u G u hu]
  rfl

theorem ihxHyps_ihxMove (G : UniTrivalentGraph β) (u : G.HalfEdge)
    (hu : IhxHyps G u) : IhxHyps (G.ihxMove u) u := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hu
  refine ⟨h₁, ?_, ?_, ?_⟩ <;> rw [ihxMove_pair_u G u ⟨h₁, h₂, h₃, h₄⟩]
  · exact h₂
  · exact h₃
  · exact h₄

theorem mem_swap_of_iff {γ : Type*} [DecidableEq γ] (S : Finset γ) (x y z : γ)
    (hxy : x ∈ S ↔ y ∈ S) : Equiv.swap x y z ∈ S ↔ z ∈ S := by
  by_cases h1 : z = x
  · subst h1
    rw [Equiv.swap_apply_left]
    exact hxy.symm
  by_cases h2 : z = y
  · subst h2
    rw [Equiv.swap_apply_right]
    exact hxy
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem mem_ihxPerm_iff (G : UniTrivalentGraph β) (u : G.HalfEdge)
    (S : Finset G.HalfEdge) (hr : ∀ x ∈ S, G.rot x ∈ S) (hp : u ∈ S ↔ G.pair u ∈ S)
    (x : G.HalfEdge) : ihxPerm G u x ∈ S ↔ x ∈ S := by
  have rotMem : ∀ y, G.rot y ∈ S ↔ y ∈ S := fun y => ⟨fun a => by
    have := hr _ (hr _ a)
    rwa [G.rot_rot_rot] at this, hr y⟩
  have ha := rotMem u
  have hb := (rotMem (G.rot u)).trans ha
  have hc := (rotMem (G.pair u)).trans hp.symm
  simp only [ihxPerm, Equiv.Perm.mul_apply]
  rw [mem_swap_of_iff S _ _ _ (ha.trans hb.symm), mem_swap_of_iff S _ _ _ (hb.trans hc.symm)]

theorem closed_ihx_iff (G : UniTrivalentGraph β) (u : G.HalfEdge)
    (hu : IhxHyps G u) (S : Finset G.HalfEdge) :
    (∀ x ∈ S, (G.ihxMove u).pair x ∈ S ∧ (G.ihxMove u).rot x ∈ S) ↔
      ∀ x ∈ S, G.pair x ∈ S ∧ G.rot x ∈ S := by
  have hpu := ihxMove_pair_u G u hu
  constructor
  · intro hc
    have hr : ∀ y ∈ S, G.rot y ∈ S := fun y hy => (hc y hy).2
    have hp : u ∈ S ↔ G.pair u ∈ S := ⟨fun a => hpu ▸ (hc u a).1, fun a => by
      have := (hc _ a).1
      rw [← hpu] at this
      exact ((G.ihxMove u).pair_pair u) ▸ this⟩
    intro x hx
    refine ⟨?_, hr x hx⟩
    have := (hc _ ((mem_ihxPerm_iff G u S hr hp x).2 hx)).1
    rw [ihxMove_pair', Equiv.symm_apply_apply] at this
    exact (mem_ihxPerm_iff G u S hr hp _).1 this
  · intro hc
    have hr : ∀ y ∈ S, G.rot y ∈ S := fun y hy => (hc y hy).2
    have hp : u ∈ S ↔ G.pair u ∈ S := ⟨fun a => (hc u a).1, fun a => by
      have := (hc _ a).1
      rwa [G.pair_pair] at this⟩
    intro x hx
    refine ⟨?_, hr x hx⟩
    rw [ihxMove_pair']
    have hx' : (ihxPerm G u).symm x ∈ S := by
      rw [← mem_ihxPerm_iff G u S hr hp, Equiv.apply_symm_apply]
      exact hx
    exact (mem_ihxPerm_iff G u S hr hp _).2 (hc _ hx').1

end Moves

section Resolution

variable {α : Type*}

def IsResolutionBy (D T : UniTrivalentGraph α) (h₀ : D.HalfEdge) (a b : α)
    (e : T.HalfEdge → D.HalfEdge) : Prop :=
  Function.Injective e ∧
    (∀ h, (∃ t, e t = h) ↔ h ≠ h₀ ∧ h ≠ D.pair h₀) ∧ ∀ t, D.pair (e t) = e (T.pair t) ∧
      if e t = D.rot (D.pair h₀) then T.rot t = t ∧ T.foot t = some b
      else if e t = D.rot (D.rot (D.pair h₀)) then T.rot t = t ∧ T.foot t = some a
      else D.rot (e t) = e (T.rot t) ∧ T.foot t = D.foot (e t)

theorem resolution_cases {D T : UniTrivalentGraph α} {h₀ : D.HalfEdge} {a b : α}
    {e : T.HalfEdge → D.HalfEdge} (H : IsResolutionBy D T h₀ a b e) (t : T.HalfEdge) :
    (e t = D.rot (D.pair h₀) ∧ T.rot t = t ∧ T.foot t = some b) ∨
      (e t = D.rot (D.rot (D.pair h₀)) ∧ T.rot t = t ∧ T.foot t = some a) ∨
      (e t ≠ D.rot (D.pair h₀) ∧ e t ≠ D.rot (D.rot (D.pair h₀)) ∧
        D.rot (e t) = e (T.rot t) ∧ T.foot t = D.foot (e t)) := by
  have H' := (H.2.2 t).2
  by_cases h1 : e t = D.rot (D.pair h₀)
  · rw [if_pos h1] at H'
    exact Or.inl ⟨h1, H'⟩
  · rw [if_neg h1] at H'
    by_cases h2 : e t = D.rot (D.rot (D.pair h₀))
    · rw [if_pos h2] at H'
      exact Or.inr (Or.inl ⟨h2, H'⟩)
    · rw [if_neg h2] at H'
      exact Or.inr (Or.inr ⟨h1, h2, H'⟩)

theorem trivalent_facts (D : UniTrivalentGraph α) (x : D.HalfEdge) (hx : D.rot x ≠ x) :
    D.rot (D.rot x) ≠ x ∧ D.rot (D.rot x) ≠ D.rot x ∧
      D.rot (D.rot (D.rot x)) ≠ D.rot (D.rot x) := by
  have r2x : D.rot (D.rot x) ≠ x := fun h => hx (by
    have := congrArg D.rot h
    rw [D.rot_rot_rot] at this
    exact this.symm)
  refine ⟨r2x, fun h => hx ?_, ?_⟩
  · have := congrArg D.rot h
    rw [D.rot_rot_rot, h] at this
    exact this.symm
  · rw [D.rot_rot_rot]
    exact r2x.symm

theorem resolutionBy_of_cases {D T : UniTrivalentGraph α} {h₀ : D.HalfEdge} {a b : α}
    {e : T.HalfEdge → D.HalfEdge} (hx : D.rot (D.pair h₀) ≠ D.pair h₀)
    (he : Function.Injective e) (hrange : ∀ h, (∃ t, e t = h) ↔ h ≠ h₀ ∧ h ≠ D.pair h₀)
    (hpair : ∀ t, D.pair (e t) = e (T.pair t))
    (hc : ∀ t, (e t = D.rot (D.pair h₀) ∧ T.rot t = t ∧ T.foot t = some b) ∨
      (e t = D.rot (D.rot (D.pair h₀)) ∧ T.rot t = t ∧ T.foot t = some a) ∨
      (e t ≠ D.rot (D.pair h₀) ∧ e t ≠ D.rot (D.rot (D.pair h₀)) ∧
        D.rot (e t) = e (T.rot t) ∧ T.foot t = D.foot (e t))) :
    IsResolutionBy D T h₀ a b e := by
  refine ⟨he, hrange, fun t => ⟨hpair t, ?_⟩⟩
  rcases hc t with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · rw [if_pos h1]
    exact ⟨h2, h3⟩
  · have hne : e t ≠ D.rot (D.pair h₀) := fun h =>
      (trivalent_facts D _ hx).2.1 (h1.symm.trans h)
    rw [if_neg hne, if_pos h1]
    exact ⟨h2, h3⟩
  · rw [if_neg h1, if_neg h2]
    exact ⟨h3, h4⟩

theorem card_of_resolutionBy {D T : UniTrivalentGraph α} {h₀ : D.HalfEdge}
    {a b : α} {e : T.HalfEdge → D.HalfEdge} (H : IsResolutionBy D T h₀ a b e) :
    Fintype.card T.HalfEdge + 2 = Fintype.card D.HalfEdge := by
  classical
  have he := H.1
  have hrange := H.2.1
  have hU : (Finset.univ : Finset D.HalfEdge) =
      (Finset.univ : Finset T.HalfEdge).map ⟨e, he⟩ ∪ {h₀, D.pair h₀} := by
    ext p
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
    by_cases hp : p = h₀ ∨ p = D.pair h₀
    · exact iff_of_true trivial (Or.inr hp)
    · push Not at hp
      exact iff_of_true trivial (Or.inl ((hrange p).2 hp))
  have hUd : Disjoint ((Finset.univ : Finset T.HalfEdge).map ⟨e, he⟩) {h₀, D.pair h₀} := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hp
    obtain ⟨t, rfl⟩ := hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    have := (hrange _).1 ⟨t, rfl⟩
    rcases hp' with h | h
    · exact this.1 h
    · exact this.2 h
  rw [← Finset.card_univ, ← Finset.card_univ, hU, Finset.card_union_of_disjoint hUd,
    Finset.card_map, Finset.card_pair (D.pair_ne h₀).symm]

theorem degree_eq_of_resolutionBy {D T : UniTrivalentGraph α} {h₀ : D.HalfEdge} {a b : α}
    {e : T.HalfEdge → D.HalfEdge} (hfix : D.rot h₀ = h₀) (hx : D.rot (D.pair h₀) ≠ D.pair h₀)
    (H : IsResolutionBy D T h₀ a b e) : T.degree = D.degree := by
  classical
  obtain ⟨r2x, n1, n2⟩ := trivalent_facts D _ hx
  have he := H.1
  have hrange := H.2.1
  have hcase := resolution_cases H
  have hN : Finset.univ.filter (fun p => D.rot p ≠ p) =
      (Finset.univ.filter (fun t => T.rot t ≠ t)).map ⟨e, he⟩ ∪
        {D.pair h₀, D.rot (D.pair h₀), D.rot (D.rot (D.pair h₀))} := by
    ext p
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
    constructor
    · intro hp
      by_cases hpx : p = D.pair h₀ ∨ p = D.rot (D.pair h₀) ∨ p = D.rot (D.rot (D.pair h₀))
      · exact Or.inr hpx
      · push Not at hpx
        obtain ⟨t, rfl⟩ := (hrange p).2 ⟨fun h => hp (by rw [h]; exact hfix), hpx.1⟩
        refine Or.inl ⟨t, fun ht => hp ?_, rfl⟩
        rcases hcase t with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, h3, -⟩
        · exact absurd h1 hpx.2.1
        · exact absurd h2 hpx.2.2
        · rw [h3, ht]
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl | rfl)
      · rcases hcase t with ⟨-, h1, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3, -⟩
        · exact absurd h1 ht
        · exact absurd h2 ht
        · rw [h3]
          exact fun h => ht (he h)
      · exact hx
      · exact n1
      · exact n2
  have hdisj : Disjoint ((Finset.univ.filter (fun t => T.rot t ≠ t)).map ⟨e, he⟩)
      {D.pair h₀, D.rot (D.pair h₀), D.rot (D.rot (D.pair h₀))} := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with h | h | h
    · exact ((hrange _).1 ⟨t, rfl⟩).2 h
    · rcases hcase t with ⟨-, h1, -⟩ | ⟨-, h2, -⟩ | ⟨h3, -, -⟩
      · exact ht h1
      · exact ht h2
      · exact h3 h
    · rcases hcase t with ⟨-, h1, -⟩ | ⟨-, h2, -⟩ | ⟨-, h3, -⟩
      · exact ht h1
      · exact ht h2
      · exact h3 h
  have card3 : ({D.pair h₀, D.rot (D.pair h₀), D.rot (D.rot (D.pair h₀))} :
      Finset D.HalfEdge).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, hx.symm, r2x.symm, n1.symm, rfl⟩
  have hNc : (Finset.univ.filter (fun p => D.rot p ≠ p)).card =
      (Finset.univ.filter (fun t => T.rot t ≠ t)).card + 3 := by
    rw [hN, Finset.card_union_of_disjoint hdisj, Finset.card_map, card3]
  have hUc : (Finset.univ : Finset D.HalfEdge).card =
      (Finset.univ : Finset T.HalfEdge).card + 2 := by
    rw [Finset.card_univ, Finset.card_univ, card_of_resolutionBy H]
  have hD := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun p => D.rot p = p)
  have hT := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun t => T.rot t = t)
  simp only [ne_eq] at hNc hD hT ⊢
  unfold UniTrivalentGraph.degree
  simp only [ne_eq]
  omega

theorem card_ne_two_of_trivalent (G : UniTrivalentGraph α) (h : G.HalfEdge)
    (hh : G.rot h ≠ h) : Fintype.card G.HalfEdge ≠ 2 := by
  classical
  obtain ⟨r2, n1, -⟩ := trivalent_facts G h hh
  have h3 : ({h, G.rot h, G.rot (G.rot h)} : Finset G.HalfEdge).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, hh.symm, r2.symm, n1.symm, rfl⟩
  have := Finset.card_le_univ ({h, G.rot h, G.rot (G.rot h)} : Finset G.HalfEdge)
  omega

def pre {D T : UniTrivalentGraph α} (e : T.HalfEdge → D.HalfEdge)
    (S : Finset D.HalfEdge) : Finset T.HalfEdge :=
  Finset.univ.filter fun t => e t ∈ S

theorem mem_pre {D T : UniTrivalentGraph α} (e : T.HalfEdge → D.HalfEdge)
    (S : Finset D.HalfEdge) (t : T.HalfEdge) : t ∈ pre e S ↔ e t ∈ S := by
  simp [pre]

theorem pre_compl {D T : UniTrivalentGraph α} (e : T.HalfEdge → D.HalfEdge)
    (S : Finset D.HalfEdge) : (pre e S)ᶜ = pre e Sᶜ := by
  ext t
  simp [mem_pre]

theorem closed_pre {D T : UniTrivalentGraph α} {h₀ : D.HalfEdge} {a b : α}
    {e : T.HalfEdge → D.HalfEdge} (H : IsResolutionBy D T h₀ a b e) {S : Finset D.HalfEdge}
    (hS : ∀ h ∈ S, D.pair h ∈ S ∧ D.rot h ∈ S) :
    ∀ t ∈ pre e S, T.pair t ∈ pre e S ∧ T.rot t ∈ pre e S := by
  intro t ht
  rw [mem_pre] at ht
  simp only [mem_pre]
  refine ⟨by rw [← (H.2.2 t).1]; exact (hS _ ht).1, ?_⟩
  rcases resolution_cases H t with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3, -⟩
  · rw [h2]
    exact ht
  · rw [h2]
    exact ht
  · rw [← h3]
    exact (hS _ ht).2

end Resolution

def endPt (e : Bool) : Circle := if e then Circle.exp Real.pi else 1

theorem endPt_injective : Function.Injective endPt := by
  have hne : (1 : Circle) ≠ Circle.exp Real.pi := fun h => by
    have h1 := congrArg (fun z : Circle => Complex.arg (z : ℂ)) h
    simp only [Circle.coe_one, Complex.arg_one] at h1
    rw [Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at h1
    exact Real.pi_ne_zero h1.symm
  intro a b h
  cases a <;> cases b <;> simp_all [endPt, eq_comm]

abbrev oneCircle : TangleSkeleton := ⟨1, 0, 0, 0, Equiv.equivOfIsEmpty _ _⟩

def circlePt (e : Bool) : oneCircle.Point := .inl (0, endPt e)

theorem circlePt_injective : Function.Injective circlePt := fun _ _ h =>
  endPt_injective (Prod.ext_iff.1 (Sum.inl_injective h)).2

section Count

variable {X : TangleSkeleton} (R : Type*) [CommRing R]

def twoCoeff (c : Σ k, SkeletonClass X k) : R :=
  Quot.lift (fun D : SkeletonGenerator X c.1 =>
      if Fintype.card D.1.HalfEdge = 2 then (1 : R) else 0)
    (fun _ _ ⟨e, _, _⟩ => by simp only [Fintype.card_congr e]) c.2

theorem lift_twoCoeff_single {k : ℕ} (G : SkeletonGenerator X k) :
    Finsupp.lift R R _ (twoCoeff (X := X) R) (Finsupp.single ⟨k, Quot.mk _ G⟩ 1) =
      if Fintype.card G.1.HalfEdge = 2 then 1 else 0 := by
  rw [Finsupp.lift_apply, Finsupp.sum_single_index (by simp), one_smul]
  rfl

def twoCount : SkeletonJacobiModule R X →ₗ[R] R :=
  Submodule.liftQ _ (Finsupp.lift R R _ (twoCoeff R)) <| by
    rw [Submodule.span_le]
    rintro x (⟨D, hD⟩ | ⟨k, S, T, U, ⟨h₀, f, -, -, hrot, -, ⟨eT, HT⟩, ⟨eU, HU⟩⟩, rfl⟩)
    · dsimp only at hD
      rcases hD with ⟨h, hh, hD1, rfl⟩ | ⟨u, h₁, -, -, -, hD1, hD2, rfl⟩
      · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add]
        have c1 : Fintype.card (D 1).2.1.HalfEdge ≠ 2 := by
          rw [hD1]
          exact card_ne_two_of_trivalent ((D 0).2.1.asMove h) h hh
        rw [lift_twoCoeff_single, lift_twoCoeff_single,
          if_neg (card_ne_two_of_trivalent _ h hh), if_neg c1, add_zero]
      · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add]
        have c1 : Fintype.card (D 1).2.1.HalfEdge ≠ 2 := by
          rw [hD1]
          exact card_ne_two_of_trivalent ((D 0).2.1.ihxMove u) u h₁
        have c2 : Fintype.card (D 2).2.1.HalfEdge ≠ 2 := by
          rw [hD2]
          exact card_ne_two_of_trivalent (((D 0).2.1.ihxMove u).ihxMove u) u h₁
        rw [lift_twoCoeff_single, lift_twoCoeff_single, lift_twoCoeff_single,
          if_neg (card_ne_two_of_trivalent _ u h₁), if_neg c1, if_neg c2, add_zero, add_zero]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub]
      rw [lift_twoCoeff_single, lift_twoCoeff_single, lift_twoCoeff_single,
        if_neg (card_ne_two_of_trivalent _ _ hrot)]
      have h1 := card_of_resolutionBy HT
      have h2 := card_of_resolutionBy HU
      have : Fintype.card T.1.HalfEdge = Fintype.card U.1.HalfEdge := by omega
      rw [this, zero_sub, neg_add_cancel]

open scoped TensorProduct in
def pairCount : SkeletonJacobiModule R X ⊗[R] SkeletonJacobiModule R X →ₗ[R] R :=
  TensorProduct.lid R R ∘ₗ TensorProduct.map (twoCount R) (twoCount R)

open scoped TensorProduct in
theorem pairCount_tmul (a b : SkeletonJacobiModule R X) :
    pairCount R (a ⊗ₜ b) = twoCount R a * twoCount R b := by
  simp [pairCount]

end Count

end JacobiGraphMoves
