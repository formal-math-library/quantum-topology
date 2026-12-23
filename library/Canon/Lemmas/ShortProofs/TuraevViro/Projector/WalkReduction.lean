/-
Every disc is swept by a route along a part of its boundary.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.WalkSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# A disc is swept by the moves of routes

A triangulated disc, given by the corners of its oriented triangles, has a boundary made of two
routes with common ends, the second of them simple.  Expanding the first route across one triangle
after the other removes one edge each time, so the Euler characteristic leaves a tree in the end,
and deleting backtracks at its leaves leaves the second route.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsDiscLink`: an oriented disc between two routes.

## Main results

* `ShortProofs.TuraevViroExtended.IsDiscLink.sweeps`: the sweep.
-/

universe w v u uJ uI uT

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Route

variable {U : Type} [DecidableEq U] {T : Type uT}

namespace Route

/-- The darts of a route, each from the head to the end. -/
def darts : ∀ {v a : U}, Route U v a → List (U × U)
  | _, _, .nil _ => []
  | v, _, .cons (u := u) _ γ => (v, u) :: γ.darts

omit [DecidableEq U] in
theorem mk_mem_edges {p a : U} {γ : Route U p a} {d : U × U} (h : d ∈ γ.darts) :
    s(d.2, d.1) ∈ γ.edges := by
  induction γ with
  | nil => exact absurd h List.not_mem_nil
  | cons v γ ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

omit [DecidableEq U] in
theorem exists_dart_of_mem_edges {p a : U} {γ : Route U p a} {e : Sym2 U} (h : e ∈ γ.edges) :
    ∃ d ∈ γ.darts, e = s(d.2, d.1) := by
  induction γ with
  | nil => exact absurd h List.not_mem_nil
  | cons v γ ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := ih h
      exact ⟨d, List.mem_cons_of_mem _ hd, rfl⟩

omit [DecidableEq U] in
theorem mem_verts_of_mem_darts {p a : U} {γ : Route U p a} {d : U × U} (h : d ∈ γ.darts) :
    d.1 ∈ γ.verts ∧ d.2 ∈ γ.verts :=
  ⟨γ.mem_verts_of_mem_edges (mk_mem_edges h) (Sym2.mem_mk_right _ _),
    γ.mem_verts_of_mem_edges (mk_mem_edges h) (Sym2.mem_mk_left _ _)⟩

omit [DecidableEq U] in
theorem exists_expands {p a : U} {γ : Route U p a} {v u : U} (h : (v, u) ∈ γ.darts) (w : U) :
    ∃ γ₁ : Route U p a, γ.Expands u w v γ₁ := by
  induction γ with
  | nil => exact absurd h List.not_mem_nil
  | @cons u' a v' γ ih =>
    rcases List.mem_cons.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨_, Expands.head v w γ⟩
    · obtain ⟨γ₁, h₁⟩ := ih h
      exact ⟨_, Expands.cons v' h₁⟩

omit [DecidableEq U] in
theorem Expands.darts_perm {p a u w v : U} {γ γ₁ : Route U p a} (h : γ.Expands u w v γ₁) :
    ((v, u) :: γ₁.darts).Perm ((v, w) :: (w, u) :: γ.darts) := by
  induction h with
  | head v w γ => exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  | cons p' _ ih =>
    simp only [darts]
    exact (List.Perm.swap _ _ _).trans ((ih.cons _).trans
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)))

omit [DecidableEq U] in
theorem Deletes.darts_perm {p a u w : U} {γ γ₁ : Route U p a} (h : γ.Deletes u w γ₁) :
    γ.darts.Perm ((u, w) :: (w, u) :: γ₁.darts) := by
  induction h with
  | head w γ => exact List.Perm.refl _
  | cons p' _ ih =>
    simp only [darts]
    exact (ih.cons _).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))

omit [DecidableEq U] in
/-- A vertex other than the ends with one neighbour is the turn of a backtrack. -/
theorem exists_deletes {p a : U} {γ : Route U p a} {w u : U} (hw : w ∈ γ.verts) (hp : w ≠ p)
    (ha : w ≠ a) (hnb : ∀ d ∈ γ.darts, (d.1 = w → d.2 = u) ∧ (d.2 = w → d.1 = u)) :
    ∃ γ₁ : Route U p a, γ.Deletes u w γ₁ := by
  induction γ with
  | nil u' => exact absurd (List.mem_singleton.1 hw) hp
  | @cons u₀ a v γ ih =>
    have hw' : w ∈ γ.verts := (List.mem_cons.1 hw).resolve_left hp
    by_cases h : w = u₀
    · subst h
      cases γ with
      | nil => exact absurd rfl ha
      | @cons u₁ _ _ γ =>
        obtain rfl : v = u := (hnb (v, w) List.mem_cons_self).2 rfl
        obtain rfl : u₁ = v :=
          (hnb (w, u₁) (List.mem_cons_of_mem _ List.mem_cons_self)).1 rfl
        exact ⟨_, Deletes.head w γ⟩
    · obtain ⟨γ₁, h₁⟩ := ih hw' h ha fun d hd => hnb d (List.mem_cons_of_mem _ hd)
      exact ⟨_, Deletes.cons v h₁⟩

omit [DecidableEq U] in
theorem exists_dart_fst {p a : U} {γ : Route U p a} {w : U} (hw : w ∈ γ.verts) (ha : w ≠ a) :
    ∃ d ∈ γ.darts, d.1 = w := by
  induction γ with
  | nil u => exact absurd (List.mem_singleton.1 hw) ha
  | @cons u a v γ ih =>
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := ih hw ha
      exact ⟨d, List.mem_cons_of_mem _ hd, rfl⟩

omit [DecidableEq U] in
/-- A route from outside a set into it has a dart that enters it. -/
theorem exists_dart_enter {p a : U} {γ : Route U p a} (Q : U → Prop) (hp : ¬Q p) {w : U}
    (hw : w ∈ γ.verts) (hQ : Q w) : ∃ d ∈ γ.darts, ¬Q d.1 ∧ Q d.2 := by
  induction γ with
  | nil u => exact absurd (List.mem_singleton.1 hw ▸ hQ) hp
  | @cons u a v γ ih =>
    have hw' : w ∈ γ.verts := (List.mem_cons.1 hw).resolve_left fun h => hp (h ▸ hQ)
    by_cases hu : Q u
    · exact ⟨(v, u), List.mem_cons_self, hp, hu⟩
    · obtain ⟨d, hd, h⟩ := ih hu hw'
      exact ⟨d, List.mem_cons_of_mem _ hd, h⟩

omit [DecidableEq U] in
/-- A route without repeated darts along a simple one with the same ends is that one. -/
theorem eq_of_darts_subset {p a : U} (γ γ' : Route U p a) (hγ : γ.darts.Nodup)
    (hγ' : γ'.verts.Nodup) (h : ∀ d ∈ γ.darts, d ∈ γ'.darts) : γ = γ' := by
  induction γ with
  | nil u =>
    cases γ' with
    | nil => rfl
    | cons _ γ' => exact absurd γ'.last_mem (List.nodup_cons.1 hγ').1
  | @cons u a v γ ih =>
    cases γ' with
    | nil => exact absurd (h _ List.mem_cons_self) List.not_mem_nil
    | @cons u' _ _ γ' =>
      have hv : v ∉ γ'.verts := (List.nodup_cons.1 hγ').1
      have hu : (v, u) = (v, u') := (List.mem_cons.1 (h _ List.mem_cons_self)).resolve_right
        fun h' => hv (mem_verts_of_mem_darts h').1
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 hu
      rw [ih γ' (List.nodup_cons.1 hγ).2 (List.nodup_cons.1 hγ').2 fun d hd =>
        (List.mem_cons.1 (h d (List.mem_cons_of_mem _ hd))).resolve_left
          fun e => (List.nodup_cons.1 hγ).1 (e ▸ hd)]

end Route

variable (corners : T → Fin 3 → U)

/-- The directed sides of some triangles, in the sense of their corners. -/
def sideDarts (R : Finset T) : Finset (U × U) :=
  R.biUnion fun t => Finset.univ.image fun i => (corners t i, corners t (i + 1))

/-- The edges of some triangles. -/
def sideEdges (R : Finset T) : Finset (Sym2 U) :=
  (sideDarts corners R).image fun d => s(d.2, d.1)

/-- The vertices of some triangles. -/
def cornerVerts (R : Finset T) : Finset U :=
  R.biUnion fun t => Finset.univ.image (corners t)

/-- Oriented triangles forming a disc whose boundary consists of the route `γ` and of the simple
route `γ'` backwards: every directed side is one of one triangle only, the boundary consists of
those whose reverse is no side, every proper part has a neighbour outside, and the Euler
characteristic is one. -/
structure IsDiscLink (R : Finset T) {p a : U} (γ γ' : Route U p a) : Prop where
  corners_injective : ∀ t ∈ R, Function.Injective (corners t)
  side_unique : ∀ t ∈ R, ∀ t' ∈ R, ∀ i j,
    (corners t i, corners t (i + 1)) = (corners t' j, corners t' (j + 1)) → t = t'
  boundary : ∀ d : U × U, d ∈ γ.darts ∨ d.swap ∈ γ'.darts ↔
    d ∈ sideDarts corners R ∧ d.swap ∉ sideDarts corners R
  nodup : (γ.darts ++ γ'.darts.map Prod.swap).Nodup
  simple : γ'.verts.Nodup
  ne_nil : γ.darts ≠ []
  connected : ∀ R' ⊂ R, R'.Nonempty →
    ∃ d ∈ sideDarts corners R', d.swap ∈ sideDarts corners R ∧ d.swap ∉ sideDarts corners R'
  euler : (cornerVerts corners R).card + R.card = (sideEdges corners R).card + 1

variable {corners}

theorem mem_sideDarts {R : Finset T} {d : U × U} :
    d ∈ sideDarts corners R ↔ ∃ t ∈ R, ∃ i, (corners t i, corners t (i + 1)) = d := by
  simp [sideDarts]

/-- The state between two moves: the route has no dart twice, the chain of the route minus the
simple one is the boundary of the remaining triangles, and no dart runs against a remaining
side. -/
structure SweepState (R : Finset T) {p a : U} (γ γ' : Route U p a) : Prop where
  nodup : γ.darts.Nodup
  noLoop : ∀ d ∈ γ.darts, d.1 ≠ d.2
  chain : ∀ d : U × U, (if d ∈ γ.darts then (1 : ℤ) else 0) -
      (if d.swap ∈ γ.darts then 1 else 0) =
    ((if d ∈ sideDarts corners R then 1 else 0) - if d.swap ∈ sideDarts corners R then 1 else 0) +
      ((if d ∈ γ'.darts then 1 else 0) - if d.swap ∈ γ'.darts then 1 else 0)
  opposite : ∀ d ∈ sideDarts corners R, d.swap ∉ γ.darts

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {J : Type uJ} [Fintype J] {I : Type uI} [Fintype I]
  [DecidableEq I] (D : LinkData k C U J I T)

omit [DecidableEq U] in
theorem swap_notMem_of_simple {p a : U} {γ' : Route U p a} (h : γ'.verts.Nodup) {d : U × U}
    (hd : d ∈ γ'.darts) : d.swap ∉ γ'.darts := by
  induction γ' with
  | nil => exact absurd hd List.not_mem_nil
  | @cons u a v γ ih =>
    have hv : v ∉ γ.verts := (List.nodup_cons.1 h).1
    intro hs
    rcases List.mem_cons.1 hd with rfl | hd
    · rcases List.mem_cons.1 hs with hs | hs
      · exact hv ((show u = v from (Prod.ext_iff.1 hs).1) ▸ γ.head_mem)
      · exact hv (mem_verts_of_mem_darts hs).2
    · rcases List.mem_cons.1 hs with hs | hs
      · exact hv ((show d.2 = v from (Prod.ext_iff.1 hs).1) ▸ (mem_verts_of_mem_darts hd).2)
      · exact ih (List.nodup_cons.1 h).2 hd hs

/-- The end of a sweep: deleting backtracks from a tree. -/
theorem sweeps_of_tree [DecidableEq T] {p a : U} {γ' : Route U p a} (hγ' : γ'.verts.Nodup) :
    ∀ γ : Route U p a, SweepState (corners := corners) ∅ γ γ' →
      γ.verts.toFinset.card = γ.edges.toFinset.card + 1 → D.Sweeps γ' γ ∅ := by
  suffices ∀ (n : ℕ) (γ : Route U p a), γ.verts.length ≤ n →
      SweepState (corners := corners) ∅ γ γ' →
      γ.verts.toFinset.card = γ.edges.toFinset.card + 1 → D.Sweeps γ' γ ∅ from
    fun γ => this _ γ le_rfl
  intro n
  induction n with
  | zero =>
    intro γ h
    exact absurd γ.head_mem (by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)]; simp)
  | succ n ih =>
    intro γ hlen hst hcard
    -- on every edge the route runs along the simple one or in both directions
    have hcases : ∀ d ∈ γ.darts, d ∈ γ'.darts ∧ d.swap ∉ γ.darts ∨
        d ∉ γ'.darts ∧ d.swap ∉ γ'.darts ∧ d.swap ∈ γ.darts := by
      intro d hd
      have hc := hst.chain d
      simp only [sideDarts, Finset.biUnion_empty, Finset.notMem_empty, if_false, sub_zero,
        zero_add, if_pos hd] at hc
      have hs := swap_notMem_of_simple (d := d) hγ'
      by_cases h₁ : d ∈ γ'.darts <;> by_cases h₂ : d.swap ∈ γ'.darts <;>
        by_cases h₃ : d.swap ∈ γ.darts <;> simp_all
    have hsub : ∀ d ∈ γ'.darts, d ∈ γ.darts := by
      intro d hd
      have hc := hst.chain d
      simp only [sideDarts, Finset.biUnion_empty, Finset.notMem_empty, if_false, sub_zero,
        zero_add, if_pos hd, if_neg (swap_notMem_of_simple hγ' hd)] at hc
      by_contra h
      rw [if_neg h] at hc
      split at hc <;> omega
    set Q := γ.verts.toFinset \ γ'.verts.toFinset with hQdef
    set E' := γ.edges.toFinset \ γ'.edges.toFinset with hE'def
    have hV : γ'.verts.toFinset ⊆ γ.verts.toFinset := by
      intro x hx
      by_cases hxa : x = a
      · rw [hxa]
        exact List.mem_toFinset.2 γ.last_mem
      · obtain ⟨d, hd, rfl⟩ := exists_dart_fst (List.mem_toFinset.1 hx) hxa
        exact List.mem_toFinset.2 (mem_verts_of_mem_darts (hsub d hd)).1
    have hE : γ'.edges.toFinset ⊆ γ.edges.toFinset := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := exists_dart_of_mem_edges (List.mem_toFinset.1 he)
      exact List.mem_toFinset.2 (mk_mem_edges (hsub d hd))
    have hsimple : γ'.verts.toFinset.card = γ'.edges.toFinset.card + 1 := by
      clear * - hγ'
      induction γ' with
      | nil u => simp [verts, edges]
      | @cons u a v γ ihγ =>
        have hv : v ∉ γ.verts := (List.nodup_cons.1 hγ').1
        have he : s(u, v) ∉ γ.edges := fun h =>
          hv (γ.mem_verts_of_mem_edges h (Sym2.mem_mk_right _ _))
        simp only [verts, edges, List.toFinset_cons]
        rw [Finset.card_insert_of_notMem (by simpa using hv),
          Finset.card_insert_of_notMem (by simpa using he), ihγ (List.nodup_cons.1 hγ').2]
    have hQE : Q.card = E'.card := by
      have h₁ := Finset.card_sdiff_add_card_eq_card hV
      have h₂ := Finset.card_sdiff_add_card_eq_card hE
      rw [← hQdef] at h₁
      rw [← hE'def] at h₂
      omega
    by_cases hempty : E' = ∅
    · obtain rfl : γ = γ' := eq_of_darts_subset γ γ' hst.nodup hγ' fun d hd => by
        by_contra hn
        obtain ⟨d', hd', he⟩ : ∃ d' ∈ γ'.darts, s(d.2, d.1) = s(d'.2, d'.1) :=
          exists_dart_of_mem_edges (List.mem_toFinset.1 ((Finset.sdiff_eq_empty_iff_subset.1
            hempty) (List.mem_toFinset.2 (mk_mem_edges hd))))
        rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact hn (Prod.ext h₂ h₁ ▸ hd')
        · rcases hcases d hd with h | h
          · exact hn h.1
          · exact h.2.1 (by convert hd'; exact Prod.ext h₁ h₂)
      exact .refl hγ'
    -- an outer vertex with one neighbour
    have hleaf : ∃ w ∈ Q, (E'.filter (w ∈ ·)).card ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have h2 : ∀ e ∈ E', (Q.filter (· ∈ e)).card ≤ 2 := by
        intro e _
        induction e using Sym2.ind with
        | h x y =>
          refine (Finset.card_le_card (t := {x, y}) fun z hz => ?_).trans Finset.card_le_two
          simpa using Sym2.mem_iff.1 (Finset.mem_filter.1 hz).2
      have hswap : ∑ w ∈ Q, (E'.filter (w ∈ ·)).card = ∑ e ∈ E', (Q.filter (· ∈ e)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (hQE ▸ (Finset.card_pos.2
        (Finset.nonempty_iff_ne_empty.2 hempty)))
      obtain ⟨d, hd, hd₁, hd₂⟩ := exists_dart_enter (fun x => x ∈ Q)
        (fun h => (Finset.mem_sdiff.1 h).2 (List.mem_toFinset.2 γ'.head_mem))
        (List.mem_toFinset.1 (Finset.mem_sdiff.1 hw).1) hw
      have hdE : s(d.2, d.1) ∈ E' := by
        refine Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 (mk_mem_edges hd), fun h => ?_⟩
        exact (Finset.mem_sdiff.1 hd₂).2 (List.mem_toFinset.2
          (γ'.mem_verts_of_mem_edges (List.mem_toFinset.1 h) (Sym2.mem_mk_left _ _)))
      have hlt : ∑ e ∈ E', (Q.filter (· ∈ e)).card < ∑ _e ∈ E', 2 := by
        refine Finset.sum_lt_sum h2 ⟨_, hdE, lt_of_le_of_lt (b := 1) ?_ one_lt_two⟩
        refine (Finset.card_le_card fun z hz => ?_).trans (Finset.card_singleton d.2).le
        rcases Sym2.mem_iff.1 (Finset.mem_filter.1 hz).2 with h | h
        · exact Finset.mem_singleton.2 h
        · exact absurd (h ▸ (Finset.mem_filter.1 hz).1) hd₁
      have hge : ∑ _w ∈ Q, 2 ≤ ∑ w ∈ Q, (E'.filter (w ∈ ·)).card :=
        Finset.sum_le_sum fun w hw => hcon w hw
      simp only [Finset.sum_const, smul_eq_mul] at hlt hge
      omega
    obtain ⟨w, hw, hone⟩ := hleaf
    obtain ⟨hwV, hwP⟩ := Finset.mem_sdiff.1 hw
    have hwp : w ≠ p := fun h => hwP (by rw [h]; exact List.mem_toFinset.2 γ'.head_mem)
    have hwa : w ≠ a := fun h => hwP (by rw [h]; exact List.mem_toFinset.2 γ'.last_mem)
    have hinE : ∀ e ∈ γ.edges, w ∈ e → e ∈ E'.filter (w ∈ ·) := fun e he hwe =>
      Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 he, fun h =>
        hwP (List.mem_toFinset.2 (γ'.mem_verts_of_mem_edges (List.mem_toFinset.1 h) hwe))⟩, hwe⟩
    obtain ⟨d₀, hd₀, hd₀w⟩ := exists_dart_fst (List.mem_toFinset.1 hwV) hwa
    have hd₀' : d₀.swap ∈ γ.darts := by
      rcases hcases d₀ hd₀ with h | h
      · exact absurd (hd₀w ▸ (mem_verts_of_mem_darts h.1).1)
          (fun h' => hwP (List.mem_toFinset.2 h'))
      · exact h.2.2
    set u := d₀.2 with hu
    have huw : u ≠ w := fun h => hst.noLoop d₀ hd₀ (hd₀w.trans h.symm)
    have hsame : ∀ e ∈ γ.edges, w ∈ e → e = s(u, w) := fun e he hwe =>
      Finset.card_le_one.1 hone _ (hinE e he hwe) _
        (hinE _ (by simpa [hd₀w] using mk_mem_edges hd₀) (Sym2.mem_mk_right _ _))
    obtain ⟨γ₁, hdel⟩ := exists_deletes (u := u) (List.mem_toFinset.1 hwV) hwp hwa fun d hd => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases Sym2.eq_iff.1 (hsame _ (mk_mem_edges hd) (Sym2.mem_iff.2 (Or.inr h.symm))) with
          ⟨h₁, -⟩ | ⟨-, h₂⟩
        · exact h₁
        · exact absurd (h.symm.trans h₂) huw.symm
      · rcases Sym2.eq_iff.1 (hsame _ (mk_mem_edges hd) (Sym2.mem_iff.2 (Or.inl h.symm))) with
          ⟨h₁, -⟩ | ⟨-, h₂⟩
        · exact absurd (h.symm.trans h₁) huw.symm
        · exact h₂
    have hperm := hdel.darts_perm
    have hnd := List.nodup_cons.1 (hperm.nodup_iff.1 hst.nodup)
    have hnd₂ := List.nodup_cons.1 hnd.2
    have hvert : w ∉ γ₁.verts := by
      intro h
      obtain ⟨d, hd, hdw⟩ := exists_dart_fst h hwa
      have hd' : d ∈ γ.darts := hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
      rcases Sym2.eq_iff.1 (hsame _ (mk_mem_edges hd') (Sym2.mem_iff.2 (Or.inr hdw.symm))) with
        ⟨h₁, -⟩ | ⟨-, h₂⟩
      · exact hnd₂.1 ((Prod.ext hdw.symm h₁.symm : (w, u) = d) ▸ hd)
      · exact huw (h₂.symm.trans hdw)
    have hedge : s(u, w) ∉ γ₁.edges := fun h =>
      hvert (γ₁.mem_verts_of_mem_edges h (Sym2.mem_mk_right _ _))
    have hmem : ∀ d, d ∈ γ.darts ↔ d = (u, w) ∨ d = (w, u) ∨ d ∈ γ₁.darts := fun d => by
      simp [hperm.mem_iff]
    refine .delete huw hdel (by simpa [LinkData.scopeVerts] using hvert)
      (by simpa [LinkData.scopeEdges] using hedge)
      (ih γ₁ ?_ ⟨hnd₂.2, fun d hd => hst.noLoop d ((hmem d).2 (Or.inr (Or.inr hd))), fun d => ?_,
        fun d hd => ?_⟩ ?_)
    · have := hdel.perm.length_eq
      simp only [List.length_cons] at this
      omega
    · have hc := hst.chain d
      have h₁ : (u, w) ∉ γ₁.darts := fun h => hnd.1 (List.mem_cons_of_mem _ h)
      have h₂ : (w, u) ∉ γ₁.darts := hnd₂.1
      by_cases e₁ : d = (u, w)
      · subst e₁
        have hne : (w, u) ≠ (u, w) := fun h => huw (Prod.ext_iff.1 h).2
        simp [hmem, h₁, h₂] at hc ⊢
        exact hc
      · by_cases e₂ : d = (w, u)
        · subst e₂
          simp [hmem, h₁, h₂] at hc ⊢
          exact hc
        · have e₁' : d.swap ≠ (w, u) := fun h => e₁ (by simpa using congrArg Prod.swap h)
          have e₂' : d.swap ≠ (u, w) := fun h => e₂ (by simpa using congrArg Prod.swap h)
          simpa [hmem, e₁, e₂, e₁', e₂'] using hc
    · simp [sideDarts] at hd
    · have hv : γ.verts.toFinset = insert w γ₁.verts.toFinset := by
        ext x
        have := hdel.mem_verts
        simp [hdel.perm.mem_iff]
        rintro rfl
        exact Or.inr this
      have he : γ.edges.toFinset = insert s(u, w) γ₁.edges.toFinset := by
        ext x
        simp [hdel.edges_perm.mem_iff, Sym2.eq_swap (a := w) (b := u)]
      rw [hv, he, Finset.card_insert_of_notMem (by simpa using hvert),
        Finset.card_insert_of_notMem (by simpa using hedge)] at hcard
      omega

open Classical in
/-- The chain equation of the boundary at one edge. -/
theorem chain_of_iff {A B G G' H H' : Prop} (h₁ : A ∨ H' ↔ G ∧ ¬G') (h₂ : B ∨ H ↔ G' ∧ ¬G)
    (h₃ : ¬(A ∧ H')) (h₄ : ¬(B ∧ H)) :
    (if A then (1 : ℤ) else 0) - (if B then 1 else 0) =
      ((if G then 1 else 0) - if G' then 1 else 0) + ((if H then 1 else 0) - if H' then 1 else 0) := by
  by_cases G <;> by_cases G' <;> simp_all <;> by_cases A <;> by_cases B <;> simp_all

theorem cornerVerts_eq (D : LinkData k C U J I T) {R : Finset T}
    (hacross : ∀ t ∈ R, ∀ i, D.IsAcross t (corners t i) (corners t (i + 1)) (corners t (i + 2)))
    {p a : U} (γ : Route U p a) : D.scopeVerts γ R = γ.verts.toFinset ∪ cornerVerts corners R := by
  refine congrArg _ (Finset.biUnion_congr rfl fun t ht => ?_)
  rw [D.triVerts_eq (hacross t ht 0)]
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

theorem sideEdges_eq (D : LinkData k C U J I T) {R : Finset T}
    (hacross : ∀ t ∈ R, ∀ i, D.IsAcross t (corners t i) (corners t (i + 1)) (corners t (i + 2)))
    {p a : U} (γ : Route U p a) : D.scopeEdges γ R = γ.edges.toFinset ∪ sideEdges corners R := by
  show γ.edges.toFinset ∪ R.biUnion D.triEdges = _
  refine congrArg (fun x => γ.edges.toFinset ∪ x) ?_
  rw [sideEdges, sideDarts, Finset.biUnion_image]
  refine Finset.biUnion_congr rfl fun t ht => ?_
  rw [D.triEdges_eq (hacross t ht 0)]
  ext x
  simp [Fin.exists_fin_succ, eq_comm, Sym2.eq_swap, show (1 + 1 : Fin 3) = 2 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl]
  rw [Sym2.eq_swap (a := corners t 2) (b := corners t 0)]
  tauto

/-- The growth of a sweep: expanding across one triangle after the other. -/
theorem sweeps_of_state [DecidableEq T] {p a : U} {γ₀ γ' : Route U p a} {R₀ : Finset T}
    (h : IsDiscLink corners R₀ γ₀ γ')
    (hacross : ∀ t ∈ R₀, ∀ i, D.IsAcross t (corners t i) (corners t (i + 1)) (corners t (i + 2))) :
    ∀ (R : Finset T), R ⊆ R₀ → ∀ γ : Route U p a, SweepState (corners := corners) R γ γ' →
      (R = R₀ → ∃ d ∈ sideDarts corners R, d ∈ γ.darts) →
      (D.scopeVerts γ R).card + R.card = (D.scopeEdges γ R).card + 1 → D.Sweeps γ' γ R := by
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
    intro hR γ hst hstart hcard
    rcases R.eq_empty_or_nonempty with rfl | hne
    · exact sweeps_of_tree D h.simple γ hst (by
        simpa [LinkData.scopeVerts, LinkData.scopeEdges] using hcard)
    -- a side of a remaining triangle on the route
    obtain ⟨d, hd, hdγ⟩ : ∃ d ∈ sideDarts corners R, d ∈ γ.darts := by
      rcases eq_or_ne R R₀ with hR₀ | hR₀
      · exact hstart hR₀
      obtain ⟨d, hd, hds, hdn⟩ := h.connected R (Finset.ssubset_iff_subset_ne.2 ⟨hR, hR₀⟩) hne
      refine ⟨d, hd, ?_⟩
      have hc := hst.chain d
      have hd₀ : d ∈ sideDarts corners R₀ :=
        Finset.biUnion_subset_biUnion_of_subset_left _ hR hd
      have hs : d.swap ∉ γ'.darts := fun h' => (h.boundary d).1 (Or.inr h') |>.2 hds
      have ho := hst.opposite d hd
      by_contra hn
      simp only [if_pos hd, if_neg hdn, if_neg hn, if_neg hs, if_neg ho] at hc
      split at hc <;> omega
    obtain ⟨t, ht, i, hi⟩ := mem_sideDarts.1 hd
    set v := corners t i with hv
    set u := corners t (i + 1) with hu
    set w := corners t (i + 2) with hw
    have ht₀ := hR ht
    have hinj := h.corners_injective t ht₀
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ : i ≠ i + 1 ∧ i + 1 ≠ i + 2 ∧ i + 2 ≠ i ∧
        i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i := by
      clear * - i
      revert i
      decide
    have f₆ : i + 1 + 2 = i := by
      clear * - i
      revert i
      decide
    have hvu : v ≠ u := fun e => f₁ (hinj e)
    have huw : u ≠ w := fun e => f₂ (hinj e)
    have hwv : w ≠ v := fun e => f₃ (hinj e)
    have hA : D.IsAcross t u w v := by
      have h1 := hacross t ht₀ (i + 1)
      rwa [f₄, f₆] at h1
    obtain rfl : d = (v, u) := hi.symm
    obtain ⟨γ₁, hmove⟩ := exists_expands hdγ w
    have hperm := hmove.darts_perm
    -- the sides of the triangle
    have hsides : ∀ x, (∃ j, (corners t j, corners t (j + 1)) = x) ↔
        x = (v, u) ∨ x = (u, w) ∨ x = (w, v) := by
      intro x
      constructor
      · rintro ⟨j, rfl⟩
        have : j = i ∨ j = i + 1 ∨ j = i + 2 := by
          clear * - i j
          revert i j
          decide
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Prod.ext rfl (congrArg (corners t) f₄)))
        · exact Or.inr (Or.inr (Prod.ext rfl (congrArg (corners t) f₅)))
      · rintro (rfl | rfl | rfl)
        · exact ⟨i, rfl⟩
        · exact ⟨i + 1, Prod.ext rfl (congrArg (corners t) f₄)⟩
        · exact ⟨i + 2, Prod.ext rfl (congrArg (corners t) f₅)⟩
    have hD : ∀ x, x ∈ sideDarts corners R ↔
        x ∈ sideDarts corners (R.erase t) ∨ x = (v, u) ∨ x = (u, w) ∨ x = (w, v) := by
      intro x
      rw [← hsides x]
      conv_lhs => rw [← Finset.insert_erase ht]
      simp only [mem_sideDarts, Finset.exists_mem_insert]
      exact or_comm
    have honly : ∀ x, (x = (v, u) ∨ x = (u, w) ∨ x = (w, v)) →
        x ∉ sideDarts corners (R.erase t) := by
      intro x hx hx'
      obtain ⟨j, rfl⟩ := (hsides x).2 hx
      obtain ⟨t', ht', j', hj'⟩ := mem_sideDarts.1 hx'
      exact (Finset.mem_erase.1 ht').1
        (h.side_unique t' (hR (Finset.mem_erase.1 ht').2) t ht₀ j' j hj')
    have ho₁ : (w, u) ∉ γ.darts := hst.opposite (u, w) ((hD _).2 (Or.inr (Or.inr (Or.inl rfl))))
    have ho₂ : (v, w) ∉ γ.darts := hst.opposite (w, v) ((hD _).2 (Or.inr (Or.inr (Or.inr rfl))))
    have hnd : ((v, u) :: γ₁.darts).Nodup := by
      rw [hperm.nodup_iff]
      exact List.nodup_cons.2 ⟨by simp [ho₂, hwv.symm, huw.symm], List.nodup_cons.2 ⟨ho₁, hst.nodup⟩⟩
    have hvu₁ : (v, u) ∉ γ₁.darts := (List.nodup_cons.1 hnd).1
    have hmem : ∀ x, x ≠ (v, u) → (x ∈ γ₁.darts ↔ x = (v, w) ∨ x = (w, u) ∨ x ∈ γ.darts) :=
      fun x hx => by
        have := hperm.mem_iff (a := x)
        simpa [hx] using this
    have hsuv : (u, v) ∉ γ.darts := hst.opposite (v, u) hd
    have hsuv' : (u, v) ∉ sideDarts corners R ∧ (v, u) ∉ γ'.darts ∧ (u, v) ∉ γ'.darts := by
      have hc := hst.chain (v, u)
      simp only [Prod.swap_prod_mk, if_pos hdγ, if_neg hsuv, if_pos hd] at hc
      have hs := swap_notMem_of_simple (d := (v, u)) h.simple
      simp only [Prod.swap_prod_mk] at hs
      have h2 : (u, v) ∉ γ'.darts ∨ (u, v) ∈ sideDarts corners R₀ := by
        by_cases h' : (u, v) ∈ sideDarts corners R
        · exact Or.inr (Finset.biUnion_subset_biUnion_of_subset_left _ hR h')
        · left
          intro h''
          simp only [if_neg h', if_pos h'', if_neg (fun q => hs q h'')] at hc
          omega
      have h3 : (u, v) ∉ γ'.darts := fun h' => ((h.boundary (v, u)).1 (Or.inr h')).2
        ((h2.resolve_left fun q => q h'))
      have h5 : (v, u) ∉ γ'.darts := fun h' => by
        have h6 := (h.boundary (u, v)).1 (Or.inr h')
        exact h6.2 (Finset.biUnion_subset_biUnion_of_subset_left _ hR hd)
      simp only [if_neg h3, if_neg h5] at hc
      exact ⟨fun h4 => by rw [if_pos h4] at hc; omega, h5, h3⟩
    have hedge : s(u, v) ∉ D.scopeEdges γ₁ (R.erase t) := by
      intro hmem'
      have hE' : ∀ t' ∈ R.erase t, ∀ i, D.IsAcross t' (corners t' i) (corners t' (i + 1))
          (corners t' (i + 2)) := fun t' ht' => hacross t' (hR (Finset.mem_erase.1 ht').2)
      rw [sideEdges_eq D hE', Finset.mem_union, List.mem_toFinset] at hmem'
      rcases hmem' with h' | h'
      · obtain ⟨x, hx, hxe⟩ := exists_dart_of_mem_edges h'
        rcases Sym2.eq_iff.1 hxe with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · exact hvu₁ (by convert hx using 1; exact Prod.ext e₂ e₁)
        · obtain rfl : x = (u, v) := Prod.ext e₁.symm e₂.symm
          rcases (hmem _ (by simp [hvu.symm])).1 hx with q | q | q
          · exact hvu (Prod.ext_iff.1 q).1.symm
          · exact huw (Prod.ext_iff.1 q).1
          · exact hsuv q
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h'
        rcases Sym2.eq_iff.1 hxe with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · exact honly x (Or.inl (Prod.ext e₂ e₁)) hx
        · exact hsuv'.1 ((hD _).2 (Or.inl (by convert hx using 1; exact Prod.ext e₂.symm e₁.symm)))
    refine .expand ht hA hmove hedge (ih _ (Finset.erase_ssubset ht) ((Finset.erase_subset _ _).trans hR)
      γ₁ ⟨(List.nodup_cons.1 hnd).2, fun x hx => ?_, fun x => ?_, fun x hx => ?_⟩ ?_ ?_)
    · have hxv : x ≠ (v, u) := fun e => hvu₁ (e ▸ hx)
      rcases (hmem x hxv).1 hx with rfl | rfl | hx
      exacts [hwv.symm, huw.symm, hst.noLoop x hx]
    · have hc := hst.chain x
      have key : ∀ y, (if y ∈ γ₁.darts then (1 : ℤ) else 0) = (if y ∈ γ.darts then 1 else 0) -
          (if y = (v, u) then 1 else 0) + (if y = (v, w) then 1 else 0) +
            (if y = (w, u) then 1 else 0) := by
        intro y
        by_cases h₁ : y = (v, u)
        · subst h₁
          simp [hvu₁, hdγ, huw, hwv.symm]
        · by_cases h₂ : y = (v, w)
          · subst h₂
            simp [hmem _ h₁, ho₂, h₁, hwv.symm]
          · by_cases h₃ : y = (w, u)
            · subst h₃
              simp [hmem _ h₁, ho₁, h₁, hwv]
            · simp [hmem _ h₁, h₁, h₂, h₃]
      have keyR : ∀ y, (if y ∈ sideDarts corners R then (1 : ℤ) else 0) =
          (if y ∈ sideDarts corners (R.erase t) then 1 else 0) +
          (if y = (v, u) then 1 else 0) + (if y = (u, w) then 1 else 0) +
            (if y = (w, v) then 1 else 0) := by
        intro y
        by_cases h₁ : y = (v, u)
        · subst h₁
          simp [hd, honly _ (Or.inl rfl), hvu, hwv.symm]
        · by_cases h₂ : y = (u, w)
          · subst h₂
            simp [hD, honly _ (Or.inr (Or.inl rfl)), h₁, huw]
          · by_cases h₃ : y = (w, v)
            · subst h₃
              simp [hD, honly _ (Or.inr (Or.inr rfl)), h₁, h₂]
            · simp [hD, h₁, h₂, h₃]
      have hsw : ∀ (y : U × U) (a b : U), y.swap = (a, b) ↔ y = (b, a) := fun y a b => by
        constructor <;> intro e
        · simpa using congrArg Prod.swap e
        · simp [e]
      rw [keyR, keyR] at hc
      rw [key, key]
      simp only [hsw] at hc ⊢
      linarith
    · intro hx'
      have hx₀ := (hD x).2 (Or.inl hx)
      have h1 : x.swap ≠ (v, u) := fun e => hsuv'.1 ((by simpa using congrArg Prod.swap e :
        x = (u, v)) ▸ hx₀)
      rcases (hmem _ h1).1 hx' with e | e | e
      · exact honly x (Or.inr (Or.inr (by simpa using congrArg Prod.swap e))) hx
      · exact honly x (Or.inr (Or.inl (by simpa using congrArg Prod.swap e))) hx
      · exact hst.opposite x hx₀ e
    · intro he
      exact absurd ht (fun h' => (Finset.mem_erase.1 (he.symm ▸ ht₀ : t ∈ R.erase t)).1 rfl)
    · have h₁ := D.scopeVerts_expand ht hA hmove
      have h₂ := D.scopeEdges_expand ht hA hmove
      rw [h₂, Finset.card_insert_of_notMem hedge, ← h₁] at hcard
      rw [Finset.card_erase_of_mem ht]
      have := Finset.card_pos.2 ⟨t, ht⟩
      omega

/-- **A disc is swept**: the moves carry the first route of its boundary to the second, using
every triangle once. -/
theorem IsDiscLink.sweeps [DecidableEq T] {p a : U} {γ γ' : Route U p a} {R : Finset T}
    (h : IsDiscLink corners R γ γ')
    (hacross : ∀ t ∈ R, ∀ i, D.IsAcross t (corners t i) (corners t (i + 1)) (corners t (i + 2))) :
    D.Sweeps γ' γ R := by
  have hnd := List.nodup_append.1 h.nodup
  have hside : ∀ d ∈ γ.darts, d ∈ sideDarts corners R := fun d hd =>
    ((h.boundary d).1 (Or.inl hd)).1
  have hside' : ∀ d ∈ γ'.darts, d.swap ∈ sideDarts corners R ∧ d ∉ sideDarts corners R :=
    fun d hd => by
      have := (h.boundary d.swap).1 (Or.inr (by simpa using hd))
      simpa using this
  refine sweeps_of_state D h hacross R subset_rfl γ ⟨hnd.1, fun d hd e => ?_, fun d => ?_,
    fun d hd hs => ((h.boundary d.swap).1 (Or.inl hs)).2 (by simpa using hd)⟩ (fun _ => ?_) ?_
  · obtain ⟨t, ht, i, hi⟩ := mem_sideDarts.1 (hside d hd)
    have := h.corners_injective t ht ((congrArg Prod.fst hi).trans (e.trans (congrArg Prod.snd hi).symm))
    revert this
    clear * - i
    revert i
    decide
  · have hb := h.boundary d
    have hb' := h.boundary d.swap
    have hs := swap_notMem_of_simple (d := d) h.simple
    have hdis : ∀ x ∈ γ.darts, x.swap ∉ γ'.darts := fun x hx hx' =>
      hnd.2.2 x hx x (List.mem_map.2 ⟨x.swap, hx', by simp⟩) rfl
    simp only [Prod.swap_swap] at hb'
    have h₂ := hdis d.swap
    simp only [Prod.swap_swap] at h₂
    convert chain_of_iff hb hb' (fun q => hdis d q.1 q.2) fun q => h₂ q.1 q.2
  · obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ h.ne_nil
    exact ⟨d, hside d hd, hd⟩
  · have hV : γ.verts.toFinset ⊆ cornerVerts corners R := by
      have key : ∀ d ∈ sideDarts corners R, d.1 ∈ cornerVerts corners R ∧
          d.2 ∈ cornerVerts corners R := fun d hd => by
        obtain ⟨t, ht, i, rfl⟩ := mem_sideDarts.1 hd
        simp only [cornerVerts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨t, ht, i, rfl⟩, ⟨t, ht, i + 1, rfl⟩⟩
      intro x hx
      by_cases hxp : x = p
      · cases γ with
        | nil => exact absurd rfl h.ne_nil
        | cons v γ₀ => exact hxp ▸ (key _ (hside _ List.mem_cons_self)).1
      · obtain ⟨d, hd, -, hd₂⟩ := exists_dart_enter (fun y => y = x) (fun e => hxp e.symm)
          (List.mem_toFinset.1 hx) rfl
        exact hd₂ ▸ (key d (hside d hd)).2
    have hE : γ.edges.toFinset ⊆ sideEdges corners R := by
      intro e he
      obtain ⟨d, hd, rfl⟩ := exists_dart_of_mem_edges (List.mem_toFinset.1 he)
      exact Finset.mem_image.2 ⟨d, hside d hd, rfl⟩
    rw [cornerVerts_eq D hacross, sideEdges_eq D hacross, Finset.union_eq_right.2 hV,
      Finset.union_eq_right.2 hE]
    exact h.euler

end ShortProofs.TuraevViroExtended
