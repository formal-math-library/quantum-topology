/-
The genus of a surface glued from pieces is a natural number.
-/
import Canon.Lemmas.Perm.CycleCount
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Gluing pieces along a permutation

`Setoid.card_quotient_add_le` is the counting fact behind "a connected graph has at least as many
edges, plus one, as vertices", for the bipartite graph of the classes of two equivalence relations
`r` and `s` whose join is everything, with one edge for each class of a common refinement `t`.

`Equiv.Perm.exists_gluing_genus` is the combinatorial form of the additivity of the Euler
characteristic for a surface glued from pieces.  The sides of the pieces form a finite type; the
cycles of a permutation `π` are the boundary circles of the pieces, a setoid `pc` says which
sides lie on the same piece, and a second permutation `θ` glues sides.  The cycles of `π * θ` are
then the boundary circles of the glued surface, and the number `G` of the statement is the genus
of the glued surface when the pieces have genus `0`; the statement is that it is a natural
number.
-/

namespace Setoid

variable {α : Type*}

/-- The bipartite graph on the classes of `r` and the classes of `s` in which a class of `r` is
joined to a class of `s` when they meet. -/
def meetGraph (r s : Setoid α) : SimpleGraph (Quotient r ⊕ Quotient s) where
  Adj u v :=
    (∃ x, u = Sum.inl (Quotient.mk r x) ∧ v = Sum.inr (Quotient.mk s x)) ∨
      ∃ x, v = Sum.inl (Quotient.mk r x) ∧ u = Sum.inr (Quotient.mk s x)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩ <;> rw [h1] at h2 <;> cases h2⟩

theorem meetGraph_adj_mk (r s : Setoid α) (x : α) :
    (meetGraph r s).Adj (Sum.inl (Quotient.mk r x)) (Sum.inr (Quotient.mk s x)) :=
  Or.inl ⟨x, rfl, rfl⟩

theorem meetGraph_connected [Nonempty α] (r s : Setoid α) (h : r ⊔ s = ⊤) :
    (meetGraph r s).Connected := by
  have key : ∀ x y : α, (meetGraph r s).Reachable (Sum.inl (Quotient.mk r x))
      (Sum.inl (Quotient.mk r y)) := by
    intro x y
    have hxy : (r ⊔ s) x y := by rw [h]; trivial
    rw [Setoid.sup_eq_eqvGen] at hxy
    induction hxy with
    | rel a b hab =>
      rcases hab with hab | hab
      · rw [Quotient.sound (s := r) hab]
      · have e : Quotient.mk s a = Quotient.mk s b := Quotient.sound hab
        exact ((meetGraph_adj_mk r s a).reachable).trans
          (e ▸ (meetGraph_adj_mk r s b).symm.reachable)
    | refl a => exact SimpleGraph.Reachable.refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have toL : ∀ v : Quotient r ⊕ Quotient s, ∃ x : α,
      (meetGraph r s).Reachable v (Sum.inl (Quotient.mk r x)) := by
    rintro (a | b)
    · induction a using Quotient.inductionOn with
      | _ x => exact ⟨x, SimpleGraph.Reachable.refl _⟩
    · induction b using Quotient.inductionOn with
      | _ x => exact ⟨x, (meetGraph_adj_mk r s x).symm.reachable⟩
  have : Nonempty (Quotient r ⊕ Quotient s) := ⟨Sum.inl (Quotient.mk r (Classical.arbitrary α))⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨x, hx⟩ := toL u
  obtain ⟨y, hy⟩ := toL v
  exact hx.trans ((key x y).trans hy.symm)

/-- If the join of two equivalence relations `r` and `s` on a nonempty finite type is everything,
then they have together at most one class more than any common refinement `t`. -/
theorem card_quotient_add_le [Finite α] [Nonempty α] (r s t : Setoid α) (hr : t ≤ r) (hs : t ≤ s)
    (h : r ⊔ s = ⊤) :
    Nat.card (Quotient r) + Nat.card (Quotient s) ≤ Nat.card (Quotient t) + 1 := by
  have hc := (meetGraph_connected r s h).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_sum] at hc
  let f : Quotient t → (meetGraph r s).edgeSet := fun q =>
    Quotient.liftOn q
      (fun x => (⟨s(Sum.inl (Quotient.mk r x), Sum.inr (Quotient.mk s x)),
        meetGraph_adj_mk r s x⟩ : (meetGraph r s).edgeSet))
      (fun a b hab => by
        have e1 : Quotient.mk r a = Quotient.mk r b := Quotient.sound (hr hab)
        have e2 : Quotient.mk s a = Quotient.mk s b := Quotient.sound (hs hab)
        simp only [e1, e2])
  have hf' : ∀ e : Sym2 (Quotient r ⊕ Quotient s), e ∈ (meetGraph r s).edgeSet →
      ∃ q, (f q : Sym2 (Quotient r ⊕ Quotient s)) = e := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      rcases (he : (meetGraph r s).Adj u v) with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
      · subst h1 h2
        exact ⟨Quotient.mk t x, rfl⟩
      · subst h1 h2
        exact ⟨Quotient.mk t x, Sym2.eq_swap⟩
  have hf : Function.Surjective f := fun e => by
    obtain ⟨q, hq⟩ := hf' e.1 e.2
    exact ⟨q, Subtype.ext hq⟩
  have := Nat.card_le_card_of_surjective f hf
  omega

/-- Restricting to a subtype that is a union of classes of `r ⊔ s` commutes with the join. -/
theorem comap_val_sup (r s : Setoid α) (p : α → Prop)
    (hp : ∀ x y, (r ⊔ s) x y → (p x ↔ p y)) :
    (r ⊔ s).comap (Subtype.val : {x // p x} → α) =
      r.comap Subtype.val ⊔ s.comap Subtype.val := by
  refine le_antisymm ?_ (sup_le (fun x y h => (le_sup_left : r ≤ r ⊔ s) h)
    (fun x y h => (le_sup_right : s ≤ r ⊔ s) h))
  have key : ∀ a b : α, Relation.EqvGen (fun x y => r x y ∨ s x y) a b → ∀ (ha : p a) (hb : p b),
      (r.comap (Subtype.val : {x // p x} → α) ⊔ s.comap Subtype.val) ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      intro ha hb
      rcases hab with hab | hab
      · exact (le_sup_left : r.comap (Subtype.val : {x // p x} → α) ≤ _) hab
      · exact (le_sup_right : s.comap (Subtype.val : {x // p x} → α) ≤ _) hab
    | refl a => exact fun _ _ => Setoid.refl' _ _
    | symm a b _ ih => exact fun ha hb => Setoid.symm' _ (ih hb ha)
    | trans a b c h1 _ ih1 ih2 =>
      intro ha hc
      have hb : p b := (hp a b (by rw [Setoid.sup_eq_eqvGen]; exact h1)).1 ha
      exact Setoid.trans' _ (ih1 ha hb) (ih2 hb hc)
  intro x y h
  have h' : (r ⊔ s) x.1 y.1 := h
  rw [Setoid.sup_eq_eqvGen] at h'
  exact key x.1 y.1 h' x.2 y.2

end Setoid

namespace Equiv.Perm

variable {α : Type*}

/-- **The genus of a connected surface glued from planar pieces is a natural number.**  The sides
of the pieces are the points of a nonempty finite type; the cycles of `π` are the boundary
circles of the pieces, `pc` relates the sides on the same piece, and `θ` glues the sides.  If the
glued surface is connected, then twice a natural number `G`, plus the number of cycles of `θ`,
plus the number of cycles of `π * θ`, plus twice the number of pieces, is the number of sides
plus the number of cycles of `π` plus `2`. -/
theorem exists_gluing_genus_of_connected [Finite α] [Nonempty α] (π θ : Perm α) (pc : Setoid α)
    (hpc : ∀ x, pc x (π x)) (hconn : pc ⊔ SameCycle.setoid θ = ⊤) :
    ∃ G : ℕ, 2 * G + Nat.card (Quotient (SameCycle.setoid θ)) +
        Nat.card (Quotient (SameCycle.setoid (π * θ))) + 2 * Nat.card (Quotient pc) =
      Nat.card α + Nat.card (Quotient (SameCycle.setoid π)) + 2 := by
  classical
  obtain ⟨γ, hγ⟩ := exists_genus π θ
  have hle : SameCycle.setoid π ≤ pc := sameCycle_setoid_le_of_step π pc hpc
  have hsup : pc ⊔ (SameCycle.setoid π ⊔ SameCycle.setoid θ) = ⊤ := by
    rw [← sup_assoc, sup_eq_left.2 hle, hconn]
  have hgraph := Setoid.card_quotient_add_le pc (SameCycle.setoid π ⊔ SameCycle.setoid θ)
    (SameCycle.setoid π) hle le_sup_left hsup
  refine ⟨γ + (Nat.card (Quotient (SameCycle.setoid π)) + 1 - Nat.card (Quotient pc) -
    Nat.card (Quotient (SameCycle.setoid π ⊔ SameCycle.setoid θ))), ?_⟩
  omega

/-- **The genus of a component of a surface glued from planar pieces is a natural number.**
The sides of the pieces are the points of a finite type; the cycles of `π` are the boundary
circles of the pieces, `pc` relates the sides on the same piece, and `θ` glues the sides.  On the
component of the glued surface through the side `x₀`, that is, on the class `X` of `x₀` for
`pc ⊔ SameCycle.setoid θ`: twice a natural number `G`, plus the number of cycles of `θ` in `X`,
plus the number of cycles of `π * θ` in `X`, plus twice the number of pieces in `X`, is the
number of sides in `X` plus the number of cycles of `π` in `X` plus `2`.  The classes of an
equivalence relation inside `X` are counted as the classes of its restriction to `X`. -/
theorem exists_gluing_genus [Finite α] (π θ : Perm α) (pc : Setoid α) (hpc : ∀ x, pc x (π x))
    (x₀ : α) :
    ∃ G : ℕ, 2 * G +
        Nat.card (Quotient ((SameCycle.setoid θ).comap
          (Subtype.val : {x // (pc ⊔ SameCycle.setoid θ) x₀ x} → α))) +
        Nat.card (Quotient ((SameCycle.setoid (π * θ)).comap
          (Subtype.val : {x // (pc ⊔ SameCycle.setoid θ) x₀ x} → α))) +
        2 * Nat.card (Quotient (pc.comap
          (Subtype.val : {x // (pc ⊔ SameCycle.setoid θ) x₀ x} → α))) =
      Nat.card {x // (pc ⊔ SameCycle.setoid θ) x₀ x} +
        Nat.card (Quotient ((SameCycle.setoid π).comap
          (Subtype.val : {x // (pc ⊔ SameCycle.setoid θ) x₀ x} → α))) + 2 := by
  set big : Setoid α := pc ⊔ SameCycle.setoid θ with hbig
  have hπ : ∀ x, big x₀ (π x) ↔ big x₀ x := fun x =>
    ⟨fun h => Setoid.trans' _ h (Setoid.symm' _ ((le_sup_left : pc ≤ big) (hpc x))),
      fun h => Setoid.trans' _ h ((le_sup_left : pc ≤ big) (hpc x))⟩
  have hθs : ∀ x, big x (θ x) := fun x =>
    (le_sup_right : SameCycle.setoid θ ≤ big) ⟨1, by simp⟩
  have hθ : ∀ x, big x₀ (θ x) ↔ big x₀ x := fun x =>
    ⟨fun h => Setoid.trans' _ h (Setoid.symm' _ (hθs x)), fun h => Setoid.trans' _ h (hθs x)⟩
  have : Nonempty {x // big x₀ x} := ⟨⟨x₀, Setoid.refl' _ _⟩⟩
  have e1 : ∀ (f : Perm α) (hf : ∀ x, big x₀ (f x) ↔ big x₀ x),
      SameCycle.setoid (f.subtypePerm hf) =
        (SameCycle.setoid f).comap (Subtype.val : {x // big x₀ x} → α) := fun f hf =>
    Setoid.ext fun x y => sameCycle_subtypePerm
  have hconn : pc.comap (Subtype.val : {x // big x₀ x} → α) ⊔
      SameCycle.setoid (θ.subtypePerm hθ) = ⊤ := by
    rw [e1, ← Setoid.comap_val_sup pc (SameCycle.setoid θ) (fun x => big x₀ x)
      (fun x y h => ⟨fun hx => Setoid.trans' _ hx h,
        fun hy => Setoid.trans' _ hy (Setoid.symm' _ h)⟩)]
    refine eq_top_iff.2 fun x y _ => ?_
    exact Setoid.trans' big (Setoid.symm' big x.2) y.2
  have key := exists_gluing_genus_of_connected (π.subtypePerm hπ) (θ.subtypePerm hθ)
    (pc.comap (Subtype.val : {x // big x₀ x} → α)) (fun x => hpc x.1) hconn
  have e2 := e1 (π * θ) (fun x => (hπ _).trans (hθ _))
  rw [subtypePerm_mul, e1 θ, e1 π, e2] at key
  exact key

end Equiv.Perm
