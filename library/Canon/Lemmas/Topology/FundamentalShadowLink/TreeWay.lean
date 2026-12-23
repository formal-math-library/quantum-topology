/-
Ways through the maximal subtree of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Passage
import Canon.Lemmas.Topology.FundamentalShadowLink.TreeLayout
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Ways through the tree

Each edge off the maximal subtree is accompanied by a way through the tree, which leads from its
first end to its second and passes every vertex at most once.

## Main definitions and results

* `FundamentalShadowLink.TreeFilling.Way`, `FundamentalShadowLink.TreeFilling.nonempty_way`.
-/

noncomputable section

open Set

namespace FundamentalShadowLink.TreeFilling

variable {g : ℕ} {D : FundamentalShadowLink g} (F : D.TreeFilling)

/-- A way through the tree along an edge `e` off the tree. -/
structure Way (e : F.Edge) where
  /-- The number of edges of the way. -/
  length : ℕ
  /-- The vertices in order. -/
  vertex : ℕ → Fin g
  /-- The corners at each vertex, in an order that begins with the corner where the way enters. -/
  perm : ℕ → Equiv.Perm (Fin 4)
  /-- The place of the corner where the way leaves. -/
  side : ℕ → Fin 3
  vertex_inj : ∀ m ≤ length, ∀ m' ≤ length, vertex m = vertex m' → m = m'
  first : (vertex 0, perm 0 0) = e.1
  last : (vertex length, perm length (side length).succ) = D.partner e.1
  mem_tree : ∀ m < length, (vertex m, perm m (side m).succ) ∈ F.tree
  vertex_succ : ∀ m < length, vertex (m + 1) = (D.partner (vertex m, perm m (side m).succ)).1
  perm_succ : ∀ m < length, perm (m + 1) =
    D.gluing (vertex m, perm m (side m).succ) * perm m * Equiv.swap 0 (side m).succ

/-- Two vertices are joined by a way in the tree without repetitions. -/
theorem exists_simple_way (v w : Fin g) : ∃ (n : ℕ) (x : ℕ → Fin g), x 0 = v ∧ x n = w ∧
    (∀ m ≤ n, ∀ m' ≤ n, x m = x m' → m = m') ∧
    ∀ m < n, ∃ i, (x m, i) ∈ F.tree ∧ (D.partner (x m, i)).1 = x (m + 1) := by
  let G : SimpleGraph (Fin g) :=
    { Adj := fun x y => x ≠ y ∧ ∃ i, (x, i) ∈ F.tree ∧ (D.partner (x, i)).1 = y
      symm := ⟨fun x y ⟨h, i, hi, hxy⟩ => ⟨h.symm, (D.partner (x, i)).2, by
        subst hxy
        exact ⟨F.partner_mem _ hi, congrArg Prod.fst (D.partner_partner (x, i))⟩⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have h : Nonempty (G.Walk v w) := by
    induction F.connected v w with
    | refl => exact ⟨.nil⟩
    | @tail x y _ hxy ih =>
      by_cases h : x = y
      · exact h ▸ ih
      · exact ih.map fun p => p.concat ⟨h, hxy⟩
  obtain ⟨p⟩ := h
  have hp := p.bypass_isPath
  exact ⟨p.bypass.length, p.bypass.getVert, p.bypass.getVert_zero, p.bypass.getVert_length,
    fun m hm m' hm' h => hp.getVert_injOn hm hm' h, fun m hm => (p.bypass.adj_getVert_succ hm).2⟩

/-- **Every edge off the tree has a way.** -/
theorem nonempty_way (e : F.Edge) : Nonempty (F.Way e) := by
  obtain ⟨n, v, hv0, hvn, hinj, hstep⟩ := F.exists_simple_way e.1.1 (D.partner e.1).1
  choose! k hk using hstep
  let leg : ℕ → Fin 4 := fun m => if m < n then k m else (D.partner e.1).2
  have leg_lt : ∀ m < n, leg m = k m := fun m hm => if_pos hm
  have leg_n : leg n = (D.partner e.1).2 := if_neg (lt_irrefl n)
  let π : ℕ → Equiv.Perm (Fin 4) := fun m => Nat.rec (Equiv.swap 0 e.1.2)
    (fun m σ => D.gluing (v m, leg m) * Equiv.swap (σ 0) (leg m) * σ) m
  have π_succ : ∀ m, π (m + 1) = D.gluing (v m, leg m) * Equiv.swap (π m 0) (leg m) * π m :=
    fun _ => rfl
  have hfirst : (v 0, π 0 0) = e.1 := Prod.ext hv0 (Equiv.swap_apply_left _ _)
  have hlast : (v n, leg n) = D.partner e.1 := Prod.ext hvn leg_n
  have hmem : ∀ m < n, (v m, leg m) ∈ F.tree := fun m hm => leg_lt m hm ▸ (hk m hm).1
  have hnext : ∀ m < n, (v (m + 1), π (m + 1) 0) = D.partner (v m, leg m) := fun m hm => by
    refine Prod.ext (leg_lt m hm ▸ (hk m hm).2.symm) ?_
    rw [π_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact D.gluing_apply (v m, leg m)
  have hpe : D.partner e.1 ∉ F.tree := fun h => e.2.1 (D.partner_partner e.1 ▸ F.partner_mem _ h)
  have hne : ∀ m ≤ n, leg m ≠ π m 0 := by
    rintro (_ | m) hm h
    · have h₁ : (v 0, leg 0) = e.1 := h ▸ hfirst
      rcases hm.lt_or_eq with h₂ | rfl
      · exact e.2.1 (h₁ ▸ hmem 0 h₂)
      · exact D.partner_ne e.1 (hlast.symm.trans h₁)
    · have h₁ : (v (m + 1), leg (m + 1)) = D.partner (v m, leg m) := h ▸ hnext m hm
      rcases hm.lt_or_eq with h₂ | rfl
      · have h₃ := hnext (m + 1) h₂
        rw [h₁, D.partner_partner] at h₃
        have := hinj (m + 1 + 1) h₂ m (by omega) (congrArg Prod.fst h₃)
        omega
      · exact hpe (hlast ▸ h₁ ▸ F.partner_mem _ (hmem m m.lt_succ_self))
  have hside : ∀ m, ∃ a : Fin 3, m ≤ n → π m a.succ = leg m := fun m => by
    by_cases hm : m ≤ n
    · obtain ⟨a, ha⟩ : ∃ a : Fin 3, a.succ = (π m).symm (leg m) := Fin.exists_succ_eq.2
        fun h => hne m hm (by rw [← h, Equiv.apply_symm_apply])
      exact ⟨a, fun _ => by rw [ha, Equiv.apply_symm_apply]⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose a ha using hside
  exact ⟨{
    length := n
    vertex := v
    perm := π
    side := a
    vertex_inj := hinj
    first := hfirst
    last := by rw [ha n le_rfl, hlast]
    mem_tree := fun m hm => by rw [ha m hm.le]; exact hmem m hm
    vertex_succ := fun m hm => by rw [ha m hm.le, ← hnext m hm]
    perm_succ := fun m hm => by
      rw [π_succ, ha m hm.le, mul_assoc _ (π m), Equiv.mul_swap_eq_swap_mul (π m), ha m hm.le,
        mul_assoc] }⟩

end FundamentalShadowLink.TreeFilling
