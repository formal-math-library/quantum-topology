/-
Groups that fix a vertex in every acylindrical action on a tree.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.TreeSegments
import Canon.Bridge.Proofs.JSJ.TreeCommensurable
import Mathlib.Tactic.Group

/-!
# Rigid groups

An action on a tree is acylindrical here when nothing inverts an edge, two elements that fix one
edge commute, and the vertices fixed by an element other than the identity are near each other.
A group is rigid when two of its squares do not commute and it fixes a vertex in every such
action.  A group with an infinite cyclic normal subgroup and two
squares that do not commute is rigid: a power of the generator fixes a bounded set of vertices,
or it translates along a line on which all squares act as shifts, which commute.

## Main results

* `LowDimensionalTopology.Splitting.IsAcylindrical`, `LowDimensionalTopology.Splitting.IsRigid`.
* `LowDimensionalTopology.Splitting.IsAcylindrical.eq_of_fixed`: such a fixed vertex is unique.
* `LowDimensionalTopology.Splitting.isRigid_of_normal_cyclic`: groups with an infinite cyclic normal
  subgroup.
-/

open SimpleGraph Canon.TreeSplitting

namespace LowDimensionalTopology.Splitting

universe u

variable {G : Type u} [Group G] {V : Type*} [MulAction G V] {T : SimpleGraph V}

/-- An acylindrical action on a tree: no inversions, commutative stabilisers of edges, and
bounded fixed sets of the elements other than the identity. -/
structure IsAcylindrical (G : Type u) [Group G] {V : Type*} [MulAction G V]
    (T : SimpleGraph V) : Prop where
  /-- The graph is a tree. -/
  isTree : T.IsTree
  /-- The action keeps adjacency. -/
  preservesAdj : PreservesAdj G T
  /-- No element inverts an edge. -/
  noInversion : NoInversion G T
  /-- Elements fixing one edge commute. -/
  commute : ∀ ⦃a b : V⦄, T.Adj a b → ∀ g k : G, g • a = a → g • b = b → k • a = a → k • b = b →
    Commute g k
  /-- The fixed set of an element other than the identity is bounded. -/
  bounded : ∀ g : G, g ≠ 1 → ∃ n : ℕ, ∀ x y : V, g • x = x → g • y = y → T.dist x y ≤ n

/-- An acylindrical action stays so for a group mapping injectively into the group. -/
theorem IsAcylindrical.comp (h : IsAcylindrical G T) {H : Type*} [Group H] (f : H →* G)
    (hf : Function.Injective f) :
    letI := MulAction.compHom V f
    IsAcylindrical H T := by
  let _ := MulAction.compHom V f
  exact
    { isTree := h.isTree
      preservesAdj := fun g => h.preservesAdj (f g)
      noInversion := fun g => h.noInversion (f g)
      commute := fun a b hab g k h1 h2 h3 h4 =>
        hf (by rw [map_mul, map_mul]; exact h.commute hab (f g) (f k) h1 h2 h3 h4)
      bounded := fun g hg => h.bounded (f g) fun e => hg (hf (e.trans (map_one f).symm)) }

/-- A rigid group: two squares do not commute, and the group fixes a vertex in every acylindrical
action on a tree. -/
def IsRigid (G : Type u) [Group G] : Prop :=
  (∃ a b : G, ¬ Commute (a * a) (b * b)) ∧
    ∀ (V : Type) [MulAction G V] (T : SimpleGraph V), IsAcylindrical G T →
      ∃ v : V, ∀ g : G, g • v = v

/-- A group with two squares that do not commute fixes at most one vertex. -/
theorem IsAcylindrical.eq_of_fixed (h : IsAcylindrical G T)
    (hG : ∃ a b : G, ¬ Commute (a * a) (b * b)) {v w : V} (hv : ∀ g : G, g • v = v)
    (hw : ∀ g : G, g • w = w) : v = w := by
  by_contra hne
  obtain ⟨a, b, hab⟩ := hG
  exact hab (commute_of_fix_two h.isTree h.preservesAdj h.commute hne (hv _) (hw _) (hv _) (hw _))

/-- Rigidity is kept by isomorphisms. -/
theorem IsRigid.congr {H : Type*} [Group H] (hG : IsRigid G) (e : G ≃* H) : IsRigid H := by
  obtain ⟨⟨a, b, hab⟩, hfix⟩ := hG
  refine ⟨⟨e a, e b, fun hc => hab (e.injective (by simpa only [map_mul] using hc.eq))⟩,
    fun V _ T h => ?_⟩
  let _ := MulAction.compHom V e.toMonoidHom
  obtain ⟨v, hv⟩ := hfix V T (h.comp e.toMonoidHom e.injective)
  exact ⟨v, fun g => by rw [← e.apply_symm_apply g]; exact hv (e.symm g)⟩

/-- **Commutators of elements that commute with a translation are trivial.** -/
theorem IsAcylindrical.commute_of_translation (h : IsAcylindrical G T) {t : G}
    (hper : ∀ x : V, ∀ m : ℤ, m ≠ 0 → t ^ m • x ≠ x) {a b : G} (hat : Commute a t)
    (hbt : Commute b t) : Commute a b := by
  classical
  have hT := h.isTree
  have hadj := h.preservesAdj
  have hdist : ∀ (g : G) x y, T.dist (g • x) (g • y) = T.dist x y := fun g x y =>
    Canon.TreePotential.dist_smul hT hadj g x y
  obtain ⟨v₀⟩ := hT.connected.nonempty
  have hex : ∃ d, ∃ x : V, T.dist x (t • x) = d := ⟨_, v₀, rfl⟩
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  have hmin : ∀ x, T.dist u (t • u) ≤ T.dist x (t • x) := fun x =>
    hu.trans_le (Nat.find_min' hex ⟨x, rfl⟩)
  have hfree : ∀ x : V, t • t • x ≠ x := fun x hx =>
    hper x 2 (by norm_num) (by rw [zpow_two, mul_smul]; exact hx)
  by_contra hne
  obtain ⟨n, hn⟩ := h.bounded (a * b * a⁻¹ * b⁻¹) fun e =>
    hne (mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 e))
  set D := max (T.dist u (a • u)) (T.dist u (b • u))
  set N := 20 * D + 2 * n + 10
  set q := t ^ N • u
  have hpq : N ≤ T.dist u q := by
    rw [dist_pow_smul hT hadj hmin hfree N]
    exact Nat.le_mul_of_pos_right _ (hT.connected.pos_dist_of_ne fun e =>
      hfree u (by rw [← e, ← e]))
  have hq : ∀ g : G, Commute g t → T.dist u (g • u) ≤ D → T.dist q (g • q) ≤ D := fun g hg hgu => by
    rw [smul_smul, (hg.pow_right N).eq, mul_smul, hdist]
    exact hgu
  obtain ⟨σ, hσ, hmove⟩ := exists_shift hT hadj a (le_max_left _ _)
    (hq a hat (le_max_left _ _)) (by omega)
  obtain ⟨τ, hτ, hmove'⟩ := exists_shift hT hadj b (le_max_right _ _)
    (hq b hbt (le_max_right _ _)) (by omega)
  -- the two composites agree on the middle
  have heq : ∀ y, Between T u q y → 3 * D < T.dist u y → 3 * D < T.dist y q →
      a • b • y = b • a • y := fun y hy h1 h2 => by
    obtain ⟨hb1, hb2⟩ := hmove' y hy (by omega) (by omega)
    obtain ⟨ha1, ha2⟩ := hmove y hy (by omega) (by omega)
    have e1 : T.dist u (b • y) + T.dist (b • y) q = T.dist u q := hb1
    have e2 : T.dist u (a • y) + T.dist (a • y) q = T.dist u q := ha1
    have e3 : T.dist u y + T.dist y q = T.dist u q := hy
    obtain ⟨hab1, hab2⟩ := hmove (b • y) hb1 (by omega) (by omega)
    obtain ⟨hba1, hba2⟩ := hmove' (a • y) ha1 (by omega) (by omega)
    exact hab1.eq_of_dist_eq hT hba1 (by omega)
  have hfix : ∀ y, Between T u q y → 3 * D < T.dist u y → 3 * D < T.dist y q →
      (a * b * a⁻¹ * b⁻¹) • (b • a • y) = b • a • y := fun y hy h1 h2 => by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
    exact heq y hy h1 h2
  obtain ⟨x, hx, hxd⟩ := exists_between hT u q (i := 3 * D + 1) (by omega)
  obtain ⟨y, hy, hyd⟩ := exists_between hT u q (i := 3 * D + 2 + n) (by omega)
  have e1 : T.dist u x + T.dist x q = T.dist u q := hx
  have e2 : T.dist u y + T.dist y q = T.dist u q := hy
  have hxy := hn _ _ (hfix x hx (by omega) (by omega)) (hfix y hy (by omega) (by omega))
  rw [hdist, hdist, hx.dist_eq hT hy (by omega)] at hxy
  omega

/-- **A group with an infinite cyclic normal subgroup is rigid** when two squares do not
commute. -/
theorem isRigid_of_normal_cyclic (t : G) (ht : ∀ m : ℤ, t ^ m = 1 → m = 0)
    (hnorm : ∀ g : G, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹)
    (hsq : ∃ a b : G, ¬ Commute (a * a) (b * b)) : IsRigid G := by
  refine ⟨hsq, fun V _ T h => ?_⟩
  by_cases hper : ∃ x : V, ∃ m : ℤ, m ≠ 0 ∧ t ^ m • x = x
  · obtain ⟨x, m, hm, hx⟩ := hper
    obtain ⟨n, hn⟩ := h.bounded (t ^ m) fun e => hm (ht m e)
    refine exists_fixed_of_bounded h.isTree h.preservesAdj h.noInversion
      (S := {y | t ^ m • y = y}) ⟨x, hx⟩ (B := n) (fun a ha b hb => hn a b ha hb)
      fun g y hy => ?_
    have hc : g⁻¹ * t ^ m * g = t ^ m ∨ g⁻¹ * t ^ m * g = (t ^ m)⁻¹ := by
      have e := hnorm g⁻¹
      rw [inv_inv] at e
      rw [show g⁻¹ * t ^ m * g = (g⁻¹ * t * g) ^ m by
        simpa using (conj_zpow (a := g⁻¹) (b := t) (i := m)).symm]
      rcases e with e | e <;> simp [e]
    show t ^ m • g • y = g • y
    have hy' : (g⁻¹ * t ^ m * g) • y = y := by
      rcases hc with e | e <;> rw [e]
      · exact hy
      · exact inv_smul_eq_iff.2 hy.symm
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at hy'
    exact hy'
  · push Not at hper
    obtain ⟨a, b, hab⟩ := hsq
    have hsqt : ∀ g : G, Commute (g * g) t := fun g => by
      refine mul_inv_eq_iff_eq_mul.1 ?_
      rcases hnorm g with e | e <;>
        rw [show g * g * t * (g * g)⁻¹ = g * (g * t * g⁻¹) * g⁻¹ by group, e]
      · exact e
      · rw [← conj_inv, e, inv_inv]
    exact absurd (h.commute_of_translation (fun x m hm => hper x m hm) (hsqt a) (hsqt b)) hab

end LowDimensionalTopology.Splitting
