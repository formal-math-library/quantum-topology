import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Virtual diagrams as paired points on circles

A virtual link diagram can be given by finitely or infinitely many points, a permutation `τ` that
sends each point to the next one along its circle, and an involution of the points that pairs the
two visits of each crossing. Points that are their own mate lie on no crossing. Erasing a crossing
then changes neither the points nor the edges, which makes the effect of moves and of coverings on
cycles easy to follow.

The flows on the edges with no net flow out of any crossing are the cycles of the surface that the
diagram fills. `PairedPoints.inter` is twice their intersection number, computed crossing by
crossing.
-/

noncomputable section

namespace Canon

/-- A diagram on circles made of points: `mate` exchanges the two visits of each crossing and
fixes the other points, `over` says whether a visit is the upper one, and `positive` records the
sign of the crossing. -/
@[ext]
structure PairedPoints (Q : Type*) where
  /-- The other visit of the crossing, or the point itself if it lies on no crossing. -/
  mate : Q → Q
  /-- Whether a visit is the upper one. -/
  over : Q → Bool
  /-- Whether a crossing is positive. -/
  positive : Q → Bool
  mate_mate : ∀ q, mate (mate q) = q
  over_mate : ∀ q, mate q ≠ q → over (mate q) = !over q
  positive_mate : ∀ q, positive (mate q) = positive q

namespace PairedPoints

variable {Q : Type*} (G : PairedPoints Q) (τ : Equiv.Perm Q)

/-- Whether turning anticlockwise at a visit changes the direction with respect to the strand. -/
def flips (q : Q) : Bool := G.positive q != G.over q

/-- The sign with which a visit enters the intersection number: that of its crossing for the
upper visit and the opposite one for the lower visit. -/
def weight (q : Q) : ℚ := if G.flips q then -1 else 1

lemma mate_ne_iff {q : Q} : G.mate (G.mate q) ≠ G.mate q ↔ G.mate q ≠ q := by
  rw [G.mate_mate]; exact ne_comm

lemma flips_mate {q : Q} (h : G.mate q ≠ q) : G.flips (G.mate q) = !G.flips q := by
  simp only [flips, G.over_mate q h, G.positive_mate]
  cases G.positive q <;> cases G.over q <;> rfl

lemma weight_mate {q : Q} (h : G.mate q ≠ q) : G.weight (G.mate q) = -G.weight q := by
  rw [weight, weight, G.flips_mate h]
  cases G.flips q <;> simp

open Classical in
/-- One step anticlockwise round a crossing. The ends of edges are the pairs of a point and a
Boolean, true for the edge that leaves the point. -/
def turn (s : Q × Bool) : Q × Bool :=
  if G.mate s.1 = s.1 then (s.1, !s.2) else (G.mate s.1, xor s.2 (G.flips s.1))

/-- The other end of the edge at an end. -/
def edgeEnd : Equiv.Perm (Q × Bool) where
  toFun s := if s.2 then (τ s.1, false) else (τ.symm s.1, true)
  invFun s := if s.2 then (τ s.1, false) else (τ.symm s.1, true)
  left_inv := by rintro ⟨q, _ | _⟩ <;> simp
  right_inv := by rintro ⟨q, _ | _⟩ <;> simp

@[simp] lemma edgeEnd_true (q : Q) : edgeEnd τ (q, true) = (τ q, false) := rfl

@[simp] lemma edgeEnd_false (q : Q) : edgeEnd τ (q, false) = (τ.symm q, true) := rfl

@[simp] lemma edgeEnd_edgeEnd (s : Q × Bool) : edgeEnd τ (edgeEnd τ s) = s :=
  (edgeEnd τ).left_inv s

/-- Turning twice passes straight through. -/
lemma turn_turn (s : Q × Bool) :
    G.turn (G.turn s) = (s.1, open Classical in if G.mate s.1 = s.1 then s.2 else !s.2) := by
  obtain ⟨q, o⟩ := s
  by_cases h : G.mate q = q
  · simp [turn, h]
  · simp only [turn, h, if_false, G.mate_mate, Ne.symm h, G.flips_mate h]
    cases o <;> cases G.flips q <;> rfl

lemma turn_bijective : Function.Bijective G.turn := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun s => G.turn (G.turn (G.turn s)), ?_, ?_⟩ <;>
  · rintro ⟨q, o⟩
    by_cases h : G.mate q = q
    · simp [turn, h]
    · simp only [turn, h, if_false, G.mate_mate, Ne.symm h, G.flips_mate h]
      cases o <;> cases G.flips q <;> rfl

/-- Turning anticlockwise, as a permutation of the ends. -/
def turnPerm : Equiv.Perm (Q × Bool) := Equiv.ofBijective G.turn G.turn_bijective

/-- The successor of an end along the face on its side: cross the edge, then turn. -/
def face : Equiv.Perm (Q × Bool) := (edgeEnd τ).trans G.turnPerm

@[simp] lemma face_apply (s : Q × Bool) : G.face τ s = G.turn (edgeEnd τ s) := rfl

/-- The flow out along the edge at an end. -/
def outflow (s : Q × Bool) : (Q →₀ ℚ) →ₗ[ℚ] ℚ :=
  if s.2 then Finsupp.lapply s.1 else -Finsupp.lapply (τ.symm s.1)

@[simp] lemma outflow_true (q : Q) (c : Q →₀ ℚ) : outflow τ (q, true) c = c q := rfl

@[simp] lemma outflow_false (q : Q) (c : Q →₀ ℚ) :
    outflow τ (q, false) c = -c (τ.symm q) := rfl

lemma outflow_edgeEnd (s : Q × Bool) (c : Q →₀ ℚ) :
    outflow τ (edgeEnd τ s) c = -outflow τ s c := by
  obtain ⟨q, _ | _⟩ := s <;> simp

/-- The net flow out of the crossing of a point, a point on no crossing counting twice. -/
def netFlow (q : Q) : (Q →₀ ℚ) →ₗ[ℚ] ℚ :=
  outflow τ (q, true) + outflow τ (q, false) + outflow τ (G.mate q, true) +
    outflow τ (G.mate q, false)

lemma netFlow_apply (q : Q) (c : Q →₀ ℚ) :
    G.netFlow τ q c = c q - c (τ.symm q) + c (G.mate q) - c (τ.symm (G.mate q)) := by
  simp [netFlow]; ring

lemma netFlow_mate (q : Q) (c : Q →₀ ℚ) : G.netFlow τ (G.mate q) c = G.netFlow τ q c := by
  simp only [netFlow_apply, G.mate_mate]; ring

/-- The cycles: flows on the edges with no net flow out of any crossing. -/
def cycles : Submodule ℚ (Q →₀ ℚ) := ⨅ q, LinearMap.ker (G.netFlow τ q)

lemma mem_cycles {c : Q →₀ ℚ} : c ∈ G.cycles τ ↔ ∀ q, G.netFlow τ q c = 0 := by
  simp [cycles]

/-- A cycle runs straight through a point on no crossing. -/
lemma apply_symm_of_mem_cycles {c : Q →₀ ℚ} (hc : c ∈ G.cycles τ) {q : Q} (h : G.mate q = q) :
    c (τ.symm q) = c q := by
  have := (G.mem_cycles τ).1 hc q
  rw [netFlow_apply, h] at this
  linarith

/-- What a flow turns at a visit: what leaves by the strand of the visit, less what comes in by
the other strand. -/
def turnFlow (q : Q) : (Q →₀ ℚ) →ₗ[ℚ] ℚ :=
  outflow τ (q, true) + outflow τ (G.mate q, false)

lemma turnFlow_apply (q : Q) (c : Q →₀ ℚ) :
    G.turnFlow τ q c = c q - c (τ.symm (G.mate q)) := by
  simp [turnFlow]; ring

/-- What leaves a crossing by both strands. -/
def totalFlow (q : Q) : (Q →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.lapply q + Finsupp.lapply (G.mate q)

lemma totalFlow_apply (q : Q) (c : Q →₀ ℚ) : G.totalFlow q c = c q + c (G.mate q) := rfl

/-- The contribution of one visit to the intersection number of two flows. -/
def crossTerm (q : Q) (a b : Q →₀ ℚ) : ℚ :=
  G.weight q * (G.turnFlow τ q a * G.totalFlow q b - G.turnFlow τ q b * G.totalFlow q a)

lemma crossTerm_swap (q : Q) (a b : Q →₀ ℚ) : G.crossTerm τ q b a = -G.crossTerm τ q a b := by
  simp only [crossTerm]; ring

open Function in
lemma support_crossTerm_finite (a b : Q →₀ ℚ) : (support fun q => G.crossTerm τ q a b).Finite := by
  have hS := a.support.finite_toSet
  refine ((hS.union (hS.image G.mate)).union ((hS.image τ).image G.mate)).subset fun q hq => ?_
  by_contra hn
  simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Finsupp.mem_support_iff, not_or] at hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn
  have h1' : a q = 0 := not_not.1 h1
  have h2' : a (G.mate q) = 0 := by
    by_contra h; exact h2 ⟨_, h, G.mate_mate q⟩
  have h3' : a (τ.symm (G.mate q)) = 0 := by
    by_contra h
    exact h3 ⟨G.mate q, ⟨_, h, τ.apply_symm_apply _⟩, G.mate_mate q⟩
  exact hq (by simp [crossTerm, turnFlow_apply, totalFlow_apply, h1', h2', h3'])

/-- Twice the intersection number of two cycles of the surface that the diagram fills. -/
def inter : (Q →₀ ℚ) →ₗ[ℚ] (Q →₀ ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun a b => ∑ᶠ q, G.crossTerm τ q a b)
    (fun a a' b => by
      rw [← finsum_add_distrib (G.support_crossTerm_finite τ a b)
        (G.support_crossTerm_finite τ a' b)]
      exact finsum_congr fun q => by simp only [crossTerm, map_add]; ring)
    (fun r a b => by
      rw [smul_finsum' r (G.support_crossTerm_finite τ a b)]
      exact finsum_congr fun q => by simp only [crossTerm, map_smul, smul_eq_mul]; ring)
    (fun a b b' => by
      rw [← finsum_add_distrib (G.support_crossTerm_finite τ a b)
        (G.support_crossTerm_finite τ a b')]
      exact finsum_congr fun q => by simp only [crossTerm, map_add]; ring)
    (fun r a b => by
      rw [smul_finsum' r (G.support_crossTerm_finite τ a b)]
      exact finsum_congr fun q => by simp only [crossTerm, map_smul, smul_eq_mul]; ring)

lemma inter_apply (a b : Q →₀ ℚ) : G.inter τ a b = ∑ᶠ q, G.crossTerm τ q a b := rfl

lemma inter_swap (a b : Q →₀ ℚ) : G.inter τ b a = -G.inter τ a b := by
  rw [inter_apply, inter_apply, ← finsum_neg_distrib]
  exact finsum_congr fun q => G.crossTerm_swap τ q a b

/-- The contribution of a point on no crossing vanishes on cycles. -/
lemma crossTerm_eq_zero {a b : Q →₀ ℚ} (ha : a ∈ G.cycles τ) (hb : b ∈ G.cycles τ) {q : Q}
    (h : G.mate q = q) : G.crossTerm τ q a b = 0 := by
  simp [crossTerm, turnFlow_apply, h, G.apply_symm_of_mem_cycles τ ha h,
    G.apply_symm_of_mem_cycles τ hb h]

variable [DecidableEq Q]

/-- The diagram that keeps the crossings of the visits in `p` and erases the others. -/
def keep (p : Q → Prop) [DecidablePred p] (hp : ∀ q, p (G.mate q) ↔ p q) : PairedPoints Q where
  mate q := if p q then G.mate q else q
  over := G.over
  positive := G.positive
  mate_mate q := by
    by_cases h : p q
    · simp [h, hp q, G.mate_mate]
    · simp [h]
  over_mate q := by
    by_cases h : p q
    · simpa [h] using G.over_mate q
    · simp [h]
  positive_mate q := by
    by_cases h : p q <;> simp [h, G.positive_mate]

end PairedPoints

end Canon
