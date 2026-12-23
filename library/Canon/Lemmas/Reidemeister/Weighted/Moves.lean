/-
Signed Gauss codes whose arcs carry weights, and the moves that keep the sums over cycles.
-/
import Canon.Lemmas.Reidemeister.GaussOriented
import Canon.Lemmas.Reidemeister.GaussMoves
import Canon.Lemmas.Reidemeister.Weighted.Skip
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Multiset.Basic

/-!
# Weighted signed Gauss codes

A weight on a signed Gauss code gives to every passage the weight of the arc that leaves it, in an
additive commutative group `A`.  The arcs are counted in their coherent directions, which follow
the strand where the region to the left has one colour of a checkerboard colouring and oppose it
where it has the other; they agree along the circles of every smoothing.  Weights that differ by
the coboundary of a function on the crossings for these directions have the same sum over every
such circle.  For a link in the thickened annulus such a weight records how often the arcs, in
their coherent directions, turn around the axis.

When crossings are removed, the weights of the arcs that are joined are added
(`Reidemeister.GaussCode.killWeight`), and the weights of the components that close up into
components without crossings are recorded (`Reidemeister.GaussCode.killLoopWeight`).

## Main definitions

* `Reidemeister.WeightedCode A`: a planar signed Gauss code with weights on its arcs and on its
  components without crossings.
* `Reidemeister.WeightedMove`: a change of gauge, a renaming of the crossings, the removal of a
  kink or of a bigon whose inner arcs have weight zero, or a triangle move at a triangle whose
  three sides have weight zero.
-/

namespace Reidemeister

variable {A : Type*} [AddCommGroup A]

namespace GaussCode

variable {C : Type*}

section Kill

variable [DecidableEq C]

/-- The weights on the code with the crossing `x` removed. -/
def killWeight (G : GaussCode C) (ω : C × Bool → A) (x : C) : C × Bool → A :=
  skipWeight (skipPoint G.nxt (x, false)) (skipWeight G.nxt ω (x, false)) (x, true)

/-- The weights of the components that close up when the crossing `x` is removed. -/
def killLoopWeight (G : GaussCode C) (ω : C × Bool → A) (x : C) : Multiset A :=
  (if G.nxt (x, false) = (x, false) then {ω (x, false)} else 0) +
    (if skipPoint G.nxt (x, false) (x, true) = (x, true) then
      {skipWeight G.nxt ω (x, false) (x, true)} else 0)

/-- Every component that closes up gets one weight. -/
theorem card_killLoopWeight (G : GaussCode C) (ω : C × Bool → A) (x : C) :
    G.loops + (G.killLoopWeight ω x).card = (G.kill x).loops := by
  unfold killLoopWeight kill
  split_ifs <;> simp [add_assoc]

/-- The weight of an arc of the code with the crossing `x` removed, as a sum of at most three
weights of arcs of the code. -/
theorem killWeight_apply (G : GaussCode C) (ω : C × Bool → A) (x : C) {p : C × Bool}
    (hp : p.1 ≠ x) :
    G.killWeight ω x p =
      if (G.nxt p).1 ≠ x then ω p
      else if (G.nxt (G.nxt p)).1 ≠ x then ω p + ω (G.nxt p)
      else ω p + ω (G.nxt p) + ω (G.nxt (G.nxt p)) := by
  have key : ∀ r : C × Bool, (r ≠ (x, false) ∧ r ≠ (x, true)) ↔ r.1 ≠ x := by
    rintro ⟨c, b⟩
    cases b <;> simp
  rw [killWeight, skipWeight_skipWeight_apply G.nxt ω (by simp)
    (fun h => hp (congrArg Prod.fst h)) (fun h => hp (congrArg Prod.fst h))]
  simp only [key]

end Kill

end GaussCode

/-- A planar signed Gauss code with weights on its arcs, each named by the passage at which it
starts, and on its components without crossings. -/
structure WeightedCode (A : Type*) where
  /-- The number of crossings. -/
  n : ℕ
  /-- The code. -/
  code : GaussCode (Fin n)
  /-- The code is planar. -/
  planar : code.Planar
  /-- The weight of the arc out of each passage. -/
  weight : Fin n × Bool → A
  /-- The weights of the components without crossings. -/
  loopWeight : Multiset A
  /-- Every component without crossings has one weight. -/
  card_loopWeight : loopWeight.card = code.loops

/-- One move of weighted codes.  In `kink` and `bigon` the first code is the second one with the
crossings removed.  In `gauge` the function `s` tells where the coherent direction of an arc
follows the strand. -/
inductive WeightedMove : WeightedCode A → WeightedCode A → Prop
  | gauge {n : ℕ} (G : GaussCode (Fin n)) (hG : G.Planar) (ω : Fin n × Bool → A)
      (L : Multiset A) (hL : L.card = G.loops) (φ : Fin n → A) (s : Fin n × Bool → Bool)
      (hnxt : ∀ q, s (G.nxt q) = !s q) (hflip : ∀ c b, s (c, !b) = !s (c, b)) :
      WeightedMove ⟨n, G, hG, ω, L, hL⟩
        ⟨n, G, hG, fun q => ω q +
          if s q then φ (G.nxt q).1 - φ q.1 else φ q.1 - φ (G.nxt q).1, L, hL⟩
  | relabel {n n' : ℕ} (G : GaussCode (Fin n)) (hG : G.Planar) (ω : Fin n × Bool → A)
      (L : Multiset A) (hL : L.card = G.loops) (e : Fin n ≃ Fin n') (hG' : (G.map e).Planar)
      (hL' : L.card = (G.map e).loops) :
      WeightedMove ⟨n, G, hG, ω, L, hL⟩
        ⟨n', G.map e, hG', fun q => ω (e.symm q.1, q.2), L, hL'⟩
  | kink {n₀ n : ℕ} (G₀ : GaussCode (Fin n₀)) (hG₀ : G₀.Planar) (G : GaussCode (Fin n))
      (hG : G.Planar) (ω : Fin n × Bool → A) (L : Multiset A) (hL : L.card = G.loops)
      (f : Fin n₀ → Fin n) (x : Fin n) (u : Bool) (hu : G.nxt (x, u) = (x, !u))
      (hz : ω (x, u) = 0) (hL₀ : (L + G.killLoopWeight ω x).card = G₀.loops)
      (h : G₀.Embeds (G.kill x) f) (hf : ∀ b, b = x ↔ ∀ c, f c ≠ b) :
      WeightedMove ⟨n₀, G₀, hG₀, fun q => G.killWeight ω x (f q.1, q.2),
          L + G.killLoopWeight ω x, hL₀⟩ ⟨n, G, hG, ω, L, hL⟩
  | bigon {n₀ n : ℕ} (G₀ : GaussCode (Fin n₀)) (hG₀ : G₀.Planar) (G : GaussCode (Fin n))
      (hG : G.Planar) (ω : Fin n × Bool → A) (L : Multiset A) (hL : L.card = G.loops)
      (f : Fin n₀ → Fin n) (x y : Fin n) (par : Bool) (hs : G.sgn x ≠ G.sgn y)
      (hu : G.nxt (x, true) = (y, true))
      (hl : if par then G.nxt (x, false) = (y, false) else G.nxt (y, false) = (x, false))
      (hzu : ω (x, true) = 0) (hzl : ω (if par then x else y, false) = 0)
      (hL₀ : (L + G.killLoopWeight ω y +
        (G.kill y).killLoopWeight (G.killWeight ω y) x).card = G₀.loops)
      (h : G₀.Embeds ((G.kill y).kill x) f) (hf : ∀ b, (b = x ∨ b = y) ↔ ∀ c, f c ≠ b) :
      WeightedMove
        ⟨n₀, G₀, hG₀, fun q => (G.kill y).killWeight (G.killWeight ω y) x (f q.1, q.2),
          L + G.killLoopWeight ω y + (G.kill y).killLoopWeight (G.killWeight ω y) x, hL₀⟩
        ⟨n, G, hG, ω, L, hL⟩
  | triangle {n : ℕ} (G : GaussCode (Fin n)) (hG : G.Planar) (ω : Fin n × Bool → A)
      (L : Multiset A) (hL : L.card = G.loops) (x y z : Fin n) (dT dM dB : Bool)
      (htri : G.IsTriangle x y z dT dM dB)
      (hz : ∀ q ∈ GaussCode.triangleStarts x y z dT dM dB, ω q = 0)
      (hG' : (G.triangleFlip x y z).Planar) :
      WeightedMove ⟨n, G, hG, ω, L, hL⟩
        ⟨n, G.triangleFlip x y z, hG', fun q => ω (GaussCode.triangleSwap x y z q), L, hL⟩

omit [AddCommGroup A] in
/-- Weighted codes with the same data are equal. -/
theorem WeightedCode.mk_congr {n : ℕ} {G G' : GaussCode (Fin n)} {hG : G.Planar}
    {hG' : G'.Planar} {ω ω' : Fin n × Bool → A} {L L' : Multiset A} {hL : L.card = G.loops}
    {hL' : L'.card = G'.loops} (h1 : G = G') (h2 : ω = ω') (h3 : L = L') :
    (⟨n, G, hG, ω, L, hL⟩ : WeightedCode A) = ⟨n, G', hG', ω', L', hL'⟩ := by
  subst h1 h2 h3
  rfl

end Reidemeister
