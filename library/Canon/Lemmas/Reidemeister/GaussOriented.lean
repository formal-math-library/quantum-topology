/-
Moves on signed Gauss codes as oriented Reidemeister moves on their diagrams.
-/
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Diagram.TriangleFlipRaw
import Canon.Lemmas.Reidemeister.GaussPD
import Canon.Lemmas.Reidemeister.GaussThread

/-!
# Gauss-code moves are oriented Reidemeister moves

The diagram of a planar signed Gauss code carries directions on its strands
(`Reidemeister.GaussCode.orientation`).  This file shows that the moves on signed Gauss codes of
`Canon.Lemmas.Reidemeister.GaussMoves` are oriented Reidemeister moves
(`Diagram.PD.IsOrientedMove`) between the diagrams with these directions, and names the oriented
form of each.

* `Reidemeister.GaussCode.isOrientedMove_of_kink`: removing a kink is a first move; the loop is
  passed counterclockwise exactly if the passage that enters it is the upper one at a negative
  crossing or the lower one at a positive crossing;
* `Reidemeister.GaussCode.isOrientedMove_of_bigon`,
  `Reidemeister.GaussCode.IsBigon.exists_isOrientedMove`: removing a bigon is a second move,
  parallel or antiparallel according to the order of the two passages of the lower strand;
* `Reidemeister.GaussCode.IsTriangle.planar_triangleFlip`,
  `Reidemeister.GaussCode.IsTriangle.isOrientedMove`: the triangle move keeps a code planar and is
  a third move, whose form is given by the signs of the three crossings;
* `Reidemeister.GaussCode.IsThreadedKink.orientedReidemeisterEquivalent`: a threaded kink is
  removed by oriented Reidemeister moves: if `G₀` is the code `G` with the threaded kink removed
  and with the two passages of every through strand exchanged, then the diagrams of `G₀` and `G`
  are related by one move of the first kind and one move of the third kind for every through
  strand;
* `Reidemeister.GaussCode.IsThreadedKink.reidemeisterEquivalent`: the same without directions.
-/

namespace Reidemeister

namespace GaussCode

open Diagram

variable {n : ℕ}

/-- **Removing a kink is an oriented first Reidemeister move.**  If the passage `(x, u)` of the
signed Gauss code `G` is followed by the other passage of `x`, and `G₀` is the code `G` with the
crossing `x` removed, then the diagram of `G` is the diagram of `G₀` with a curl added, the
directions being kept.  The strand is the over strand when it enters the loop exactly if `u` is
true, and the loop is passed counterclockwise exactly if `u` differs from the sign of `x`. -/
theorem isOrientedMove_of_kink {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar]
    {G : GaussCode (Fin n)} [G.Planar]
    {f : Fin n₀ → Fin n} {x : Fin n} {u : Bool} (hu : G.nxt (x, u) = (x, !u))
    (h : G₀.Embeds (G.kill x) f) (hf : ∀ b, b = x ↔ ∀ c, f c ≠ b) :
    PD.IsOrientedMove (.inl (u != G.sgn x, u)) ⟨G₀.toPD, G₀.orientation⟩
      ⟨G.toPD, G.orientation⟩ := by
  have hE : G.toPD.ErasesCarrying [x] G₀.toPD G.orientation.out G₀.orientation.out :=
    Embeds.erasesCarrying (cs := [x]) h (fun b => by rw [List.mem_singleton]; exact hf b)
  obtain ⟨i, h1, -, h3, h4⟩ := G.exists_curl_of_nxt hu
  refine ⟨(x, i), h1, h3, ?_, hE⟩
  have e : (if G.orientation.out (x, i) = true then ((x, i) : Fin n × ZMod 4)
      else G.toPD.rot (x, i)) = (x, if slotOut (G.sgn x) i = true then i else i + 1) := by
    change (if slotOut (G.sgn x) i = true then ((x, i) : Fin n × ZMod 4) else (x, i + 1)) = _
    split_ifs <;> rfl
  change G.toPD.isOver (if G.orientation.out (x, i) = true then ((x, i) : Fin n × ZMod 4)
      else G.toPD.rot (x, i)) = u
  rw [e, toPD_isOver]
  exact h4

/-- **Removing a bigon is an oriented second Reidemeister move.**  Let the upper strand of the
signed Gauss code `G` pass the crossing `x` and then the crossing `y`, of opposite signs, and let
the lower strand pass them in the same order (`par` true) or in the opposite order (`par` false),
with nothing in between.  If `G₀` is the code `G` with the two crossings removed, then the diagram
of `G` is the diagram of `G₀` with one strand pushed over another, the directions being kept: the
two strands run in the same direction along the new face exactly if `par` is true, and the
crossing that the upper strand meets first is `x`. -/
theorem isOrientedMove_of_bigon {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar]
    {G : GaussCode (Fin n)} [G.Planar]
    {f : Fin n₀ → Fin n} {x y : Fin n} {par : Bool} (hs : G.sgn x ≠ G.sgn y)
    (hu : G.nxt (x, true) = (y, true))
    (hl : if par then G.nxt (x, false) = (y, false) else G.nxt (y, false) = (x, false))
    (h : G₀.Embeds ((G.kill y).kill x) f) (hf : ∀ b, (b = x ∨ b = y) ↔ ∀ c, f c ≠ b) :
    PD.IsOrientedMove (.inr (.inl (par, G.sgn x))) ⟨G₀.toPD, G₀.orientation⟩
      ⟨G.toPD, G.orientation⟩ := by
  have hxy : x ≠ y := fun e => hs (by rw [e])
  obtain ⟨a, b, hab, h1, h2, ha, hb, hpar, hfirst⟩ := G.exists_bigon_face hs hu hl
  refine ⟨⟨a, b, ?_, h1, h2, ?_, ?_, hpar, ?_, Embeds.erasesCarrying_pair hxy h hf hab⟩,
    PD.sameGenus _ _⟩
  · rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      exact hxy
    · rw [e1, e2]
      exact Ne.symm hxy
  · rw [toPD_isOver]
    exact ha
  · rw [toPD_isOver]
    exact hb
  · change G.sgn x = true ↔ G.toPD.sign G.orientation (if G.dartOut a = true then a.1 else b.1) = 1
    rw [hfirst, sign_orientation]
    cases G.sgn x <;> simp

/-- Removing the two crossings of a bigon of a signed Gauss code is an oriented second
Reidemeister move on the diagrams, parallel or antiparallel; the crossing that the upper strand
meets first is the first crossing of the bigon. -/
theorem IsBigon.exists_isOrientedMove {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar]
    {G : GaussCode (Fin n)} [G.Planar]
    {f : Fin n₀ → Fin n} {x y : Fin n} (hb : G.IsBigon x y)
    (h : G₀.Embeds ((G.kill y).kill x) f) (hf : ∀ b, (b = x ∨ b = y) ↔ ∀ c, f c ≠ b) :
    ∃ par : Bool, PD.IsOrientedMove (.inr (.inl (par, G.sgn x))) ⟨G₀.toPD, G₀.orientation⟩
      ⟨G.toPD, G.orientation⟩ := by
  obtain ⟨par, hl⟩ := hb.exists_par
  exact ⟨par, isOrientedMove_of_bigon hb.2.1 hb.2.2.1 hl h hf⟩

/-- **The triangle move keeps a signed Gauss code planar.** -/
theorem IsTriangle.planar_triangleFlip {G : GaussCode (Fin n)} [G.Planar] {x y z : Fin n}
    {dT dM dB : Bool} (h : G.IsTriangle x y z dT dM dB) : (G.triangleFlip x y z).Planar := by
  obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, -, -, -, -, -, hflip⟩ := h.exists_face
  have he : ∀ d, G.toPD.trianglePerm a b c (G.toPD.edge ((G.toPD.trianglePerm a b c).symm d)) =
      (G.triangleFlip x y z).edge d := fun d => congrFun hflip d
  have key := G.isPlanar_toPD.flows_coboundaries_of_flip hab hbc hac h1 h2 h3
  simp only [he] at key
  exact ⟨Diagram.faceCount_eq_of_flows _ _ (G.triangleFlip x y z).edge_ne key⟩

/-- **The triangle move is an oriented third Reidemeister move.**  For a triangle of the signed
Gauss code `G` with crossings `x` (top and middle strands), `y` (top and bottom strands) and `z`
(middle and bottom strands), the diagram of the code after the triangle move is the diagram of `G`
with a strand moved across the triangle, the directions being kept; the form of the move is given
by the signs of `x`, `y` and `z`. -/
theorem IsTriangle.isOrientedMove {G : GaussCode (Fin n)} [G.Planar] {x y z : Fin n}
    {dT dM dB : Bool} [(G.triangleFlip x y z).Planar] (h : G.IsTriangle x y z dT dM dB) :
    PD.IsOrientedMove (.inr (.inr (G.sgn x, G.sgn y, G.sgn z))) ⟨G.toPD, G.orientation⟩
      ⟨(G.triangleFlip x y z).toPD, (G.triangleFlip x y z).orientation⟩ := by
  obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, ha, hc, hx, hy, hz, hflip⟩ := h.exists_face
  have key : ∀ w : Fin n, G.sgn w = true ↔ G.toPD.sign G.orientation w = 1 := by
    intro w
    rw [sign_orientation]
    cases G.sgn w <;> simp
  refine ⟨a, b, c, hab, hbc, hac, h1, h2, h3, ?_, ?_, ?_, ?_, ?_, rfl, Equiv.refl _,
    fun _ => 0, fun w i => ?_, fun w i => ?_, fun w i => ?_⟩
  · rw [toPD_isOver]
    exact ha
  · rw [toPD_isOver]
    exact hc
  · change G.sgn x = true ↔ G.toPD.sign G.orientation (if G.toPD.isOver b = true then a.1
      else c.1) = 1
    rw [toPD_isOver, hx]
    exact key x
  · change G.sgn y = true ↔ G.toPD.sign G.orientation (if G.toPD.isOver b = true then c.1
      else a.1) = 1
    rw [toPD_isOver, hy]
    exact key y
  · change G.sgn z = true ↔ G.toPD.sign G.orientation b.1 = 1
    rw [hz]
    exact key z
  · simp only [add_zero, Equiv.refl_apply, Prod.mk.eta]
    exact (congrFun hflip (w, i)).symm
  · rw [add_zero]
    exact (toPD_isOver (G.triangleFlip x y z) (w, i)).trans (toPD_isOver G (w, i)).symm
  · rw [add_zero]
    rfl

/-- **A threaded kink is removed by oriented Reidemeister moves.**  Let `X` be a threaded kink of
the signed Gauss code `G`, with through strands listed by `l`, and let `G₀` be, on the crossings
other than `X`, the code `G` with `X` removed and with the two passages of every through strand
exchanged.  Then the diagram of `G₀` is carried to the diagram of `G` by oriented Reidemeister
moves, the directions being kept: one move of the first kind, and one move of the third kind for
every through strand. -/
theorem IsThreadedKink.orientedReidemeisterEquivalent {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar]
    {G : GaussCode (Fin n)} [G.Planar] {f : Fin n₀ → Fin n} {X : Fin n} {b : Bool}
    {l : List ((Fin n × Bool) × (Fin n × Bool))} (hl : G.IsThreadedKink X b l)
    (h : G₀.Embeds ((G.kill X).conj (threadSwap l)) f) (hf : ∀ c, c = X ↔ ∀ c₀, f c₀ ≠ c) :
    PD.OrientedReidemeisterEquivalent Set.univ ⟨G₀.toPD, G₀.orientation⟩
      ⟨G.toPD, G.orientation⟩ := by
  induction l generalizing G with
  | nil =>
    have h' : G₀.Embeds (G.kill X) f := by
      have e : (G.kill X).conj (threadSwap []) = G.kill X := conj_one _
      rw [e] at h
      exact h
    exact PD.OrientedReidemeisterEquivalent.of_move (Set.mem_univ _)
      (Or.inl (isOrientedMove_of_kink hl.1 h' hf))
  | cons p l ih =>
    obtain ⟨x, y, z, dT, dM, dB, htri, hl', hkill⟩ := hl.step
    have h' : G₀.Embeds (((G.triangleFlip x y z).kill X).conj (threadSwap l)) f := by
      rw [hkill, conj_conj]
      exact h
    have := htri.planar_triangleFlip
    exact (ih hl' h').trans
      (PD.OrientedReidemeisterEquivalent.of_move (Set.mem_univ _) (Or.inr htri.isOrientedMove))

/-- **A threaded kink is removed by Reidemeister moves.**  Let `X` be a threaded kink of the signed
Gauss code `G`, with through strands listed by `l`, and let `G₀` be, on the crossings other than
`X`, the code `G` with `X` removed and with the two passages of every through strand exchanged.
Then the diagram of `G₀` is carried to the diagram of `G` by Reidemeister moves. -/
theorem IsThreadedKink.reidemeisterEquivalent {n₀ : ℕ} {G₀ : GaussCode (Fin n₀)} [G₀.Planar]
    {G : GaussCode (Fin n)} [G.Planar] {f : Fin n₀ → Fin n} {X : Fin n} {b : Bool}
    {l : List ((Fin n × Bool) × (Fin n × Bool))} (hl : G.IsThreadedKink X b l)
    (h : G₀.Embeds ((G.kill X).conj (threadSwap l)) f) (hf : ∀ c, c = X ↔ ∀ c₀, f c₀ ≠ c) :
    G₀.toPD.ReidemeisterEquivalent G.toPD :=
  (hl.orientedReidemeisterEquivalent h hf).reidemeisterEquivalent

end GaussCode

end Reidemeister
