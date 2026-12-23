import Canon.Other.Proofs.Lemmas.Combinatorics.NoncrossingMatching
import Canon.Skein.TemperleyLieb.Diagram

/-!
# Matchings without crossings are Temperley–Lieb diagrams

`Canon.NoncrossingMatching.IsMatching n M` says that the function `M` joins the points
`0, …, 2 n - 1` in pairs without crossings. A Temperley–Lieb diagram with `n` points on each side
does the same after its boundary points are numbered in turn, up the left side and down the right
one. So a function is such a matching exactly when it is read off from a diagram, which it then
determines, and every diagram arises.

## Main results

* `Published3.Links.NoncrossingMatching.diagramEquiv`: diagrams are the matchings that fix all
  further numbers.
* `Published3.Links.NoncrossingMatching.isMatching_iff`: a matching is given by a diagram.
-/

open TemperleyLieb Canon.NoncrossingMatching

namespace Published3.Links.NoncrossingMatching

variable {n : ℕ}

/-- The places of the boundary points are the numbers below `2 n`. -/
theorem position_lt (x : Fin n ⊕ Fin n) : NDiagram.position n x < 2 * n := by
  rcases x with a | a <;> have := a.isLt <;> simp only [NDiagram.position, Sum.elim_inl,
    Sum.elim_inr] <;> omega

/-- Different boundary points have different places. -/
theorem position_injective (n : ℕ) : Function.Injective (NDiagram.position n) := by
  rintro (a | a) (b | b) h <;> have := a.isLt <;> have := b.isLt <;>
    simp only [NDiagram.position, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

/-- The boundary point at a place. -/
def pointAt {p : ℕ} (hp : p < 2 * n) : Fin n ⊕ Fin n :=
  if h : p < n then .inl ⟨p, h⟩ else .inr ⟨2 * n - 1 - p, by omega⟩

/-- The boundary point at a place is there. -/
theorem position_pointAt {p : ℕ} (hp : p < 2 * n) :
    NDiagram.position n (pointAt hp) = p := by
  unfold pointAt
  split_ifs <;> simp only [NDiagram.position, Sum.elim_inl, Sum.elim_inr]
  omega

/-- The diagram that a matching gives. -/
def toDiagram {M : ℕ → ℕ} (h : IsMatching n M) : NDiagram n :=
  have hM : ∀ x, M (NDiagram.position n x) < 2 * n := fun x => h.mem _ (position_lt x)
  { pair := fun x => pointAt (hM x)
    pair_pair := fun x => position_injective n (by
      rw [position_pointAt, position_pointAt, h.inv _ (position_lt x)])
    pair_ne := fun x e => h.ne _ (position_lt x) (by
      rw [← position_pointAt (hM x), e])
    noncrossing := fun x y h₁ h₂ => by
      rw [position_pointAt] at h₂
      rw [position_pointAt, position_pointAt]
      exact h.nested _ (position_lt x) _ (position_lt y) h₁ h₂ }

/-- The diagram of a matching joins the points at places that the matching joins. -/
theorem position_pair_toDiagram {M : ℕ → ℕ} (h : IsMatching n M) (x : Fin n ⊕ Fin n) :
    NDiagram.position n ((toDiagram h).pair x) = M (NDiagram.position n x) :=
  position_pointAt (h.mem _ (position_lt x))

/-- A function that joins the places as a diagram joins their points is a matching. -/
theorem isMatching_of_diagram {M : ℕ → ℕ} (d : NDiagram n)
    (h : ∀ x, NDiagram.position n (d.pair x) = M (NDiagram.position n x)) : IsMatching n M := by
  have hp : ∀ p < 2 * n, ∃ x, NDiagram.position n x = p := fun p hp => ⟨_, position_pointAt hp⟩
  refine ⟨fun p hp' => ?_, fun p hp' => ?_, fun p hp' e => ?_, fun p hp' q hq h₁ h₂ => ?_⟩ <;>
    obtain ⟨x, rfl⟩ := hp p hp'
  · exact h x ▸ position_lt _
  · rw [← h, ← h, d.pair_pair]
  · exact d.pair_ne x (position_injective n ((h x).trans e))
  · obtain ⟨y, rfl⟩ := hp q hq
    rw [← h] at h₂ ⊢
    rw [← h]
    exact d.noncrossing x y h₁ h₂

/-- **Matchings are diagrams.** A function joins the first `2 n` numbers in pairs without crossings
exactly when a Temperley–Lieb diagram with `n` points on each side joins its boundary points so,
numbered up the left side and down the right one; only one diagram does. -/
theorem isMatching_iff (M : ℕ → ℕ) : IsMatching n M ↔ ∃! d : NDiagram n,
    ∀ x, NDiagram.position n (d.pair x) = M (NDiagram.position n x) :=
  ⟨fun h => ⟨toDiagram h, position_pair_toDiagram h, fun _ hd => NDiagram.ext (funext fun x =>
    position_injective n ((hd x).trans (position_pair_toDiagram h x).symm))⟩,
    fun ⟨d, hd, _⟩ => isMatching_of_diagram d hd⟩

/-- The matching of a diagram, extended by the identity. -/
def ofDiagram (d : NDiagram n) (p : ℕ) : ℕ :=
  if hp : p < 2 * n then NDiagram.position n (d.pair (pointAt hp)) else p

/-- The matching of a diagram joins the places of the points that the diagram joins. -/
theorem ofDiagram_position (d : NDiagram n) (x : Fin n ⊕ Fin n) :
    NDiagram.position n (d.pair x) = ofDiagram d (NDiagram.position n x) := by
  rw [ofDiagram, dif_pos (position_lt x),
    position_injective n (position_pointAt (position_lt x))]

/-- Temperley–Lieb diagrams with `n` points on each side are the matchings without crossings of the
first `2 n` numbers, taken to fix the others. -/
def diagramEquiv (n : ℕ) :
    NDiagram n ≃ {M : ℕ → ℕ // IsMatching n M ∧ ∀ p, 2 * n ≤ p → M p = p} where
  toFun d := ⟨ofDiagram d, isMatching_of_diagram d (ofDiagram_position d),
    fun _ hp => dif_neg (not_lt.2 hp)⟩
  invFun M := toDiagram M.2.1
  left_inv d := NDiagram.ext (funext fun x => position_injective n
    ((position_pair_toDiagram _ x).trans (ofDiagram_position d x).symm))
  right_inv M := Subtype.ext (funext fun p => by
    show ofDiagram (toDiagram M.2.1) p = M.1 p
    unfold ofDiagram
    split_ifs with hp
    · rw [position_pair_toDiagram, position_pointAt]
    · exact (M.2.2 p (not_lt.1 hp)).symm)

end Published3.Links.NoncrossingMatching
