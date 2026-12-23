import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Knot.LinkingNumber.DiagramMatrix
import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.Lemmas.Knot.Cable.Projection
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance

/-!
# The coloured brackets of framed links

The cables of a diagram of a framed link are projections of its parallels, for a matching of the
components that carries the linking matrix; diagrams with equal brackets of matched cables have
equal brackets of every decorated cable.
-/

noncomputable section

open Set Filter LaurentPolynomial
open scoped Topology

namespace Canon.LinkDiagram

variable {D D' : LinkDiagram}

/-- The cables of a drawing on a link represent the parallels of every framed link isotopic to
it with its blackboard framing, the components matched through the drawing. -/
theorem Drawing.eventually_cable_represents {L : Link} (W : D.Drawing L) {F : SpatialFramedLink}
    {e : Fin L.numComponents ≃ Fin F.numComponents}
    (he : (L.blackboard W.generic.immersed).IsIsotopicVia F e) (j : Fin F.numComponents → ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ N, F.IsParallelLink j ε N →
      (D.cable (j ∘ W.componentEquiv.trans e)).Represents N := by
  filter_upwards [W.eventually_exists_visits (j ∘ W.componentEquiv.trans e),
    (L.blackboard W.generic.immersed).eventually_exists_isParallelLink (j ∘ e),
    he.eventually_parallel j] with ε hvis ⟨M, eM, hM⟩ hiso N hN
  let r : W.Parallels (j ∘ W.componentEquiv.trans e) ≃
      Σ i : Fin L.numComponents, Fin ((j ∘ e) i) :=
    Equiv.sigmaCongrRight fun i => finCongr (by
      show j (e (W.componentEquiv (W.componentEquiv.symm i))) = j (e i)
      rw [Equiv.apply_symm_apply])
  obtain ⟨V, -⟩ := hvis M (r.trans eM) fun p => hM (r p)
  exact ⟨M, (hiso M N ⟨eM, hM⟩ hN).symm, V.generic, V.strand, V.injective, V.mem_range,
    fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩

/-- A diagram of a framed link has its components matched with those of the link so that its
doubled linking matrix is twice that of the link and each cable represents the parallels. -/
theorem RepresentsFramed.exists_cable_represents {F : SpatialFramedLink}
    (h : D.RepresentsFramed F) :
    ∃ κ : D.Component ≃ Fin F.numComponents,
      (∀ x y, D.doubledLinkingMatrix x y = 2 * F.linkingMatrix (κ x) (κ y)) ∧
      ∀ j : Fin F.numComponents → ℕ,
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ N, F.IsParallelLink j ε N → (D.cable (j ∘ κ)).Represents N := by
  obtain ⟨L, hL, e, he⟩ := h
  obtain ⟨W⟩ := hL.nonempty_drawing
  exact ⟨W.componentEquiv.trans e, fun x y => (W.toVisits.doubledLinkingMatrix_eq
    W.componentEquiv W.componentEquiv_componentAt x y).trans
    (congrArg (2 * ·) (he.linkingMatrix_eq _ _).symm), W.eventually_cable_represents he⟩

/-- A sum over the crossings of a cable is a sum over the grids. -/
theorem sum_cable (D : LinkDiagram) (j : D.Component → ℕ)
    {f : Fin (D.cable j).numCrossings → ℤ}
    {g : ∀ c, Fin (j (D.componentAt (c, false))) × Fin (j (D.componentAt (c, true))) → ℤ}
    (h : ∀ c x, f (D.cableNumbering j ⟨c, x⟩) = g c x) : ∑ i, f i = ∑ c, ∑ x, g c x :=
  ((D.cableNumbering j).sum_comp f).symm.trans <|
    (Fintype.sum_sigma _).trans <| Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ =>
      h c x

/-- The sign of a crossing of a cable is that of the crossing whose grid it is in. -/
theorem sign_cable (D : LinkDiagram) (j : D.Component → ℕ) (g : D.CableCrossing j) :
    (D.cable j).sign (D.cableNumbering j g) = D.sign g.1 := by
  show (if D.isPositive ((D.cableNumbering j).symm (D.cableNumbering j g)).1 then
    (1 : ℤ) else -1) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Diagrams whose cables have, for a matching of the components, equal brackets have equal
decorated brackets. -/
theorem decoratedBracket_comp_eq {e : D.Component ≃ D'.Component}
    (h : ∀ j : D'.Component → ℕ,
      (D.cable (j ∘ e)).kauffmanBracket = (D'.cable j).kauffmanBracket)
    (P : D'.Component → Polynomial ℤ) :
    D.decoratedBracket (P ∘ e) = D'.decoratedBracket P := by
  classical
  refine Finset.sum_nbij' (· ∘ e.symm) (· ∘ e) (fun j hj => ?_) (fun j hj => ?_)
    (fun j _ => by funext i; simp) (fun j _ => by funext i; simp) fun j _ => ?_
  · simp only [Fintype.mem_piFinset] at hj ⊢
    exact fun i => by simpa using hj (e.symm i)
  · simp only [Fintype.mem_piFinset] at hj ⊢
    exact fun i => hj (e i)
  · rw [← h, show (j ∘ e.symm) ∘ e = j by funext i; simp]
    congr 2
    exact Fintype.prod_equiv e _ _ fun i => by simp

end Canon.LinkDiagram

end
