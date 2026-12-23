/-
Two triangulated stars of arcs in a disc with holes on the axis.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.PathSpine

/-!
# Stars of paths in a disc with holes on the axis

Two triangulations of a space with a planar model have stars of paths of edges from the mark `1`
with the same ends and labels, and isotopies fixed on the circles carry both stars into the closed
lower half.  Then one isotopy fixed on the circles carries the first star onto the second, edge
by edge and point by point.

## Main results

* `IsHoledDisc.exists_isotopy_lower_fans`: fans carried into the lower half.
* `IsHoledDisc.exists_isotopy_spine`: stars of paths.
-/

open Set Function AbstractSimplicialComplex
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {k : ℕ} {c r : Fin k → ℝ} {κ : X → ℂ}
  {N : ℕ} {o : X} {x : Fin N → X} {a : Fin N → ℝ}

/-- **Two fans carried into the lower half** by isotopies fixed on the circles are isotopic. -/
theorem IsHoledDisc.exists_isotopy_lower_fans (h : IsHoledDisc κ c r) (ho : κ o = 1)
    (ha : ∀ i, κ (x i) = a i) (hax : ∀ i, x i ∈ rimPoints κ c r) (hxo : ∀ i, x i ≠ o)
    (hxi : Injective x) {α β : Fin N → ℝ → X} {P Q : I → X → X}
    (hP : IsIsotopyFixing (rimPoints κ c r) P) (hQ : IsIsotopyFixing (rimPoints κ c r) Q)
    (hα : ∀ i, IsLowerArc κ c r o (x i) (P 1 ∘ α i))
    (hβ : ∀ i, IsLowerArc κ c r o (x i) (Q 1 ∘ β i))
    (hα' : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t)
    (hβ' : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β i s ≠ β j t) :
    ∃ G, IsIsotopyFixing (rimPoints κ c r) G ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, G 1 (α i s) = β i s := by
  have : T2Space X := (h.continuous.isClosedEmbedding h.injective).isEmbedding.t2Space
  obtain ⟨G, hG, hG1⟩ := h.exists_isotopy_fan ho ha hax hxo hxi hα hβ
    (fun i j hij s hs t ht e => hα' i j hij s hs t ht ((hP.bijective 1).1 e))
    fun i j hij s hs t ht e => hβ' i j hij s hs t ht ((hQ.bijective 1).1 e)
  obtain ⟨R, hR, hRQ⟩ := hQ.exists_inv
  refine ⟨fun t => R t ∘ (G t ∘ P t), hR.comp (hG.comp hP), fun i s hs => ?_⟩
  show R 1 (G 1 ((P 1 ∘ α i) s)) = β i s
  rw [hG1 i s hs]
  exact hRQ 1 _

variable {V : Type*} [DecidableEq V] {n n₂ : ℕ} {L : AbstractSimplicialComplex (Fin n)}
  {L₂ : AbstractSimplicialComplex (Fin n₂)} {m : Fin N → ℕ}

/-- **Two stars of paths with the same labels.**  Every edge with labels in `E` lies on a path or
is a fixed edge of the circles; then an isotopy fixed on the circles carries the points of these
edges in the first triangulation to those in the second. -/
theorem IsHoledDisc.exists_isotopy_spine (h : IsHoledDisc κ c r) (hL : L.stdRealization ≃ₜ X)
    (hL₂ : L₂.stdRealization ≃ₜ X) {ρ : Fin n → V} {ρ₂ : Fin n₂ → V} (hρ : Injective ρ)
    (hρ₂ : Injective ρ₂) (ho : κ o = 1) (ha : ∀ i, κ (x i) = a i)
    (hax : ∀ i, x i ∈ rimPoints κ c r) (hxo : ∀ i, x i ≠ o) (hxi : Injective x)
    {v : ∀ i, Fin (m i + 1) → Fin n} {v₂ : ∀ i, Fin (m i + 1) → Fin n₂} {α β : Fin N → ℝ → X}
    (hαv : ∀ i, IsPathCurve hL (v i) (α i)) (hβv : ∀ i, IsPathCurve hL₂ (v₂ i) (β i))
    (hlab : ∀ i l, ρ (v i l) = ρ₂ (v₂ i l)) {P Q : I → X → X}
    (hP : IsIsotopyFixing (rimPoints κ c r) P) (hQ : IsIsotopyFixing (rimPoints κ c r) Q)
    (hα : ∀ i, IsLowerArc κ c r o (x i) (P 1 ∘ α i))
    (hβ : ∀ i, IsLowerArc κ c r o (x i) (Q 1 ∘ β i))
    (hα' : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t)
    (hβ' : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β i s ≠ β j t)
    {E : Set (Finset V)}
    (hE : ∀ i j i' j', ρ i = ρ₂ i' → ρ j = ρ₂ j' → ({ρ i, ρ j} : Finset V) ∈ E →
      (∃ l, ∃ e : Fin (m l), ρ i = ρ (v l e.castSucc) ∧ ρ j = ρ (v l e.succ) ∨
        ρ i = ρ (v l e.succ) ∧ ρ j = ρ (v l e.castSucc)) ∨
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![i, j] z : Fin n → ℝ) ∈ L.stdRealization)
        (hz' : (stdSimplex.map ![i', j'] z : Fin n₂ → ℝ) ∈ L₂.stdRealization),
        hL ⟨_, hz⟩ = hL₂ ⟨_, hz'⟩ ∧ hL ⟨_, hz⟩ ∈ rimPoints κ c r) :
    ∃ G, IsIsotopyFixing (rimPoints κ c r) G ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, G 1 (α i s) = β i s) ∧
      ∀ i j i' j', ρ i = ρ₂ i' → ρ j = ρ₂ j' → ({ρ i, ρ j} : Finset V) ∈ E →
        ∀ (z : stdSimplex ℝ (Fin 2))
          (hz : (stdSimplex.map ![i, j] z : Fin n → ℝ) ∈ L.stdRealization)
          (hz' : (stdSimplex.map ![i', j'] z : Fin n₂ → ℝ) ∈ L₂.stdRealization),
          G 1 (hL ⟨_, hz⟩) = hL₂ ⟨_, hz'⟩ := by
  obtain ⟨G, hG, hG1⟩ := h.exists_isotopy_lower_fans ho ha hax hxo hxi hP hQ hα hβ hα' hβ'
  refine ⟨G, hG, hG1, fun i j i' j' hi hj he z hz hz' => ?_⟩
  rcases hE i j i' j' hi hj he with ⟨l, hl⟩ | hfix
  · exact (hαv l).apply_edge_eq (hβv l) (hG1 l) hρ hρ₂ (hlab l) hi hj hl z hz hz'
  · obtain ⟨e, hmem⟩ := hfix z hz hz'
    rw [hG.fixed 1 _ hmem, e]

end ShortProofs.TuraevViroExtended
