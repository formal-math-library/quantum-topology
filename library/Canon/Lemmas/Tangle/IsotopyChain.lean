/-
Reidemeister's theorem for tangles in one box: from an isotopy to a chain of diagrams.
-/
import Canon.Lemmas.Tangle.DiagramChain
import Canon.Lemmas.Tangle.EventChain
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.CollaredFamily
import Canon.Lemmas.Tangle.GenericFamily
import Canon.Lemmas.Tangle.HybridIsotopy
import Canon.Lemmas.Tangle.EventCurl
import Canon.Lemmas.Tangle.EventBigon
import Canon.Lemmas.Tangle.EventTriangle

/-!
# From an isotopy of tangles to a chain of diagrams

The hard direction of Reidemeister's theorem for plane diagrams of tangles, for two tangles in one
box.  An isotopy with fixed end points between two `(m, n)`-tangles in generic position is first
made vertical near the two faces of the box and then put in general position: the projections of
its members are generic except at finitely many times, at each of which exactly one nondegenerate
cusp, tangency or triple point occurs.  Between exceptional times the diagrams are isotopic, and
an exceptional time is passed by one Reidemeister move followed by an isotopy of diagrams.

## Main result

* `TangleB.eqvGen_of_fixedEndIsotopic`: two `(m, n)`-tangles in generic position that are isotopic
  with fixed end points are connected by a chain of plane diagrams of `(m, n)`-tangles in which
  consecutive diagrams differ by an isotopy of plane diagrams or a Reidemeister move.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

/-- Two `(m, n)`-tangles in generic position that are isotopic with fixed end points have plane
diagrams connected by a chain of plane diagrams of `(m, n)`-tangles in which any two consecutive
diagrams differ by an isotopy of plane diagrams, the insertion or removal of a curl of either
twist, a tangency move or a triple point move. -/
theorem eqvGen_of_fixedEndIsotopic {m n c : ℕ} {T T' : TangleB (n + m) c}
    (hT : T.IsEvenTangle m n) (hT' : T'.IsEvenTangle m n)
    (hg : T.HasGenericProjection) (hg' : T'.HasGenericProjection)
    (hiso : T.FixedEndIsotopic T') :
    Relation.EqvGen
      (fun D D' : TangleB (n + m) c =>
        (D.IsEvenTangle m n ∧ D.HasGenericProjection) ∧
        (D'.IsEvenTangle m n ∧ D'.HasGenericProjection) ∧
        (D.DiagramIsotopic D' ∨ D.IsCurlMove false D' ∨ D.IsCurlMove true D' ∨
          D.IsTangencyMove D' ∨ D.IsTriplePointMove D'))
      T T' := by
  obtain ⟨F₀, hF₀, hE₀, hr0, hr1⟩ := hiso
  -- the two ends of the isotopy are even tangles in generic position
  have he0 : (F₀ 0).IsEvenTangle m n := hr0.isEvenTangle hT
  have hg0 : (F₀ 0).HasGenericProjection := hr0.hasGenericProjection hg
  have he1 : (F₀ 1).IsEvenTangle m n := hr1.symm.isEvenTangle hT'
  have hg1 : (F₀ 1).HasGenericProjection := hr1.symm.hasGenericProjection hg'
  -- vertical collars
  obtain ⟨G₁, hG₁, hE₁, hG₁0, hG₁1, η, ζ, hcol₁⟩ :=
    exists_isCollared_family hF₀ hE₀ he0.2.2 he1.2.2
  -- general position
  obtain ⟨G, hG, hE, hG0, hG1, ⟨η', ζ', hcol⟩, S, hS, hgen, hevt⟩ :=
    exists_generic_family hG₁ hE₁ hcol₁ (fun u hu => (hG₁0 u hu).trans (hG₁0 0 le_rfl).symm)
      (fun u hu => (hG₁1 u hu).trans (hG₁1 1 le_rfl).symm) (by rw [hG₁0 0 le_rfl]; exact hg0)
      (by rw [hG₁1 1 le_rfl]; exact hg1)
  have hG0' : G 0 = F₀ 0 := hG0.trans (hG₁0 0 le_rfl)
  have hG1' : G 1 = F₀ 1 := hG1.trans (hG₁1 1 le_rfl)
  have hev : ∀ u, (G u).IsEvenTangle m n := hcol.isEvenTangle hG hE (hG0' ▸ he0)
  have hζ' : 0 < ζ' := hcol.2.2.1
  -- the chain along the family
  have hchain : Relation.ReflTransGen
      (fun D D' : TangleB (n + m) c => D'.IsEvenTangle m n ∧
        (D.DiagramIsotopic D' ∨ D.IsCurlMove false D' ∨ D.IsCurlMove true D' ∨
          D.IsTangencyMove D' ∨ D.IsTriplePointMove D')) (G 0) (G 1) := by
    refine reflTransGen_of_events hG hE hev (fun D D' hD' h => ⟨hD', Or.inl h⟩) hS hgen
      fun e he => ?_
    obtain ⟨x, hx⟩ := hevt e he
    have hstrip := hx.mem_strip hcol
    have hx2 : ζ' ≤ x.2 ∧ x.2 ≤ 1 - ζ' := by
      have h1 := (hev e).1
      rw [h1] at hstrip
      exact hstrip.2
    have hP3 : ∀ ρ > 0, ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ y ∈ Metric.ball x ρ, χ y = 1) →
        ∀ᶠ p : ℝ × ℝ in 𝓝 (e, e), (G p.2).HasGenericProjection →
          ∃ H : TangleB (n + m) c, IsHybrid G e χ p H ∧ H.HasGenericProjection ∧
            H.DiagramIsotopic (G p.2) :=
      fun ρ hρ χ hχ hχ1 => eventually_exists_isHybrid hG hE hρ hχ hχ1 hx.1
    rcases hx.2 with ⟨k, t₀, hcusp, rfl⟩ | ⟨k₁, t₁, k₂, t₂, htan, rfl⟩ | ⟨k, t, htri, rfl⟩
    · obtain ⟨δ, hδ, h⟩ := exists_chain_through_event (m := m) (n := n) hE hev
        (M := fun D D' => ∃ pos : Bool, D.IsCurlMove pos D') hζ' hx2 hP3
        (hcusp.exists_isCurlMove hG hstrip.1)
      refine ⟨δ, hδ, fun s t hs hse het ht hgs hgt => ?_⟩
      refine Relation.ReflTransGen.mono (fun D D' hDD' => ⟨hDD'.1, ?_⟩) _ _
        (h s t hs hse het ht hgs hgt)
      rcases hDD'.2 with h1 | ⟨pos, h1⟩
      · exact Or.inl h1
      · cases pos
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
    · obtain ⟨δ, hδ, h⟩ := exists_chain_through_event (m := m) (n := n) hE hev
        (M := fun D D' => D.IsTangencyMove D') hζ' hx2 hP3
        (htan.exists_isTangencyMove hG hE hx.1 hstrip.1)
      refine ⟨δ, hδ, fun s t hs hse het ht hgs hgt => ?_⟩
      refine Relation.ReflTransGen.mono (fun D D' hDD' => ⟨hDD'.1, ?_⟩) _ _
        (h s t hs hse het ht hgs hgt)
      rcases hDD'.2 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · obtain ⟨δ, hδ, h⟩ := exists_chain_through_event (m := m) (n := n) hE hev
        (M := fun D D' => D.IsTriplePointMove D') hζ' hx2 hP3
        (htri.exists_isTriplePointMove hG hE hx.1 hstrip.1)
      refine ⟨δ, hδ, fun s t hs hse het ht hgs hgt => ?_⟩
      refine Relation.ReflTransGen.mono (fun D D' hDD' => ⟨hDD'.1, ?_⟩) _ _
        (h s t hs hse het ht hgs hgt)
      rcases hDD'.2 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
  -- the first and the last step: the ends of the family have the images of `T` and `T'`
  have hfirst : T.DiagramIsotopic (G 0) := by
    rw [hG0']
    exact ⟨hr0.width_eq, hr0.height_eq, fun _ => F₀ 0, isSmoothFamily_const _,
      hasFixedEnds_const _, fun _ => hg0, hr0.width_eq.symm, hr0.height_eq.symm,
      hr0.carrier_eq.symm, rfl⟩
  have hlast : (G 1).DiagramIsotopic T' := by
    rw [hG1']
    exact ⟨hr1.width_eq, hr1.height_eq, fun _ => F₀ 1, isSmoothFamily_const _,
      hasFixedEnds_const _, fun _ => hg1, rfl, rfl, rfl, hr1.carrier_eq⟩
  exact (eqvGen_of_reflTransGen hT hg
    ((Relation.ReflTransGen.head ⟨hev 0, Or.inl hfirst⟩ hchain).tail ⟨hT', Or.inl hlast⟩)).1

end TangleB
