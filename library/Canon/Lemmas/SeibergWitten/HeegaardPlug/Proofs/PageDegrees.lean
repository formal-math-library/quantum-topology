/-
One more page outside the plug changes the degrees by two, for all fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RigidPages

/-!
# Degrees along a page of a generic diagram

For all fine fields of a generic Heegaard diagram there are monopoles near each generator with `k`
and with `k + 1` points of the short orbit that have the same phases, and their degrees differ by
two.

## Main result

* `SeibergWitten.HeegaardPlug.holds_exists_isReference_still`
-/

open Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}

/-- **One more page** changes the degrees of the monopoles near a generator by two, for all fine
fields. -/
theorem holds_exists_isReference_still (hE : IsGenericDiagram E)
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
    {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody) (ht : (F 0).HasTime)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {w : ℝ} (hw : 0 < w) {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) {ε₁ : ℝ} (hε₁ : (F 0).IsFine ε₁) {Z : Set E.Surface}
    (hZ : IsCompact Z) (hZ1 : Disjoint Z (c.symm '' closedBall 0 1))
    (hZ2 : ∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
      Disjoint Z (chartDisc p ε₁)) (x : E.spinGenerators s)
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ points x.1.1) :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ (G G₀ : ExactField (-o)) Q (v : E.spinGenerators s → Y → Fin 3 → ℝ), N.IsStill η x' G →
        v x = G.field → G₀.frame = N.frame → IsFieldPath Q G₀ → N.IsFitting Q.direction →
        Q.direction = m → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ᶠ r in atTop,
          ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) < T → ∃ z₀ z₁ i,
            (F n).IsReference Q (fun x => x.1.1) v ε₁ r (x.1.1, k) z₀ i ∧
              (F n).IsReference Q (fun x => x.1.1) v ε₁ r (x.1.1, k + 1) z₁ (i - 2) ∧
                (F n).phaseClass m Z z₀ z₁ = 1 := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hT := hD.lt
  have hx : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨X⟩ := (F 0).nonempty_pageDisc hD.closedBall_subset hT
  obtain ⟨O, hO, h⟩ :=
    exists_holds_exists_isPage hE hD hz hF hcl ht hv hwind hm hm1 hw hA hx' X one_pos
  obtain ⟨Z'⟩ := X.nonempty_clocks hT hO
  obtain ⟨δ₁, η₁, κ, ℓ, C, K, -, -, hκ, hℓ, h⟩ := h Z'
  refine (h.and ((hA.holds_exists_page_eq hF hD hw hx hx').and (.of_eventually
    (Q := fun {n _ _ _ _} _ _ => Disjoint (A n) (F n).middle ∧ (F n).IsThin)
      (((hA.eventually_disjoint_middle hF hT).and (hF.eventually_isThin hT)).mono
        fun n hn _ => hn)))).mono fun {n d H μ B} η N _ h G G₀ Q v hG hvG hG₀ hQ hfit hQm hs => ?_
  obtain ⟨h, ⟨hd, hμ, hB, hε, hFA, hH, -⟩, hAF, hFt⟩ := h
  have h := h G G₀ Q hG hG₀ hQ hfit hQm hs
  refine (eventually_all_finite ((finite_lt_nat ⌈T⌉₊).subset fun k hk => Nat.lt_ceil.2
    (lt_trans (by simp) hk))).2 fun k hk => ?_
  obtain ⟨R, hR, -, h⟩ := h k hk
  obtain ⟨x₁, x₂, z, h⟩ := h ε₁ ((hF.isFine_iff n).2 hε₁)
  rw [← hQm]
  exact h.eventually_exists_isReference (gen := fun x : E.spinGenerators s => x.1.1)
    (fun j s t _ => by simp [hR.curve_eq, AlignedField.guide, edgeGuide, edgeCurve])
    (N.contMDiff_vector_comp hm) (N.vector_ne_zero hm1) hD (hA.isClosed n) hAF hFA hκ hℓ hμ hd hε hB
    hH hFt ((hF.isFine_iff n).2 hε₁) (hQm ▸ hm1) hQ hG₀
    ((ExactField.direction_eq hm1).trans hQm.symm) hZ hZ1 hZ2
    (fun x => ⟨x.1.2.2, x.1.2.1⟩) hk hvG

end SeibergWitten.HeegaardPlug
