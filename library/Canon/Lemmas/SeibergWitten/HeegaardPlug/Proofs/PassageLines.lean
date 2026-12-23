/-
Rigid solutions that pass a page outside a plug, for the generators of a Heegaard diagram.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PageExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PassagesOfLines

/-!
# Passage lines

For a generator of a Heegaard diagram and all fine fields there is a rigid solution that passes the
page of a point outside the plug. It leads from the monopole of the generator with one more point of
the short orbit to the one without this point. A component of its spinor turns once around the point
of the page, and the solutions between labels whose component vanishes there have the same ends. The
means of the curvature tell when these solutions pass the page.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_nonempty_passageLine`: the solutions exist.
-/

open EmbeddedContact EmbeddedContact.Ends Filter FloerAnalysis Manifold Metric MonopoleFloer
open FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField Topology
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Diagram

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hpos : ∀ y, (F 0).field y ≠ 0 → 0 < (F 0).density y)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) {a : ℝ} (haL : a < L) (hLT : L ≤ T)
  (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA haL hLT hx hx' hm hm1

/-- **Rigid solutions that pass a page** exist for all generators and all fine fields, and for all
large multiples of these fields the solutions between labels pass the same point only from a label
to the one with one point less. -/
theorem exists_holds_nonempty_passageLine : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → ContinuousLog.HasLogOn f K →
      ContinuousLog.HasLogOn f univ) → ∀ C : ℝ, 4 * (a + 2) * π < C →
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ᶠ r in atTop, ∀ D,
        (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r K
          D → let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        let B := Q.opposite.datum r
        ∀ x w₁ b η₁, B.IsClusterLabelling lab w₁ (π * r)⁻¹ b a η₁ (C * r) → 2 * η₁ ≤ 1 →
          (∃ t ∈ Icc (0 : ℝ) 1, w₁ t = r • (G x).field) → ∃ (p : Y) (ψ : ℍ[ℝ]),
          (∀ {l l' v}, B.IsLabelledFlow lab (fun _ => (r • (G x).field, 0)) (C * r) l l' v →
            l.degree ≤ l'.degree + 2 → B.component ψ (v 0) p = 0 →
              l.label = (l'.label.1, l'.label.2 + 1) ∧ l.degree = l'.degree + 2) ∧
          ∀ (ξ : Y → Fin 3 → ℝ) (k : ℕ), exactForm B.isLocalFrameOn ξ = r • (G x).field →
            (F n).action x.1.1 + (k + 1) ≤ a → Nonempty (B.PassageLine
              (A := fun x : E.spinGenerators s => (F n).action x.1.1) lab (C * r) p ψ ξ x k) := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have hT := hD.lt
  let I := E.spinGenerators s × {k : ℕ // ((k + 1 : ℕ) : ℝ) < T}
  have : Finite {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} :=
    ((finite_lt_nat ⌈T⌉₊).subset fun k hk => Nat.lt_ceil.2
      ((Nat.cast_lt.2 k.lt_succ_self).trans hk)).to_subtype
  obtain ⟨X⟩ := (F 0).nonempty_pageDisc hD.closedBall_subset hT
  choose U hU hline using fun x =>
    exists_holds_areLines_page hE hD hz hF ht hcl hwind hv hw hA hx' hm hm1 x X
  obtain ⟨ψ, V, hV, hpass⟩ := exists_holds_exists_passageLine hE hD hz hF ht hcl hshort hpos hwind
    hv hw hA haL hLT hx hx' hm hm1 X
  have hO : interior ((⋂ x, U x) ∩ V) ∈ 𝓝 ((0 : ℝ), X.point 0) :=
    interior_mem_nhds.2 (inter_mem (iInter_mem.2 hU) hV)
  obtain ⟨Z⟩ := X.nonempty_clocks hT hO
  choose κ ℓ C₁ K₁ hκ hℓ hline using fun x =>
    hline x Z (interior_subset.trans (inter_subset_left.trans (iInter_subset U x)))
  choose e he hpass using fun x => hpass Z isOpen_interior (mem_of_mem_nhds hO)
    (interior_subset.trans inter_subset_right) x (hκ x) (hℓ x) (C₁ x) (K₁ x)
  obtain ⟨ε₀, hεe, hε₀⟩ : ∃ ε₀ : ℝ, (∀ x, ε₀ ≤ e x) ∧ 0 < ε₀ :=
    ((eventually_all.2 fun x => (eventually_le_nhds (he x)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin).exists (f := 𝓝[>] 0)
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hK3 C hC => ?_⟩
  refine ((HoldsForFineFields.finite_forall fun x => hline x ε₁ hfine).and
    ((HoldsForFineFields.finite_forall fun x => hpass x ε₁ (hε₁.trans_le (hεe x)) hfine K hK hK1 hK2
      hK3 C hC).and (HoldsForFineFields.of_eventually (F := F) (w := w) (A := A) (P := P) (ν := ν)
        (ε := ε) (δ := δ) (Q := fun {n _ _ _ _} _ _ => (F n).HasMildZeros)
        (hv.mono fun n hn _ => hn.hasMildZeros)))).mono
          fun {n d H μ B} η N _ h G G₀ Q hG hQm hG₀ hs => ?_
  obtain ⟨hline, hpass, hmild⟩ := h
  choose v δ₁ η₁ R hδ₁ hη₁ hvm hvs hpage hends x₁ x₂ z hzl using
    fun i : I => hline i.1 G G₀ Q hG hQm hs i.2.1 i.2.2
  filter_upwards [eventually_all.2 fun x => (hpass x G G₀ Q hG hQm hG₀ hs).1,
    eventually_all.2 fun i : I => (hpass i.1 G G₀ Q hG hQm hG₀ hs).2 (v i) i.2.1 (δ₁ i) (η₁ i) (R i)
      i.2.2 (hδ₁ i) (hη₁ i) (hvm i) (hvs i) (hpage i) (hends i) _ _ _ (hzl i)] with r h1 h2 D hdeg
  intro lab B x w₁ b η₂ hcl hη₂ hw₁
  refine ⟨X.point 0, ψ, h1 x D hdeg, fun ξ k hξ hk => ?_⟩
  have hkT : ((k + 1 : ℕ) : ℝ) < T := by
    have h1 : 0 ≤ (F n).action x.1.1 := PlugField.action_nonneg hmild fun hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points ⟨x.1.2.2, x.1.2.1⟩ hp).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    push_cast
    linarith
  obtain ⟨S, -⟩ := h2 ⟨x, k, hkT⟩ D hdeg w₁ b η₂ hcl hη₂ hw₁ ξ hξ hk
  exact ⟨S⟩

end Diagram

end SeibergWitten.HeegaardPlug
