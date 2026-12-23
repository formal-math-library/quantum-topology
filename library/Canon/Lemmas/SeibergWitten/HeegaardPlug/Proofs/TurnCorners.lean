/-
The generators at the points of the ways of one turn about a handle.
-/
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OnlyGenerators
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FamilyClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnPaths

/-!
# The generators along the ways of a turn

In one turn about a handle the collars of one curve move once around. Along this way, and for large
multiples of the fields, there is one monopole near each generator of the diagram, up to gauge. It
is not degenerate, and its sign is the one that we see from the exact monopoles.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_turn_hasOnly`: the generators at each point of a turn.
* `SeibergWitten.HeegaardPlug.exists_holdsForTurns_hasOnly`: the corners of finitely many turns.
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer
open FurtherProofs.MonopoleKnot Set SymmetricProductSpace Topology
open FurtherProofs.InstantonKnot (BorderFunction)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T)
  {a : ℝ} (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx ha hm hm1

/-- **One generator near each generator of the diagram**, with a sign, at each point of the ways of
a turn. -/
theorem exists_forall_turn_hasOnly : ∃ ζ₀ > 0, ∃ ε₀ > 0, ∀ ζ ∈ Ioc 0 ζ₀, ∀ ε₁ < ε₀,
    (F 0).IsFine ε₁ → ∀ C : Set E.Surface, IsClosed C → Disjoint C (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint C (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f C → HasLogOn f univ) →
    ∀ (y : E.spinGenerators s) (x : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x j) ∈ SymmetricProductSpace.points y.1.1) → ∀ j,
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
      Q.direction = m → G₀.HasMildZeros → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      ∀ Z₀ Z₁ Θ K K', N.IsStill η x Z₀ → N.IsStill η (Function.update x j (x j + w)) Z₁ →
      N.IsTurnWay y.1.1 x j ζ G₀ Z₀ Z₁ Θ K K' → ∀ (W : ℝ × ℝ → ExactField (-o)) (p : ℝ × ℝ),
      W = K ∧ p.1 ∈ Icc 0 6 ∧ p.2 = 0 ∨ W = K' ∧ p = (7, 1) → ∀ᶠ r in atTop, ∀ D,
        (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r C
          D → ∀ X, IsFieldFamily m r W X → ∀ (O : OfficialLines), ∀ r₁ > 0, ∀ k : ℕ,
          (F n).action y.1.1 + k ≤ a →
          X.HasOnly ((F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1) (y, k)
            (O.signs r₁ (fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) a) p := by
  obtain hempty | hne := isEmpty_or_nonempty (E.spinGenerators s)
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ y => (hempty.false y).elim⟩
  obtain ⟨γ, η₀, C₀, hη₀, e₀, he₀, h⟩ := exists_holds_hasClusters (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx ha hm hm1
  obtain ⟨e₁, he₁, h1⟩ := exists_holds_exists_monopole_turn (s := s) hD hz hF hcl hv hwind hm hm1 hw
    hA
  refine ⟨η₀ / ((E.genus + 1 - 1 : ℕ) + 1), by positivity, min e₀ e₁, lt_min he₀ he₁,
    fun ζ hζ ε₁ hε₁ hfine C hC hC1 hC2 hC3 y x hxy j => ?_⟩
  have hζη : (E.genus + 1 - 1 : ℕ) * ζ < η₀ := by
    have h2 := hζ.2
    rw [le_div_iff₀ (by positivity)] at h2
    linarith [hζ.1]
  refine ((h ε₁ (hε₁.trans_le (min_le_left _ _)) hfine C hC hC1 hC2 hC3 ζ hζη).and
    (h1 ε₁ (hε₁.trans_le (min_le_right _ _)) hfine y x hxy j)).mono
      fun {n d H μ B} η N _ h G G₀ Q hG hQm hG₀ hs Z₀ Z₁ Θ K K' hZ₀ hZ₁ hK W p hp => ?_
  have hW : (F n).IsVariantFamily (A n) L ζ W := by
    rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hK.isVariantFamily, hK.isVariantFamily_straight]
  have h0 : 0 ≤ (F n).action y.1.1 := by
    obtain ⟨i, hi⟩ := hv.exists
    rw [hF.action_eq n, ← hF.action_eq i]
    refine PlugField.action_nonneg hi.hasMildZeros fun hp => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1
      (mem_circleSet_of_mem_points (b := E.lower) ⟨y.1.2.2, y.1.2.1⟩ hp).1
    exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
  obtain ⟨b, -, hb⟩ :=
    IsMildPath.exists_continuous_isZeroEnergy (K := W) (fun hγ => hW.isMildPath hγ) hm hm1
  filter_upwards [h.1 G G₀ Q hG hQm hG₀ hs hW (isCompact_singleton (x := p)) fun q _ => hb q,
    h.2 G₀ Z₀ Z₁ Q hG.frame_eq hG.isFieldPath hG.isFitting hQm hs hZ₀ hZ₁ ζ Θ K K' hK W p hp]
    with r h1 h2 D hdeg X hX O r₁ hr₁ k hk
  have hP := h1 D hdeg X hX.direction_eq fun q _ => hX.eq q
  obtain ⟨z, hz, hzn, hu⟩ := h2 k (by linarith) X hX
  refine PlugField.hasOnly hP (mem_singleton p) (j := y) hk hz hzn hu fun {q} hq => ?_
  refine ((hP.isClusterLabelling (mem_singleton p)).eventually_exists_hasSign ⟨le_rfl, zero_le_one⟩
    hq.1 hzn (m := ⟨(y, k), -D (y.1.1, k) (z.1, (√r)⁻¹ • z.2)⟩) ⟨hk, hz, (neg_neg _).symm⟩ hk
    (fun {z' l} hz' hl hly => ?_) (O.isLimitLine _) (O.isPathSign _) hr₁).mono
      fun i hi Z hZ g hg => (hi Z hZ g hg).imp fun μ hμ => ⟨_, rfl, hμ⟩
  obtain ⟨l, i⟩ := l
  obtain rfl : l = (y, k) := hly
  obtain ⟨g, hg, rfl⟩ := hu z' hl.2.1 hz'
  exact ⟨_, inv_mem_gaugeGroup hg, gaugeField_inv_gaugeField (X.datum p).field_ne_zero hg z⟩

/-- **One generator near each generator of the diagram**, with a sign, at the corners of the ways of
finitely many turns. -/
theorem exists_holdsForTurns_hasOnly {I : Type*} [Finite I] (y : I → E.spinGenerators s)
    (x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (hxy : ∀ i j, P j (x i j) ∈ SymmetricProductSpace.points (y i).1.1)
    (j : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) :
    HoldsForTurns F w A P ν ε δ a x' m y x j fun {n _ _ _ _} _ _ _ _ _ _ _ _ _ _ X X' lab =>
      ∀ i, ∀ (O : OfficialLines), ∀ r₁ > 0, ∀ k : ℕ, (F n).action (y i).1.1 + k ≤ a →
        let σ := O.signs r₁ (fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) a
        (∀ u : Fin 7, (X i).HasOnly lab (y i, k) σ (u, 0)) ∧
          (X' i).HasOnly lab (y i, k) σ (7, 1) := by
  refine HoldsForTurns.of_forall (Ψ := fun i {n _ _ _ _} _ _ _ _ _ _ _ _ _ _ X X' lab =>
    ∀ (O : OfficialLines), ∀ r₁ > 0, ∀ k : ℕ, (F n).action (y i).1.1 + k ≤ a →
      let σ := O.signs r₁ (fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) a
      (∀ u : Fin 7, X.HasOnly lab (y i, k) σ (u, 0)) ∧ X'.HasOnly lab (y i, k) σ (7, 1)) fun i => ?_
  obtain ⟨ζ₀, hζ₀, ε₀, hε₀, h⟩ := exists_forall_turn_hasOnly (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx ha hm hm1
  refine ⟨ζ₀, hζ₀, ε₀, hε₀, fun ζ hζ ε₁ hε₁ hfine C hC hC1 hC2 hC3 =>
    (h ζ hζ ε₁ hε₁ hfine C hC hC1 hC2 hC3 (y i) (x i) (hxy i) (j i)).holdsWithScale.mono ?_⟩
  intro n d H μ B _ η N h G G₀ Q hG hQm hG₀ hs Z₀ Z₁ K K' hK
  obtain ⟨hZ₀, hZ₁, Θ, hK⟩ := hK ()
  have h1 := h G G₀ Q hG hQm hG₀ hs _ _ Θ _ _ hZ₀ hZ₁ hK
  have h6 (u : Fin 7) : (u : ℝ) ≤ 6 := mod_cast u.is_le
  filter_upwards [eventually_all.2 fun u : Fin 7 =>
    h1 (K ()) (u, 0) (.inl ⟨rfl, ⟨by simp, h6 u⟩, rfl⟩), h1 (K' ()) (7, 1) (.inr ⟨rfl, rfl⟩)]
    with r h2 h3 D hD X X' hX O r₁ hr₁ k hk
  exact ⟨fun u => h2 u D hD _ (hX ()).1 O r₁ hr₁ k hk, h3 D hD _ (hX ()).2 O r₁ hr₁ k hk⟩

end SeibergWitten.HeegaardPlug
