/-
The ends of two copies of the plug on the legs of turns where copies of fields are carried along.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopyLegEndsExist
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NonnegActions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.CarriedMonopoles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RestingTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillFamilies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StopCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedLift

/-!
# Copied ends on the legs of turns

Two turns about handles of the same kind lead through a leg where nothing moves near the lines, and
then through a leg where copies of one field are carried along. The ends that leave the first stop
with its static ends are carried along both legs, and they arrive at the last stop with the static
ends there.

## Main result

* `SeibergWitten.HeegaardPlug.holdsForTurns_hasCopyLegEnds`
-/

open Filter HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open FloerAnalysis MeasureTheory SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- **The ends of both copies on the legs `2` and `3` of turns**: those that leave the static ends
of the stop `2` are carried along to the static ends of the stop `4`. -/
theorem holdsForTurns_hasCopyLegEnds {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
    {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
    (hz : c.symm 0 = E.basepoint) (hF : IsThinning F) (ht : (F 0).HasTime)
    (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
    (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (hLT : L ≤ T) {a : ℝ}
    (haL : a < L) {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (l : Fin 2 → E.spinGenerators s × ℕ)
    (x : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (hxl : ∀ i j, P j (x i j) ∈ points (l i).1.1.1)
    (j : Fin 2 → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (hj : (j 0).isLeft = (j 1).isLeft)
    (n₀ : ℕ) :
    HoldsForTurns F w A P ν ε δ a x' m (fun i => (l i).1) x j
      fun {n _ _ _ _} σ _ N _ r _ _ _ K _ X _ lab =>
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      let v (i : Fin 2) (u : ℝ) : StopEnd E := (K i (u, 0), (l i).1.1, (l i).2)
      (∀ i, act (l i) ≤ a) → (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
        ∀ Q p, N.IsLegDisc m j K Q p → ∀ Z, N.IsStripSize σ Z →
        -- both legs in the disc
        ∀ {ψ : Fin 2 → ℝ → ℝ} {γ : Fin 2 → ℝ → ℂ} (hγ : ∀ k v, γ k v ∈ closedBall (0 : ℂ) 1),
        (∀ k, ContDiff ℝ ∞ (ψ k) ∧ (∀ t, ψ k t ∈ Icc 0 1) ∧ ψ k 0 = 0 ∧ ψ k 1 = 1 ∧
          ContDiff ℝ ∞ (γ k) ∧
            ∀ i t, (X i).frame ((![2, 3] k : ℝ) + ψ k t, 0) = (Q i).frame (γ k t)) →
        γ 0 1 = γ 1 0 → ∀ {t t' u₁ u₁' J C f},
        (Q 0).AreSignsOver (Q 1) (closedBall 0 1) Z.green t t' u₁ u₁' J C f →
        (∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField (-o), G.form = N.form ∧ G'.form = N.form ∧
          ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
            N.IsExchange σ Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (C z)) →
          N.HasCopyLegEnds Ω n₀ σ m r Z lab l X (fun t => (2 + ψ 0 t, 0)) (fun t => (3 + ψ 1 t, 0))
            (Q 0) (Q 1) (fun v => ⟨γ 0 v, hγ 0 v⟩) (fun v => ⟨γ 1 v, hγ 1 v⟩) t t' J C f
              (fun i => v i 2) fun i => v i 4 := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : Nonempty E.Surface := ⟨E.basepoint⟩
  refine (exists_holdsWithScale_isEndCurve_stops (x' := x') hE hD hz hF ht hcl hwind hv hw hA Ω hLT
    haL hm hm1 l x hxl j).elim fun k h1 => ?_
  refine (exists_holdsWithScale_isRestingLeg (s := s) hD hz hF hcl hv hwind hm hm1 hw hA Ω k).elim
    fun e₁ h2 => ?_
  refine (exists_holds_isMonopolePath_copies (s := s) hD hz hF hcl hv hwind hm hm1 hw hA).elim
    fun e₂ h3 => ?_
  refine ⟨1, one_pos, min e₁ e₂, lt_min h2.1 h3.1, fun ζ _ ε₁ hε₁ hf C _ _ _ _ => ?_⟩
  rw [lt_min_iff] at hε₁
  have h4 := holdsWithScale_hasCopyLegEnds hD hF hwind hA hw Ω hm hm1 (hxl 0) hj n₀ k h1.1
  have h5 (i : Fin 2) := (h3.2 ε₁ hε₁.2 hf (l i).1 (x i) (hxl i) (j i)).and
    (hA.holds_hasBentNecks hD hw ⟨(l i).1.1.2.2, (l i).1.1.2.1⟩
      (hA.mem_points_update (hxl i) (j i)))
  refine ((h1.2.and (.finite_forall fun i => h2.2 ε₁ hε₁.1 hf (l i).1 (x i) (hxl i) (j i))).and
    (h4.and (.finite_forall fun i => (h5 i).holdsWithScale))).mono ?_
  clear h1 h2 h3 h4 h5
  intro n d H μ B σ η N h G G₀ Q₀ hG hQ₀ _ hs Z₀ Z₁ K K' hK
  by_cases hl : ∀ i, (F n).action (l i).1.1.1 + (l i).2 ≤ a
  swap
  · exact .of_forall fun _ _ _ _ _ _ h => absurd h hl
  by_cases hmN : ∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]
  swap
  · exact .of_forall fun _ _ _ _ _ _ _ h => absurd h hmN
  have hqT (i) : ((l i).2 : ℝ) < T := by
    linarith [hl i, hF.action_nonneg hD hv (l i).1.1 n]
  -- the static ends of both stops
  have hc (u : ℝ) (hu : u ∈ Icc (1 : ℝ) 2 ∪ Icc 4 6) (i) := h.1.1.2 G G₀ Q₀ hG hQ₀ hs ζ Z₀ Z₁ K K'
    hK i (hl i) (K i (u, 0)) (.inr (.inr ⟨u, hu, rfl⟩))
  let e (u : ℝ) (hu : u ∈ Icc (1 : ℝ) 2 ∪ Icc 4 6) (i : Fin 2) : N.StripLabel Ω σ n₀ m :=
    ⟨((K i (u, 0), (l i).1.1, (l i).2), 0), by simp, k n σ, h.1.1.1, _, hc u hu i⟩
  have hu2 : (2 : ℝ) ∈ Icc (1 : ℝ) 2 ∪ Icc 4 6 := by norm_num
  have hu4 : (4 : ℝ) ∈ Icc (1 : ℝ) 2 ∪ Icc 4 6 := by norm_num
  choose hZ₀ hZ₁ Θ hΘ using hK
  choose B₀ B' hB using fun i => h.1.2 i G₀ (Z₀ i) (Z₁ i) Q₀ hG.frame_eq hG.isFieldPath hG.isFitting
    hQ₀ hs (hZ₀ i) (hZ₁ i) ζ (Θ i) (K i) (K' i) (hΘ i) _ (.inr (.inl rfl))
  have h4 := h.2.1 hmN (fun i => ⟨(h.2.2 i).2 _ (hZ₁ i), hΘ i⟩) (l := e 2 hu2) (e := e 4 hu4)
    (fun i => ⟨hc 2 hu2 i, hc 4 hu4 i, rfl, rfl, rfl, rfl, rfl, rfl⟩) ((hF.isFine_iff n).2 hf)
    (fun i => hB i (e 2 hu2 i) rfl (by simp [e]) (by simp [e]) rfl (hqT i) (hc 2 hu2 i))
    ((eventually_all.2 fun i => (h.2.2 i).1 G₀ (Z₀ i) (Z₁ i) Q₀ hG.frame_eq hG.isFieldPath
      hG.isFitting hQ₀ hs (hZ₀ i) (hZ₁ i) ζ (Θ i) (K i) (K' i) (hΘ i)).mono fun r h i =>
        @h i (l i).2 (hqT i))
  filter_upwards [h4] with r h4 D _ X X' hX _ _ _ _ Q p hQ Z hZ ψ γ hγ hψ hγ1 t t' u u' J C₁ f hf hJ
  refine h4 X (fun i => (hX i).1) _ l (fun i => ?_) Q p hQ Z hZ hγ (fun k => ?_) hγ1 hf hJ
  · ext z
    simp only [mem_iUnion, PlugField.gradedSet, mem_ofPred_eq]
    exact ⟨fun h => ⟨_, hl i, h, (neg_neg _).symm⟩, fun ⟨_, _, h, _⟩ => h⟩
  · obtain ⟨h5, h6, h7, h8, h9, h10⟩ := hψ k
    exact ⟨h5, h6, h7, h8, h9, fun i t => (h10 i t).symm.trans ((hX i).1.eq _).1⟩

end SeibergWitten.HeegaardPlug
