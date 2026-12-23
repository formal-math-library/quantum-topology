/-
The entries of the resting parts of a turn about a handle.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FamilyLegs
import Canon.Lemmas.MonopoleFloer.Lines.SignedLegs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnPaths

/-!
# The resting parts of a turn

A turn about a handle is a closed way of fields with seven parts. In five of them no line slides,
and the monopole near a generator moves continuously. There the entries of normal maps are products
of signs at the ends.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holdsForTurns_isMonopolePath`: the monopoles.
* `SeibergWitten.HeegaardPlug.exists_holdsForTurns_hasLegEntry`: **the entries**.
-/

open Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ} {P : DataPath Y V}

/-- **Data in clusters** have such entries along all ways. -/
theorem HasClusters.hasLegEntry {C : Set V} {κ γ η E i : ℝ} {b : V → ℝ}
    (h : P.HasClusters C lab a κ b γ η E i) {l : Λ} (hl : A l ≤ a) {τ : ℝ → V}
    (hτ : ContDiff ℝ ∞ τ) (hC : MapsTo τ (Icc 0 1) C) (O : OfficialLines) :
    P.HasLegEntry C i lab a l O τ := by
  intro z x r u m n T τ₀ τ₁ hz hx hr hu hT hτ₀ hτ₁
  obtain ⟨r₁, hr₁, h1⟩ := h.exists_hasEntry_of_leg hl hτ hC (z := z) (fun p hp => by
    obtain ⟨h2, h3, h4⟩ := hz.1 p hp
    refine ⟨h3, (mem_iUnion.1 h2).imp' (⟨l, ·⟩) fun d hd => ⟨hd, rfl⟩, fun y hy m hm hml => ?_⟩
    exact h4 y (mem_iUnion.2 ⟨m.degree, hml ▸ hm⟩) hy) hz.2 hx hr hu hT (O.isLimitLine _)
      (O.isPathSign _) hτ₀ (O.isLimitLine _) (O.isPathSign _) hτ₁
  refine ⟨r₁, hr₁, h1 _ ?_ ?_⟩
  · rintro X g μ ⟨v, hv, h2⟩
    obtain rfl : v = P.form (τ 0) := congrArg Prod.fst (congrFun hv 0).symm
    exact h2
  · rintro X g μ ⟨v, hv, h2⟩
    obtain rfl : v = P.form (τ 1) := congrArg Prod.fst (congrFun hv 0).symm
    exact h2

end FurtherProofs.MonopoleKnot.DataPath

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
  {I : Type*} [Finite I] (y : I → E.spinGenerators s)
  (x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
  (k : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
include hD hz hF hcl hwind hv hw hA hLT haL hm hm1

/-- **The monopoles on the resting parts of a turn.** -/
theorem exists_holdsForTurns_isMonopolePath
    (hxy : ∀ i j, P j (x i j) ∈ SymmetricProductSpace.points (y i).1.1) :
    HoldsForTurns F w A P ν ε δ a x' m y x k fun {n _ _ _ _} _ _ _ _ _ _ _ _ _ _ X X' lab =>
      ∀ i, ∀ q : ℕ, (F n).action (y i).1.1 + q ≤ a → (∀ u ∈ ({0, 2, 3, 5} : Set ℝ), ∃ z,
        (X i).IsMonopolePath (fun t => (u + t, 0)) (⋃ d, lab ⟨(y i, q), d⟩) z) ∧
          ∃ z, (X' i).IsMonopolePath (fun t => (6 + t, 1)) (⋃ d, lab ⟨(y i, q), d⟩) z := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_holds_exists_monopole_path_turn (s := s) hD hz hF hcl hv hwind hm
    hm1 hw hA
  refine ⟨1, one_pos, ε₀, hε₀, fun ζ hζ ε₁ hε₁ hf C₀ _ _ _ _ => (HoldsForFineFields.finite_forall
    fun i => h ε₁ hε₁ hf (y i) (x i) (hxy i) (k i)).holdsWithScale.mono
      fun {n _ _ _ _} σ η N h G G₀ Q hG hQm hG₀ hs Z₀ Z₁ K K' hZ => ?_⟩
  have hqT (x : E.spinGenerators s) (q : ℕ) (h : (F 0).action x.1.1 + q ≤ a) : (q : ℝ) < T := by
    obtain ⟨n, hn⟩ := hv.exists
    have h1 := PlugField.action_nonneg hn.hasMildZeros (x := x.1.1) fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points ⟨x.1.2.2, x.1.2.1⟩ h).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    rw [hF.action_eq] at h1
    linarith
  choose Θ hΘ using fun i => (hZ i).2.2
  filter_upwards [eventually_all.2 fun i => h i G₀ (Z₀ i) (Z₁ i) Q hG.frame_eq hG.isFieldPath
    hG.isFitting hQm hs (hZ i).1 (hZ i).2.1 ζ (Θ i) (K i) (K' i) (hΘ i)]
    with r h D hD X X' hX i q hq
  have h2 : (⋃ d, (F n).gradedSet m ε₁ r a D (fun x : E.spinGenerators s => x.1.1)
      ⟨(y i, q), d⟩) = (F n).labelSet m ε₁ r (y i).1.1 q := by
    ext z
    simp only [mem_iUnion, PlugField.gradedSet, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨_, hq, h, (neg_neg _).symm⟩⟩
  rw [h2]
  obtain ⟨h3, h4⟩ := h i q (hqT (y i) q (hF.action_eq n ▸ hq))
  exact ⟨h3 _ (hX i).1, h4 _ (hX i).2⟩

include hE ht hshort hx' hx ha

/-- **The entries of the resting parts of a turn.** They are products of signs at both ends, for all
smooth paths over the squares of fields. -/
theorem exists_holdsForTurns_hasLegEntry :
    HoldsForTurns F w A P ν ε δ a x' m y x k fun {n _ _ _ _} _ _ _ _ r _ _ _ _ _ X X' lab =>
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      ∀ O : OfficialLines, ∀ i, ∀ q : ℕ, (F n).action (y i).1.1 + q ≤ a → ∀ τ : ℝ → ℝ × ℝ,
        ContDiff ℝ ∞ τ → (MapsTo τ (Icc 0 1) (Icc 0 6 ×ˢ Icc 0 1) →
          (X i).HasLegEntry (Icc 0 6 ×ˢ Icc 0 1) h lab a (y i, q) O τ) ∧
        (MapsTo τ (Icc 0 1) (Icc 0 7 ×ˢ Icc 0 1) →
          (X' i).HasLegEntry (Icc 0 7 ×ˢ Icc 0 1) h lab a (y i, q) O τ) := by
  refine (exists_holdsForTurns_hasClusters hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx
    ha hm hm1 y x k).mono ?_
  intro n d H μ B σ η N Q r G₀ Z₀ Z₁ K K' X X' lab h h' O i q hq τ hτ
  obtain ⟨κ, γ, η, E', b, b', hC, hC'⟩ := h i
  exact ⟨fun h => hC.hasLegEntry hq hτ h O, fun h => hC'.hasLegEntry hq hτ h O⟩

end SeibergWitten.HeegaardPlug
