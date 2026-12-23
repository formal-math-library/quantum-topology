/-
The signs of the turns of fine fields.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FineNets
import Canon.Lemmas.MonopoleFloer.Signs.TurnSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OneTurn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillSegments
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnCorners
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedLift

/-!
# The signs of turns

The normal maps from one still field to another one, through the field of the plug, have a sign
between the generators with one label. If the lifts of the still fields differ by one turn about a
handle, then it is the product of the entries of the seven parts of the closed way.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForTurns_hasTurnSign`
-/

open HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SymmetricProductSpace
open Filter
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
  (hx' : ∀ x j, P j (x' x j) ∈ points x.1.1) (hLT : L ≤ T) {a : ℝ} (haL : a < L)
  (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a) {m : Y → Fin 3 → ℝ}
  (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {I : Type*} [Finite I]
  (y : I → E.spinGenerators s) (x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
  (hxy : ∀ i j, P j (x i j) ∈ points (y i).1.1)
  (k : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx ha hm hm1 hxy

/-- **The sign of one turn** is the product of the entries of the parts of the closed way. -/
theorem exists_holdsForTurns_hasTurnSign :
    HoldsForTurns F w A P ν ε δ a x' m y x k fun {n _ _ _ _} _ _ _ Q r G₀ Z₀ Z₁ _ _ X X' lab =>
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      ∀ O : OfficialLines, ∀ r₁ > 0, ∀ i, ∀ l : ℕ, act (y i, l) ≤ a → ∀ c : Fin 7 → ℤ,
        (∀ u : Fin 6, (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab (y i, l) (O.signs r₁ act a) (u, 0)
          (u + 1, 0) (c u.castSucc)) →
        (X' i).HasEntry (Icc 0 7 ×ˢ Icc 0 1) h lab (y i, l) (O.signs r₁ act a) (6, 1) (7, 1)
          (c (Fin.last 6)) →
        Q.opposite.HasTurnSign r h (r • G₀.field) (r • (Z₁ i).field) (r • (Z₀ i).field) lab a
          (O.line (Q.opposite.datum r)) (O.path (Q.opposite.datum r)) (y i, l) (∏ u, c u) := by
  let b : I ⊕ I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ :=
    Sum.elim x fun i => Function.update (x i) (k i) (x i (k i) + w)
  have hb : ∀ i j, P j (b i j) ∈ points (y (i.elim id id)).1.1
    | .inl i, j => hxy i j
    | .inr i, j => hA.mem_points_update (hxy i) (k i) j
  have h1 : HoldsForStars F w A P ν ε δ a x' m b fun {n _ _ _ _} _ _ _ Q r G₀ _ Z lab => ∀ i,
      Q.opposite.HasSegment r ((F n).reducibleValue (A n) / 4 * r ^ 2) (r • G₀.field)
        (r • (Z i).field) lab a :=
    .finite_forall fun i => (exists_holdsForStars_hasSegment hE hD hz hF ht hcl hshort hwind hv hw
      hA hx' hLT haL hx ha hm hm1 (hb i)).comp (fun _ => i) fun _ => rfl
  refine (((exists_holdsForTurns_hasClusters hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx
    ha hm hm1 y x k).and (exists_holdsForTurns_hasOnly hE hD hz hF ht hcl hshort hwind hv hw hA hx'
      hLT haL hx ha hm hm1 y x hxy k)).and (h1.holdsForTurns y)).mono_of_isTurnWay ?_
  intro n _ _ _ _ σ η N G Q r G₀ Z₀ Z₁ K K' X X' lab ζ hG hm hZ hX ⟨⟨h1, h2⟩, h3⟩ h act O r₁ hr₁ i l
    hl c hc hc'
  obtain ⟨κ, γ, η', C, b, b', hC, hC'⟩ := h1 i
  obtain ⟨-, hZ₁, Θ, hN⟩ := hZ i
  refine ⟨r₁, hr₁, hN.hasTurn (Q := Q.opposite) (hX i).1 (hX i).2
    (hC.hasPathWays (isCompact_Icc.prod isCompact_Icc) ((convex_Icc 0 6).prod (convex_Icc 0 1)))
    (hC'.hasPathWays (isCompact_Icc.prod isCompact_Icc) ((convex_Icc 0 7).prod (convex_Icc 0 1)))
    ?_ hm (h3 (.inl i)) (h3 (.inr i)) hl (fun hw p X g μ h => OfficialLines.signs_on h) hc hc'
    fun u => ?_⟩
  · rw [hZ₁.frame_eq, ← hG.frame_eq]
    exact funext₂ fun k y => congrArg Neg.neg (congrFun (congrFun (hG.isFieldPath.frame_eq r) k) y)
  · have h4 := (h2 i O r₁ hr₁ l hl).1 u.succ
    rwa [Fin.val_succ, Nat.cast_succ] at h4

end SeibergWitten.HeegaardPlug
