/-
The monopoles of the still fields of a star.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineStars
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillClusters

/-!
# The monopoles of a star of fields

For late multiples of a still field, each label with small action belongs to one nondegenerate
monopole.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForStars_monopole`
-/

open Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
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
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ}
  (hw : 0 < w) {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx hm hm1

/-- **The monopoles of a still field**: one for each label of small action. -/
theorem exists_holdsForStars_monopole {y : E.spinGenerators s}
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hy' : ∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) :
    HoldsForStars F w A P ν ε δ a x' m (fun _ : Unit => y')
      fun {n _ _ _ _} _ _ _ Q r _ _ G' lab =>
      let B := Q.opposite.datum r
      let v := r • (G' ()).field
      ∀ k : ℕ, (F n).action y.1.1 + k ≤ a →
        ∃ z, (∃ h, (B.perturb (q := fun _ => (v, 0)) h).IsNondegenerate z) ∧
          (∃ l, z ∈ lab l ∧ l.label = (y, k)) ∧
          ∀ z', IsStationary B.isLocalFrameOn B.field (fun _ => (v, 0)) z' →
            ∀ l, z' ∈ lab l → l.label = (y, k) →
              ∃ γ ∈ gaugeGroup Y, gaugeField B.isLocalFrameOn B.field γ z = z' := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_forall_holds_still (s := s) hE hD hz hF ht hcl hshort hv hwind hw hA
    hx' hLT haL hx hm hm1
  have h0 : 0 ≤ (F 0).action y.1.1 := by
    obtain ⟨i, hi⟩ := hv.exists
    rw [← hF.action_eq i]
    refine PlugField.action_nonneg hi.hasMildZeros fun hp => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (b := E.lower)
      ⟨y.1.2.2, y.1.2.1⟩ hp).1
    exact disjoint_left.1 (hD.disjoint_lower j) hj ⟨0, by simp, rfl⟩
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hf K hK hK1 hK2 hK3 =>
    (h ε₁ hε₁ hf K hK hK1 hK2 hK3 1 one_pos 0 y y' hy').holdsWithScale.mono ?_⟩
  intro n d H μ B σ η N h G G₀ Q hG hQ hG₀ hs G' hG'
  filter_upwards [(h G G₀ Q hG hQ hG₀ hs (G' ()) (hG' ())).2] with r h D hD
  intro B v k hk
  obtain ⟨z, hz, hzn, hzu⟩ := (h D hD).2 k (by linarith [hF.action_eq n ▸ hk])
  refine ⟨z, hzn, ⟨⟨(y, k), -D (y.1.1, k) (z.1, (√r)⁻¹ • z.2)⟩, ⟨hk, hz, (neg_neg _).symm⟩, rfl⟩,
    fun z' hz' l hl hlk => hzu z' ?_ hz'⟩
  have h1 := hl.2.1
  rwa [hlk] at h1

end SeibergWitten.HeegaardPlug
