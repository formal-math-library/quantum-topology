/-
Lines of a plug whose spinor is small outside the plug.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NonnegActions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PassedPage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscIndex
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineDegrees

/-!
# Lines that pass a page

For all fine fields, exact lines whose spinor is small somewhere outside the plug change their
labels by one point of the short orbit. They have these labels before and after this time, up to a
time that is good for all fine fields.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_passes`
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric
open MonopoleFloer Set Topology
open FloerAnalysis.Duality FurtherProofs.MonopoleKnot SymmetricProductSpace
open SeibergWitten.LargeField (alphaPart)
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
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx'

/-- **Exact lines whose spinor is small outside the plug** change their labels by one point. They
have these labels before and after this time, up to a time `R` that is good for all fine fields. -/
theorem exists_holds_passes (hLT : L ≤ T) (hL : ∀ x : E.spinGenerators s, (F 0).action x.1.1 < L)
    {a : ℝ} (haL : a < L) {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K →
    Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ D₀ : ℝ, ∃ R : ℝ, HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ κ : ℝ,
      ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
        (fun x => (G x).field) ε₁ r K D →
      let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
      let he := (Q.opposite.datum r).isLocalFrameOn
      let u := (Q.opposite.datum r).field
      ∀ v, (F n).IsMotion (A n) (Q.opposite.datum r).frame κ v → ∀ z,
        IsFlowOn he u (fun t _ => (r • v t, 0)) univ z → (∀ a b, a ≤ b →
          ∫ t in a..b, fieldNorm (Q.opposite.datum r).frame 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
        ∀ l l', (∀ᶠ t in atBot, z t ∈ lab l) → (∀ᶠ t in atTop, z t ∈ lab l') →
          l.degree ≤ l'.degree + 2 → ∀ t₀, ∀ y ∈ (F 0).slab (11 / 4) (13 / 4),
          ε₁ ≤ ‖(F 0).winding y‖ →
          ‖alphaPart ((F n).field y) (m y) ((√r)⁻¹ • (z t₀).2 y)‖ ^ 2 < 3 / 4 →
            l.label = (l'.label.1, l'.label.2 + 1) ∧ l.degree = l'.degree + 2 ∧
              ∀ t, (t < t₀ - R → z t ∈ lab l) ∧ (t₀ + R < t → z t ∈ lab l') := by
  borelize Y
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hx (x : E.spinGenerators s) : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) :=
    ⟨x.1.2.2, x.1.2.1⟩
  have hT (x : E.spinGenerators s) (k : ℕ) (hk : (F 0).action x.1.1 + k ≤ a) : (k : ℝ) < T := by
    linarith [hF.action_nonneg hD hv x.1 0]
  obtain ⟨ε₁, hε₁, hdeg⟩ := exists_holds_of_hasDegrees (s := s) hE hD hz hF ht hcl hshort hwind hv
    hw hA hx' hLT hL hm hm1
  obtain ⟨ε₂, hε₂, hpass⟩ := exists_forall_passes_page hD hF hA.toIsShrinking hm hm1
    (fun y x u hu h => hE.exists_hasMaslovIndex hu h)
    (q := fun x : E.spinGenerators s => x.1.1) (Subtype.val_injective.comp Subtype.val_injective) hx
    fun y x u hu => ⟨⟨⟨y, (endpoints_mem hu).1.symm⟩, SpinClass.mem_spinGenerators_of_whitneyClass E
      (F 0).isFrame x.2 (classEquiv (Quot.mk _ ⟨u, hu⟩))⟩, rfl⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ρ hρ hfine K hK hK1 hK2 hK3 D₀ => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hρ
  obtain ⟨j, h⟩ := hdeg ρ h1 hfine K hK hK1 hK2 hK3 (I := ℝ)
    (fun j {n _ _ _ _} _ N _ _ _ κ r D => ∀ (f : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
      (u : (y : Y) → TangentSpace (𝓡 3) y), f = (fun k y => -N.frame k y) →
      u = (fun y => ∑ k, m y k • -N.frame k y) → ∀ v, (F n).IsMotion (A n) f κ v →
      let lab := (F n).gradedSet m ρ r a D fun x : E.spinGenerators s => x.1.1
      ∀ z, IsFlowOn hf u (fun t _ => (r • v t, 0)) univ z →
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) → ∀ l l',
        (∀ᶠ t in atBot, z t ∈ lab l) → (∀ᶠ t in atTop, z t ∈ lab l') → l.degree ≤ l'.degree + 2 →
        ∀ t₀, ∀ y ∈ (F 0).slab (11 / 4) (13 / 4), ρ ≤ ‖(F 0).winding y‖ →
          ‖alphaPart ((F n).field y) (m y) ((√r)⁻¹ • (z t₀).2 y)‖ ^ 2 < 3 / 4 →
            l.label = (l'.label.1, l'.label.2 + 1) ∧ l.degree = l'.degree + 2 ∧
              ∀ t, (t < t₀ - j → z t ∈ lab l) ∧ (t₀ + j < t → z t ∈ lab l'))
    fun φ hφ N G G₀ Q κ D e _ _ _ ⟨_, he⟩ => by
      obtain ⟨R, hR⟩ := hpass ρ h2 hfine K hK hK1 hK2 φ hφ _ D e he a D₀ hT
      refine ((hR.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop R)).mono
        fun j ⟨hj, hRj⟩ => ?_).frequently
      refine (hj _ (FurtherProofs.PropertyP.isLocalFrameOn_neg_fun (N j).field.isFrame)
        (κ j)).mono fun r hr f hf u hfN hu => ?_
      subst hfN hu
      intro v hv lab z hz hzC l l' hl hl' hll t₀ y hy hy0 hyt
      obtain ⟨h4, h5, h6⟩ := hr v hv z hz hzC l l' hl hl' hll t₀ y hy hy0 hyt
      exact ⟨h4, h5, fun t => ⟨fun ht => (h6 t).1 (by linarith), fun ht => (h6 t).2 (by linarith)⟩⟩
  refine ⟨j, h.mono fun {n _ _ _ _} η N _ h G G₀ Q hG hQm hG₀ hs κ =>
    (h G G₀ Q hG hQm hG₀ hs κ).mono fun r hr D hD => ?_⟩
  refine hr.2 D hD _ _ _ (funext₂ fun k (y : Y) => ?_) (funext fun (y : Y) => ?_)
  · change -Q.frame r k y = -N.frame k y
    rw [hG.isFieldPath.frame_eq, hG.frame_eq]
  · change ∑ k, Q.direction y k • -Q.frame r k y = ∑ k, m y k • -N.frame k y
    rw [hQm, hG.isFieldPath.frame_eq, hG.frame_eq]

end SeibergWitten.HeegaardPlug
