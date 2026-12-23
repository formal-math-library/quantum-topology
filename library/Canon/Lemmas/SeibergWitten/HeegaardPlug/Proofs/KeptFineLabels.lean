/-
Trajectories do not raise the labels of the monopoles of fine fields.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.SeibergWitten.HeegaardPlug.KeptLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscIndex
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineDegrees

/-!
# The labels of fine fields

Trajectories of low energy do not raise the labels of the monopoles near the generators, for large
multiples of the fields on the way from a fine field to a static field.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_keepsLabels_of_isMotion`: all fields at rest.
* `SeibergWitten.HeegaardPlug.exists_holds_keepsLabels`: the fields on the way to a static one.
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set Topology
open FloerAnalysis.Duality FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Labels in equal frames. -/
private theorem keepsLabels_congr {M Λ : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [Preorder Λ]
    [MeasurableSpace M] [BorelSpace M]
    {f f' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
    {hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ}
    {u u' : (x : M) → TangentSpace (𝓡 3) x} {lab : Λ → Set (MonopoleFloer.Field M)}
    {q : Unit → MonopoleFloer.Field M → MonopoleFloer.Field M} {B : ℕ → ℝ} {n : ℕ} {ρ C : ℝ}
    (h : f = f') (hu : u = u') (hx : KeepsLabels hf u lab q B n ρ C) :
    KeepsLabels hf' u' lab q B n ρ C := by
  subst h hu
  exact hx

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody) (ht : (F 0).HasTime)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hL : ∀ x : E.spinGenerators s, (F 0).action x.1.1 < L) (hLT : L ≤ T)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF hcl ht hshort hv hwind hL hLT hm hm1 hw hA hx'

/-- **The labels do not rise** along the trajectories for fields that agree with the field of the
plug off the small sets. -/
theorem exists_holds_keepsLabels_of_isMotion : ∃ ε₀ > 0, ∀ ρ < ε₀, (F 0).IsFine ρ →
      ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ρ)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ c₀ C : ℝ, (∀ (x : E.spinGenerators s) (k : ℕ), (F 0).action x.1.1 + k ≤ c₀ → k < T) →
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
        Q.direction = m → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ κ, ∀ᶠ r in atTop,
          ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
            (fun x => (G x).field) ρ r K D → ∀ v : Y → Fin 3 → ℝ,
              (F n).IsMotion (A n) (fun k x => -G₀.frame k x) κ (fun _ => v) →
                ∀ (B : ℕ → ℝ) (N : ℕ),
                  KeepsLabels (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
                    ((F n).gradedSet m ρ r c₀ D fun x : E.spinGenerators s => x.1.1)
                    (fun (_ : Unit) _ => (r • v, 0)) B N 0 (C * r) := by
  borelize Y
  have := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hx (x : E.spinGenerators s) : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) :=
    ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨ε₁, hε₁, hdeg⟩ := exists_holds_of_hasDegrees_of (s := s) hE hD hz hF ht hcl hshort hwind
    hv hw hA hx' hLT hL hm hm1 fun _ => True
  obtain ⟨ε₂, hε₂, hkeep⟩ := exists_forall_keepsLabels hD hF hA.toIsShrinking hm hm1
    (q := fun x : E.spinGenerators s => x.1.1) hx
    (fun y x u hu h => hE.exists_hasMaslovIndex hu h)
    (fun y x u hu n h hn => (F 0).action_lt_of_isHolomorphicDisk hD hz hshort hu h hn)
    (Subtype.val_injective.comp Subtype.val_injective) fun y x u hu =>
      ⟨⟨⟨y, (endpoints_mem hu).1.symm⟩, SpinClass.mem_spinGenerators_of_whitneyClass E
        (F 0).isFrame x.2 (classEquiv (Quot.mk _ ⟨u, hu⟩))⟩, rfl⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ρ hρ hfine K hK hK1 hK2 hK3 c₀ C hc₀ => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hρ
  obtain ⟨-, h⟩ := hdeg ρ h1 hfine K hK hK1 hK2 hK3 (I := ℝ)
    (fun _ {n _ _ _ _} _ _ _ G₀ _ κ r D =>
      ∀ v, (F n).IsMotion (A n) (fun k x => -G₀.frame k x) κ (fun _ => v) →
        ∀ (B : ℕ → ℝ) (N : ℕ),
          KeepsLabels (FurtherProofs.PropertyP.isLocalFrameOn_neg_fun G₀.isFrame)
            (fun x => ∑ k, m x k • -G₀.frame k x)
            ((F n).gradedSet m ρ r c₀ D fun x : E.spinGenerators s => x.1.1)
            (fun (_ : Unit) _ => (r • v, 0)) B N 0 (C * r))
    fun φ hφ N G G₀ Q i D e _ _ _ ⟨Ref, h⟩ =>
      ((hkeep ρ h2 hfine K hK hK1 hK2 φ hφ Ref D e h c₀ C hc₀).mono fun j h =>
        h _ (FurtherProofs.PropertyP.isLocalFrameOn_neg_fun (G₀ j).isFrame) (i j)).frequently
  refine h.mono ?_
  rintro n _ H μ B η N - h G G₀ Q hG rfl hs κ
  refine (h G G₀ Q hG rfl trivial hs κ).mono fun r h D hD v hv B N => keepsLabels_congr
    (funext₂ fun k (y : Y) => ?_) (funext fun (y : Y) => ?_) (h.2 D hD v hv B N)
  · change -G₀.frame k y = -Q.frame r k y
    rw [hG.isFieldPath.frame_eq r]
  · change ∑ k, Q.direction y k • -G₀.frame k y = ∑ k, Q.direction y k • -Q.frame r k y
    rw [hG.isFieldPath.frame_eq r]

/-- **The labels do not rise** along the trajectories for the fields on the way to a static one. -/
theorem exists_holds_keepsLabels : ∃ ε₀ > 0, ∀ ρ < ε₀, (F 0).IsFine ρ → ∀ K : Set E.Surface,
      IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ρ)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ c₀ C : ℝ, (∀ (x : E.spinGenerators s) (k : ℕ), (F 0).action x.1.1 + k ≤ c₀ → k < T) →
      ∀ (y : E.spinGenerators s) (y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
      (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) →
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
        Q.direction = m → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ G₁,
        N.IsStill η y' G₁ → ∀ᶠ r in atTop, ∀ D,
          (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ρ r K
            D → ∀ t ∈ Icc (0 : ℝ) 1, ∀ (B : ℕ → ℝ) (N : ℕ),
              KeepsLabels (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
                ((F n).gradedSet m ρ r c₀ D fun x : E.spinGenerators s => x.1.1)
                (fun (_ : Unit) _ => (r • (G₀.field + t • (G₁.field - G₀.field)), 0)) B N 0
                  (C * r) := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hx (x : E.spinGenerators s) : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) :=
    ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨ε₀, hε₀, hkeep⟩ := exists_holds_keepsLabels_of_isMotion hE hD hz hF hcl ht hshort hv hwind
    hL hLT hm hm1 hw hA hx'
  refine ⟨ε₀, hε₀, fun ρ hρ hfine K hK hK1 hK2 hK3 c₀ C hc₀ y y' hy' =>
    ((hkeep ρ hρ hfine K hK hK1 hK2 hK3 c₀ C hc₀).and
      (hA.holds_exists_isMildSegment hF hD ht hv hw (hx y) hy' one_pos)).mono ?_⟩
  rintro n _ H μ B η N - ⟨h, hseg⟩ G G₀ Q hG hQ hs G₁ hG₁
  obtain ⟨G', hG', hGf, hvar, -⟩ := hseg G₁ G₀ hG₁ hG.frame_eq hG.form_eq
  obtain ⟨κ, hκ⟩ := hG'.exists_forall_isMotion hvar
  refine (h G G₀ Q hG hQ hs κ).mono fun r h D hD t ht => h D hD _ ?_
  have h1 := hκ t ht
  rwa [(hGf 0).1.trans hG.frame_eq.symm, (hGf t).2] at h1

end SeibergWitten.HeegaardPlug
