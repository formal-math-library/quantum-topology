/-
Trajectories for fine fields follow the rigid discs of a generic Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FallingLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NonnegActions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscIndex
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineDegrees

/-!
# Trajectories that follow discs, for fine fields

We consider trajectories of bounded energy for large multiples of a fine field, which may move near
the handles. They do not raise the labels of the monopoles near the generators. If the degree falls
by at most one, the curvature over the pages has nearly the means of a rigid disc, or of a
generator.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_forall_follows`: trajectories for any frame.
* `SeibergWitten.HeegaardPlug.exists_holds_follows`: the frame of a star.
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer
open Set Topology Uniformity
open FloerAnalysis.Duality FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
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
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a) {m : Y → Fin 3 → ℝ}
  (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {C₀ : (E.Surface × ℝ → ℝ) → ℝ} (hC₀ : HasVacuumMeans F m C₀)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx hm hm1 hC₀

/-- **Trajectories follow the rigid discs** of a generic diagram, if the degree falls by at most
one, and no trajectory raises the label. -/
theorem exists_holds_forall_follows : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ V ∈ 𝓤 (Weight × PageFunction c → ℝ), ∀ D₀ : ℝ,
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
        Q.direction = m → G₀.HasMildZeros → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ (f : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
          (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ),
        ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
          (fun x => (G x).field) ε₁ r K D →
        let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        ∀ v, (F n).IsMotion (A n) f κ v → ∀ z,
          IsFlowOn hf (fun x => ∑ k, m x k • f k x) (fun t _ => (r • v t, 0)) univ z →
          (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) → ∀ l,
          (∀ᶠ t in atBot, z t ∈ lab l) → (∃ l' ≤ l, ∀ᶠ t in atTop, z t ∈ lab l') ∧ ∀ l',
            (∀ᶠ t in atTop, z t ∈ lab l') → l.degree ≤ l'.degree + 1 → ∃ u σ,
              (l = l' ∧ (∀ w, u w = l.label.1.1.1) ∨ l.degree = l'.degree + 1 ∧
                IsRigidDisc E.upper E.lower E.basepoint l'.label.1.1.1 l.label.1.1.1
                  ((l.label.2 : ℤ) - l'.label.2) u) ∧
              ∀ τ, (discMeans (fun h => C₀ h.1) u τ, (F n).pageMeans hf
                (fun x => ∑ k, m x k • f k x) fun t => z (t + (σ + τ))) ∈ V := by
  have := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) :=
    ⟨x.1.2.2, x.1.2.1⟩
  have hinj : Function.Injective fun x : E.spinGenerators s => x.1.1 :=
    Subtype.val_injective.comp Subtype.val_injective
  have hμ := fun y x u hu h => hE.exists_hasMaslovIndex (y := y) (x := x) (u := u) hu h
  have hq (y : E.SymProduct) (x : E.spinGenerators s) u
      (hu : IsWhitneyDisk (torus fun j => range (E.upper j)) (torus fun j => range (E.lower j)) y
        x.1.1 u) : y ∈ range fun x : E.spinGenerators s => x.1.1 :=
    ⟨⟨⟨y, (endpoints_mem hu).1.symm⟩, SpinClass.mem_spinGenerators_of_whitneyClass E
      (F 0).isFrame x.2 (classEquiv (Quot.mk _ ⟨u, hu⟩))⟩, rfl⟩
  have haT (x : E.spinGenerators s) (k : ℕ) (h : (F 0).action x.1.1 + k ≤ a) : (k : ℝ) < T := by
    linarith [hF.action_nonneg hD hv x.1 0]
  obtain ⟨ε₁, hε₁, hdeg⟩ := exists_holds_of_hasDegrees (s := s) hE hD hz hF ht hcl hshort hwind hv
    hw hA hx' hLT (fun x => (hx x).trans_lt haL) hm hm1
  obtain ⟨ε₂, hε₂, hfall⟩ := exists_forall_exists_le hD hF hA.toIsShrinking hm hm1 hμ
    (fun y x u hu n h hn => (F 0).action_lt_of_isHolomorphicDisk hD hz hshort hu h hn) hinj hgT hq
  obtain ⟨ε₃, hε₃, hfol⟩ := exists_forall_follows hD hF hA.toIsShrinking hm hm1 hμ hinj hgT hq hC₀
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, fun ρ hρ hfine K hK hK1 hK2 hK3 V hV D₀ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := by simpa only [lt_min_iff] using hρ
  obtain ⟨-, h⟩ := hdeg ρ h1 hfine K hK hK1 hK2 hK3
    (I := {f : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x //
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} × ℝ)
    (fun _ {n _ _ _ _} _ _ _ _ _ i r D =>
      let lab := (F n).gradedSet m ρ r a D fun x : E.spinGenerators s => x.1.1
      let field x := ∑ k, m x k • i.1.1 k x
      ∀ v, (F n).IsMotion (A n) i.1.1 i.2 v → ∀ z,
        IsFlowOn i.1.2 field (fun t _ => (r • v t, 0)) univ z →
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm i.1.1 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) → ∀ l,
        (∀ᶠ t in atBot, z t ∈ lab l) → (∃ l' ≤ l, ∀ᶠ t in atTop, z t ∈ lab l') ∧ ∀ l',
          (∀ᶠ t in atTop, z t ∈ lab l') → l.degree ≤ l'.degree + 1 → ∃ u σ,
            (l = l' ∧ (∀ w, u w = l.label.1.1.1) ∨ l.degree = l'.degree + 1 ∧
              IsRigidDisc E.upper E.lower E.basepoint l'.label.1.1.1 l.label.1.1.1
                ((l.label.2 : ℤ) - l'.label.2) u) ∧
            ∀ τ, (discMeans (fun h => C₀ h.1) u τ,
              (F n).pageMeans i.1.2 field fun t => z (t + (σ + τ))) ∈ V)
    fun χ hχ N G G₀ Q i D e _ _ _ ⟨_, h⟩ => Eventually.frequently <| by
      filter_upwards [hfall ρ h2 hfine K hK hK1 hK2 χ hχ _ D e h a D₀ haT,
        hfol ρ h3 hfine K hK hK1 hK2 χ hχ _ D e h a D₀ haT V hV] with j h4 h5
      filter_upwards [h4, h5 _ (i j).1.2 (i j).2, (F (χ j)).eventually_isPathAt (hA.isClosed _)
        ((hA.handles_subset _).trans interior_subset) hm hm1 (i j).1.2 (i j).2 D₀]
        with r h4 h5 h6 lab field v hv z hz' hzD l hl
      refine ⟨h4 z (h6 v hv z hz' hzD) l hl, fun l' hl' hll => ?_⟩
      obtain ⟨u, σ, h7, h8⟩ := h5 v hv z hz' hzD l l' hl hl' hll
      exact ⟨u, σ, h7.imp_right fun ⟨h7, h9, h10⟩ => ⟨h7, hz ▸ ⟨h9, h10⟩⟩, h8⟩
  exact h.mono fun _ _ _ h G G₀ Q hG hQ hG₀ hs f hf κ =>
    (h G G₀ Q hG hQ hG₀ hs ⟨⟨f, hf⟩, κ⟩).mono fun _ h => h.2

/-- **Trajectories for the frame of a star** follow the rigid discs, if the degree falls by at most
one. -/
theorem exists_holds_follows : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ V ∈ 𝓤 (Weight × PageFunction c → ℝ), ∀ D₀ : ℝ,
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
        Q.direction = m → G₀.HasMildZeros → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ κ : ℝ, ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q
          (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r K D →
        let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        let B := Q.opposite.datum r
        ∀ v, (F n).IsMotion (A n) B.frame κ v → ∀ z,
          IsFlowOn B.isLocalFrameOn B.field (fun t _ => (r • v t, 0)) univ z →
          (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) → ∀ l,
          (∀ᶠ t in atBot, z t ∈ lab l) → (∃ l' ≤ l, ∀ᶠ t in atTop, z t ∈ lab l') ∧ ∀ l',
            (∀ᶠ t in atTop, z t ∈ lab l') → l.degree ≤ l'.degree + 1 → ∃ u σ,
              (l = l' ∧ (∀ w, u w = l.label.1.1.1) ∨ l.degree = l'.degree + 1 ∧
                IsRigidDisc E.upper E.lower E.basepoint l'.label.1.1.1 l.label.1.1.1
                  ((l.label.2 : ℤ) - l'.label.2) u) ∧
              ∀ τ, (discMeans (fun h => C₀ h.1) u τ,
                (F n).pageMeans B.isLocalFrameOn B.field fun t => z (t + (σ + τ))) ∈ V := by
  borelize Y
  obtain ⟨ε₀, hε₀, h⟩ := exists_holds_forall_follows hE hD hz hF ht hcl hshort hwind hv hw hA hx'
    hLT haL hx hm hm1 hC₀
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hK3 V hV D₀ =>
    (h ε₁ hε₁ hfine K hK hK1 hK2 hK3 V hV D₀).mono fun _ _ _ h G G₀ Q hG hQ hG₀ hs κ => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, ∀ r, Q.opposite.frame r = f :=
    ⟨_, fun r => congrArg (fun e k y => -e k y) (hG.isFieldPath.frame_eq r)⟩
  filter_upwards [h G G₀ Q hG hQ hG₀ hs f (hf 0 ▸ Q.opposite.isLocalFrameOn 0) κ] with r h
  obtain rfl := hQ
  obtain rfl := hf r
  exact h

end SeibergWitten.HeegaardPlug
