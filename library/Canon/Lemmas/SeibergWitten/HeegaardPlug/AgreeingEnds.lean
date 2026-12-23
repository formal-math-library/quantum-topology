/-
Ends of both copies which are carried along a leg, for ways in the disc.
-/
import Canon.Lemmas.MonopoleFloer.Lines.AgreeingLegEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopyLegs

/-!
# Ends which are carried along a leg agree

The ends of both copies of a Heegaard plug are carried along a leg, and the signs of both copies
together agree along it. So they are ends which agree, for each way in the disc through the same
points.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_areAgreeingEnds`: **these ends agree.**
-/

open ContinuousLinearMap FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open SymmetricProductSpace Topology UniformSpace
open scoped ContDiff Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

private theorem of_eq_of {α : Sort*} {p : α → Prop} {a b : α} (h : a = b) (hb : p b) : p a :=
  h ▸ hb

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {ι : S → Y} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}
  {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

set_option maxHeartbeats 1000000 in -- the types of both copies are compared
/-- The ends of both copies which are carried along the way `γ` are such ends for each way `ℓ` in
the disc with the same points. -/
private theorem exists_areAgreeingEnds_of_way {m : Y → Fin 3 → ℝ} {Z : StripSize g} {r κ : ℝ}
    {Q Q' : DataPath Y ℂ} {R R' : FrameTurn Y} {K K' : ℝ → ExactField o}
    {γ : ℝ → closedBall (0 : ℂ) 1} {t : ∀ z : closedBall (0 : ℂ) 1, (Q.datum z).Limit}
    {t' : ∀ z : closedBall (0 : ℂ) 1, (Q'.datum z).Limit}
    {J C : ∀ z : closedBall (0 : ℂ) 1, DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' z →L[ℝ]
      DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' z}
    {f : ∀ z : closedBall (0 : ℂ) 1, (unitInterval →
      DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' z →L[ℝ]
        DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' z) → BorderFunction
        (SquarePaths (DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' z))
        (SquarePaths (DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) Q Q' z))}
    {ℓ : unitInterval → closedBall (0 : ℂ) 1} (hℓ : ∀ v, ℓ v = γ v)
    {z₀ z₀' : MonopoleFloer.Field Y} {G G' : ExactField o}
    (h : ∀ {x₀ : (Q.datum (γ 0)).Limit} {x₀' : (Q'.datum (γ 0)).Limit}
      {a₀ : MovedEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
      {a₀' : MovedEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection (Q'.datum (γ 0)).pairs))},
      N.IsOwnEnd m r G (t ⟨γ 0, (γ 0).2⟩).term z₀ x₀ a₀ →
      N.IsOwnEnd m r G' (t' ⟨γ 0, (γ 0).2⟩).term z₀' x₀' a₀' →
      ArePartnerPaths (greenSum Z.green (-(Q.datum (γ 0)).green (t ⟨γ 0, (γ 0).2⟩).term))
        (greenSum Z.green (-(Q'.datum (γ 0)).green (t' ⟨γ 0, (γ 0).2⟩).term)) (J ⟨γ 0, (γ 0).2⟩)
          (C ⟨γ 0, (γ 0).2⟩) (a₀.path κ) (a₀'.path κ) →
      ∃ (z z' : ℝ → MonopoleFloer.Field Y) (x : ∀ v : unitInterval, (Q.datum (γ v)).Limit)
        (x' : ∀ v : unitInterval, (Q'.datum (γ v)).Limit)
        (a₁ : MovedEnd (IntervalFunctions g Z.α Z.β)
          (Completion (SmoothSection (Q.datum (γ 1)).pairs)))
        (a₁' : MovedEnd (IntervalFunctions g Z.α Z.β)
          (Completion (SmoothSection (Q'.datum (γ 1)).pairs))),
        z 0 = reverseField (fun _ => z₀) 0 ∧ z' 0 = reverseField (fun _ => z₀') 0 ∧ x 0 = x₀ ∧
        x' 0 = x₀' ∧
        N.IsCarriedEnd m r R K (Q := Q) (γ := fun v => γ v) (fun v => (t ⟨γ v, (γ v).2⟩).term) z x
          a₀ a₁ ∧
        N.IsCarriedEnd m r R' K' (Q := Q') (γ := fun v => γ v) (fun v => (t' ⟨γ v, (γ v).2⟩).term)
          z' x' a₀' a₁' ∧
        ArePartnerPaths (greenSum Z.green (-(Q.datum (γ 1)).green (t ⟨γ 1, (γ 1).2⟩).term))
          (greenSum Z.green (-(Q'.datum (γ 1)).green (t' ⟨γ 1, (γ 1).2⟩).term)) (J ⟨γ 1, (γ 1).2⟩)
            (C ⟨γ 1, (γ 1).2⟩) (a₁.path κ) (a₁'.path κ) ∧
        AgreeAlong (fun v : unitInterval =>
            copiesEquiv _ _ (Q.sliceChange (γ v) 0) (Q'.sliceChange (γ v) 0)) 1
          (fun v => copiesGreen Z.green (-(Q.datum (γ v)).green (t ⟨γ v, (γ v).2⟩).term) Z.green
            (-(Q'.datum (γ v)).green (t' ⟨γ v, (γ v).2⟩).term))
          (fun v => termSum (termSum a₀.β₁ (adjoint ((t ⟨γ v, (γ v).2⟩).term - (x v).term)))
            (termSum a₀'.β₁ (adjoint ((t' ⟨γ v, (γ v).2⟩).term - (x' v).term))))
          (f ⟨γ 0, (γ 0).2⟩ (besidePath (J ⟨γ 0, (γ 0).2⟩) (C ⟨γ 0, (γ 0).2⟩) ⇑(a₀.path κ)
            ⇑(a₀'.path κ)))
          (f ⟨γ 1, (γ 1).2⟩ (besidePath (J ⟨γ 1, (γ 1).2⟩) (C ⟨γ 1, (γ 1).2⟩) ⇑(a₁.path κ)
            ⇑(a₁'.path κ)))) :
    ∀ {x₀ : (Q.datum (ℓ 0)).Limit} {x₀' : (Q'.datum (ℓ 0)).Limit}
      {a₀ : MovedEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection (Q.datum (ℓ 0)).pairs))}
      {a₀' : MovedEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection (Q'.datum (ℓ 0)).pairs))},
    N.IsOwnEnd m r G (t (ℓ 0)).term z₀ x₀ a₀ →
    N.IsOwnEnd m r G' (t' (ℓ 0)).term z₀' x₀' a₀' →
    ArePartnerPaths (greenSum Z.green (-(Q.datum (ℓ 0)).green (t (ℓ 0)).term))
      (greenSum Z.green (-(Q'.datum (ℓ 0)).green (t' (ℓ 0)).term)) (J (ℓ 0)) (C (ℓ 0)) (a₀.path κ)
        (a₀'.path κ) →
    ∃ (z z' : ℝ → MonopoleFloer.Field Y) (x : ∀ v, (Q.datum (ℓ v)).Limit)
      (x' : ∀ v, (Q'.datum (ℓ v)).Limit)
      (a₁ : MovedEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection (Q.datum (ℓ 1)).pairs)))
      (a₁' : MovedEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection (Q'.datum (ℓ 1)).pairs))),
      z 0 = reverseField (fun _ => z₀) 0 ∧ z' 0 = reverseField (fun _ => z₀') 0 ∧ x 0 = x₀ ∧
      x' 0 = x₀' ∧
      N.IsCarriedEnd m r R K (Q := Q) (γ := fun v => ℓ v) (fun v => (t (ℓ v)).term) z x a₀ a₁ ∧
      N.IsCarriedEnd m r R' K' (Q := Q') (γ := fun v => ℓ v) (fun v => (t' (ℓ v)).term) z' x' a₀'
        a₁' ∧
      DataPath.AreAgreeingEnds Z.green t t' J C f ℓ a₀.β₁ a₀'.β₁ x x' (a₀.path κ) (a₀'.path κ)
        (a₁.path κ) (a₁'.path κ) := by
  apply of_eq_of (b := fun v : unitInterval => γ v) (funext hℓ)
  intro x₀ x₀' a₀ a₀' h₀ h₀' hp
  have h := @h x₀ x₀' a₀ a₀' h₀ h₀' hp
  refine h.elim fun z h => h.elim fun z' h => h.elim fun x h => h.elim fun x' h =>
    h.elim fun a₁ h => h.elim fun a₁' h => ?_
  clear hp h₀ h₀'
  refine ⟨z, z', x, x', a₁, a₁', h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_⟩
  have h1 := h.2.2.2.2.2.2.1
  have h2 := h.2.2.2.2.2.2.2
  have h3 := h.2.2.2.2.1.β₁_eq
  have h3' := h.2.2.2.2.2.1.β₁_eq
  have h4 := h.2.2.2.2.1.isOwnEnd.start_eq
  have h4' := h.2.2.2.2.2.1.isOwnEnd.start_eq
  clear h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (a₁.path κ).source.trans (congrArg₂ (fun u v => termSum u (adjoint v)) h3 h4)
  · exact (a₁'.path κ).source.trans (congrArg₂ (fun u v => termSum u (adjoint v)) h3' h4')
  · exact h1
  · exact h2

set_option maxHeartbeats 1000000 in -- the types of the ends and of their signs are long
/-- **The ends which are carried along a leg agree**: the turns `R i` carry ends of both copies
along the leg, for each way `ℓ` in the disc. If they are partners at the beginning, they agree. -/
theorem AlignedField.exists_areAgreeingEnds [RiemannSurface S]
    (N : AlignedField F A H P ν ε δ μ B) {s : FineScale w d} (hs : 156 ≤ s.room) (hw : 0 < w)
    (hd : 2 < d) (hε : ε < 1 / 2) (hμ : 0 < μ)
    (hx₀ : (∀ j, N.rayPlace s s.right j = N.barrierPlace s) ∧
      μ * s.room ≤ -((1 - 2 * ε) * N.barrierPlace s)) (hsH : s.handle.IsRaised H s.left s.right)
    (hHB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hH : H.core < B) {thin₀ : Set (S × ℝ)} {F₀ : PlugField o ι a b c thin₀ T L}
    (hF₀ : N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper)) (hF : F₀.form = F.form)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (hmN : ∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) {j : Fin 2 → Fin g ⊕ Fin g}
    (hj : (j 0).isLeft = (j 1).isLeft) {y : Fin 2 → SymmetricProductSpace S g}
    {x : Fin 2 → Fin g ⊕ Fin g → ℝ} {ζ : ℝ} {G₀ : ExactField o} {Z₀ Z₁ : Fin 2 → ExactField o}
    {Θ : Fin 2 → Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {K K' : Fin 2 → ℝ × ℝ → ExactField o}
    (hK : ∀ i, N.IsTurnWay (y i) (x i) (j i) ζ G₀ (Z₀ i) (Z₁ i) (Θ i) (K i) (K' i))
    (hZ₁ : ∀ i, N.HasBentNecks (Z₁ i)) (hZN : ∀ i, (Z₁ i).frame = N.frame) :
    ∃ R : Fin 2 → FrameTurn Y, (∀ i, (R i).map = Θ i 0 1 ∧
      (R i).Carries (K i (3, 0)).isFrame (fun q => (K i (3, 0)).vector (m q) q) (K i (4, 0)).isFrame
        (fun q => (K i (4, 0)).vector (m q) q) ∧
      ∀ y ∈ N.exchangeRoom s, (R i).map y = y ∧ (R i).matrix y = 1 ∧ (R i).unit y = 1) ∧
    ∀ {Z : StripSize g}, N.IsStripSize s Z → ∀ {r : ℝ}, 0 < r →
      ∀ {Q : Fin 2 → DataPath Y ℂ} {p : Fin 3 → closedBall (0 : ℂ) 1}, N.IsLegDisc m j K Q p →
      ∀ {t : ∀ z : closedBall (0 : ℂ) 1, ((Q 0).datum z).Limit}
        {t' : ∀ z : closedBall (0 : ℂ) 1, ((Q 1).datum z).Limit} {u u'}
        {J C₁ : ∀ z : closedBall (0 : ℂ) 1, DataPath.CopiesAt
          (IntervalFunctions g Z.α Z.β) (Q 0) (Q 1) z →L[ℝ]
            DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) (Q 0) (Q 1) z} {f},
      DataPath.AreSignsOver (Q 0) (Q 1) (closedBall 0 1) Z.green t t' u u' J C₁ f →
      (∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField o, G.form = N.form ∧ G'.form = N.form ∧
        ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
          N.IsExchange s Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (C₁ z)) →
      ∀ {γ : ℝ → closedBall (0 : ℂ) 1}, ContDiff ℝ ∞ (fun v => (γ v : ℂ)) → ∀ {ψ : ℝ → ℝ},
      ContDiff ℝ ∞ ψ → (∀ v, ψ v ∈ Icc (0 : ℝ) 1) → ψ 0 = 0 → ψ 1 = 1 →
      (∀ v i, (Q i).frame (γ v) = fun l x => -(K i (3 + ψ v, 0)).frame l x) →
      ∀ {ℓ : unitInterval → closedBall (0 : ℂ) 1}, (∀ v, ℓ v = γ v) →
      ∀ {z₀ z₀' : MonopoleFloer.Field Y} {x₀ : ((Q 0).datum (ℓ 0)).Limit}
        {x₀' : ((Q 1).datum (ℓ 0)).Limit}
        {a₀ : MovedEnd (IntervalFunctions g Z.α Z.β)
          (Completion (SmoothSection ((Q 0).datum (ℓ 0)).pairs))}
        {a₀' : MovedEnd (IntervalFunctions g Z.α Z.β)
          (Completion (SmoothSection ((Q 1).datum (ℓ 0)).pairs))} {κ : ℝ},
      N.IsOwnEnd m r (K 0 (3, 0)) (t (ℓ 0)).term z₀ x₀ a₀ →
      N.IsOwnEnd m r (K 1 (3, 0)) (t' (ℓ 0)).term z₀' x₀' a₀' →
      ArePartnerPaths (greenSum Z.green (-((Q 0).datum (ℓ 0)).green (t (ℓ 0)).term))
        (greenSum Z.green (-((Q 1).datum (ℓ 0)).green (t' (ℓ 0)).term)) (J (ℓ 0)) (C₁ (ℓ 0))
          (a₀.path κ) (a₀'.path κ) →
      ∃ (z z' : ℝ → MonopoleFloer.Field Y) (x : ∀ v, ((Q 0).datum (ℓ v)).Limit)
        (x' : ∀ v, ((Q 1).datum (ℓ v)).Limit)
        (a₁ : MovedEnd (IntervalFunctions g Z.α Z.β)
          (Completion (SmoothSection ((Q 0).datum (ℓ 1)).pairs)))
        (a₁' : MovedEnd (IntervalFunctions g Z.α Z.β)
          (Completion (SmoothSection ((Q 1).datum (ℓ 1)).pairs))),
        z 0 = reverseField (fun _ => z₀) 0 ∧ z' 0 = reverseField (fun _ => z₀') 0 ∧ x 0 = x₀ ∧
        x' 0 = x₀' ∧
        N.IsCarriedEnd m r (R 0) (fun v => K 0 (3 + ψ v, 0)) (Q := Q 0) (γ := fun v => ℓ v)
          (fun v => (t (ℓ v)).term) z x a₀ a₁ ∧
        N.IsCarriedEnd m r (R 1) (fun v => K 1 (3 + ψ v, 0)) (Q := Q 1) (γ := fun v => ℓ v)
          (fun v => (t' (ℓ v)).term) z' x' a₀' a₁' ∧
        DataPath.AreAgreeingEnds Z.green t t' J C₁ f ℓ a₀.β₁ a₀'.β₁ x x' (a₀.path κ) (a₀'.path κ)
          (a₁.path κ) (a₁'.path κ) := by
  refine (N.exists_isCarriedEnd hs hw hd hε hμ hx₀ hsH hHB hH hF₀ hF hm hm1 hmN hj hK hZ₁ hZN).elim
    fun R hR => ⟨R, hR.1, ?_⟩
  intro Z hZ r hr Q p hL t t' u u' J C₁ f hf hJ γ hγ ψ hψ hψ01 hψ0 hψ1 hγK ℓ hℓ z₀ z₀' x₀ x₀' a₀ a₀'
    κ h₀ h₀' hp
  exact exists_areAgreeingEnds_of_way hℓ (fun g₀ g₀' hq => hR.2 hZ hL hf hJ hγ (fun v => (γ v).2) hψ
    hψ01 hψ0 hψ1 hγK hr g₀ g₀' hq) h₀ h₀' hp

end SeibergWitten.HeegaardPlug
