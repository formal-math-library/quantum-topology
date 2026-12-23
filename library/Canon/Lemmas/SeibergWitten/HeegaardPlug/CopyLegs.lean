/-
The leg of copies in the closed ways of two turns.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiesSquare
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopyEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerExchange

/-!
# The leg of copies

Two copies of a Heegaard plug turn one handle each. On the last leg of both ways the field is copied
by the turn. Ends of monopoles of both copies which are partners are carried along this leg, and
they stay partners. The signs which agree with complex ones agree along the leg.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_isCarriedEnd`: **the leg of copies.**
-/

open ContinuousLinearMap Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open Metric SeibergWitten.VortexSurface SymmetricProductSpace Topology UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold Matrix Quaternion
open private StripSize.isStatic_green from Canon.Lemmas.SeibergWitten.VortexSurface.PartnerExchange

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {S : Type*} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {ι : S → Y} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

set_option maxHeartbeats 1000000 in -- the types of the ends and of their signs are long
/-- **The leg of copies**: ends of both copies are carried along it, with turns `R i` of the frames,
and if they are partners at the beginning, they are partners at the end. -/
theorem AlignedField.exists_isCarriedEnd (N : AlignedField F A H P ν ε δ μ B) {s : FineScale w d}
    (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hε : ε < 1 / 2) (hμ : 0 < μ)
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
    ∀ {Z : StripSize g} (_ : N.IsStripSize s Z) {Q : Fin 2 → DataPath Y ℂ}
      {p : Fin 3 → closedBall (0 : ℂ) 1} (_ : N.IsLegDisc m j K Q p)
      {t : ∀ z : closedBall (0 : ℂ) 1, ((Q 0).datum z).Limit}
      {t' : ∀ z : closedBall (0 : ℂ) 1, ((Q 1).datum z).Limit} {u u'}
      {J C : ∀ z : closedBall (0 : ℂ) 1,
        DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) (Q 0) (Q 1) z →L[ℝ]
          DataPath.CopiesAt (IntervalFunctions g Z.α Z.β) (Q 0) (Q 1) z} {f}
      (_ : DataPath.AreSignsOver (Q 0) (Q 1) (closedBall 0 1) Z.green t t' u u' J C f)
      (_ : ∀ z : closedBall (0 : ℂ) 1, ∃ G G' : ExactField o, G.form = N.form ∧ G'.form = N.form ∧
        ((Q 0).frame z = fun k y => -G.frame k y) ∧ ((Q 1).frame z = fun k y => -G'.frame k y) ∧
          N.IsExchange s Z G G' (swapMatrix (j 0) (j 1)) (t z).term (t' z).term (J z) (C z))
      {γ : ℝ → ℂ} (_ : ContDiff ℝ ∞ γ) (hγ1 : ∀ v, γ v ∈ closedBall (0 : ℂ) 1) {ψ : ℝ → ℝ}
      (_ : ContDiff ℝ ∞ ψ) (_ : ∀ v, ψ v ∈ Icc (0 : ℝ) 1) (_ : ψ 0 = 0) (_ : ψ 1 = 1)
      (_ : ∀ v i, (Q i).frame (γ v) = fun l x => -(K i (3 + ψ v, 0)).frame l x)
      {r : ℝ} (_ : 0 < r) {z₀ z₀' : MonopoleFloer.Field Y} {x₀ : ((Q 0).datum (γ 0)).Limit}
      {x₀' : ((Q 1).datum (γ 0)).Limit}
      {a₀ : MovedEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection ((Q 0).datum (γ 0)).pairs))}
      {a₀' : MovedEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection ((Q 1).datum (γ 0)).pairs))}
      {κ : ℝ} (_ : N.IsOwnEnd m r (K 0 (3, 0)) (t ⟨γ 0, hγ1 0⟩).term z₀ x₀ a₀)
      (_ : N.IsOwnEnd m r (K 1 (3, 0)) (t' ⟨γ 0, hγ1 0⟩).term z₀' x₀' a₀')
      (_ : ArePartnerPaths (greenSum Z.green (-((Q 0).datum (γ 0)).green (t ⟨γ 0, hγ1 0⟩).term))
        (greenSum Z.green (-((Q 1).datum (γ 0)).green (t' ⟨γ 0, hγ1 0⟩).term)) (J ⟨γ 0, hγ1 0⟩)
          (C ⟨γ 0, hγ1 0⟩) (a₀.path κ) (a₀'.path κ)),
    ∃ (z z' : ℝ → MonopoleFloer.Field Y) (x : ∀ v : unitInterval, ((Q 0).datum (γ v)).Limit)
      (x' : ∀ v : unitInterval, ((Q 1).datum (γ v)).Limit)
      (a₁ : MovedEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection ((Q 0).datum (γ 1)).pairs)))
      (a₁' : MovedEnd (IntervalFunctions g Z.α Z.β)
        (Completion (SmoothSection ((Q 1).datum (γ 1)).pairs))),
      z 0 = reverseField (fun _ => z₀) 0 ∧ z' 0 = reverseField (fun _ => z₀') 0 ∧ x 0 = x₀ ∧
      x' 0 = x₀' ∧
      N.IsCarriedEnd m r (R 0) (fun v => K 0 (3 + ψ v, 0)) (γ := fun v => γ v)
        (fun v => (t ⟨γ v, hγ1 v⟩).term) z x a₀ a₁ ∧
      N.IsCarriedEnd m r (R 1) (fun v => K 1 (3 + ψ v, 0)) (γ := fun v => γ v)
        (fun v => (t' ⟨γ v, hγ1 v⟩).term) z' x' a₀' a₁' ∧
      ArePartnerPaths (greenSum Z.green (-((Q 0).datum (γ 1)).green (t ⟨γ 1, hγ1 1⟩).term))
        (greenSum Z.green (-((Q 1).datum (γ 1)).green (t' ⟨γ 1, hγ1 1⟩).term)) (J ⟨γ 1, hγ1 1⟩)
          (C ⟨γ 1, hγ1 1⟩) (a₁.path κ) (a₁'.path κ) ∧
      AgreeAlong
        (fun v => copiesEquiv _ _ ((Q 0).sliceChange (γ v) 0) ((Q 1).sliceChange (γ v) 0)) 1
        (fun v => copiesGreen Z.green (-((Q 0).datum (γ v)).green (t ⟨γ v, hγ1 v⟩).term) Z.green
          (-((Q 1).datum (γ v)).green (t' ⟨γ v, hγ1 v⟩).term))
        (fun v => termSum (termSum a₀.β₁ (adjoint ((t ⟨γ v, hγ1 v⟩).term - (x v).term)))
          (termSum a₀'.β₁ (adjoint ((t' ⟨γ v, hγ1 v⟩).term - (x' v).term))))
        (f ⟨γ 0, hγ1 0⟩ (besidePath (J ⟨γ 0, hγ1 0⟩) (C ⟨γ 0, hγ1 0⟩) ⇑(a₀.path κ) ⇑(a₀'.path κ)))
        (f ⟨γ 1, hγ1 1⟩
          (besidePath (J ⟨γ 1, hγ1 1⟩) (C ⟨γ 1, hγ1 1⟩) ⇑(a₁.path κ) ⇑(a₁'.path κ))) := by
  refine (N.exists_carriesEnds hμ.ne' (by linarith) hsH hHB hH hm hm1 hmN).elim fun φ hφ => ?_
  refine (Classical.axiomOfChoice fun i => hφ (hK i) (hZ₁ i) (hZN i)).elim fun R hR => ?_
  refine ⟨R, fun i => ⟨(hR i).1, (hR i).2.1, (hR i).2.2.1⟩, ?_⟩
  intro Z hZ Q p hL t t' u u' J C f hf hJ γ hγ hγ1 ψ hψ hψ01 hψ0 hψ1 hγK r hr z₀ z₀' x₀ x₀' a₀ a₀'
    κ h₀ h₀' hp
  refine ((hR 0).2.2.2 (hL.direction_eq 0) (hL.form_eq 0) hf.isMovingLimit hf.isSymmetric hγ hγ1 hψ
    hψ01 hψ0 hψ1 (fun v => hγK v 0) hr h₀).elim fun z h1 => h1.elim fun x h1 => h1.elim fun e h1 =>
    h1.elim fun V h1 => h1.elim fun ξ h1 => h1.elim fun I h1 => ?_
  refine ((hR 1).2.2.2 (hL.direction_eq 1) (hL.form_eq 1) hf.isMovingLimit' hf.isSymmetric' hγ hγ1
    hψ hψ01 hψ0 hψ1 (fun v => hγK v 1) hr h₀').elim fun z' h2 => h2.elim fun x' h2 =>
    h2.elim fun e' h2 => h2.elim fun V' h2 => h2.elim fun ξ' h2 => h2.elim fun I' h2 => ?_
  refine ⟨z, z', x, x', e 1, e' 1, h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.2.1, h2.2.2.2.1, ?_⟩
  have h3 : Z.α < Z.β := (hJ 0).elim fun _ h => h.elim fun _ h => h.2.2.2.2.elim fun h _ => h.lt
  have h4 := StripSize.isStatic_green Z h3
  have h5 (w : closedBall (0 : ℂ) 1) :=
    (((Q 0).datum w).isStatic_green (hf.isSymmetric w) (t w).isInvertible_line).neg
  have h5' (w : closedBall (0 : ℂ) 1) :=
    (((Q 1).datum w).isStatic_green (hf.isSymmetric' w) (t' w).isInvertible_line).neg
  have h6 := (Q 0).continuous_green 0 continuous_subtype_val hf.isMovingLimit
    fun w => (t w).isInvertible_line
  have h6' := (Q 1).continuous_green 0 continuous_subtype_val hf.isMovingLimit'
    fun w => (t' w).isInvertible_line
  have h7 := N.exists_square hZ hs hw hd hε hμ hx₀ hsH hHB hH hF₀ hF hmN hj hK hZ₁ hL
    hf.isMovingLimit hf.isMovingLimit' hJ hγ hγ1 hψ hψ01 hψ0 hψ1 hγK h1.2.2.2.2.2.2.1
    h2.2.2.2.2.2.2.1
    h1.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2.2
  have h8 := hf.areCopiesSigns.agreeAlong_of_carriesEnds (κ := κ) hf.areCopiesStructures
    (one_div_pos.2 Z.c_pos).ne' (neg_ne_zero.2 one_ne_zero) h4 h5 h4 h5'
    (h6.neg.congr fun _ => (map_neg _ _).symm) (h6'.neg.congr fun _ => (map_neg _ _).symm)
    (by fun_prop) h1.2.2.2.2.2.1 h2.2.2.2.2.2.1 h7
  have h9 := h1.2.2.2.2.1
  have h9' := h2.2.2.2.2.1
  have h10 := h1.2.2.1
  have h10' := h2.2.2.1
  clear h1 h2 hR hφ h7
  subst h10 h10'
  have h11 := h8 hp
  simp only [h9, h9'] at h11
  refine ⟨?_, ?_⟩
  · exact h11.1
  · exact h11.2

end SeibergWitten.HeegaardPlug
