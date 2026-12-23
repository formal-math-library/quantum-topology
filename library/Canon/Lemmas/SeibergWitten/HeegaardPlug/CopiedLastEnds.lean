/-
The last one of the ends which are carried along copies of a fine field.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LimitFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.CopiedCouplings

/-!
# The last end along copies

An end is carried along copies of a fine field.  Then its last copy is the end of the last monopole.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.isCarriedEnd_of_carriesEnd`
-/

open Manifold MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {ι : S → Y} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}
  {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V}

/-- **The last end** along copies is the end of the last monopole. -/
theorem AlignedField.isCarriedEnd_of_carriesEnd {N : AlignedField F A H P ν ε δ μ B}
    {m : Y → Fin 3 → ℝ} {r : ℝ} {R : FrameTurn Y} {K : ℝ → ExactField o} {γ : unitInterval → V}
    -- the isometries of pairs along the copies
    {X : DataPath Y} {Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {I : ℝ → PairIso Y Y} (hXm : X.direction = m)
    (hXK : ∀ v ∈ Icc (0 : ℝ) 1, X.frame v = (fun k y => -(K v).frame k y) ∧
      X.form v = r • (K v).field) (hX : X.IsCopied Φ)
    (hI : ∀ v, (I v).CarriesGradient (X.isLocalFrameOn 0) (X.datum 0).field
      (X.datum 0).perturbation (X.isLocalFrameOn v) (X.datum v).field (X.datum v).perturbation)
    (hI0 : ∀ z, (I 0).pair z = z)
    (hIs : ∀ z, IsSmoothField z → IsSmoothFamily fun v => (I v).pair z)
    (hR : ∀ V r, R.pair V r = fun q => (I 1).value q (V r ((I 1).map q)))
    (hR' : ∀ (z : MonopoleFloer.Field Y) q, imQ ((oppositeField ((I 1).pair z)).1 q) =
        R.form (fun _ q => imQ ((oppositeField z).1 q)) 0 q ∧
      (oppositeField ((I 1).pair z)).2 q = R.spinor (fun _ => (oppositeField z).2) 0 q)
    -- the limits of the monopoles
    (hQ : Q.direction = m) (hQK : Q.frame (γ 1) = fun k y => -(K 1).frame k y)
    {β : ∀ v, (Q.datum (γ v)).ZeroTerm} (hβ : ((Q.datum (γ 1)).line (.const ℝ (β 1))).IsInvertible)
    {z : MonopoleFloer.Field Y} {x : ∀ v, (Q.datum (γ v)).Limit}
    (hx : ∀ v : unitInterval, (Q.datum (γ v)).IsLimitAt (r • (K v).field) ((I v).pair z) (x v))
    (hxm : Q.IsMovingLimit γ x) {T₁ : C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (hT₁ : (x 1).term = (Q.datum (γ 1)).fieldTerm T₁)
    -- the ends
    {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {s₀ : MovedEnd H₁ (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
    {s₁ : MovedEnd H₁ (Completion (SmoothSection (Q.datum (γ 1)).pairs))}
    {G : PathOperator (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
    {G' : PathOperator (Completion (SmoothSection (Q.datum (γ 1)).pairs))}
    {U : unitInterval → Completion (SmoothSection (Q.datum (γ 0)).pairs) ≃L[ℝ]
      Completion (SmoothSection (Q.datum (γ 1)).pairs)} (hU : CarriesEnd G G' U s₀ s₁)
    (hs : s₁.start = β 1 - (x 1).term)
    (hs' : ∀ θ : unitInterval, ∃ T' : C(Y, SpinorPair →L[ℝ] SpinorPair),
      s₁.terms θ = β 1 - (Q.datum (γ 1)).fieldTerm T' ∧
        ∀ q, T' q = (Q.datum (γ 1)).turnedPart (N.exchangeUnit (K 1).field)
          (N.exchangeUnit (N.inFrame (K 1)).field) T₁ θ q)
    (hUI : N.IsCopiedTurn (K 0) (K 1) (I 1)
      (U 1 : Completion (SmoothSection (Q.datum (γ 0)).pairs) →L[ℝ]
        Completion (SmoothSection (Q.datum (γ 1)).pairs)))
    -- the turns
    (hk : ∀ v, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.exchangeUnit (K v).field))
    (hn : ∀ v, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.exchangeUnit (N.inFrame (K v)).field)) {κ : ℝ}
    (hκ : 0 < κ) (hkn : ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ q,
      κ ≤ 1 + N.exchangeUnit (N.inFrame (K v)).field q ⬝ᵥ N.exchangeUnit (K v).field q)
    (hfn : ∀ q, 0 < 1 + N.exchangeUnit (N.inFrame (K 1)).field q ⬝ᵥ
      N.exchangeUnit (F.inFrame (K 1)).field q)
    (hkfn : ∀ q, N.exchangeUnit (K 1).field q = N.exchangeUnit (N.inFrame (K 1)).field q ∨
      N.exchangeUnit (F.inFrame (K 1)).field q = N.exchangeUnit (N.inFrame (K 1)).field q) :
    N.IsCarriedEnd m r R K β (fun v => (I v).pair z) x s₀ s₁ := by
  have hz : IsSmoothField z := by
    obtain ⟨-, h1, -⟩ := hx 0
    exact (congrArg IsSmoothField (hI0 z)).mp h1
  refine ⟨⟨X, Φ, I, hXm, hXK, hX, hI, hIs z hz, fun v => congrArg _ (hI0 z).symm⟩, fun q => ?_, hx,
    hxm, fun v => ?_, ?_, hU.β₁_eq, ?_⟩
  · have h1 := hR' ((I 0).pair z) q
    rwa [hI0] at h1 ⊢
  · obtain ⟨h1, h2, -⟩ := hx v
    rw [(hx v).term_eq h1 h2]
    exact SliceDatum.isSymmetric_limitTerm _
  · refine isOwnEnd_of_terms_eq hQ hβ (hk 1) (hn 1) hκ (hkn 1 (.inr rfl)) hT₁ hQK ?_ hs hs'
    exact (congrArg (fun z => (Q.datum (γ 1)).IsLimitAt (r • (K 1).field) z (x 1))
      (oppositeField_oppositeField _).symm).mp (hx 1)
  · obtain ⟨q₀, q₁, h₀, h₁, h2, h3, M, M', hM, hM', h4⟩ := hUI
    exact DataPath.exists_isometry_of_carriesEnd h₀ h₁ h2 h3 (hk 0) (hn 0)
      (fun q => hκ.trans_le (hkn 0 (.inl rfl) q)) (hk 1) (hn 1)
      (fun q => hκ.trans_le (hkn 1 (.inr rfl) q)) hfn hkfn hM hM' hU h4 hR

end SeibergWitten.HeegaardPlug
