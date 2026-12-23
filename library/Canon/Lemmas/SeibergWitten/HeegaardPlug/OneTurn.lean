/-
The entry of one turn about a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedEntries
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StraightTurn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnStars

/-!
# The entry of one turn

One turn about a handle leads from one still field to another one. The normal maps through the field
of the plug have an entry between the generators with one label. It is the product of the entries of
the seven parts of the closed way.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.hasTurn`
-/

open HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {S : Type*}
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) Y} {ι : S → Y}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **The entry of one turn** is the product of the entries of the parts of the closed way. -/
theorem AlignedField.IsTurnWay.hasTurn {N : AlignedField F A H P ν ε δ μ B}
    {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
    {G G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {K K' : ℝ × ℝ → ExactField o}
    (hN : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K') {m : Y → Fin 3 → ℝ} {r : ℝ}
    {X X' : DataPath Y (ℝ × ℝ)} (hX : IsFieldFamily m r K X) (hX' : IsFieldFamily m r K' X')
    {Λ : Type*} {act : Λ → ℝ} {lab : GradedLabel act → Set (MonopoleFloer.Field Y)} {t h : ℝ}
    (hC : X.HasPathWays (Icc 0 6 ×ˢ Icc 0 1) h lab t)
    (hC' : X'.HasPathWays (Icc 0 7 ×ˢ Icc 0 1) h lab t) {Q : DataPath Y}
    (hQ : Q.frame r = fun k y => -G₁.frame k y) (hm : Q.direction = m)
    (h0 : Q.HasSegment r h (r • G.field) (r • G₀.field) lab t)
    (h1 : Q.HasSegment r h (r • G.field) (r • G₁.field) lab t) {l : Λ} (hl : act l ≤ t)
    {σ : SignSystem act t} {σ' : (Y → Fin 3 → ℝ) → GeneratorSigns (Q.datum r) lab t}
    (hσ : ∀ {w : ℝ × ℝ → Y → Fin 3 → ℝ} (hw : Q.AreForms r w) p X g μ, σ' (w p) X g μ →
      σ _ _ (X.on hw p) g μ) {c : Fin 7 → ℤ}
    (h2 : ∀ k : Fin 6, X.HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab l σ (k, 0) (k + 1, 0) (c k.castSucc))
    (h3 : X'.HasEntry (Icc 0 7 ×ˢ Icc 0 1) h lab l σ (6, 1) (7, 1) (c (Fin.last 6)))
    (h4 : ∀ k : Fin 6, X.HasOnly lab l σ (k + 1, 0)) :
    Q.HasTurn r h (r • G.field) (r • G₁.field) (r • G₀.field) l σ' (∏ k, c k) :=
  hN.isStraightWay.hasTurn (fun p => ⟨(hX'.eq p).1.trans (by rw [hN.isStraightWay.frame_eq, hQ]),
    (hX'.eq p).2⟩) (hX'.direction_eq.trans hm.symm) hC' h0 h1 hl hσ
      (hN.isCopyWay.hasEntry hN.isStraightWay hX.eq hX'.eq (hX.direction_eq.trans
        hX'.direction_eq.symm) hC hC' hl h2 h3 h4)

end SeibergWitten.HeegaardPlug
