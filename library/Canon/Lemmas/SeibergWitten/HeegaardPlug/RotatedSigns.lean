/-
The signs of pairs of static ends do not see rotations of the cores.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovingPairs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwapMatrix
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueExchange

/-!
# Signs for rotated exchanges

Two copies of the plug can be exchanged in many ways, since the cores of all handles of one kind may
be mixed by an orthogonal matrix. A path of rotations leads from the exchange which preserves all
cores to the one which swaps two of them. So for both exchanges two pairs of static ends have signs
with the same product.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.ArePartners`: static ends which are partners
  for all these exchanges.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.AreStopSigns.mul_eq_mul`: **the signs for both exchanges
  have the same product.**
-/

open HeegaardFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {n₀ : ℕ} {s : FineScale w d}

/-- The static ends `l` and `l'` are partners at the scale `r`, for all exchanges which mix cores of
one kind. -/
def AlignedField.StripLabel.ArePartners (Q : DataPath Y) (r : ℝ) (Z : StripSize (E.genus + 1 - 1))
    (l l' : N.StripLabel Ω s n₀ Q.direction) : Prop :=
  ∀ t t' a a', l.IsPath Q r Z r (Q.datum r).massTerm t a →
    l'.IsPath Q r Z r (Q.datum r).massTerm t' a' → ∀ C₀ ∈ Matrix.orthogonalGroup _ ℝ,
      (∀ i j, C₀ i j ≠ 0 → i.isLeft = j.isLeft) → ∀ J C, N.IsExchange s Z N.toExactField
        N.toExactField C₀ (Q.datum r).massTerm (Q.datum r).massTerm J C →
          ArePartnerPaths ((Q.datum r).besideStrip Z (Q.datum r).massTerm)
            ((Q.datum r).besideStrip Z (Q.datum r).massTerm) J C (a.path (Z.M / Z.r))
              (a'.path (Z.M / Z.r))

/-- The path of the limits of a label begins at the limit of the label. -/
theorem AlignedField.StripLabel.IsPath.path_zero {m : Y → Fin 3 → ℝ} {l : N.StripLabel Ω s n₀ m}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V}
    {Z : StripSize (E.genus + 1 - 1)} {r : ℝ} {β : (Q.datum v).ZeroTerm} {t : (Q.datum v).Limit}
    {a : MovedEnd _ _} (h : l.IsPath Q v Z r β t a) :
    a.path (Z.M / Z.r) 0 = (Q.datum v).besideLimit Z β (StripLabel.term Z) (l, t) :=
  (a.path _).source.trans (congrArg₂ (fun b c => termSum b (ContinuousLinearMap.adjoint c))
    (h.2.isStaticEnd.stripTerm_eq 0).symm h.2.start_eq)

/-- `P` is the path of the limits of the label `l`, whose monopole has the degree `k`. -/
private def IsEndPath (Q : DataPath Y) (r : ℝ) (Z : StripSize (E.genus + 1 - 1))
    (l : N.StripLabel Ω s n₀ Q.direction)
    (P : LimitPath ((Q.datum r).besideLimit Z (Q.datum r).massTerm
      fun l : N.StripLabel Ω s n₀ Q.direction => l.term Z)) (k : ℤ) : Prop :=
  ∃ t a, l.IsPath Q r Z r (Q.datum r).massTerm t a ∧ P.1 = ((l, t), ⇑(a.path (Z.M / Z.r))) ∧
    (Q.datum r).HasDegree (reverseField (fun _ => l.curve.monopole r) 0) k

private theorem exists_isEndPath {Q : DataPath Y} {r : ℝ} {Z : StripSize (E.genus + 1 - 1)}
    {l : N.StripLabel Ω s n₀ Q.direction} (h : ∃ t a, l.IsPath Q r Z r (Q.datum r).massTerm t a) :
    ∃ P k, IsEndPath Q r Z l P k := by
  obtain ⟨t, a, h⟩ := h
  obtain ⟨-, h1, -⟩ := h.2.isLimitAt
  have h2 := (Q.datum r).exists_hasFlow (SliceDatum.zeroPart_mem_symmOps h1)
  exact h2.elim fun k hk => ⟨⟨_, h.path_zero⟩, k, t, a, h, rfl, hk⟩

private theorem exists_arePairSigns {Q : DataPath Y} {r : ℝ}
    (hQ : Q.frame r = fun k y => -N.frame k y) {ρ : _} {C₀ : _}
    {S : StopEnd E × ℤ → StopEnd E → ℤˣ} (hS : N.AreStopSigns Ω n₀ s r Q Q r ρ ρ C₀ S)
    {Z : StripSize (E.genus + 1 - 1)} (hZ : N.IsStripSize s Z) {J C : _}
    (hJC : N.IsExchange s Z N.toExactField N.toExactField C₀ (Q.datum r).massTerm
      (Q.datum r).massTerm J C) :
    ∃ τ E', ArePairSigns (one_mul (1 : ℝ)) ((Q.datum r).besideStrip Z (Q.datum r).massTerm)
      ((Q.datum r).besideStrip Z (Q.datum r).massTerm) J C
        ((Q.datum r).besideLimit Z (Q.datum r).massTerm
          fun l : N.StripLabel Ω s n₀ Q.direction => l.term Z)
        ((Q.datum r).besideLimit Z (Q.datum r).massTerm
          fun l : N.StripLabel Ω s n₀ Q.direction => l.term Z)
        (N.endSigns Ω s n₀ Q.direction Z (Q.datum r) ρ)
        (N.endSigns Ω s n₀ Q.direction Z (Q.datum r) ρ) τ E' ∧
      ∀ (l l' : N.StripLabel Ω s n₀ Q.direction) p p' k k', l'.1.2 = 0 → IsEndPath Q r Z l p k →
        IsEndPath Q r Z l' p' k' → ArePartnerPaths ((Q.datum r).besideStrip Z (Q.datum r).massTerm)
          ((Q.datum r).besideStrip Z (Q.datum r).massTerm) J C p.1.2 p'.1.2 →
            E' p p' = ((k' / 2).negOnePow * S l.1 l'.1.1 : ℤˣ) := by
  have h1 := (hS Z hZ).2.2.2 N.toExactField N.toExactField rfl rfl hQ hQ J C hJC
  obtain ⟨τ, E', h2, h3⟩ := h1
  refine ⟨τ, E', h2, fun l l' p p' k k' hl h4 h5 h6 => ?_⟩
  obtain ⟨t, a, h7, h8, -⟩ := h4
  obtain ⟨t', a', h9, h10, h11⟩ := h5
  exact h3 l l' t t' a a' p p' k' hl h11 h7 h9 h8 h10 h6

private theorem mul_eq_mul_of_isEndPath {Q : DataPath Y} {r : ℝ}
    (hQ : Q.frame r = fun k y => -N.frame k y) {ρ : _} {B : unitInterval → _} (hB : Continuous B)
    {S S' : StopEnd E × ℤ → StopEnd E → ℤˣ} (hS : N.AreStopSigns Ω n₀ s r Q Q r ρ ρ (B 0) S)
    (hS' : N.AreStopSigns Ω n₀ s r Q Q r ρ ρ (B 1) S') {Z : StripSize (E.genus + 1 - 1)}
    (hZ : N.IsStripSize s Z)
    (hJ : ∀ θ, ∃ J C, N.IsExchange s Z N.toExactField N.toExactField (B θ) (Q.datum r).massTerm
      (Q.datum r).massTerm J C)
    {l₀ l₁ l₀' l₁' : N.StripLabel Ω s n₀ Q.direction} {p p' q q' k₀ k₁ k₀' k₁'}
    (hp : IsEndPath Q r Z l₀ p k₀) (hp' : IsEndPath Q r Z l₁ p' k₁) (hq : IsEndPath Q r Z l₀' q k₀')
    (hq' : IsEndPath Q r Z l₁' q' k₁') (hl : l₀'.1.2 = 0) (hl' : l₁'.1.2 = 0)
    (h₁ : ∀ θ J C, N.IsExchange s Z N.toExactField N.toExactField (B θ) (Q.datum r).massTerm
      (Q.datum r).massTerm J C →
        ArePartnerPaths ((Q.datum r).besideStrip Z (Q.datum r).massTerm)
          ((Q.datum r).besideStrip Z (Q.datum r).massTerm) J C p.1.2 q.1.2)
    (h₂ : ∀ θ J C, N.IsExchange s Z N.toExactField N.toExactField (B θ) (Q.datum r).massTerm
      (Q.datum r).massTerm J C →
        ArePartnerPaths ((Q.datum r).besideStrip Z (Q.datum r).massTerm)
          ((Q.datum r).besideStrip Z (Q.datum r).massTerm) J C p'.1.2 q'.1.2)
    (h₃ : ∀ θ J C, N.IsExchange s Z N.toExactField N.toExactField (B θ) (Q.datum r).massTerm
      (Q.datum r).massTerm J C →
        ArePartnerPaths ((Q.datum r).besideStrip Z (Q.datum r).massTerm)
          ((Q.datum r).besideStrip Z (Q.datum r).massTerm) J C p'.1.2 q.1.2) :
    S l₀.1 l₀'.1.1 * S l₁.1 l₁'.1.1 = S' l₀.1 l₀'.1.1 * S' l₁.1 l₁'.1.1 := by
  have h4 := AlignedField.exists_continuous_isExchange hB hJ
  obtain ⟨J, C, hJ, hC, hJC⟩ := h4
  have h5 := exists_arePairSigns hQ hS hZ (hJC 0)
  have h6 := exists_arePairSigns hQ hS' hZ (hJC 1)
  obtain ⟨τ, e, he, h5⟩ := h5
  obtain ⟨τ', e', he', h6⟩ := h6
  have h7 := he.mul_eq_mul hJ hC (fun θ => (hJC θ).isComplexFor) he' (p := p) (p' := p') (q := q)
    (q' := q') (fun θ => h₁ θ _ _ (hJC θ)) (fun θ => h₂ θ _ _ (hJC θ)) (h₃ 0 _ _ (hJC 0))
  rw [h5 _ _ _ _ _ _ hl hp hq (h₁ 0 _ _ (hJC 0)), h5 _ _ _ _ _ _ hl' hp' hq' (h₂ 0 _ _ (hJC 0)),
    h6 _ _ _ _ _ _ hl hp hq (h₁ 1 _ _ (hJC 1)), h6 _ _ _ _ _ _ hl' hp' hq' (h₂ 1 _ _ (hJC 1))] at h7
  rw [← Units.val_mul, ← Units.val_mul] at h7
  have h8 := Units.ext h7
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (S' _ _)] at h8
  exact mul_left_cancel h8

/-- **The signs of two pairs of static ends have the same product** whether all cores are preserved
or two of them are swapped. -/
theorem AlignedField.AreStopSigns.mul_eq_mul {Q : DataPath Y} {r : ℝ}
    (hQ : Q.frame r = fun k y => -N.frame k y) {ρ : _}
    {i j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)} (hij : i.isLeft = j.isLeft)
    {S S' : StopEnd E × ℤ → StopEnd E → ℤˣ}
    (hS : N.AreStopSigns Ω n₀ s r Q Q r ρ ρ (swapMatrix i j) S)
    (hS' : N.AreStopSigns Ω n₀ s r Q Q r ρ ρ 1 S') {Z : StripSize (E.genus + 1 - 1)}
    (hZ : N.IsStripSize s Z)
    (hJ : ∀ C₀ ∈ Matrix.orthogonalGroup _ ℝ, (∀ i j, C₀ i j ≠ 0 → i.isLeft = j.isLeft) →
      ∃ J C, N.IsExchange s Z N.toExactField N.toExactField C₀ (Q.datum r).massTerm
        (Q.datum r).massTerm J C)
    {p p' q q' : N.StripLabel Ω s n₀ Q.direction} (hq : q.1.2 = 0) (hq' : q'.1.2 = 0)
    (hP : ∀ l, l = p ∨ l = p' ∨ l = q ∨ l = q' →
      ∃ t a, l.IsPath Q r Z r (Q.datum r).massTerm t a)
    (h₁ : p.ArePartners Q r Z q) (h₂ : p'.ArePartners Q r Z q') (h₃ : p'.ArePartners Q r Z q) :
    S p.1 q.1.1 * S p'.1 q'.1.1 = S' p.1 q.1.1 * S' p'.1 q'.1.1 := by
  obtain ⟨B, hB, hB0, hB1, hBθ⟩ := exists_continuous_swapMatrix i j
  have hB' (θ) : ∀ k l, B θ k l ≠ 0 → k.isLeft = l.isLeft := fun k l hkl => by
    obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (hBθ θ).2 k l hkl
    exacts [rfl, hij, hij.symm]
  have h4 (l) (hl : l = p ∨ l = p' ∨ l = q ∨ l = q') := exists_isEndPath (hP l hl)
  choose R k h4 using h4
  have h5 {l l'} (hl : l = p ∨ l = p' ∨ l = q ∨ l = q') (hl' : l' = p ∨ l' = p' ∨ l' = q ∨ l' = q')
      (h : l.ArePartners Q r Z l') (θ) (J C)
      (hJC : N.IsExchange s Z N.toExactField N.toExactField (B θ) (Q.datum r).massTerm
        (Q.datum r).massTerm J C) :
      ArePartnerPaths ((Q.datum r).besideStrip Z (Q.datum r).massTerm)
          ((Q.datum r).besideStrip Z (Q.datum r).massTerm) J C (R l hl).1.2 (R l' hl').1.2 := by
    have h6 := h4 l hl
    have h7 := h4 l' hl'
    obtain ⟨t, a, h8, h9, -⟩ := h6
    obtain ⟨t', a', h10, h11, -⟩ := h7
    rw [h9, h11]
    exact h _ _ _ _ h8 h10 _ (hBθ θ).1 (hB' θ) _ _ hJC
  exact (mul_eq_mul_of_isEndPath hQ hB (hB0.symm ▸ hS') (hB1.symm ▸ hS) hZ
    (fun θ => hJ _ (hBθ θ).1 (hB' θ)) (h4 _ (.inl rfl)) (h4 _ (.inr (.inl rfl)))
      (h4 _ (.inr (.inr (.inl rfl)))) (h4 _ (.inr (.inr (.inr rfl)))) hq hq' (h5 _ _ h₁) (h5 _ _ h₂)
        (h5 _ _ h₃)).symm

end SeibergWitten.HeegaardPlug
