/-
Changes of the upper circles near long necks on any surface, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LowerNeckSquares
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.UpperNeckHoms

/-!
# Signed squares of a long neck for the upper circles

The third family of a long neck is that of the lower circles, and the first two are upper ones.
Changes of the upper circles commute with the signed maps that add a crossing of the torus.

## Main results

* `RefinedNotions.SignedNaturality.IsLongNeck.eventually_hasUpperSquare`: the squares.
-/

open CategoryTheory Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove
open FurtherProofs.NeckTriangles RefinedNotions.SignedNecks
open FarFloer.Signs hiding crossAngle
open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D W : MultiDiagram 3} {V : ∀ i j, Set (D.Generator i j)} {Δ : MultiAnalyticData D}
  {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn} {δ : Fin 3 → Circle → AngleTorus}
  {Δ₁ : MultiAnalyticData W} {J₁ : Fin 3 → Fin 3 → W.PathOn}
  {o : ∀ i j, D.Generator i j → ∀ p ∈ range (δ i) ∩ range (δ j), W.Generator i j}

/-- **The complexes near the reversed paths of a long neck** are those of the surface, with the
signs of the last crossings. -/
theorem IsLongNeck.eventually_isCarriedBy_reverse (h : IsLongNeck V Δ J K δ W Δ₁ J₁ o)
    (hk : D.k = 1) {i j : Fin 3} (hij : i < j) {N : ℕ}
    (hN : HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hV : ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j) {m : Fin D.k} {m' : Fin W.k}
    {u : C(D.Surface, Circle)} {u' : C(W.Surface, Circle)} (hu : IsMapAbove u u')
    {A : Set (Fin D.d → Circle → D.Surface)} {A' : Set (Fin W.d → Circle → W.Surface)}
    (hA : ∀ i, D.curve i ∈ A ↔ W.curve i ∈ A') {S' : Set (W.Generator j i)}
    (hS : ∀ x p hp, o j i x p hp ∈ S' ↔ x ∈ swapSet (V i j)) {p : AngleTorus}
    (hp : p ∈ range (δ j) ∩ range (δ i)) (hall : ∀ r ∈ range (δ j) ∩ range (δ i), r = p) :
    ∀ᶠ P in nearPaths Δ₁ hij.ne' (orderedPath J₁ j i), ∀ ι : swapSet (V i j) → S',
      (∀ x, (ι x).1 = o j i x.1 p hp) →
      (((absoluteRule _ _).twist (classTwist u A)).pathComplex m (orderedPath J j i)
        (swapSet (V i j))).IsCarriedBy
        (((absoluteRule _ _).twist (classTwist u' A')).pathComplex m' P S') ι
          fun x => lastSign (crossingFrame (W.curve j) (W.curve i) (ι x).1.1).1 := by
  obtain @⟨T, hT, J, K, S, B, C, O, ρ, t, χ, c, hc, hdis, β, Δ', J', K', Θ, h, hd, hs, hρ⟩ := h
  obtain ⟨hW, hW'⟩ := hu.apply
  have : Subsingleton (Fin D.k) := hk ▸ inferInstance
  obtain rfl : m' = m := this.elim m' m
  have e : ∀ {n : ℕ} {M : MultiDiagram n} (J : Fin n → Fin n → M.PathOn) {i j : Fin n}, i < j →
      orderedPath J j i = fun s => J i j (1 - s) := fun J _ _ h => if_neg h.not_gt
  rw [e J hij, e J' hij]
  filter_upwards [eventually_isCarriedBy_lift_reverse h hd hT hk hW hW' hA rfl rfl hij hρ.le hN hV
    hS hp hall] with P hP ι hι
  obtain rfl : ι = AreAbove.lift hS hp := funext fun x => Subtype.ext (hι x)
  have he := fun x => lastSign_overGenerator hc hdis (T := T) (i := j) (j := i) x hp
  simp only [AreAbove.lift, he]
  exact hP

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Changes of the upper circles** commute with the maps `x ↦ x × {q}` and `x ↦ x × {r}` near a
long neck. -/
theorem IsLongNeck.eventually_hasUpperSquare (h : IsLongNeck V Δ J K δ W Δ₁ J₁ o) (hk : D.k = 1)
    {N : ℕ} (hN : HasLowTriangleBound D V N)
    (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j) {m : Fin D.k}
    {m' : Fin W.k} (hVm : V 0 1 = torsionGenerators D m 0 1) {u : C(D.Surface, Circle)}
    {u' : C(W.Surface, Circle)} (hu : IsMapAbove u u')
    {A : Set (Fin D.d → Circle → D.Surface)} {A' : Set (Fin W.d → Circle → W.Surface)}
    (hA : ∀ i, D.curve i ∈ A ↔ W.curve i ∈ A')
    (htop : ((absoluteRule _ _).twist (classTwist u A)).HasHatTop m 0 1 (J 0 1)) {q r : AngleTorus}
    (hq : q ∈ range (δ 2) ∩ range (δ 1)) (hr : r ∈ range (δ 2) ∩ range (δ 0))
    {S₁' : Set (W.Generator 2 0)} {S₃' : Set (W.Generator 2 1)}
    (h₁ : ∀ x p hp, o 2 0 x p hp ∈ S₁' ↔ x ∈ swapSet (V 0 2))
    (h₃ : ∀ x p hp, o 2 1 x p hp ∈ S₃' ↔ x ∈ swapSet (V 1 2))
    (H : IsUpperCorner D m (swapSet (V 0 2)) (swapSet (V 1 2))) (H' : IsUpperCorner W m' S₁' S₃') :
    ∀ᶠ P in nearPaths Δ₁ (i := 2) (j := 0) (by decide) (orderedPath J₁ 2 0) ×ˢ
        nearPaths Δ₁ (i := 2) (j := 1) (by decide) (orderedPath J₁ 2 1),
      Δ₁.IsRegularPath 3 2 0 (by decide) P.1 → Δ₁.IsRegularPath 3 2 1 (by decide) P.2 →
      ∀ (ι₁ : swapSet (V 0 2) → S₁') (ι₃ : swapSet (V 1 2) → S₃'),
        (∀ x, (ι₁ x).1 = o 2 0 x.1 r hr) → (∀ x, (ι₃ x).1 = o 2 1 x.1 q hq) →
        SignRule.HasUpperSquare ((absoluteRule _ _).twist (classTwist u A))
          ((absoluteRule _ _).twist (classTwist u' A')) m m' H.product.ne.2.1 H.product.ne.2.1 ι₁ ι₃
          (fun x => lastSign (crossingFrame (W.curve 2) (W.curve 0) (ι₁ x).1.1).1)
          (fun x => lastSign (crossingFrame (W.curve 2) (W.curve 1) (ι₃ x).1.1).1) Δ Δ₁
          (orderedPath J 2 0) (orderedPath J 2 1) P.1 P.2 := by
  obtain @⟨T, hT, J, K, S, B, C, O, ρ, t, χ, c, hc, hdis, β, Δ', J', K', Θ, h, hd, hs, hρ⟩ := h
  obtain ⟨hW, hW'⟩ := hu.apply
  have : Subsingleton (Fin D.k) := hk ▸ inferInstance
  obtain rfl : m' = m := this.elim m' m
  filter_upwards [SignedNaturality.eventually_hasUpperSquare h hd hT hk hW hW' hA rfl rfl hs hρ hN
    hN' hV hVm htop hq hr h₁ h₃ H H'] with P hP h1 h2 ι₁ ι₃ e₁ e₃
  obtain rfl : ι₁ = AreAbove.lift h₁ hr := funext fun x => Subtype.ext (e₁ x)
  obtain rfl : ι₃ = AreAbove.lift h₃ hq := funext fun x => Subtype.ext (e₃ x)
  exact (hP h1 h2).of_eq (fun x => lastSign_overGenerator hc hdis x.1 hr)
    fun x => lastSign_overGenerator hc hdis x.1 hq

end RefinedNotions.SignedNaturality
