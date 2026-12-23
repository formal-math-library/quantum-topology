/-
Coupled operators which stay partners along a way of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ChangedPartners
import Canon.Lemmas.MonopoleFloer.Levels.MovingEnds
import Canon.Lemmas.MonopoleFloer.Lines.CarriedCopies

/-!
# Coupled operators along a way of data

The operators over the slices of two copies are coupled to strips. Along a way of data which is at
rest near the couplings, the couplings stay the same. Elsewhere the operators have a large mass, and
they are almost complex linear. Then the coupled operators over both copies stay partners.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.IsCarriedCoupling`: couplings and a way of data which is at
  rest near them.
* `FurtherProofs.MonopoleKnot.DataPath.carriedEnd`: the couplings at a place of this way.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_areCarriedEnds`: **they stay partners.**
-/

open Manifold Set UniformSpace
open ContinuousLinearMap (adjoint)
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **The couplings `e` along a way `s` of data** which is at rest near them. They belong to the
place `v₀`. The limits `x` have the parts `T₀` of order zero. At each place `v` this part moves
along `T v`, and near the couplings it comes to the part `S v` of the term `b v` at `v₀`. Elsewhere
the operators have a large mass, seen from the references `t`, and they are almost linear for `K v`.
-/
structure IsCarriedCoupling (P : DataPath Y V) (s : unitInterval → V)
    (K : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair)) (L O : Set Y) (θ : C(Y, ℝ)) (ε m : ℝ)
    (t x : ∀ v, (P.datum (s v)).Limit) {T₀ T₁ : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (T : ∀ v, Path (T₀ v) (T₁ v)) (S : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair))
    {v₀ : unitInterval} (b : unitInterval → (P.datum (s v₀)).ZeroTerm)
    (e : CoupledEnd H (Completion (SmoothSection (P.datum (s v₀)).pairs))) : Prop where
  continuous : Continuous fun p : unitInterval × unitInterval => T p.1 p.2
  term_eq (v : unitInterval) : (x v).term = (P.datum (s v)).fieldTerm (T₀ v)
  isChangedEnd (v : unitInterval) :
    P.IsChangedEnd L O θ ε (t v).term (t v₀).term (T₁ v) (S v) { e with β₂ := b v }
  isAlmostLinear (v : unitInterval) : IsAlmostLinear (K v) L m (T₁ v)
  eq (v : unitInterval) {y : Y} (hy : y ∈ O) : K v y = K v₀ y
  adjoint_eq (v z : unitInterval) :
    adjoint ((P.datum (s v)).fieldTerm (T v z)) = (P.datum (s v)).fieldTerm (T v z)
  isInvertible (v z : unitInterval) : (greenOperator (-(P.datum (s v)).green (t v).term)
    (.const ℝ ((t v).term - (P.datum (s v)).fieldTerm (T v z)))).IsInvertible

/-- The couplings `e` at the place `v` of a way `s` of data. -/
def carriedEnd (P : DataPath Y V) {s : unitInterval → V} (t : ∀ v, (P.datum (s v)).Limit)
    {T₀ T₁ : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair)} (T : ∀ v, Path (T₀ v) (T₁ v))
    {v₀ : unitInterval} (e : CoupledEnd H (Completion (SmoothSection (P.datum (s v₀)).pairs)))
    (v : unitInterval) : MovedEnd H (Completion (SmoothSection (P.datum (s v)).pairs)) :=
  e.moved (P.sliceChange (s v₀) (s v)).toContinuousLinearMap (P.partPath (t v).term (T v))

/-- Weaker bounds. -/
theorem IsChangedEnd.mono {P : DataPath Y V} {L O : Set Y} {θ : C(Y, ℝ)} {ε ε' : ℝ} {s t : V}
    {β : (P.datum s).ZeroTerm} {β₀ : (P.datum t).ZeroTerm}
    {T T₀ : C(Y, SpinorPair →L[ℝ] SpinorPair)}
    {e : CoupledEnd H (Completion (SmoothSection (P.datum t).pairs))}
    (h : P.IsChangedEnd L O θ ε β β₀ T T₀ e) (hε : ε ≤ ε') :
    P.IsChangedEnd L O θ ε' β β₀ T T₀ e :=
  { h with
    hasLargeMass := fun f => (h.hasLargeMass f).trans (by gcongr)
    exists_hasValuesIn := h.exists_hasValuesIn.imp fun _ h => ⟨h.1, h.2.trans hε⟩
    exists_hasValuesIn' := h.exists_hasValuesIn'.imp fun _ h => ⟨h.1, h.2.trans hε⟩ }

section One

variable {P : DataPath Y V} {s : unitInterval → V}
  {K : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair)} {L O : Set Y} {θ : C(Y, ℝ)} {ε m : ℝ}
  {t x : ∀ v, (P.datum (s v)).Limit} {T₀ T₁ : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair)}
  {T : ∀ v, Path (T₀ v) (T₁ v)} {S : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair)}
  {v₀ : unitInterval} {b : unitInterval → (P.datum (s v₀)).ZeroTerm}
  {e : CoupledEnd H (Completion (SmoothSection (P.datum (s v₀)).pairs))}

/-- Weaker bounds. -/
theorem IsCarriedCoupling.mono {ε' m' : ℝ} (h : P.IsCarriedCoupling s K L O θ ε m t x T S b e)
    (hε : ε ≤ ε') (hm : m ≤ m') : P.IsCarriedCoupling s K L O θ ε' m' t x T S b e :=
  { h with
    isChangedEnd := fun v => (h.isChangedEnd v).mono hε
    isAlmostLinear := fun v y hy p => (h.isAlmostLinear v y hy p).trans (by gcongr) }

private theorem adjoint_eq_of_isSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {β : E →L[ℝ] E} (h : β.toLinearMap.IsSymmetric) : adjoint β = β :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 h).adjoint_eq

/-- The terms are symmetric. -/
private theorem IsCarriedCoupling.adjoint_partPath
    (h : P.IsCarriedCoupling s K L O θ ε m t x T S b e) (v z : unitInterval) :
    adjoint (P.partPath (t v).term (T v) z) = P.partPath (t v).term (T v) z :=
  (map_sub _ _ _).trans (congrArg₂ (· - ·)
    (adjoint_eq_of_isSymmetric (h.isChangedEnd v).isSymmetric) (h.adjoint_eq v z))

private theorem moved_path_zero {S K : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [CompleteSpace S] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (e : CoupledEnd H S) (Z : S →L[ℝ] K) {γ₀ γ₁ γ₂ : K →L[ℝ] K} (γ : Path γ₀ γ₁) (h : γ₀ = γ₂)
    (κ : ℝ) : (e.moved Z γ).path κ 0 = termSum e.β₁ (adjoint γ₂) := by
  rw [Path.source, ← h]
  rfl

/-- Where the carried end begins. -/
private theorem IsCarriedCoupling.apply_zero (h : P.IsCarriedCoupling s K L O θ ε m t x T S b e)
    (κ : ℝ) (v : unitInterval) : (P.carriedEnd t T e v).path κ 0 =
      termSum e.β₁ (adjoint ((t v).term - (x v).term)) :=
  moved_path_zero e (P.sliceChange (s v₀) (s v)).toContinuousLinearMap
    (P.partPath (t v).term (T v)) (congrArg ((t v).term - ·) (h.term_eq v).symm) κ

/-- The carried ends move continuously. -/
private theorem IsCarriedCoupling.continuous_path
    (h : P.IsCarriedCoupling s K L O θ ε m t x T S b e) (hs : Continuous s)
    (ht : P.IsMovingLimit s t) (κ : ℝ) :
    Continuous fun y : unitInterval × unitInterval =>
      (pairEquiv (.refl ℝ H) (P.sliceChange (s y.1) 0)).arrowCongr
        (pairEquiv (.refl ℝ H) (P.sliceChange (s y.1) 0)) ((P.carriedEnd t T e y.1).path κ y.2) :=
  P.continuous_movedPath hs 0 (s v₀) (fun v z => h.adjoint_partPath v z)
    (P.continuous_partPath (s := s) 0 (β := fun v => (t v).term) ht h.continuous) e κ

end One

section Both

variable {P P' : DataPath Y V} {X ι : Type*} [TopologicalSpace X] [Fintype ι]
  {c c' : ι → OpenPartialHomeomorph X Y} {χ χ' : Y → ℝ}

private theorem arePartnerPaths_moved {S S' K K' : Type} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
    [CompleteSpace S'] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [CompleteSpace K'] {R : PathOperator H}
    {G : PathOperator K} {G' : PathOperator K'} {J C : Copies H K H K' →L[ℝ] Copies H K H K'}
    {e : CoupledEnd H S} {e' : CoupledEnd H S'} {Z : S →L[ℝ] K} {Z' : S' →L[ℝ] K'}
    {γ₀ γ₁ : K →L[ℝ] K} {γ₀' γ₁' : K' →L[ℝ] K'} {γ : Path γ₀ γ₁} {γ' : Path γ₀' γ₁'} {κ : ℝ}
    (h : ArePartnerPaths (greenSum R G) (greenSum R G') J C ((e.changed Z γ₁).path κ)
      ((e'.changed Z' γ₁').path κ)) (hγ : ∀ z, adjoint (γ z) = γ z)
    (hγ' : ∀ z, adjoint (γ' z) = γ' z) (hi : (greenOperator R (.const ℝ e.β₁)).IsInvertible)
    (hi' : (greenOperator R (.const ℝ e'.β₁)).IsInvertible)
    (h₁ : ∀ z, (greenOperator G (.const ℝ (γ z))).IsInvertible)
    (h₂ : ∀ z, (greenOperator G' (.const ℝ (γ' z))).IsInvertible) :
    ArePartnerPaths (greenSum R G) (greenSum R G') J C ((e.moved Z γ).path κ)
      ((e'.moved Z' γ').path κ) :=
  ArePartnerPaths.moved (s := e.moved Z γ) (s' := e'.moved Z' γ') h hi
    (fun z => (hγ z).symm ▸ h₁ z) hi' fun z => (hγ' z).symm ▸ h₂ z

private theorem isChangedEnd_comp {ψ : ℝ → V} {hψ : ContDiff ℝ ∞ ψ} {L O : Set Y} {θ : C(Y, ℝ)}
    {ε : ℝ} {s t : ℝ} {β : ((P.comp hψ).datum s).ZeroTerm} {β₀ : ((P.comp hψ).datum t).ZeroTerm}
    {T T₀ : C(Y, SpinorPair →L[ℝ] SpinorPair)}
    {e : CoupledEnd H (Completion (SmoothSection ((P.comp hψ).datum t).pairs))}
    (h : (P.comp hψ).IsChangedEnd L O θ ε β β₀ T T₀ e) :
    P.IsChangedEnd (s := ψ s) (t := ψ t) L O θ ε β β₀ T T₀ e :=
  ⟨h.frame_eq, h.part_eq, h.hasLargeMass, h.isInvertible, h.isInvertible_start, h.isSymmetric,
    h.isSymmetric_start, h.adjoint_eq, h.adjoint_start, h.exists_hasValuesIn, h.exists_hasValuesIn'⟩

private theorem isChangedEnd_of_comp {ψ : ℝ → V} {hψ : ContDiff ℝ ∞ ψ} {L O : Set Y} {θ : C(Y, ℝ)}
    {ε : ℝ} {s t : ℝ} {β : (P.datum (ψ s)).ZeroTerm} {β₀ : (P.datum (ψ t)).ZeroTerm}
    {T T₀ : C(Y, SpinorPair →L[ℝ] SpinorPair)}
    {e : CoupledEnd H (Completion (SmoothSection (P.datum (ψ t)).pairs))}
    (h : P.IsChangedEnd L O θ ε β β₀ T T₀ e) :
    (P.comp hψ).IsChangedEnd (s := s) (t := t) L O θ ε β β₀ T T₀ e :=
  ⟨h.frame_eq, h.part_eq, h.hasLargeMass, h.isInvertible, h.isInvertible_start, h.isSymmetric,
    h.isSymmetric_start, h.adjoint_eq, h.adjoint_start, h.exists_hasValuesIn, h.exists_hasValuesIn'⟩

set_option maxHeartbeats 800000 in -- the types over both copies are compared
private theorem exists_forall_arePartnerPaths_comp {S : Set V} (hS : IsCompact S)
    {L O L' O' : Set Y} (hL : IsClosed L) (hO : IsOpen O) (hLO : L ⊆ O) (hL' : IsClosed L')
    (hO' : IsOpen O') (hLO' : L' ⊆ O') {ϕ θ ϕ' θ' : C(Y, ℝ)} (hϕ : AreCutoffs L O ϕ θ)
    (hϕ' : AreCutoffs L' O' ϕ' θ') {K K' : V → C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (hKs : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : V × Y => K p.1 p.2)
    (hKs' : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : V × Y => K' p.1 p.2)
    (hKσ : ∀ s i y p, K s y (sliceSymbol i p) = sliceSymbol i (K s y p))
    (hKσ' : ∀ s i y p, K' s y (sliceSymbol i p) = sliceSymbol i (K' s y p))
    (hK : ∀ s ∈ S, ∀ y ∉ L, ∀ p, χ y = 0 ∧ K s y (K s y p) = -p)
    (hK' : ∀ s ∈ S, ∀ y ∉ L', ∀ p, χ' y = 0 ∧ K' s y (K' s y p) = -p) {M : ℝ} (hM : 0 ≤ M) :
    ∃ δ > 0, ∀ ε m, 0 ≤ ε → 0 ≤ m → ε ≤ δ → ε * m ≤ δ → ∀ {ψ : ℝ → V} (hψ : ContDiff ℝ ∞ ψ)
      {Q Q' : DataPath Y ℝ}, Q = P.comp hψ → Q' = P'.comp hψ → ∀ s t, ψ s ∈ S → ψ t ∈ S →
      (∀ y ∈ O, K (ψ s) y = K (ψ t) y) → (∀ y ∈ O', K' (ψ s) y = K' (ψ t) y) →
      ∀ {B : Matrix ι ι ℝ} (h : (Q.datum s).AreCores (Q'.datum s) c c' B χ χ')
      (h₀ : (Q.datum t).AreCores (Q'.datum t) c c' B χ χ') {H : Type} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] {R : PathOperator H} {a : ℝ} {w w' A : H →L[ℝ] H}
      {β : (Q.datum s).ZeroTerm} {β₀ : (Q.datum t).ZeroTerm}
      {β' : (Q'.datum s).ZeroTerm} {β₀' : (Q'.datum t).ZeroTerm}
      {T T₀ T' T₀' : C(Y, SpinorPair →L[ℝ] SpinorPair)}
      {e : CoupledEnd H (Completion (SmoothSection (Q.datum t).pairs))}
      {e' : CoupledEnd H (Completion (SmoothSection (Q'.datum t).pairs))} {κ : ℝ} {J C J₀ C₀},
      Q.IsChangedEnd L O θ ε β β₀ T T₀ e → Q'.IsChangedEnd L' O' θ' ε β' β₀' T' T₀' e' →
      IsAlmostLinear (K (ψ s)) L m T → IsAlmostLinear (K' (ψ s)) L' m T' → a ≠ 0 → IsStatic a R →
      (greenOperator R (.const ℝ e.β₁)).IsInvertible →
      (greenOperator R (.const ℝ e'.β₁)).IsInvertible →
      (greenOperator (-(Q.datum s).green β)
        (.const ℝ (β - (Q.datum s).fieldTerm T))).IsInvertible →
      (greenOperator (-(Q'.datum s).green β')
        (.const ℝ (β' - (Q'.datum s).fieldTerm T'))).IsInvertible →
      J = copiesExchange w w' A ((Q.datum s).fieldTerm (K (ψ s)))
        ((Q'.datum s).fieldTerm (K' (ψ s))) h.coreTerm →
      J₀ = copiesExchange w w' A ((Q.datum t).fieldTerm (K (ψ t)))
        ((Q'.datum t).fieldTerm (K' (ψ t))) h₀.coreTerm →
      IsCopiesStructure R (-(Q.datum s).green β) R (-(Q'.datum s).green β') J C →
      IsCopiesStructure R (-(Q.datum t).green β₀) R (-(Q'.datum t).green β₀') J₀ C₀ → |κ| ≤ M →
      AreBoundedEnds M R (-(Q.datum t).green β₀) R (-(Q'.datum t).green β₀') J₀ C₀ κ e e' →
      ArePartnerPaths (greenSum R (-(Q.datum s).green β)) (greenSum R (-(Q'.datum s).green β')) J C
        ((e.changed (Q.sliceChange t s).toContinuousLinearMap
          (β - (Q.datum s).fieldTerm T)).path κ)
        ((e'.changed (Q'.sliceChange t s).toContinuousLinearMap
          (β' - (Q'.datum s).fieldTerm T')).path κ) := by
  obtain ⟨δ, hδ, h1⟩ := exists_forall_arePartnerPaths (P := P) (P' := P') (c := c) (c' := c')
    hS hL hO hLO hL' hO' hLO' hϕ hϕ' hKs hKs' hKσ hKσ' hK hK' hM
  refine ⟨δ, hδ, fun ε m hε hm hεδ hεm ψ hψ => ?_⟩
  rintro _ _ rfl rfl s t hs ht hKt hKt' B h h₀ H _ _ _ R a w w' A β β₀ β' β₀' T T₀ T' T₀' e e' κ
    _ C _ C₀ he he' hT hT' ha hR hi hi' hγ hγ' rfl rfl hJ hJ₀ hκ hM'
  exact h1 ε m hε hm hεδ hεm (ψ s) hs (ψ t) ht hKt hKt' h h₀ (isChangedEnd_comp he)
    (isChangedEnd_comp he') hT hT' ha hR hR hi hi' hγ hγ' hJ hJ₀ hκ hM'

set_option maxHeartbeats 800000 in -- the types over both copies are compared
/-- **Coupled operators stay partners** along a way of data which is at rest near the couplings. The
bounds belong to a family of data through which the way leads. -/
theorem exists_forall_areCarriedEnds {S : Set V} (hS : IsCompact S) {L O L' O' : Set Y}
    (hL : IsClosed L) (hO : IsOpen O) (hLO : L ⊆ O) (hL' : IsClosed L') (hO' : IsOpen O')
    (hLO' : L' ⊆ O') {ϕ θ ϕ' θ' : C(Y, ℝ)} (hϕ : AreCutoffs L O ϕ θ) (hϕ' : AreCutoffs L' O' ϕ' θ')
    {K K' : V → C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (hKs : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : V × Y => K p.1 p.2)
    (hKs' : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : V × Y => K' p.1 p.2)
    (hKσ : ∀ s i y p, K s y (sliceSymbol i p) = sliceSymbol i (K s y p))
    (hKσ' : ∀ s i y p, K' s y (sliceSymbol i p) = sliceSymbol i (K' s y p))
    (hK : ∀ s ∈ S, ∀ y ∉ L, ∀ p, χ y = 0 ∧ K s y (K s y p) = -p)
    (hK' : ∀ s ∈ S, ∀ y ∉ L', ∀ p, χ' y = 0 ∧ K' s y (K' s y p) = -p) {M : ℝ} (hM : 0 ≤ M) :
    ∃ δ > 0, ∀ ε m, 0 ≤ ε → 0 ≤ m → ε ≤ δ → ε * m ≤ δ → ∀ {U : Type} [NormedAddCommGroup U]
      [NormedSpace ℝ U] {Q Q' : DataPath Y U} {D : Set U} {γ : ℝ → D} {ψ : ℝ → V}
      (hγ : ContDiff ℝ ∞ fun v => (γ v : U)) (hψ : ContDiff ℝ ∞ ψ), Q.comp hγ = P.comp hψ →
      Q'.comp hγ = P'.comp hψ → (∀ v : unitInterval, ψ v ∈ S) →
      ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {R : PathOperator H} {a : ℝ} {w w' A : H →L[ℝ] H} {t : ∀ z : D, (Q.datum z).Limit}
      {t' : ∀ z : D, (Q'.datum z).Limit} {J C : ∀ z : D, CopiesAt H Q Q' z →L[ℝ] CopiesAt H Q Q' z}
      {B : Matrix ι ι ℝ}
      (h : ∀ v : unitInterval, (Q.datum (γ v)).AreCores (Q'.datum (γ v)) c c' B χ χ')
      {x : ∀ v : unitInterval, (Q.datum (γ v)).Limit}
      {x' : ∀ v : unitInterval, (Q'.datum (γ v)).Limit}
      {T₀ T₁ T₀' T₁' : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair)}
      {T : ∀ v, Path (T₀ v) (T₁ v)} {T' : ∀ v, Path (T₀' v) (T₁' v)}
      {N N' : unitInterval → C(Y, SpinorPair →L[ℝ] SpinorPair)} {v₀ : unitInterval}
      {b : unitInterval → (Q.datum (γ v₀)).ZeroTerm}
      {b' : unitInterval → (Q'.datum (γ v₀)).ZeroTerm}
      {e : CoupledEnd H (Completion (SmoothSection (Q.datum (γ v₀)).pairs))}
      {e' : CoupledEnd H (Completion (SmoothSection (Q'.datum (γ v₀)).pairs))} {κ : ℝ},
      a ≠ 0 → IsStatic a R → Q.IsMovingLimit (fun z : D => (z : U)) t →
      Q'.IsMovingLimit (fun z : D => (z : U)) t' →
      (∀ v : unitInterval, J (γ v) = copiesExchange w w' A ((Q.datum (γ v)).fieldTerm (K (ψ v)))
        ((Q'.datum (γ v)).fieldTerm (K' (ψ v))) (h v).coreTerm) →
      (∀ v : unitInterval, IsCopiesStructure R (-(Q.datum (γ v)).green (t (γ v)).term) R
        (-(Q'.datum (γ v)).green (t' (γ v)).term) (J (γ v)) (C (γ v))) →
      Q.IsCarriedCoupling (fun v => γ v) (fun v => K (ψ v)) L O θ ε m (fun v => t (γ v)) x T N b e →
      Q'.IsCarriedCoupling (fun v => γ v) (fun v => K' (ψ v)) L' O' θ' ε m (fun v => t' (γ v)) x' T'
        N' b' e' →
      (greenOperator R (.const ℝ e.β₁)).IsInvertible →
      (greenOperator R (.const ℝ e'.β₁)).IsInvertible → |κ| ≤ M →
      (∀ v : unitInterval, AreBoundedEnds M R (-(Q.datum (γ v₀)).green (t (γ v₀)).term) R
        (-(Q'.datum (γ v₀)).green (t' (γ v₀)).term) (J (γ v₀)) (C (γ v₀)) κ
          { e with β₂ := b v } { e' with β₂ := b' v }) →
      AreCarriedEnds R t t' J C (fun v => γ v) e.β₁ e'.β₁ x x'
        (fun v => (Q.carriedEnd (fun v => t (γ v)) T e v).path κ)
        fun v => (Q'.carriedEnd (fun v => t' (γ v)) T' e' v).path κ := by
  refine (exists_forall_arePartnerPaths_comp (P := P) (P' := P') (c := c) (c' := c') hS hL hO hLO
    hL' hO' hLO' hϕ hϕ' hKs hKs' hKσ hKσ' hK hK' hM).imp fun δ h1 => ⟨h1.1, fun ε m hε hm hεδ
      hεm => ?_⟩
  intro U _ _ Q Q' D γ ψ hγ hψ hQ hQ' hψS H _ _ _ R a w w' A t t' J C B h x x' T₀ T₁ T₀' T₁' T T'
    N N' v₀ b b' e e' κ ha hR ht ht' hJ hC he he' hi hi' hκ hM'
  have hγ' : Continuous fun v : unitInterval => (γ v : U) :=
    hγ.continuous.comp continuous_subtype_val
  have hγc : Continuous fun v : unitInterval => γ v := hγ'.subtype_mk fun v => (γ v).2
  refine ⟨he.apply_zero κ, he'.apply_zero κ, he.continuous_path hγ' (ht.comp hγc) κ,
    he'.continuous_path hγ' (ht'.comp hγc) κ, fun v => ?_⟩
  have hT (v : unitInterval) : (greenOperator (-(Q.datum (γ v)).green (t (γ v)).term) (.const ℝ
      ((t (γ v)).term - (Q.datum (γ v)).fieldTerm (T₁ v)))).IsInvertible :=
    (T v).target ▸ he.isInvertible v 1
  have hT' (v : unitInterval) : (greenOperator (-(Q'.datum (γ v)).green (t' (γ v)).term) (.const ℝ
      ((t' (γ v)).term - (Q'.datum (γ v)).fieldTerm (T₁' v)))).IsInvertible :=
    (T' v).target ▸ he'.isInvertible v 1
  have h2 : ArePartnerPaths (greenSum R (-(Q.datum (γ v)).green (t (γ v)).term))
      (greenSum R (-(Q'.datum (γ v)).green (t' (γ v)).term)) (J (γ v)) (C (γ v))
      ((e.changed (Q.sliceChange (γ v₀) (γ v)).toContinuousLinearMap
        ((t (γ v)).term - (Q.datum (γ v)).fieldTerm (T₁ v))).path κ)
      ((e'.changed (Q'.sliceChange (γ v₀) (γ v)).toContinuousLinearMap
        ((t' (γ v)).term - (Q'.datum (γ v)).fieldTerm (T₁' v))).path κ) :=
    h1.2 ε m hε hm hεδ hεm hψ hQ hQ' v v₀ (e := { e with β₂ := b v })
      (e' := { e' with β₂ := b' v }) (hψS v) (hψS v₀) (fun y hy => he.eq v hy)
      (fun y hy => he'.eq v hy) (h v) (h v₀) (isChangedEnd_of_comp (hψ := hγ) (he.isChangedEnd v))
      (isChangedEnd_of_comp (hψ := hγ) (he'.isChangedEnd v)) (he.isAlmostLinear v)
      (he'.isAlmostLinear v) ha hR hi hi' (hT v) (hT' v) (hJ v) (hJ v₀) (hC v) (hC v₀) hκ (hM' v)
  exact arePartnerPaths_moved h2 (he.adjoint_partPath v) (he'.adjoint_partPath v) hi hi'
    (he.isInvertible v) (he'.isInvertible v)

end Both

end FurtherProofs.MonopoleKnot.DataPath
