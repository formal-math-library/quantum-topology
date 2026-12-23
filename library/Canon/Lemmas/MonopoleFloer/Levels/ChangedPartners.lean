/-
Partners over two slices whose data change away from the couplings.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ChangedCouplings
import Canon.Lemmas.MonopoleFloer.Levels.CutCores
import Canon.Lemmas.MonopoleFloer.Signs.ConjugateTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangedEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.StaticGreen

/-!
# Partners whose data change away from the couplings

Operators over the slices of two data are coupled to others near some curves, and a complex
structure exchanges both slices near these curves.  If the data change, but not near the curves, and
if the operators have a large mass elsewhere, then the coupled operators stay partners: they become
complex linear beside each other.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.IsAlmostLinear`: terms which are almost complex linear.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_arePartnerPaths`: **coupled operators stay
  partners.**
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
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P P' : DataPath Y V} {X ι : Type*} [TopologicalSpace X]
  [Fintype ι] {c c' : ι → OpenPartialHomeomorph X Y} {χ χ' : Y → ℝ}

section Exchange

variable {B : Matrix ι ι ℝ} {s t : V} {ϕ ϕ' θ θ' : C(Y, ℝ)}

private theorem comp_comp_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : E →L[ℝ] E} {k₀ k₁ f : F →L[ℝ] F} {S : E ≃L[ℝ] F}
    (h₁ : f ∘L k₁ = k₀ ∘L f) (h₂ : ∀ x, k₁ (S x) = S (k x)) :
    k₀ ∘L (f ∘L S.toContinuousLinearMap) = (f ∘L S.toContinuousLinearMap) ∘L k :=
  ContinuousLinearMap.ext fun x =>
    (DFunLike.congr_fun h₁ (S x)).symm.trans (congrArg f (h₂ x))

private theorem fieldTerm_comp_cutTerm (P : DataPath Y V)
    {K K₀ : C(Y, SpinorPair →L[ℝ] SpinorPair)} (h : ∀ y, ϕ y ≠ 0 → K y = K₀ y) (s t : V) :
    (P.datum t).fieldTerm K₀ ∘L P.cutTerm ϕ s t =
      P.cutTerm ϕ s t ∘L (P.datum s).fieldTerm K := by
  have h1 : (ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair))) * K = K₀ * ϕ • 1 := by
    refine ContinuousMap.ext fun y => ContinuousLinearMap.ext fun v => ?_
    change ϕ y • K y v = K₀ y (ϕ y • v)
    by_cases hy : ϕ y = 0
    · simp [hy]
    · rw [h y hy, map_smul]
  exact comp_comp_eq ((SliceDatum.fieldTerm_mul (D := P.datum t) _ _).symm.trans
    ((congrArg (P.datum t).fieldTerm h1).trans (SliceDatum.fieldTerm_mul (D := P.datum t) _ _)))
      (P.fieldTerm_sliceChange s t K)

private theorem adjoint_coreTerm_comp_cutTerm (h : (P.datum s).AreCores (P'.datum s) c c' B χ χ')
    (h₀ : (P.datum t).AreCores (P'.datum t) c c' B χ χ') (hϕ : ∀ y, χ y ≠ 0 → ϕ y = 1)
    (hϕ' : ∀ y, χ' y ≠ 0 → ϕ' y = 1) :
    adjoint h₀.coreTerm ∘L P'.cutTerm ϕ' s t = P.cutTerm ϕ s t ∘L adjoint h.coreTerm :=
  (congrArg (· ∘L P'.cutTerm ϕ' s t) h₀.adjoint_coreTerm).trans
    ((coreTerm_comp_cutTerm h.symm h₀.symm hϕ' hϕ).trans
      (congrArg (P.cutTerm ϕ s t ∘L ·) h.adjoint_coreTerm.symm))

private theorem comp_eq_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e : E →L[ℝ] F} {f f₁ f₂ : E →L[ℝ] E}
    {g g₁ g₂ : F →L[ℝ] F} (hf : f₂ + f = f₁) (hg : g₂ + g = g₁) (h₁ : e ∘L f₁ = g₁ ∘L e)
    (h₂ : e ∘L f₂ = g₂ ∘L e) : e ∘L f = g ∘L e := by
  rw [← hf, ← hg, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, h₂] at h₁
  exact add_left_cancel h₁

private theorem coreTerm_comp_functionTerm (h : (P.datum s).AreCores (P'.datum s) c c' B χ χ')
    (hθ : ∀ y, χ y ≠ 0 → θ y = 0) (hθ' : ∀ y, χ' y ≠ 0 → θ' y = 0) :
    h.coreTerm ∘L P.functionTerm θ s = P'.functionTerm θ' s ∘L h.coreTerm := by
  have h1 {ϕ ϕ' : C(Y, ℝ)} (hϕ : ∀ y, χ y ≠ 0 → ϕ y = 1) (hϕ' : ∀ y, χ' y ≠ 0 → ϕ' y = 1) :
      h.coreTerm ∘L P.functionTerm ϕ s = P'.functionTerm ϕ' s ∘L h.coreTerm :=
    (congrArg (h.coreTerm ∘L ·) (P.cutTerm_self ϕ s)).symm.trans
      ((coreTerm_comp_cutTerm h h hϕ hϕ').trans (congrArg (· ∘L h.coreTerm) (P'.cutTerm_self ϕ' s)))
  exact comp_eq_comp (P.functionTerm_one_sub_add θ s) (P'.functionTerm_one_sub_add θ' s)
    (h1 (fun _ _ => rfl) fun _ _ => rfl)
    (h1 (fun y hy => (congrArg (1 - ·) (hθ y hy)).trans (sub_zero 1))
      fun y hy => (congrArg (1 - ·) (hθ' y hy)).trans (sub_zero 1))

private theorem adjoint_coreTerm_comp_functionTerm
    (h : (P.datum s).AreCores (P'.datum s) c c' B χ χ') (hθ : ∀ y, χ y ≠ 0 → θ y = 0)
    (hθ' : ∀ y, χ' y ≠ 0 → θ' y = 0) :
    adjoint h.coreTerm ∘L P'.functionTerm θ' s = P.functionTerm θ s ∘L adjoint h.coreTerm :=
  (congrArg (· ∘L P'.functionTerm θ' s) h.adjoint_coreTerm).trans
    ((coreTerm_comp_functionTerm h.symm hθ' hθ).trans
      (congrArg (P.functionTerm θ s ∘L ·) h.adjoint_coreTerm.symm))

end Exchange

/-- Off `L` the part `T` of order zero is almost linear for the complex structure `K`. -/
def IsAlmostLinear (K : C(Y, SpinorPair →L[ℝ] SpinorPair)) (L : Set Y) (m : ℝ)
    (T : C(Y, SpinorPair →L[ℝ] SpinorPair)) : Prop :=
  ∀ y ∉ L, ∀ p, ‖T y p + K y (T y (K y p))‖ ≤ m * ‖p‖

private theorem exists_constants (C₂ C₃ D : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N δ : ℝ, 0 < δ ∧ 1 ≤ N ∧ C₂ ≤ N ∧ C₃ ≤ N ∧ ∀ ε m : ℝ, 0 ≤ ε → 0 ≤ m → ε ≤ δ → ε * m ≤ δ →
      0 ≤ |D| + m ∧ ε * (|D| + m) ≤ 1 ∧ 16 * N ^ 3 * (M + 1) ^ 2 * ε ≤ 1 := by
  obtain ⟨N, hN1, hN2, hN3⟩ : ∃ N : ℝ, 1 ≤ N ∧ C₂ ≤ N ∧ C₃ ≤ N :=
    ⟨max 1 (max C₂ C₃), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hN0 : 0 < N := one_pos.trans_le hN1
  have h1 : 0 < |D| + 1 + 16 * N ^ 3 * (M + 1) ^ 2 := by positivity
  refine ⟨N, 1 / (|D| + 1 + 16 * N ^ 3 * (M + 1) ^ 2), by positivity, hN1, hN2, hN3,
    fun ε m hε hm h2 h3 => ⟨by positivity, ?_, ?_⟩⟩
  · have h4 : 1 / (|D| + 1 + 16 * N ^ 3 * (M + 1) ^ 2) * (|D| + 1) ≤ 1 := by
      rw [one_div, inv_mul_le_one₀ h1]
      linarith [show 0 ≤ 16 * N ^ 3 * (M + 1) ^ 2 by positivity]
    nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg D)]
  · have h4 : 1 / (|D| + 1 + 16 * N ^ 3 * (M + 1) ^ 2) * (16 * N ^ 3 * (M + 1) ^ 2) ≤ 1 := by
      rw [one_div, inv_mul_le_one₀ h1]
      linarith [abs_nonneg D]
    have h5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 16 * N ^ 3 * (M + 1) ^ 2 by positivity)
    linarith

private theorem le_abs_add_mul {x D m n : ℝ} (h : x ≤ (D + m) * n) (hn : 0 ≤ n) :
    x ≤ (|D| + m) * n :=
  h.trans (mul_le_mul_of_nonneg_right (add_le_add_left (le_abs_self D) _) hn)

/-- **Static ends of both copies** stay good while the data change away from the couplings. The
complex structures `K` and `K'` change, too, but not near the couplings. -/
theorem exists_forall_arePartnerPaths {S : Set V} (hS : IsCompact S) {L O L' O' : Set Y}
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
    ∃ δ > 0, ∀ ε m, 0 ≤ ε → 0 ≤ m → ε ≤ δ → ε * m ≤ δ → ∀ s ∈ S, ∀ t ∈ S,
      (∀ y ∈ O, K s y = K t y) → (∀ y ∈ O', K' s y = K' t y) → ∀ {B : Matrix ι ι ℝ}
      (h : (P.datum s).AreCores (P'.datum s) c c' B χ χ')
      (h₀ : (P.datum t).AreCores (P'.datum t) c c' B χ χ') {H H' : Type} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
      [CompleteSpace H'] {R : PathOperator H} {R' : PathOperator H'} {a : ℝ} {w : H →L[ℝ] H}
      {w' : H' →L[ℝ] H'} {A : H →L[ℝ] H'} {β : (P.datum s).ZeroTerm} {β₀ : (P.datum t).ZeroTerm}
      {β' : (P'.datum s).ZeroTerm} {β₀' : (P'.datum t).ZeroTerm}
      {T T₀ T' T₀' : C(Y, SpinorPair →L[ℝ] SpinorPair)}
      {e : CoupledEnd H (Completion (SmoothSection (P.datum t).pairs))}
      {e' : CoupledEnd H' (Completion (SmoothSection (P'.datum t).pairs))} {κ : ℝ} {C C₀},
      P.IsChangedEnd L O θ ε β β₀ T T₀ e → P'.IsChangedEnd L' O' θ' ε β' β₀' T' T₀' e' →
      IsAlmostLinear (K s) L m T → IsAlmostLinear (K' s) L' m T' → a ≠ 0 → IsStatic a R →
      IsStatic a R' →
      (greenOperator R (.const ℝ e.β₁)).IsInvertible →
      (greenOperator R' (.const ℝ e'.β₁)).IsInvertible →
      (greenOperator (-(P.datum s).green β)
        (.const ℝ (β - (P.datum s).fieldTerm T))).IsInvertible →
      (greenOperator (-(P'.datum s).green β')
        (.const ℝ (β' - (P'.datum s).fieldTerm T'))).IsInvertible →
      IsCopiesStructure R (-(P.datum s).green β) R' (-(P'.datum s).green β') (copiesExchange w w' A
        ((P.datum s).fieldTerm (K s)) ((P'.datum s).fieldTerm (K' s)) h.coreTerm) C →
      IsCopiesStructure R (-(P.datum t).green β₀) R' (-(P'.datum t).green β₀') (copiesExchange w w'
        A ((P.datum t).fieldTerm (K t)) ((P'.datum t).fieldTerm (K' t)) h₀.coreTerm) C₀ →
      |κ| ≤ M → AreBoundedEnds M R (-(P.datum t).green β₀) R' (-(P'.datum t).green β₀')
        (copiesExchange w w' A ((P.datum t).fieldTerm (K t)) ((P'.datum t).fieldTerm (K' t))
          h₀.coreTerm) C₀ κ e e' →
      ArePartnerPaths (greenSum R (-(P.datum s).green β)) (greenSum R' (-(P'.datum s).green β'))
        (copiesExchange w w' A ((P.datum s).fieldTerm (K s)) ((P'.datum s).fieldTerm (K' s))
          h.coreTerm) C
        ((e.changed (P.sliceChange t s).toContinuousLinearMap
          (β - (P.datum s).fieldTerm T)).path κ)
        ((e'.changed (P'.sliceChange t s).toContinuousLinearMap
          (β' - (P'.datum s).fieldTerm T')).path κ) := by
  refine (exists_norm_sub_conjugateTerm_le.{_, _, 0, 0} (P := P) (P' := P') (c := c) (c' := c')
      (χ := χ) (χ' := χ') hS hKs hKs' hKσ hKσ' (θ := θ) (θ' := θ')
      (fun s hs y hy => hK s hs y (hϕ.notMem hy))
      fun s hs y hy => hK' s hs y (hϕ'.notMem hy)).elim fun D h1 =>
    (hϕ.exists_forall_agreesOff (P := P) hL hO hLO hS).elim fun C₂ h2 =>
    (hϕ'.exists_forall_agreesOff (P := P') hL' hO' hLO' hS).elim fun C₃ h3 =>
    (exists_constants C₂ C₃ D hM).elim fun N hN => hN.elim fun δ hN => ⟨δ, hN.1, ?_⟩
  intro ε m hε hm hεδ hεm s hs t ht hKt hKt' B h h₀ H H' _ _ _ _ _ _ R R' a w w' A β β₀ β' β₀' T T₀
    T' T₀' e e' κ C C₀ he he' hT hT' ha hR hR' hi hi' hγ hγ' hJ hJ₀ hκ hM'
  have hχ (y) (hy : χ y ≠ 0) : y ∈ L := by_contra fun h => hy (hK s hs y h 0).1
  have hχ' (y) (hy : χ' y ≠ 0) : y ∈ L' := by_contra fun h => hy (hK' s hs y h 0).1
  have h4 := hN.2.2.2.2 ε m hε hm hεδ hεm
  have h5 := h2 N hN.2.2.1 s hs t ht he
  have h6 := h3 N hN.2.2.2.1 s hs t ht he'
  have h7 := h1 s hs h (b := e.β₁) (b' := e'.β₁) (hR.denseRange ha) (hR'.denseRange ha)
    he.isInvertible he'.isInvertible hJ.hasCommutator rfl rfl hm
    (fun y hy => hT y (hϕ.notMem hy)) fun y hy => hT' y (hϕ'.notMem hy)
  refine hM'.arePartnerPaths_copiesExchange (a := a) (b := -1) (m := |D| + m) (c := N) (ε := ε) h5
    h6 ha (neg_ne_zero.2 one_ne_zero) hR hR'
    ((P.datum s).isStatic_green he.isSymmetric he.isInvertible).neg
    ((P'.datum s).isStatic_green he'.isSymmetric he'.isInvertible).neg
    ((P.datum t).isStatic_green he.isSymmetric_start he.isInvertible_start).neg
    ((P'.datum t).isStatic_green he'.isSymmetric_start he'.isInvertible_start).neg
    hJ hJ₀ hi hi' he.adjoint_eq he'.adjoint_eq hγ hγ'
    (P.fieldTerm_comp_cutTerm (fun y hy => hKt y (hϕ.tsupport_subset (subset_tsupport _ hy))) s t)
    (P'.fieldTerm_comp_cutTerm (fun y hy => hKt' y (hϕ'.tsupport_subset (subset_tsupport _ hy))) s
      t)
    (coreTerm_comp_cutTerm h h₀ (fun y hy => hϕ.eq_one (hχ y hy)) fun y hy => hϕ'.eq_one (hχ' y hy))
    (adjoint_coreTerm_comp_cutTerm h h₀ (fun y hy => hϕ.eq_one (hχ y hy))
      fun y hy => hϕ'.eq_one (hχ' y hy))
    (P.functionTerm_comp_fieldTerm θ (K s) s).symm
    (P'.functionTerm_comp_fieldTerm θ' (K' s) s).symm
    (coreTerm_comp_functionTerm h (fun y hy => hϕ.eq_zero (hχ y hy))
      fun y hy => hϕ'.eq_zero (hχ' y hy))
    (adjoint_coreTerm_comp_functionTerm h (fun y hy => hϕ.eq_zero (hχ y hy))
      fun y hy => hϕ'.eq_zero (hχ' y hy))
    h4.1 ?_ hM hκ hN.2.1 hε h4.2.1 h4.2.2
  intro x
  with_reducible exact le_abs_add_mul (h7 x) (norm_nonneg _)

end FurtherProofs.MonopoleKnot.DataPath
