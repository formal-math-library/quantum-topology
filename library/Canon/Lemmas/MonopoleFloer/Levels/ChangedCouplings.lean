/-
Coupled operators over a slice whose data change away from the coupling.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CutAdjoints
import Canon.Lemmas.MonopoleFloer.Levels.CutCommutators
import Canon.Lemmas.MonopoleFloer.Levels.SliceBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AgreeingEnds

/-!
# Coupled operators and data which change away from the coupling

An operator over a slice is coupled to another one near some curves.  If its data change, but not
near these curves, and if it has a large mass elsewhere, then the coupled operators agree in a part
of the slice.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.AreCutoffs`: functions which cut off a part of the slice.
* `FurtherProofs.MonopoleKnot.DataPath.HasLargeMass`: operators with a large mass.
* `FurtherProofs.MonopoleKnot.DataPath.IsChangedEnd`: the limits of coupled operators over a slice
  whose data change.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.AreCutoffs.exists_forall_agreesOff`: **they agree near the
  curves.**
-/

open Manifold MeasureTheory Set UniformSpace
open ContinuousLinearMap (adjoint)
open scoped ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- The function `ϕ` is one near `L` and zero off `O`, and `θ` is zero near `L` and one where `ϕ` is
not one. -/
structure AreCutoffs (L O : Set Y) (ϕ θ : C(Y, ℝ)) : Prop where
  contMDiff_fst : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ϕ
  contMDiff_snd : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ
  tsupport_subset : tsupport ϕ ⊆ O
  eventually_or (y : Y) : (∀ᶠ z in 𝓝 y, ϕ z = 1) ∨ θ y = 1
  eq_one {y : Y} (hy : y ∈ L) : ϕ y = 1
  notMem {y : Y} (hy : y ∈ tsupport θ) : y ∉ L
  mem_Icc (y : Y) : θ y ∈ Icc 0 1

omit [ConnectedSpace Y] in
theorem exists_areCutoffs {L O : Set Y} (hL : IsClosed L) (hO : IsOpen O) (hLO : L ⊆ O) :
    ∃ ϕ θ, AreCutoffs L O ϕ θ := by
  obtain ⟨U, hU, hLU, hUO⟩ := normal_exists_closure_subset hL hO hLO
  obtain ⟨ϕ, hϕ0, hϕ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hO.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hUO)
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hL hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hLU)
  refine ⟨⟨ϕ, ϕ.contMDiff.continuous⟩, ⟨θ, θ.contMDiff.continuous⟩, ϕ.contMDiff, θ.contMDiff,
    fun y hy => ?_, fun y => ?_, fun {y} hy => hϕ1.self_of_nhdsSet y (subset_closure (hLU hy)),
    fun {y} hy hyL => notMem_tsupport_iff_eventuallyEq.2 (mem_nhdsSet_iff_forall.1 hθ0 y hyL) hy,
    hθ⟩
  · by_contra h
    exact notMem_tsupport_iff_eventuallyEq.2 (mem_nhdsSet_iff_forall.1 hϕ0 y h) hy
  · by_cases hy : y ∈ closure U
    · exact .inl (mem_nhdsSet_iff_forall.1 hϕ1 y hy)
    · exact .inr (hθ1.self_of_nhdsSet y fun h => hy (subset_closure h))

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
theorem AreCutoffs.eq_zero {L O : Set Y} {ϕ θ : C(Y, ℝ)} (h : AreCutoffs L O ϕ θ) {y : Y}
    (hy : y ∈ L) : θ y = 0 :=
  by_contra fun h0 => h.notMem (subset_tsupport _ h0) hy

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Where `θ` is one, the static operator with the term `γ` has a mass of the order `1 / ε`. -/
def HasLargeMass (P : DataPath Y V) (θ : C(Y, ℝ)) (ε : ℝ) {s : V} (β γ : (P.datum s).ZeroTerm) :
    Prop :=
  ∀ f, ‖(P.functionTerm θ s).compLpL 2 volume ((P.datum s).green β f)‖ ≤ ε *
    (‖(P.functionTerm θ s).compLpL 2 volume (greenOperator (-(P.datum s).green β) (.const ℝ γ) f)‖ +
      ‖(P.datum s).green β f‖)

/-- The limits `e` of coupled operators over the datum `t`, where the second operator has the part
`T₀` of order zero.  Near `L`, where the couplings are up to errors of the size `ε`, the datum `s`
and the part `T` are the same, and elsewhere the operator with the part `T` has a large mass. -/
structure IsChangedEnd (P : DataPath Y V) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L O : Set Y) (θ : C(Y, ℝ)) (ε : ℝ) {s t : V} (β : (P.datum s).ZeroTerm)
    (β₀ : (P.datum t).ZeroTerm) (T T₀ : C(Y, SpinorPair →L[ℝ] SpinorPair))
    (e : CoupledEnd H (Completion (SmoothSection (P.datum t).pairs))) : Prop where
  frame_eq : ∀ y ∈ O, ∀ k, P.frame s k y = P.frame t k y
  part_eq : ∀ y ∈ O, T y = T₀ y
  hasLargeMass : P.HasLargeMass θ ε β (β - (P.datum s).fieldTerm T)
  isInvertible : ((P.datum s).line (.const ℝ β)).IsInvertible
  isInvertible_start : ((P.datum t).line (.const ℝ β₀)).IsInvertible
  isSymmetric : β.toLinearMap.IsSymmetric
  isSymmetric_start : β₀.toLinearMap.IsSymmetric
  adjoint_eq : adjoint (β - (P.datum s).fieldTerm T) = β - (P.datum s).fieldTerm T
  adjoint_start : adjoint e.β₂ = β₀ - (P.datum t).fieldTerm T₀
  exists_hasValuesIn : ∃ n, P.HasValuesIn L t n ∧ ‖e.n - n‖ ≤ ε
  exists_hasValuesIn' : ∃ n', P.HasValuesIn L t n' ∧ ‖e.n' - n'‖ ≤ ε

private theorem agreeOff_of_norm_le {H H₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] {R : PathOperator H} {R₀ : PathOperator H₀}
    {A : H →L[ℝ] H₀} {M γ : H →L[ℝ] H} {γ₀ : H₀ →L[ℝ] H₀} {c ε : ℝ}
    (h1 : ∃ X', HasCommutator (-R) R₀ A X' ∧ ∀ v, ‖(X' + γ₀ ∘L A - A ∘L γ) v‖ ≤ c * ‖M v‖)
    (h2 : ∀ v, ‖v‖ ≤ c * (‖A v‖ + ‖M v‖)) (h3 : ∀ f, ‖M.compLpL 2 volume (R f)‖ ≤ ε *
      (‖M.compLpL 2 volume (greenOperator (-R) (.const ℝ γ) f)‖ + ‖R f‖)) :
    AgreeOff (-R) R₀ A M γ γ₀ c ε := by
  refine ⟨h1, h2, fun f => ?_⟩
  rw [neg_apply, map_neg, norm_neg, norm_neg]
  exact h3 f

private theorem agreesOff_of_eq {H S S₀ : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [CompleteSpace S₀] {G : PathOperator S}
    {G₀ : PathOperator S₀} {X Z' : S →L[ℝ] S₀} {Z : S₀ →L[ℝ] S} {θ γ γ' : S →L[ℝ] S}
    {γ₀ : S₀ →L[ℝ] S₀} {e : CoupledEnd H S₀} {c ε : ℝ} (hγ : adjoint γ = γ')
    (he : adjoint e.β₂ = γ₀) (h : AgreeOff G G₀ X θ γ' γ₀ c ε)
    (h1 : ∃ n, X ∘L Z ∘L n = n ∧ θ ∘L Z ∘L n = 0 ∧ ‖e.n - n‖ ≤ ε)
    (h2 : ∃ n', (adjoint n' ∘L X = adjoint n' ∘L Z' ∧ adjoint (Z ∘L n') = adjoint n' ∘L Z') ∧
      ‖e.n' - n'‖ ≤ ε) (h3 : ‖θ‖ ≤ 1) (h4 : ‖X‖ ≤ c) (h5 : ‖Z‖ ≤ c) :
    e.AgreesOff G G₀ X Z θ γ c ε :=
  ⟨hγ ▸ he ▸ h, h1, h2.imp fun _ h => ⟨h.1.1.trans h.1.2.symm, h.2⟩, h3, h4, h5⟩

variable {P : DataPath Y V} {L O : Set Y} {ϕ θ : C(Y, ℝ)}

private theorem norm_functionTerm_le_one {θ : C(Y, ℝ)} (h : ∀ y, θ y ∈ Icc 0 1) (s : V) :
    ‖P.functionTerm θ s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    P.norm_functionTerm_le (fun y => (abs_of_nonneg (h y).1).trans_le (h y).2) s x

/-- **Coupled operators agree** where the data do not change. -/
theorem AreCutoffs.exists_forall_agreesOff (h : AreCutoffs L O ϕ θ) (hL : IsClosed L)
    (hO : IsOpen O) (hLO : L ⊆ O) {S : Set V} (hS : IsCompact S) : ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ s ∈ S,
      ∀ t ∈ S, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {β : (P.datum s).ZeroTerm} {β₀ : (P.datum t).ZeroTerm}
      {T T₀ : C(Y, SpinorPair →L[ℝ] SpinorPair)}
      {e : CoupledEnd H (Completion (SmoothSection (P.datum t).pairs))} {ε : ℝ},
      P.IsChangedEnd L O θ ε β β₀ T T₀ e → e.AgreesOff (-(P.datum s).green β)
        (-(P.datum t).green β₀) (P.cutTerm ϕ s t) (P.sliceChange t s).toContinuousLinearMap
        (P.functionTerm θ s) (β - (P.datum s).fieldTerm T) C ε := by
  obtain ⟨c, -, h1⟩ :=
    P.exists_hasCommutator_cutTerm hS hO h.contMDiff_fst h.tsupport_subset h.eventually_or
  obtain ⟨D, hD⟩ := P.exists_forall_norm_sliceChange_le hS
  refine ⟨max 0 (max c D), fun C hC s hs t ht H _ _ _ β β₀ T T₀ e ε he => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hC
  have h2 := h1 s hs t ht he.frame_eq he.isInvertible he.isInvertible_start fun y hy =>
    he.part_eq y (h.tsupport_subset (subset_tsupport _ hy))
  have h3 {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ c * b) : a ≤ C * b :=
    hab.trans (mul_le_mul_of_nonneg_right hC.2.1 hb)
  exact agreesOff_of_eq he.adjoint_eq he.adjoint_start
    (agreeOff_of_norm_le (h2.1.imp fun _ h => ⟨h.1, fun v => h3 (norm_nonneg _) (h.2 v)⟩)
      (fun v => h3 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (h2.2 v).1) he.hasLargeMass)
    (he.exists_hasValuesIn.imp fun _ h4 => ⟨h4.1.cutTerm_comp (fun _ => h.eq_one) s,
      h4.1.functionTerm_comp_eq_zero (fun _ => h.eq_zero) s, h4.2⟩)
    (he.exists_hasValuesIn'.imp fun _ h4 =>
      ⟨⟨h4.1.adjoint_comp_cutTerm h.contMDiff_fst (fun _ => h.eq_one) s,
        h4.1.adjoint_comp hL hO hLO he.frame_eq⟩, h4.2⟩)
    (norm_functionTerm_le_one h.mem_Icc s)
    (ContinuousLinearMap.opNorm_le_bound _ hC.1 fun v => h3 (norm_nonneg _) (h2.2 v).2)
    ((hD t ht s hs).trans hC.2.2)

end FurtherProofs.MonopoleKnot.DataPath
