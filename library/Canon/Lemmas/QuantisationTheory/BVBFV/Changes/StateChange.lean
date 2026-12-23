/-
States joined by a change of data, up to constants.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryGerm
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.BoundaryOrders
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.ConstantChange
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Excess
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.LaplacianCommutes
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MasterImage
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Operator

/-!
# Changes of states

A state for one propagator changes into one for another if a change of data joins them and, on a
closed manifold, their difference is exact.  Such changes compose, they can be multiplied by series
in `ħ`, and exact terms are changes.  On manifolds with boundary so are constants, except in BF
theory, where the operators of a change are asked to raise the excess of `𝔸` over `𝔹`.

## Main definitions

* `QuantisationTheory.BVBFV.IsExactState`: images of states under `ħ² Δ + Ω`.
* `QuantisationTheory.BVBFV.IsStateChange`: changes of states.
* `QuantisationTheory.BVBFV.AreEquivalentBy`: equivalence of states by some of the operators.

## Main results

* `QuantisationTheory.BVBFV.areEquivalentStates_trans`: **equivalence of states is transitive.**
* `QuantisationTheory.BVBFV.IsStateChange.areEquivalentBy`: changes are equivalences of states.
* `QuantisationTheory.BVBFV.IsStateChange.trans`: changes compose.
* `QuantisationTheory.BVBFV.isStateChange_of_exact`: exact terms.
* `QuantisationTheory.BVBFV.isStateChange_series_smul`: constants.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n} (V : Interaction n P.M ι)
  (W : ResidualSpace P)

/-- The functional `y` is **exact**: the image `(ħ² Δ + Ω) ξ` of a state `ξ` of degree `-1`. -/
def IsExactState (y : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ) : Prop :=
  ∃ ξ ∈ OrderedStates P ι W.deg, HasDegree (-1) ξ ∧
    IsFormalImage (masterOperator V W.gaugeData P.boundaryOrientation) ξ y

/-- The endomorphism `Ω` of the states on the residual fields of `W` is **the boundary operator** of
the propagator `η`. -/
def IsBoundaryEndomorphism (η : P.PairForm n) (Ω : StateOperator P ι W.deg) : Prop :=
  ∀ F, IsFormalImage (boundaryOperator V { W.gaugeData with eta := η } P.boundaryOrientation) F.1
    (Ω F).1

/-- **The state `φ` for the propagator `η` changes into the state `ψ` for `η'`**: a change of data
joins them.  If every vertex has more `A` than `B`, as in BF theory, its operators raise the excess
of `𝔸` over `𝔹`, so that none is a constant.  On closed manifolds, where the boundary operators are
zero, the difference is exact. -/
def IsStateChange (η η' : P.PairForm n)
    (φ ψ : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ) : Prop :=
  (∃ (Ω Ω' : StateOperator P ι W.deg) (φ' ψ' : OrderedStates P ι W.deg),
    IsBoundaryEndomorphism V W η Ω ∧ IsBoundaryEndomorphism V W η' Ω' ∧ φ'.1 = φ ∧ ψ'.1 = ψ ∧
      AreJoined (⨅ _ : HasMoreA V.field, excessRaising P ι W.deg)
        ((HahnSeries.single 2 1 : LaurentSeries ℂ) • stateLaplacian ι W) Ω Ω' φ' ψ') ∧
  (IsEmpty P.N → IsExactState V W (ψ - φ))

variable {V W} {η η' η'' : P.PairForm n}
  {φ ψ χ : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}
  {Ω Ω' : StateOperator P ι W.deg}

omit [Fintype ι] in
/-- Boundary operators are unique. -/
theorem IsBoundaryEndomorphism.eq (h : IsBoundaryEndomorphism V W η Ω)
    (h' : IsBoundaryEndomorphism V W η Ω') : Ω = Ω' :=
  endomorphism_eq_of_isFormalImage h h'

/-- The operator of the master equation. -/
theorem IsBoundaryEndomorphism.isFormalImage_master (h : IsBoundaryEndomorphism V W η Ω)
    (F : OrderedStates P ι W.deg) :
    IsFormalImage (masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation) F.1
      (((HahnSeries.single 2 1 : LaurentSeries ℂ) • stateLaplacian ι W + Ω) F).1 := by
  rw [isFormalImage_masterOperator_iff_boundary]
  convert h F using 1
  exact add_sub_cancel_left _ _

/-- The image under the operator of the master equation. -/
theorem IsBoundaryEndomorphism.eq_of_isFormalImage (h : IsBoundaryEndomorphism V W η Ω)
    {F F' : OrderedStates P ι W.deg}
    (hF : IsFormalImage (masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation) F.1
      F'.1) :
    ((HahnSeries.single 2 1 : LaurentSeries ℂ) • stateLaplacian ι W + Ω) F = F' :=
  Subtype.ext (funext fun l => HahnSeries.ext (funext fun e =>
    (h.isFormalImage_master F l e).2.trans (hF l e).2.symm))

/-- Zero is exact. -/
theorem IsBoundaryEndomorphism.isExactState_zero (h : IsBoundaryEndomorphism V W W.propagator Ω) :
    IsExactState V W 0 := by
  have h₀ := h.isFormalImage_master 0
  rw [map_zero] at h₀
  exact ⟨0, Submodule.zero_mem _, fun _ _ => rfl, h₀⟩

omit [Fintype ι] in
/-- Boundary operators raise the order of perturbation theory. -/
theorem IsBoundaryEndomorphism.raisesOrder (h : IsBoundaryEndomorphism V W η Ω) (hn : n ≠ 0)
    (h3 : ∀ t, 3 ≤ V.arity t) : RaisesOrder Ω := fun c F hF l e he => by
  rw [(h F l e).2]
  refine finsum_eq_zero_of_forall_eq_zero fun p => by_contra fun hne => ?_
  obtain ⟨-, m, hm, hle⟩ := exists_order_of_coeff_boundaryOperator_ne_zero
    (G := { W.gaugeData with eta := η }) V P.boundaryOrientation hn h3 F.2.1.1 hne
  exact hm (hF m p.1 (by omega))

/-- A combination of exact functionals is exact. -/
theorem IsExactState.smul_add_smul {y y' : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t) (hwords : HasBoundedWords V W.gaugeData)
    (h : IsExactState V W y) (h' : IsExactState V W y') (a b : LaurentSeries ℂ) :
    IsExactState V W (a • y + b • y') := by
  obtain ⟨ξ, hξ, hd, he⟩ := h
  obtain ⟨ξ', hξ', hd', he'⟩ := h'
  exact ⟨a • ξ + b • ξ',
    Submodule.add_mem _ (Submodule.smul_mem _ a hξ) (Submodule.smul_mem _ b hξ'),
    fun l hl => by simp [hd l hl, hd' l hl], isFormalImage_add
      (hasCombinations_masterOperator P.boundaryOrientation hn P.isClopen_aPart)
      (isFormalImage_masterOperator_series_smul W W.propagator hn h3 hwords hξ he a)
      (isFormalImage_masterOperator_series_smul W W.propagator hn h3 hwords hξ' he' b)⟩

/-- No operator of a closed manifold sees the propagator. -/
theorem masterOperator_eta_eq_of_isEmpty [IsEmpty P.N] (η : P.PairForm n)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation F =
      masterOperator V W.gaugeData P.boundaryOrientation F :=
  BoundaryGerm.masterOperator_congr (G := W.gaugeData) (η := η) (η' := W.propagator) rfl
    (fun y => isEmptyElim y) P.boundaryOrientation F

/-- States that change are states of bounded order. -/
theorem IsStateChange.mem (h : IsStateChange V W η η' φ ψ) :
    φ ∈ OrderedStates P ι W.deg ∧
      ψ ∈ OrderedStates P ι W.deg := by
  obtain ⟨⟨-, -, φ', ψ', -, -, rfl, rfl, -⟩, -⟩ := h
  exact ⟨φ'.2, ψ'.2⟩

/-- States that change are closed. -/
theorem IsStateChange.closed (h : IsStateChange V W η η' φ ψ) :
    IsFormalImage (masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation) φ 0 ∧
    IsFormalImage (masterOperator V { W.gaugeData with eta := η' } P.boundaryOrientation) ψ 0 := by
  obtain ⟨⟨Ω, Ω', φ', ψ', hΩ, hΩ', rfl, rfl, hj⟩, -⟩ := h
  have h₁ := hΩ.isFormalImage_master φ'
  have h₂ := hΩ'.isFormalImage_master ψ'
  rw [hj.closed.1] at h₁
  rw [hj.closed.2] at h₂
  exact ⟨h₁, h₂⟩

variable (V W) in
/-- Changes of states see the boundary operators of the propagators only. -/
theorem isStateChange_congr {η₁ η₂ : P.PairForm n}
    (h₁ : ∀ F, boundaryOperator V { W.gaugeData with eta := η } P.boundaryOrientation F =
      boundaryOperator V { W.gaugeData with eta := η₁ } P.boundaryOrientation F)
    (h₂ : ∀ F, boundaryOperator V { W.gaugeData with eta := η' } P.boundaryOrientation F =
      boundaryOperator V { W.gaugeData with eta := η₂ } P.boundaryOrientation F) :
    IsStateChange V W η η' φ ψ ↔ IsStateChange V W η₁ η₂ φ ψ := by
  unfold IsStateChange IsBoundaryEndomorphism
  simp only [BoundaryGerm.isFormalImage_congr h₁, BoundaryGerm.isFormalImage_congr h₂]

section Equivalence

variable {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W₀ : ResidualSpace P}

/-- The boundary operator of a theory is that of the faces. -/
theorem isBoundaryEndomorphism_iff :
    IsBoundaryEndomorphism V.toInteraction W W₀.propagator Ω ↔
      ∀ F, IsFormalImage (W₀.boundaryOperator V) F.1 (Ω F).1 := forall_congr' fun F => by
  have h := fun p => W₀.boundaryOperator_eq (V := V) (chi := fun r => (W.chi r).1)
    (chiDual := fun r => (W.chiDual r).1) (F := orderPart F.1 p)
    (ResidualStates.orderPart_mem F.2.1.1 p).2.1
  refine forall₂_congr fun l e => ?_
  simp only [h]

/-- Equivalent states are joined by a change of data for the Laplacian. -/
theorem areEquivalentStates_iff : AreEquivalentStates V W₀ W φ ψ ↔
    ∃ Ω τ Ψ χ, (∀ F, IsFormalImage (W₀.boundaryOperator V) F.1 (Ω 0 F).1) ∧
      (∀ F, IsFormalImage (W.boundaryOperator V) F.1 (Ω 1 F).1) ∧
      IsChangePath ((HahnSeries.single 2 1 : LaurentSeries ℂ) • stateLaplacian ι W) Ω τ Ψ χ ∧
      (Ψ 0).1 = φ ∧ (Ψ 1).1 = ψ := by
  constructor
  · rintro ⟨Ω, τ, Ψ, χ, h₀, h₁, hc, rfl, rfl, h⟩
    exact ⟨Ω, τ, Ψ, χ, h₀, h₁, ⟨hc, fun t ht => ⟨Subtype.ext (h t ht).1, (h t ht).2⟩⟩, rfl, rfl⟩
  · rintro ⟨Ω, τ, Ψ, χ, h₀, h₁, h, rfl, rfl⟩
    exact ⟨Ω, τ, Ψ, χ, h₀, h₁, h.1, rfl, rfl, fun t ht =>
      ⟨congrArg Subtype.val (h.2 t ht).1, (h.2 t ht).2⟩⟩

/-- **Equivalence of states is transitive.** -/
theorem areEquivalentStates_trans (h : AreEquivalentStates V W₀ W φ ψ)
    (h' : AreEquivalentStates V W W ψ χ) : AreEquivalentStates V W₀ W φ χ := by
  obtain ⟨Ω, τ, Ψ, χ, h₀, h₁, hp, rfl, rfl⟩ := areEquivalentStates_iff.1 h
  obtain ⟨Ω', τ', Ψ', χ', h₀', h₁', hp', hmeet, rfl⟩ := areEquivalentStates_iff.1 h'
  have hj := hp.join hp' (endomorphism_eq_of_isFormalImage h₁ h₀') (Subtype.ext hmeet.symm)
  refine areEquivalentStates_iff.2 ⟨_, _, _, _, fun F => ?_, fun F => ?_, hj, ?_, ?_⟩
  · rw [joinedPath_zero]
    exact h₀ F
  · rw [joinedPath_one]
    exact h₁' F
  · rw [joinedPath_zero]
  · rw [joinedPath_one]

/-- **The states `φ` of `W₀` and `ψ` of `W` are equivalent by operators of `𝒯`**: a change of data
joins them as in `AreEquivalentStates`, and its operators `τ` belong to `𝒯`. -/
def AreEquivalentBy (V : BFLikeTheory n P.M (1 : ι → ℤ)) (W₀ W : ResidualSpace P)
    (𝒯 : Submodule (LaurentSeries ℂ) (StateOperator P ι W.deg))
    (φ ψ : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ) : Prop :=
  ∃ Ω τ Ψ χ, (∀ F, IsFormalImage (W₀.boundaryOperator V) F.1 (Ω 0 F).1) ∧
    (∀ F, IsFormalImage (W.boundaryOperator V) F.1 (Ω 1 F).1) ∧
    IsChangePath ((HahnSeries.single 2 1 : LaurentSeries ℂ) • stateLaplacian ι W) Ω τ Ψ χ ∧
    (Ψ 0).1 = φ ∧ (Ψ 1).1 = ψ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, τ t ∈ 𝒯

/-- Equivalence by some operators is equivalence. -/
theorem AreEquivalentBy.areEquivalentStates
    {𝒯 : Submodule (LaurentSeries ℂ) (StateOperator P ι W.deg)}
    (h : AreEquivalentBy V W₀ W 𝒯 φ ψ) : AreEquivalentStates V W₀ W φ ψ := by
  obtain ⟨Ω, τ, Ψ, χ, h₀, h₁, hp, hφ, hψ, -⟩ := h
  exact areEquivalentStates_iff.2 ⟨Ω, τ, Ψ, χ, h₀, h₁, hp, hφ, hψ⟩

/-- **Changes are equivalences of states**, by operators that raise the excess of `𝔸` over `𝔹` if
every vertex has more `A` than `B`. -/
theorem IsStateChange.areEquivalentBy
    (h : IsStateChange V.toInteraction W W₀.propagator W.propagator φ ψ) :
    AreEquivalentBy V W₀ W (⨅ _ : HasMoreA V.field, excessRaising P ι W.deg) φ ψ := by
  obtain ⟨⟨Ω, Ω', φ', ψ', hΩ, hΩ', rfl, rfl, A, τ, Ψ, χ, c, hA, hτ, rfl, rfl, rfl, rfl⟩, -⟩ := h
  exact ⟨A, τ, Ψ, χ, isBoundaryEndomorphism_iff.1 hΩ, isBoundaryEndomorphism_iff.1 hΩ', hA, rfl,
    rfl, fun t ht => (hτ t ht).2⟩

end Equivalence

/-- **Changes of states compose.** -/
theorem IsStateChange.trans (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V W.gaugeData) (h : IsStateChange V W η η' φ ψ)
    (h' : IsStateChange V W η' η'' ψ χ) : IsStateChange V W η η'' φ χ := by
  obtain ⟨⟨Ω₀, Ω₁, φ', ψ', h₀, h₁, rfl, rfl, hj⟩, he⟩ := h
  obtain ⟨⟨Ω₁', Ω₂, ψ'', χ', h₁', h₂, hψ, rfl, hj'⟩, he'⟩ := h'
  obtain rfl := h₁.eq h₁'
  obtain rfl := Subtype.ext hψ
  refine ⟨⟨Ω₀, Ω₂, φ', χ', h₀, h₂, rfl, rfl, hj.trans hj'⟩, fun hN => ?_⟩
  have := (he' hN).smul_add_smul hn h3 hwords (he hN) 1 1
  rwa [one_smul, one_smul, sub_add_sub_cancel] at this

/-- **Multiples of changes of states.** -/
theorem IsStateChange.series_smul (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V W.gaugeData) (h : IsStateChange V W η η' φ ψ)
    (z : LaurentSeries ℂ) : IsStateChange V W η η' (z • φ) (z • ψ) := by
  obtain ⟨⟨Ω, Ω', φ', ψ', hΩ, hΩ', rfl, rfl, hj⟩, he⟩ := h
  refine ⟨⟨Ω, Ω', z • φ', z • ψ', hΩ, hΩ', rfl, rfl, hj.series_smul z⟩, fun hN => ?_⟩
  have := (he hN).smul_add_smul hn h3 hwords (he hN) z 0
  rwa [zero_smul, add_zero, smul_sub] at this

/-- **Exact terms are changes of states.** -/
theorem isStateChange_of_exact (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hΩ : IsBoundaryEndomorphism V W η Ω)
    (hφ : φ ∈ OrderedStates P ι W.deg)
    (hφc : IsFormalImage (masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation) φ 0)
    (hψ : ψ ∈ OrderedStates P ι W.deg)
    (hψc : IsFormalImage (masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation) ψ 0)
    {ξ : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hξ : ξ ∈ OrderedStates P ι W.deg)
    (hξd : HasDegree (-1) ξ)
    (he : IsFormalImage (masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation) ξ
      (ψ - φ)) : IsStateChange V W η η φ ψ :=
  ⟨⟨Ω, Ω, ⟨φ, hφ⟩, ⟨ψ, hψ⟩, hΩ, hΩ, rfl, rfl, (areJoined_of_exact (φ := ⟨φ, hφ⟩) (ψ := ⟨ψ, hψ⟩)
    (ξ := ⟨ξ, hξ⟩) (hΩ.raisesOrder hn h3) (hΩ.eq_of_isFormalImage hφc)
    (hΩ.eq_of_isFormalImage hψc) hξd (hΩ.eq_of_isFormalImage he)).mono bot_le⟩,
    fun _ => ⟨ξ, hξ, hξd, (BoundaryGerm.isFormalImage_congr
      (masterOperator_eta_eq_of_isEmpty η) ξ _).1 he⟩⟩

/-- Closed states change into themselves. -/
theorem isStateChange_refl (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hΩ : IsBoundaryEndomorphism V W η Ω)
    (hφ : φ ∈ OrderedStates P ι W.deg)
    (hφc : IsFormalImage (masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation)
      φ 0) : IsStateChange V W η η φ φ :=
  isStateChange_of_exact hn h3 hΩ hφ hφc hφ hφc (Submodule.zero_mem _) (fun _ _ => rfl) (by
    have h₀ := hΩ.isFormalImage_master 0
    rw [map_zero] at h₀
    rw [sub_self]
    exact h₀)

/-- **Constants that start with one are changes of states** on manifolds with boundary, if some
vertex has no more `A` than `B`, as in Chern–Simons theory. -/
theorem isStateChange_series_smul [Nonempty P.N] (hV : ¬HasMoreA V.field) (hn : n ≠ 0)
    (h3 : ∀ t, 3 ≤ V.arity t)
    (hΩ : IsBoundaryEndomorphism V W η Ω)
    (hφ : φ ∈ OrderedStates P ι W.deg)
    (hφc : IsFormalImage (masterOperator V { W.gaugeData with eta := η } P.boundaryOrientation) φ 0)
    {w : LaurentSeries ℂ} (hw : ∀ e < 0, w.coeff e = 0) (hw₀ : w.coeff 0 = 1) :
    IsStateChange V W η η φ (w • φ) := by
  lift φ to OrderedStates P ι W.deg using hφ
  exact ⟨⟨Ω, Ω, φ, w • φ, hΩ, hΩ, rfl, rfl, (areJoined_series_smul hn (hΩ.raisesOrder hn h3)
    (hΩ.eq_of_isFormalImage hφc) hw hw₀).mono (le_iInf fun h => absurd h hV)⟩,
    fun h => (not_isEmpty_of_nonempty P.N h).elim⟩

end QuantisationTheory.BVBFV
