/-
Integrals over configurations in an open part of a manifold.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PieceIntegral

/-!
# Configurations in an open part

A form of top degree living over configurations in the image of a map of points, injective on an
open set, is integrable exactly when its pull-back is, and then the integrals agree.

## Main definitions

* `QuantisationTheory.BVBFV.piecePullback`: the pull-back of a form along maps of the points.
* `QuantisationTheory.BVBFV.PieceMaps.single`: one map as a pair whose second map is not used.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_piecePullback`: the integrals agree.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- One map of points as a pair of which the second is used nowhere. -/
def PieceMaps.single {d : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} {A : Type*} [TopologicalSpace A]
    [ChartedSpace H A] [IsManifold I ∞ A] {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
    [IsManifold I ∞ B] {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {f : A → B} {U : Set A} (h : IsPointMap oA oB f U 1) : PieceMaps I oA oA oB where
  fst := f
  snd := f
  domFst := U
  domSnd := ∅
  isPointMap_fst := h
  isPointMap_snd :=
    { isOpen := isOpen_empty
      smooth := h.smooth
      injOn := injOn_empty f
      bijective := fun _ hx => hx.elim
      mul_self := one_mul 1
      frameSign := fun _ _ hx => hx.2.elim }
  ne _ _ _ hy := hy.elim

variable {n K m : ℕ}
  {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (n + 1)) A]
  [IsManifold (𝓡∂ (n + 1)) ∞ A]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
  [IsManifold (𝓡 n) ∞ B]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The pull-back of a form along maps of the bulk and boundary points. -/
def piecePullback (f : A → M) (g : B → N) (F : (Fin K → M) → (Fin m → N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ) :
    (Fin K → A) → (Fin m → B) → (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ :=
  fun x y w => F (f ∘ x) (g ∘ y) (pointsTangent f g x y ∘ w)

omit [IsManifold (𝓡∂ (n + 1)) ∞ A] [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ B]
  [IsManifold (𝓡 n) ∞ N] in
/-- A form pulled back is a form. -/
theorem isTopForm_piecePullback (f : A → M) (g : B → N) {F : (Fin K → M) → (Fin m → N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ} (hF : IsTopForm F) :
    IsTopForm (piecePullback f g F) := fun x y => by
  obtain ⟨Ω, hΩ⟩ := hF (f ∘ x) (g ∘ y)
  exact ⟨Ω.compLinearMap (pointsTangent f g x y).toLinearMap, fun w => hΩ _⟩

variable [T2Space A] [CompactSpace A] [T2Space M] [CompactSpace M] [T2Space B] [CompactSpace B]
  [T2Space N] [CompactSpace N]
  {oA : Manifold.Orientation (𝓡∂ (n + 1)) A} {oM : Manifold.Orientation (𝓡∂ (n + 1)) M}
  {oB : Manifold.Orientation (𝓡 n) B} {oN : Manifold.Orientation (𝓡 n) N}
  {f : A → M} {U : Set A} {g : B → N} {W : Set B}

omit [IsManifold (𝓡∂ (n + 1)) ∞ A] [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ B]
  [IsManifold (𝓡 n) ∞ N] [T2Space A] [CompactSpace A] [T2Space M] [CompactSpace M] [T2Space B]
  [CompactSpace B] [T2Space N] [CompactSpace N] in
/-- The standard division of the points into all of them and none. -/
theorem splitVector_pairedFrame_single
    (w : Fin (K * (n + 1) + m * n) → ConfigurationVector n K m)
    (w₂ : Fin (0 * (n + 1) + 0 * n) → ConfigurationVector n 0 0) :
    ⇑(splitVector n (Equiv.sumEmpty (Fin K) (Fin 0)) (Equiv.sumEmpty (Fin m) (Fin 0))) ∘
        pairedFrame n (Equiv.sumEmpty (Fin K) (Fin 0)) (Equiv.sumEmpty (Fin m) (Fin 0)) w w₂ =
      w := by
  funext i
  have hi : Fin.cast (splitVector_dimension n (Equiv.sumEmpty (Fin K) (Fin 0))
      (Equiv.sumEmpty (Fin m) (Fin 0))) i =
      Fin.castAdd (0 * (n + 1) + 0 * n) i := Fin.ext rfl
  simp only [comp_apply, pairedFrame, hi, Fin.append_left, splitVector_apply]
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · simp [splitFamily]
  · simp [splitFamily]

omit [IsManifold (𝓡∂ (n + 1)) ∞ A] [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ B]
  [IsManifold (𝓡 n) ∞ N] [T2Space A] [CompactSpace A] [T2Space M] [CompactSpace M] [T2Space B]
  [CompactSpace B] [T2Space N] [CompactSpace N] in
/-- The sign of this division is one. -/
theorem splitSign_single :
    splitSign n (Equiv.sumEmpty (Fin K) (Fin 0)) (Equiv.sumEmpty (Fin m) (Fin 0)) = 1 := by
  rw [splitSign, splitVector_pairedFrame_single, Basis.det_self]

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The integrand without points is one, and so is its integral. -/
theorem configurationIntegral_one_nil :
    (IsConfigurationIntegrable oA oB fun (_ : Fin 0 → A) (_ : Fin 0 → B)
        (_ : Fin (0 * (n + 1) + 0 * n) → ConfigurationVector n 0 0) => (1 : ℂ)) ∧
      (∀ c e, ∀ u, configurationIntegrand oA oB (fun (_ : Fin 0 → A) (_ : Fin 0 → B)
        (_ : Fin (0 * (n + 1) + 0 * n) → ConfigurationVector n 0 0) => (1 : ℂ)) c e u = 1) ∧
      configurationIntegral oA oB (fun (_ : Fin 0 → A) (_ : Fin 0 → B)
        (_ : Fin (0 * (n + 1) + 0 * n) → ConfigurationVector n 0 0) => (1 : ℂ)) = 1 := by
  have h : ∀ (c : Fin 0 → A) (e : Fin 0 → B) u, configurationIntegrand oA oB
      (fun (_ : Fin 0 → A) (_ : Fin 0 → B)
        (_ : Fin (0 * (n + 1) + 0 * n) → ConfigurationVector n 0 0) => (1 : ℂ)) c e u = 1 :=
    fun c e u => by simp [configurationIntegrand, configurationSign]
  have huniv : ∀ (c : Fin 0 → A) (e : Fin 0 → B),
      configurationTarget (n := n) c e = univ := fun c e => eq_univ_of_forall fun u =>
    ⟨fun v => v.elim0, fun v => v.elim0, injective_of_subsingleton _, injective_of_subsingleton _⟩
  have hvol : (volume : Measure (ConfigurationVector n 0 0)) univ = 1 := by
    rw [Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod]
    simp [volume_pi]
  refine ⟨Supplements.isConfigurationIntegrable_of_eq_zero (by simp) _, h, ?_⟩
  rw [Supplements.configurationIntegral_eq_finsum
      (Supplements.isConfigurationIntegrable_of_eq_zero (by simp) _),
    finsum_eq_single _ ((Fin.elim0 : Fin 0 → A), (Fin.elim0 : Fin 0 → B))
      fun x hx => absurd (Subsingleton.elim _ _) hx]
  simp only [h, huniv, setIntegral_const, measureReal_def, hvol]
  simp

/-- **A form living over configurations in the image of an open part** is integrable exactly when
its pull-back is, and then the integrals agree. -/
theorem configurationIntegral_piecePullback (hf : IsPointMap oA oM f U 1)
    (hg : IsPointMap oB oN g W 1) {F : (Fin K → M) → (Fin m → N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ} (hF : IsTopForm F)
    (hsupp : ∀ x y w, F x y w ≠ 0 → (∀ j, x j ∈ f '' U) ∧ ∀ j, y j ∈ g '' W)
    (hdom : ∀ x y w, piecePullback f g F x y w ≠ 0 → (∀ j, x j ∈ U) ∧ ∀ j, y j ∈ W) :
    (IsConfigurationIntegrable oA oB (piecePullback f g F) ↔
        IsConfigurationIntegrable oM oN F) ∧
      (IsConfigurationIntegrable oM oN F →
        configurationIntegral oM oN F = configurationIntegral oA oB (piecePullback f g F)) := by
  set Φ := PieceMaps.single hf
  set Ψ := PieceMaps.single hg
  set σ := Equiv.sumEmpty (Fin K) (Fin 0)
  set ρ := Equiv.sumEmpty (Fin m) (Fin 0)
  obtain ⟨hone, hval, hint1⟩ := configurationIntegral_one_nil (n := n) (oA := oA) (oB := oB)
  have hover : PieceMaps.IsOverPieces Φ Ψ σ ρ F := fun x y w hne =>
    ⟨⟨fun j => (hsupp x y w hne).1 _, fun j => j.elim0⟩,
      fun j => (hsupp x y w hne).2 _, fun j => j.elim0⟩
  have hfac : PieceMaps.FactorsOverPieces Φ Ψ σ ρ F (piecePullback f g F)
      (fun _ _ _ => (1 : ℂ)) := by
    intro x₁ y₁ x₂ y₂ _ _ _ _ _ _ w₁ w₂
    rw [mul_one, splitVector_pairedFrame_single]
    exact congrArg₂ (fun p q => F p q _)
      (funext fun v => (splitFamily_inl σ _ _ v)) (funext fun v => (splitFamily_inl ρ _ _ v))
  have h₂ : ∀ (x : Fin 0 → A) (y : Fin 0 → B)
      (w : Fin (0 * (n + 1) + 0 * n) → ConfigurationVector n 0 0), (1 : ℂ) ≠ 0 →
      (∀ j, x j ∈ Φ.domSnd) ∧ ∀ j, y j ∈ Ψ.domSnd := fun _ _ _ _ =>
    ⟨fun j => j.elim0, fun j => j.elim0⟩
  have hiff : IsConfigurationIntegrable oM oN F →
      IsConfigurationIntegrable oA oB (piecePullback f g F) := by
    refine fun hi => ⟨(isTopForm_piecePullback f g hF).isConfigurationForm, fun c e => ?_⟩
    have hσ : ∀ p q : ℕ, SigmaFinite (volume : Measure (ConfigurationVector n p q)) := fun p q =>
      have := isAddHaarMeasure_volume_configurationVector (n := n) (k := p) (m := q)
      inferInstance
    have := hσ K m
    have := hσ 0 0
    set a : ((Fin K → A) × (Fin m → B)) × ((Fin 0 → A) × (Fin 0 → B)) :=
      ((c, e), (Fin.elim0, Fin.elim0))
    set S₁ := {u : ConfigurationVector n K m | u ∈ configurationTarget c e ∧
      (∀ j, configurationBulkPoint c u j ∈ Φ.domFst) ∧
        ∀ j, configurationBoundaryPoint e u j ∈ Ψ.domFst}
    set S₂ := {u : ConfigurationVector n 0 0 | u ∈ configurationTarget a.2.1 a.2.2 ∧
      (∀ j, configurationBulkPoint a.2.1 u j ∈ Φ.domSnd) ∧
        ∀ j, configurationBoundaryPoint a.2.2 u j ∈ Ψ.domSnd}
    have hS₂ : S₂ = univ := eq_univ_of_forall fun u =>
      ⟨⟨fun v => v.elim0, fun v => v.elim0, injective_of_subsingleton _,
        injective_of_subsingleton _⟩, fun j => j.elim0, fun j => j.elim0⟩
    have hpre : splitVector n σ ρ ⁻¹' PieceMaps.mixedTarget Φ Ψ (PieceMaps.splitChart σ ρ a).1
        (PieceMaps.splitChart σ ρ a).2 = S₁ ×ˢ S₂ := PieceMaps.preimage_mixedTarget
    have hmp := measurePreserving_splitVector (n := n) σ ρ
    have hme := measurableEmbedding_splitVector (n := n) σ ρ
    have hmeas : MeasurableSet (S₁ ×ˢ S₂) :=
      hpre ▸ hme.measurable PieceMaps.measurableSet_mixedTarget
    have hm := (hmp.integrableOn_comp_preimage hme).2
      (PieceMaps.integrableOn_mixedCoefficient_configurationWeight
        (Φ := Φ) (Ψ := Ψ) (c := (PieceMaps.splitChart σ ρ a).1)
        (e := (PieceMaps.splitChart σ ρ a).2) hF hi)
    rw [hpre] at hm
    have hm' : IntegrableOn (fun z : ConfigurationVector n K m × ConfigurationVector n 0 0 =>
        configurationIntegrand oA oB (piecePullback f g F) c e z.1) (S₁ ×ˢ S₂)
        (volume.prod volume) := by
      refine hm.congr_fun (fun z hz => ?_) hmeas
      refine (PieceMaps.mixedCoefficient_split (a := a) hF hfac
        (show z ∈ splitVector n σ ρ ⁻¹' _ from hpre.symm ▸ hz)).trans ?_
      rw [hval, mul_one, splitSign_single, Complex.ofReal_one, one_mul]
    rw [IntegrableOn, ← Measure.prod_restrict, hS₂,
      Measure.restrict_univ] at hm'
    have hne : NeZero (volume : Measure (ConfigurationVector n 0 0)) := ⟨fun h0 => by
      have hvol : (volume : Measure (ConfigurationVector n 0 0)) univ = 1 := by
        rw [Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod]
        simp [volume_pi]
      simp [h0] at hvol⟩
    obtain ⟨y, hy⟩ := hm'.prod_left_ae.exists
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := S₁) hy measurableSet_target fun u hu => ?_
    rw [show configurationIntegrand oA oB (piecePullback f g F) c e = _ from
      configurationIntegrand_eq_chartCoefficient (c, e)]
    simp only [chartCoefficient]
    by_contra hne'
    exact hu.2 ⟨hu.1, hdom _ _ _ fun h0 => hne' (by rw [h0, mul_zero, mul_zero])⟩
  have hpieces := fun hG => PieceMaps.configurationIntegral_pieces hF hover hfac hdom h₂ hG hone
  refine ⟨⟨fun hG => PieceMaps.isConfigurationIntegrable_pieces hF hover hfac hdom h₂ hG hone,
    hiff⟩, fun hi => ?_⟩
  rw [hpieces (hiff hi), hint1, splitSign_single]
  simp

end QuantisationTheory.BVBFV
