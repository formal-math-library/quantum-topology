/-
Complex linear parts for the data of a family.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearComplexTerms

/-!
# Complex linear parts for a family of data

The linearised equations over the slice become complex linear if a term of order zero is added.  The
complex structure acts on the same functions for all data of a family, and the complex linear part
of a term depends continuously on the term and the datum.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.sliceChange_term`: the complex structure.
* `FurtherProofs.MonopoleKnot.DataPath.continuous_linearPart`: **complex linear parts.**
* `FurtherProofs.MonopoleKnot.DataPath.continuous_commutator`: commutators with the complex
  structure.
-/

open scoped ContDiff Manifold NNReal Topology
open Filter UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A function of two variables, one of which can be chosen near a point. -/
private theorem continuousAt_of_exists {Z X X' U : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace U] {Φ : X × X' → U} (hΦ : Continuous Φ) {δ : Z → X}
    (hδ : Continuous δ) {f : Z → U} {z : Z} {b : X'} (hf : f z = Φ (δ z, b))
    (h : ∀ T ∈ 𝓝 b, ∀ᶠ w in 𝓝 z, ∃ b' ∈ T, f w = Φ (δ w, b')) : ContinuousAt f z := by
  intro T hT
  rw [hf] at hT
  obtain ⟨T₁, h₁, T₂, h₂, hT⟩ := mem_nhds_prod_iff.1 (hΦ.continuousAt hT)
  refine mem_map.2 ?_
  filter_upwards [hδ.continuousAt h₁, h T₂ h₂] with w hw ⟨b', hb', h3⟩
  exact Set.mem_preimage.2 (h3 ▸ hT ⟨hw, hb'⟩)

section Parts

/-- Complex linear parts with respect to different complex linear terms. -/
private theorem part_eq {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {J b b' : S →L[ℝ] S}
    (hJ : ∀ x, J (J x) = -x) (hb : ∀ x, (b - b') (J x) = J ((b - b') x)) (d : S →L[ℝ] S) :
    (1 / 2 : ℝ) • (d + b - J ∘L (d - b) ∘L J) = (1 / 2 : ℝ) • (d + b' - J ∘L (d - b') ∘L J) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h2 := congrArg J (hb x)
  simp only [hJ, sub_apply, map_sub] at h2
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  linear_combination (norm := module) (1 / 2 : ℝ) • h2

/-- Commutators by complex linear parts. -/
private theorem sub_part_comp {S H : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {A : S ≃L[ℝ] H} {J₀ : H →L[ℝ] H} {J : S →L[ℝ] S}
    (hA : ∀ x, A (J x) = J₀ (A x)) (hJ : ∀ x, J (J x) = -x) (d b : S →L[ℝ] S) :
    (A.arrowCongr A d - A.arrowCongr A ((1 / 2 : ℝ) • (d + b - J ∘L (d - b) ∘L J))) ∘L
      ((2 : ℝ) • J₀) = A.arrowCongr A ((d - b) ∘L J - J ∘L (d - b)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := A.surjective x
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply, ← hA, map_smul,
    ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_apply_apply, add_apply,
    hJ, map_sub, map_add, map_neg]
  module

variable {Z H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {S : Z → Type*}
  [∀ z, NormedAddCommGroup (S z)] [∀ z, NormedSpace ℝ (S z)] {A : ∀ z, S z ≃L[ℝ] H}
  {J₀ : H →L[ℝ] H} {J : ∀ z, S z →L[ℝ] S z} {C : ∀ z w, S z ≃L[ℝ] S w}

/-- Terms in isomorphic spaces. -/
private theorem arrowCongr_arrowCongr (hC : ∀ z w x, A w (C z w x) = A z x) (z w : Z)
    (b : S w →L[ℝ] S w) :
    (A z).arrowCongr (A z) ((C w z).arrowCongr (C w z) b) = (A w).arrowCongr (A w) b := by
  obtain h : C w z = (A w).trans (A z).symm :=
    ContinuousLinearEquiv.ext (funext fun x => (A z).eq_symm_apply.2 (hC w z x))
  rw [h]
  ext
  simp

/-- Complex linear parts in an isomorphic space. -/
private theorem arrowCongr_part (hA : ∀ z x, A z (J z x) = J₀ (A z x)) (z : Z)
    (d b : S z →L[ℝ] S z) :
    (A z).arrowCongr (A z) ((1 / 2 : ℝ) • (d + b - J z ∘L (d - b) ∘L J z)) =
      (1 / 2 : ℝ) • ((A z).arrowCongr (A z) d + (A z).arrowCongr (A z) b -
        J₀ ∘L ((A z).arrowCongr (A z) d - (A z).arrowCongr (A z) b) ∘L J₀) := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (A z).surjective x
  simp [← hA]

/-- Complex linear parts depend continuously on a parameter if complex linear terms exist near given
ones. -/
private theorem continuous_part [TopologicalSpace Z] (hC : ∀ z w x, A w (C z w x) = A z x)
    (hA : ∀ z x, A z (J z x) = J₀ (A z x)) (hJ : ∀ z x, J z (J z x) = -x)
    {E : ∀ z, (S z →L[ℝ] S z) → Prop}
    (hE : ∀ {z b b'}, E z b → E z b' → ∀ x, (b - b') (J z x) = J z ((b - b') x))
    (h : ∀ z, ∃ b, E z b ∧ ∀ ε > 0, ∀ᶠ w in 𝓝 z, ∃ b', E w b' ∧
      ‖(C w z).arrowCongr (C w z) b' - b‖ ≤ ε) {b δ : ∀ z, S z →L[ℝ] S z} (hb : ∀ z, E z (b z))
    (hδ : Continuous fun z => (A z).arrowCongr (A z) (δ z)) :
    Continuous fun z => (A z).arrowCongr (A z)
      ((1 / 2 : ℝ) • (δ z + b z - J z ∘L (δ z - b z) ∘L J z)) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨b₀, hb₀, h1⟩ := h z
  refine continuousAt_of_exists (Φ := fun p : (H →L[ℝ] H) × (H →L[ℝ] H) =>
    (1 / 2 : ℝ) • (p.1 + p.2 - J₀ ∘L (p.1 - p.2) ∘L J₀)) (b := (A z).arrowCongr (A z) b₀)
    (by fun_prop) hδ ?_ fun T hT => ?_
  · rw [part_eq (hJ z) (hE (hb z) hb₀), arrowCongr_part hA]
  · obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((A z).arrowCongr (A z)).continuous.continuousAt hT)
    filter_upwards [h1 ε hε] with w ⟨b', hb', h3⟩
    have h4 := h2 (mem_closedBall_iff_norm.2 h3)
    rw [Set.mem_preimage, arrowCongr_arrowCongr hC] at h4
    exact ⟨_, h4, by rw [part_eq (hJ w) (hE (hb w) hb'), arrowCongr_part hA]⟩

end Parts

section Near

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T T' : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {δ : ℝ≥0} {β : Fin n → V →L[ℝ] V}
  {J : N → V →L[ℝ] V}

/-- Complex structures over near manifolds. -/
private theorem sliceChange_complexTerm (h : F.IsNear F' δ) (hJ : IsComplexField F β J)
    (hJ' : IsComplexField F' β J) (x : Completion (SmoothSection F)) :
    h.sliceChange (hJ.term x) = hJ'.term (h.sliceChange x) := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    rw [h.sliceChange_coe (v := v) (w := h.sectionEquiv v) fun _ => rfl, hJ.term_coe, hJ'.term_coe]
    exact h.sliceChange_coe fun _ => rfl

end Near

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **The complex structure** acts on the same functions at all points. -/
theorem sliceChange_term (s t : V) (x : Completion (SmoothSection (P.datum s).pairs)) :
    P.sliceChange s t ((P.datum s).isComplexField.term x) =
      (P.datum t).isComplexField.term (P.sliceChange s t x) :=
  sliceChange_complexTerm (P.exists_isNear_pairs s t).choose_spec (P.datum s).isComplexField
    (P.datum t).isComplexField x

/-- **Complex linear parts** depend continuously on the point and the term. -/
theorem continuous_linearPart (t : V) {Z : Type*} [TopologicalSpace Z] {s : Z → V}
    (hs : Continuous s) {δ b : ∀ z, (P.datum (s z)).ZeroTerm}
    (hδ : Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P.sliceChange (s z) t) (δ z))
    (hb : ∀ z, (P.datum (s z)).IsComplexTerm (b z)) :
    Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P.sliceChange (s z) t)
      ((P.datum (s z)).isComplexField.linearPart (b z) (δ z)) := by
  refine continuous_part (C := fun z w => P.sliceChange (s z) (s w))
    (J₀ := (P.datum t).isComplexField.term) (J := fun z => (P.datum (s z)).isComplexField.term)
    (E := fun z => (P.datum (s z)).IsComplexTerm)
    (fun z w => P.sliceChange_sliceChange (s z) (s w) t) (fun z => P.sliceChange_term (s z) t)
    (fun z => DFunLike.congr_fun (P.datum (s z)).isComplexField.term_comp_term)
    (fun {z b b'} hb hb' x => CarriesTerm.sub_apply hb hb' x) (fun z => ?_) hb hδ
  have y : (P.datum (s z)).ComplexTerm := Classical.arbitrary _
  exact ⟨y.1, y.2.1, fun ε hε => (hs.continuousAt.eventually
    (P.exists_complexTerm_near (s z) y hε)).mono fun w h => h.elim fun b hb => ⟨b.1, b.2.1, hb⟩⟩

/-- **Commutators with the complex structure** depend continuously on the point and the term. -/
theorem continuous_commutator (t : V) {Z : Type*} [TopologicalSpace Z] {s : Z → V}
    (hs : Continuous s) {δ b : ∀ z, (P.datum (s z)).ZeroTerm}
    (hδ : Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P.sliceChange (s z) t) (δ z))
    (hb : ∀ z, (P.datum (s z)).IsComplexTerm (b z)) :
    Continuous fun z => (P.sliceChange (s z) t).arrowCongr (P.sliceChange (s z) t)
      ((δ z - b z) ∘L (P.datum (s z)).isComplexField.term -
        (P.datum (s z)).isComplexField.term ∘L (δ z - b z)) := by
  have h1 := (hδ.sub (P.continuous_linearPart t hs hδ hb)).clm_comp
    (continuous_const (y := (2 : ℝ) • (P.datum t).isComplexField.term))
  exact h1.congr fun z => sub_part_comp (P.sliceChange_term (s z) t)
    (DFunLike.congr_fun (P.datum (s z)).isComplexField.term_comp_term) (δ z) (b z)

end DataPath

end FurtherProofs.MonopoleKnot
