/-
Closed forms with compact support in a box of a chart.
-/
import Canon.Lemmas.Analysis.CompactPoincare
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm
import Canon.Lemmas.Manifold.LocalCohomology.Relative

/-!
# Compactly supported cohomology of a box in a chart

For a pointwise condition `P`, this file gives the forms on the whole manifold which satisfy `P`
and vanish outside a compact subset of an open set, and computes their cohomology when the open
set is the preimage of a box by a chart and `P` is the vanishing on the vectors tangent to a part
`R` of the boundary: it is zero in degrees below the dimension, of dimension at most one in the
top degree, and zero if the box meets the wall outside `R`.

## Main results

* `Manifold.LocalCohomology.eq_zero_of_mem_compactCocyclesIn_zero`: degree zero.
* `Manifold.LocalCohomology.mem_compactCoboundariesIn_of_lt`: the degrees below the top one.
* `Manifold.LocalCohomology.mem_compactCoboundariesIn_of_wall`: a box meeting the wall outside `R`.
* `Manifold.LocalCohomology.exists_smul_sub_mem_compactCoboundariesIn`: the top degree.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ))

/-- The smooth forms on the manifold which satisfy `P` and vanish outside a compact subset of
`U`. -/
def compactFormsIn (U : Set M) (q : ℕ) :
    Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {η | η ∈ smoothFormsOn P univ q ∧
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, η x = 0}
  zero_mem' := ⟨Submodule.zero_mem _, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha, K, hK, hKU, ha0⟩ ⟨hb, L, hL, hLU, hb0⟩
    refine ⟨Submodule.add_mem _ ha hb, K ∪ L, hK.union hL, union_subset hKU hLU, fun x hx => ?_⟩
    show a x + b x = 0
    rw [ha0 x fun h => hx (Or.inl h), hb0 x fun h => hx (Or.inr h), add_zero]
  smul_mem' := by
    rintro c a ⟨ha, K, hK, hKU, ha0⟩
    exact ⟨Submodule.smul_mem _ c ha, K, hK, hKU, fun x hx => by
      show c • a x = 0
      rw [ha0 x hx, smul_zero]⟩

/-- The closed forms which satisfy `P` and vanish outside a compact subset of `U`. -/
def compactCocyclesIn (U : Set M) (q : ℕ) :
    Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :=
  compactFormsIn P U q ⊓ cocyclesOn P univ q

/-- The exterior derivatives of the forms which satisfy `P` and vanish outside a compact subset of
`U`; zero in degree zero. -/
def compactCoboundariesIn (U : Set M) :
    (q : ℕ) → Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
  | 0 => ⊥
  | q + 1 =>
    { carrier := {η | ∃ α ∈ compactFormsIn P U q, ∀ x, Manifold.extDeriv I α x = η x}
      zero_mem' := ⟨0, Submodule.zero_mem _, fun x => extDeriv_zero_apply x⟩
      add_mem' := by
        rintro a b ⟨α, hα, ha⟩ ⟨β, hβ, hb⟩
        exact ⟨α + β, Submodule.add_mem _ hα hβ, fun x => by
          rw [extDeriv_add_apply (differentiableWithinAt_of_mem hα.1 (mem_univ x))
            (differentiableWithinAt_of_mem hβ.1 (mem_univ x)), ha x, hb x]
          rfl⟩
      smul_mem' := by
        rintro c a ⟨α, hα, ha⟩
        exact ⟨c • α, Submodule.smul_mem _ c hα, fun x => by
          rw [extDeriv_smul_apply, ha x]
          rfl⟩ }

variable {P}

/-- A smaller open set has fewer compactly supported forms. -/
theorem compactFormsIn_mono {U V : Set M} (h : V ⊆ U) (q : ℕ) :
    compactFormsIn P V q ≤ compactFormsIn P U q :=
  fun _ ⟨hη, K, hK, hKV, h0⟩ => ⟨hη, K, hK, hKV.trans h, h0⟩

/-- A smaller open set has fewer compactly supported closed forms. -/
theorem compactCocyclesIn_mono {U V : Set M} (h : V ⊆ U) (q : ℕ) :
    compactCocyclesIn P V q ≤ compactCocyclesIn P U q :=
  inf_le_inf_right _ (compactFormsIn_mono h q)

/-- A smaller open set has fewer compactly supported exact forms. -/
theorem compactCoboundariesIn_mono {U V : Set M} (h : V ⊆ U) :
    ∀ q : ℕ, compactCoboundariesIn P V q ≤ compactCoboundariesIn P U q
  | 0 => le_rfl
  | q + 1 => fun _ ⟨α, hα, hd⟩ => ⟨α, compactFormsIn_mono h q hα, hd⟩

end Defs

section Box

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {R : Set M}

/-- The open box with the given sides. -/
def openBox (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i, z i ∈ Ioo (a i) (b i)}

omit [NeZero n] in
/-- An open box is open. -/
theorem isOpen_openBox (a b : Fin n → ℝ) : IsOpen (openBox a b) := by
  simp only [openBox, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

omit [NeZero n] in
/-- An open box is convex. -/
theorem convex_openBox (a b : Fin n → ℝ) : Convex ℝ (openBox a b) := by
  simp only [openBox, Set.ofPred_forall]
  exact convex_iInter fun i =>
    (convex_Ioo (a i) (b i)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

/-- The range of the model is the half-space of the first coordinate. -/
theorem range_model_eq_coordHalfSpace :
    range (𝓡∂ n) = CompactPoincare.coordHalfSpace (0 : Fin n) 0 :=
  range_modelWithCornersEuclideanHalfSpace n

omit [NeZero n] in
/-- A compact subset of an open box is in a smaller closed box with sides of positive length. -/
theorem exists_subset_closedBox {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) (hCb : C ⊆ openBox a b) :
    ∃ l r : Fin n → ℝ, (∀ i, a i < l i ∧ l i < r i ∧ r i < b i) ∧
      ∀ z ∈ C, ∀ i, z i ∈ Icc (l i) (r i) := by
  have h : ∀ i, ∃ l r : ℝ, a i < l ∧ l < r ∧ r < b i ∧ ∀ z ∈ C, z i ∈ Icc l r := fun i => by
    have hi := hab i
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨(2 * a i + b i) / 3, (a i + 2 * b i) / 3, by linarith, by linarith, by linarith,
        fun z hz => hz.elim⟩
    have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) => z i) C :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn
    obtain ⟨zl, hzl, hmin⟩ := hC.exists_isMinOn hne hcont
    obtain ⟨zr, hzr, hmax⟩ := hC.exists_isMaxOn hne hcont
    have h1 := (hCb hzl i).1
    have h2 := (hCb hzr i).2
    have h3 : zl i ≤ zr i := hmin hzr
    exact ⟨(a i + zl i) / 2, (zr i + b i) / 2, by linarith, by linarith, by linarith,
      fun z hz => ⟨by linarith [show zl i ≤ z i from hmin hz],
        by linarith [show z i ≤ zr i from hmax hz]⟩⟩
  choose l r hl hlr hr hz using h
  exact ⟨l, r, fun i => ⟨hl i, hlr i, hr i⟩, fun z hzC i => hz i z hzC⟩

/-- A compact subset of an open box is in a smaller closed box with sides of positive length; if
the box meets the wall this one may start at the wall. -/
theorem exists_closedBox {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) (hCb : C ⊆ openBox a b)
    (hC0 : ∀ z ∈ C, 0 ≤ z 0) :
    ∃ l r : Fin n → ℝ, (∀ i, a i < l i ∧ l i < r i ∧ r i < b i) ∧
      (∀ z ∈ C, ∀ i, z i ∈ Icc (l i) (r i)) ∧ (a 0 < 0 → 0 < b 0 → l 0 = 0) := by
  classical
  obtain ⟨l, r, hlr', hz'⟩ := exists_subset_closedBox hab hC hCb
  have hl : ∀ i, a i < l i := fun i => (hlr' i).1
  have hlr : ∀ i, l i < r i := fun i => (hlr' i).2.1
  have hr : ∀ i, r i < b i := fun i => (hlr' i).2.2
  have hz : ∀ i, ∀ z ∈ C, z i ∈ Icc (l i) (r i) := fun i z hzC => hz' z hzC i
  by_cases h0 : a 0 < 0 ∧ 0 < b 0
  · refine ⟨Function.update l 0 0, Function.update r 0 (max (r 0) (b 0 / 2)), fun i => ?_,
      fun z hzC i => ?_, fun _ _ => by simp⟩
    · rcases eq_or_ne i 0 with rfl | hi
      · simp only [Function.update_self]
        exact ⟨h0.1, lt_max_of_lt_right (by linarith [h0.2]), max_lt (hr 0) (by linarith [h0.2])⟩
      · simp only [Function.update_of_ne hi]
        exact ⟨hl i, hlr i, hr i⟩
    · rcases eq_or_ne i 0 with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hC0 z hzC, le_max_of_le_left (hz 0 z hzC).2⟩
      · simp only [Function.update_of_ne hi]
        exact hz i z hzC
  · exact ⟨l, r, fun i => ⟨hl i, hlr i, hr i⟩, fun z hzC i => hz i z hzC,
      fun h1 h2 => absurd ⟨h1, h2⟩ h0⟩

variable {c : M} {a b : Fin n → ℝ}
  (hOt : openBox a b ∩ range (𝓡∂ n) ⊆ (extChartAt (𝓡∂ n) c).target)

include hOt in
omit [T2Space M] in
open Classical in
/-- A closed form with compact support in the preimage of a box, read in the chart and extended by
zero to the half-space, is smooth and closed there and supported in a smaller closed box. -/
theorem exists_boxReading (hRb : R ⊆ (𝓡∂ n).boundary M) {q : ℕ}
    {θ : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ : θ ∈ cocyclesOn (I := 𝓡∂ n) (tangentialZero R) univ q) {K : Set M} (hK : IsCompact K)
    (hKV : K ⊆ (extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b)
    (h0 : ∀ x ∉ K, θ x = 0) {l r : Fin n → ℝ}
    (hKlr : ∀ x ∈ K, ∀ i, extChartAt (𝓡∂ n) c x i ∈ Icc (l i) (r i)) :
    ∃ τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ τ (range (𝓡∂ n)) ∧
      (∀ z ∈ range (𝓡∂ n), extDerivWithin τ (range (𝓡∂ n)) z = 0) ∧
      CompactPoincare.SupportedInBox univ 0 l r τ ∧
      (∀ z ∈ openBox a b ∩ range (𝓡∂ n), z 0 = 0 → (extChartAt (𝓡∂ n) c).symm z ∈ R →
        ∀ v : Fin q → EuclideanSpace ℝ (Fin n), (∀ i, v i 0 = 0) → τ z v = 0) ∧
      (∀ z, z ∉ openBox a b ∩ range (𝓡∂ n) → τ z = 0) ∧
      ∀ x ∈ (extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b,
        chartForm (𝓡∂ n) c τ x = θ x := by
  set e := extChartAt (𝓡∂ n) c
  set O := openBox a b ∩ range (𝓡∂ n)
  set τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ :=
    fun z => if z ∈ O then formInChartB (𝓡∂ n) c θ z else 0 with hτ
  have hC : IsCompact (e '' K) := hK.image_of_continuousOn
    ((continuousOn_extChartAt c).mono (hKV.trans inter_subset_left))
  have hzero : ∀ z, z ∉ e '' K → τ z = 0 := fun z hz => by
    show (if z ∈ O then formInChartB (𝓡∂ n) c θ z else 0) = 0
    split_ifs with hzO
    · have hx : e.symm z ∉ K := fun h => hz ⟨_, h, e.right_inv (hOt hzO)⟩
      show (θ (e.symm z)).compContinuousLinearMap _ = 0
      rw [h0 _ hx]
      rfl
    · rfl
  have hev : ∀ z ∈ range (𝓡∂ n), z ∉ e '' K → τ =ᶠ[𝓝[range (𝓡∂ n)] z] fun _ => 0 :=
    fun z _ hz => eventually_of_mem
      (mem_nhdsWithin_of_mem_nhds (hC.isClosed.isOpen_compl.mem_nhds hz)) hzero
  have hin : ∀ z ∈ O, τ =ᶠ[𝓝[range (𝓡∂ n)] z] formInChartB (𝓡∂ n) c θ := fun z hz => by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_openBox a b).mem_nhds hz.1)] with y hy hy'
    exact if_pos ⟨hy', hy⟩
  have hKO : ∀ z ∈ e '' K, z ∈ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hKV hx).2, extChartAt_target_subset_range c (e.map_source (hKV hx).1)⟩
  refine ⟨τ, fun z hz => ?_, fun z hz => ?_, fun z _ i _ hzi => ?_, fun z hz hz0 hzR v hv => ?_,
    fun z hz => if_neg hz, fun x hx => ?_⟩
  · by_cases hzK : z ∈ e '' K
    · exact (contDiffWithinAt_formInChart c (hOt (hKO z hzK))
        (hθ.1 _ (mem_univ _)).1).congr_of_eventuallyEq (hin z (hKO z hzK))
          ((hin z (hKO z hzK)).self_of_nhdsWithin hz)
    · exact contDiffWithinAt_const.congr_of_eventuallyEq (hev z hz hzK) (hzero z hzK)
  · by_cases hzK : z ∈ e '' K
    · rw [(hin z (hKO z hzK)).extDerivWithin_eq_of_mem hz,
        ← formInChart_extDeriv_of_differentiableWithinAt c (hOt (hKO z hzK))
          (differentiableWithinAt_of_mem hθ.1 (mem_univ _))]
      show (Manifold.extDeriv (𝓡∂ n) θ (e.symm z)).compContinuousLinearMap _ = 0
      rw [hθ.2 _ (mem_univ _)]
      rfl
    · rw [(hev z hz hzK).extDerivWithin_eq_of_mem hz, extDerivWithin, fderivWithin_fun_const]
      exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ)
  · refine hzero z fun h => hzi ?_
    obtain ⟨x, hx, rfl⟩ := h
    exact hKlr x hx i
  · show (if z ∈ O then formInChartB (𝓡∂ n) c θ z else 0) v = 0
    rw [if_pos hz]
    exact formInChartB_eq_zero hθ.1 hRb (hOt hz) (mem_univ _) hzR hv
  · refine Eq.trans ?_ (chartForm_formInChartB c θ hx.1)
    refine ContinuousAlternatingMap.ext fun v => ?_
    show τ (e x) _ = formInChartB (𝓡∂ n) c θ (e x) _
    rw [show τ (e x) = formInChartB (𝓡∂ n) c θ (e x) from
      if_pos ⟨hx.2, extChartAt_target_subset_range c (e.map_source hx.1)⟩]

include hOt in
open Classical in
/-- A smooth family on the half-space supported in a closed box inside the open one gives a form
with compact support in the preimage of the open box. -/
theorem exists_compactForm_of_boxFamily (hRb : R ⊆ (𝓡∂ n).boundary M) {q : ℕ}
    {β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β (range (𝓡∂ n))) {l r : Fin n → ℝ}
    (hlr : ∀ i, a i < l i ∧ l i < r i ∧ r i < b i)
    (hs : CompactPoincare.SupportedInBox (range (𝓡∂ n)) 0 l r β)
    (hw : ∀ z ∈ openBox a b ∩ range (𝓡∂ n), z 0 = 0 → (extChartAt (𝓡∂ n) c).symm z ∈ R →
      ∀ v : Fin q → EuclideanSpace ℝ (Fin n), (∀ i, v i 0 = 0) → β z v = 0) :
    ∃ α ∈ compactFormsIn (I := 𝓡∂ n) (tangentialZero R)
        ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b) q,
      ∀ x, Manifold.extDeriv (𝓡∂ n) α x =
        if x ∈ (extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b then
          chartForm (𝓡∂ n) c (extDerivWithin β (range (𝓡∂ n))) x else 0 := by
  set e := extChartAt (𝓡∂ n) c
  set V := e.source ∩ e ⁻¹' openBox a b
  set C : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ i, z i ∈ Icc (l i) (r i)} ∩ range (𝓡∂ n)
  have hCO : C ⊆ openBox a b ∩ range (𝓡∂ n) := fun z hz =>
    ⟨fun i => ⟨(hlr i).1.trans_le (hz.1 i).1, (hz.1 i).2.trans_lt (hlr i).2.2⟩, hz.2⟩
  have hC : IsCompact C := by
    refine IsCompact.inter_right ?_ (𝓡∂ n).isClosed_range
    have : {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ∈ Icc (l i) (r i)} =
        EuclideanSpace.equiv (Fin n) ℝ ⁻¹' Set.pi univ fun i => Icc (l i) (r i) := by
      ext z
      simp [Pi.le_def, forall_and]
    rw [this]
    exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun i => isCompact_Icc)
  have hV : IsOpen V := (continuousOn_extChartAt c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) (isOpen_openBox a b)
  set L := e.symm '' C
  have hL : IsCompact L :=
    hC.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono (hCO.trans hOt))
  have hLV : L ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨e.map_target (hOt (hCO hz)), ?_⟩
    rw [mem_preimage, e.right_inv (hOt (hCO hz))]
    exact (hCO hz).1
  set α : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ :=
    fun x => if x ∈ V then chartForm (𝓡∂ n) c β x else 0
  have hzero : ∀ x ∉ L, α x = 0 := fun x hx => by
    show (if x ∈ V then chartForm (𝓡∂ n) c β x else 0) = 0
    split_ifs with hxV
    · have hzr : e x ∈ range (𝓡∂ n) := extChartAt_target_subset_range c (e.map_source hxV.1)
      obtain ⟨i, hi⟩ : ∃ i, e x i ∉ Icc (l i) (r i) := by
        by_contra h
        push Not at h
        exact hx ⟨e x, ⟨h, hzr⟩, e.left_inv hxV.1⟩
      refine ContinuousAlternatingMap.ext fun v => ?_
      show β (e x) _ = 0
      rw [hs _ hzr i (Nat.zero_le _) hi]
      rfl
    · rfl
  have hin : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, α y = chartForm (𝓡∂ n) c β y := fun x hx =>
    eventually_of_mem (hV.mem_nhds hx) fun y hy => if_pos hy
  have hout : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, α y =
      (0 : (y : M) → TangentSpace (𝓡∂ n) y [⋀^Fin q]→L[ℝ] ℝ) y := fun x hx =>
    eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds fun h => hx (hLV h)) hzero
  have hzr : ∀ x ∈ V, e x ∈ range (𝓡∂ n) := fun x hx =>
    extChartAt_target_subset_range c (e.map_source hx.1)
  refine ⟨α, ⟨?_, L, hL, hLV, hzero⟩, fun x => ?_⟩
  · refine mem_smoothFormsOn_of_eventuallyEq fun x _ => ?_
    by_cases hx : x ∈ V
    · refine ⟨chartForm (𝓡∂ n) c β, contDiffWithinAt_chartForm hx.1 (hβ _ (hzr x hx)),
        fun hxR v hv => ?_, hin x hx⟩
      have hbd : (𝓡∂ n).IsBoundaryPoint x := hRb hxR
      exact hw (e x) ⟨hx.2, hzr x hx⟩ ((isBoundaryPoint_iff_extChartAt_apply_zero hx.1).1 hbd)
        (by rwa [e.left_inv hx.1]) _ fun i => tangentCoordChange_apply_zero hx.1 hbd (hv i)
    · exact ⟨0, by rw [formInChart_zero]; exact contDiffWithinAt_const, Submodule.zero_mem _,
        hout x hx⟩
  · split_ifs with hx
    · rw [extDeriv_congr_of_eventuallyEq (hin x hx),
        extDeriv_chartForm hx.1 (hβ _ (hzr x hx))]
    · rw [extDeriv_congr_of_eventuallyEq (hout x hx)]
      exact extDeriv_zero_apply x

variable (hRb : R ⊆ (𝓡∂ n).boundary M) (hRc : IsClosed R)
  (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → y ∈ R) (hab : ∀ i, a i < b i)

include hOt hRb hab in
omit [T2Space M] in
open Classical in
/-- A closed form of degree zero with compact support in the preimage of a box is zero. -/
theorem eq_zero_of_mem_compactCocyclesIn_zero
    {θ : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin 0]→L[ℝ] ℝ}
    (hθ : θ ∈ compactCocyclesIn (I := 𝓡∂ n) (tangentialZero R)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b) 0) : θ = 0 := by
  obtain ⟨⟨-, K, hK, hKV, h0⟩, hθc⟩ := hθ
  set e := extChartAt (𝓡∂ n) c
  obtain ⟨l, r, hlr, hbox, -⟩ := exists_closedBox hab (C := e '' K)
    (hK.image_of_continuousOn ((continuousOn_extChartAt c).mono (hKV.trans inter_subset_left)))
    (by rintro _ ⟨x, hx, rfl⟩; exact (hKV hx).2)
    (by
      rintro _ ⟨x, hx, rfl⟩
      have h := extChartAt_target_subset_range c (e.map_source (hKV hx).1)
      rwa [range_modelWithCornersEuclideanHalfSpace] at h)
  obtain ⟨τ, hτ, hτd, hτs, -, -, hτθ⟩ := exists_boxReading hOt hRb hθc hK hKV h0
    fun x hx => hbox _ (mem_image_of_mem e hx)
  set z₁ : EuclideanSpace ℝ (Fin n) :=
    (|r 0| + 1) • EuclideanSpace.single (0 : Fin n) 1 with hz₁
  have hz₁r : z₁ ∈ range (𝓡∂ n) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ z₁ 0
    simp [hz₁]
    positivity
  have hτz₁ : τ z₁ = 0 := hτs z₁ (mem_univ _) 0 le_rfl fun h => by
    have h2 := h.2
    simp [hz₁] at h2
    linarith [le_abs_self (r 0)]
  funext x
  by_cases hx : x ∈ K
  · rw [← hτθ x (hKV hx)]
    refine ContinuousAlternatingMap.ext fun v => ?_
    show τ (e x) _ = 0
    refine (congrArg (τ (e x)) (Subsingleton.elim _ ![])).trans ?_
    have hg : DifferentiableOn ℝ (fun z => τ z ![]) (range (𝓡∂ n)) := fun z hz =>
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
        ![]).differentiableAt.comp_differentiableWithinAt z (hτ.differentiableOn (by simp) z hz)
    have hg0 : ∀ z ∈ range (𝓡∂ n), fderivWithin ℝ (fun z => τ z ![]) (range (𝓡∂ n)) z = 0 :=
      fun z hz => by
        refine ContinuousLinearMap.ext fun u => ?_
        have h := congrArg (fun f => f ![u]) (hτd z hz)
        rw [extDerivWithin_apply (hτ.differentiableOn (by simp) z hz)
          ((𝓡∂ n).uniqueDiffOn z hz)] at h
        have hrem : ∀ i : Fin 1, i.removeNth ![u] = (![] : Fin 0 → EuclideanSpace ℝ (Fin n)) :=
          fun i => Subsingleton.elim _ _
        simpa [hrem] using h
    have hconst := (𝓡∂ n).convex_range.is_const_of_fderivWithin_eq_zero hg hg0
      (extChartAt_target_subset_range c (e.map_source (hKV hx).1)) hz₁r
    rw [hconst, hτz₁]
    rfl
  · exact h0 x hx

include hOt hRb hRc hRo hab in
open Classical in
/-- The closed forms with support in a compact subset `K` of the preimage of a box are exact with
compact supports up to the multiples of one family, which is zero below the top degree and when
the box meets the wall outside `R`. -/
theorem exists_smul_sub_exact {k : ℕ} {K : Set M} (hK : IsCompact K)
    (hKV : K ⊆ (extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b) :
    ∃ Ω : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      (k + 1 ≠ n → Ω = 0) ∧
      ((∃ z ∈ openBox a b ∩ range (𝓡∂ n), z 0 = 0 ∧ (extChartAt (𝓡∂ n) c).symm z ∉ R) → Ω = 0) ∧
      ∀ θ ∈ cocyclesOn (I := 𝓡∂ n) (tangentialZero R) univ (k + 1), (∀ x ∉ K, θ x = 0) →
        ∃ (t : ℝ) (α : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin k]→L[ℝ] ℝ),
          α ∈ compactFormsIn (I := 𝓡∂ n) (tangentialZero R)
            ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b) k ∧
          ∀ x, Manifold.extDeriv (𝓡∂ n) α x = θ x - t • Ω x := by
  set e := extChartAt (𝓡∂ n) c
  set V := e.source ∩ e ⁻¹' openBox a b
  have hS : range (𝓡∂ n) = CompactPoincare.coordHalfSpace (0 : Fin n) 0 :=
    range_model_eq_coordHalfSpace
  have hSmem : ∀ z : EuclideanSpace ℝ (Fin n), z ∈ range (𝓡∂ n) ↔ 0 ≤ z 0 := fun z => by
    rw [hS]; rfl
  obtain ⟨l, r, hlr, hbox, hl0⟩ := exists_closedBox hab (C := e '' K)
    (hK.image_of_continuousOn ((continuousOn_extChartAt c).mono (hKV.trans inter_subset_left)))
    (by rintro _ ⟨x, hx, rfl⟩; exact (hKV hx).2)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hSmem _).1 (extChartAt_target_subset_range c (e.map_source (hKV hx).1)))
  -- from a primitive on the half-space to one on the manifold
  have hfinish : ∀
      (Ω₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ)
      (θ : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ)
      (τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ) (t : ℝ)
      (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ),
      (∀ x ∉ K, θ x = 0) → (∀ x ∈ V, chartForm (𝓡∂ n) c τ x = θ x) →
      ContDiffOn ℝ ∞ β (range (𝓡∂ n)) → CompactPoincare.SupportedInBox (range (𝓡∂ n)) 0 l r β →
      (∀ z ∈ openBox a b ∩ range (𝓡∂ n), z 0 = 0 → e.symm z ∈ R →
        ∀ v : Fin k → EuclideanSpace ℝ (Fin n), (∀ i, v i 0 = 0) → β z v = 0) →
      (∀ z ∈ range (𝓡∂ n), extDerivWithin β (range (𝓡∂ n)) z = τ z - t • Ω₀ z) →
      ∃ α ∈ compactFormsIn (I := 𝓡∂ n) (tangentialZero R) V k,
        ∀ x, Manifold.extDeriv (𝓡∂ n) α x =
          θ x - t • (if x ∈ V then chartForm (𝓡∂ n) c Ω₀ x else 0) := by
    intro Ω₀ θ τ t β hθ0 hτθ hβ hβs hβw hβd
    obtain ⟨α, hα, hαd⟩ := exists_compactForm_of_boxFamily hOt hRb hβ hlr hβs hβw
    refine ⟨α, hα, fun x => ?_⟩
    by_cases hx : x ∈ V
    · rw [hαd x, if_pos hx, if_pos hx, ← hτθ x hx]
      refine ContinuousAlternatingMap.ext fun v => ?_
      show extDerivWithin β (range (𝓡∂ n)) (e x) _ = τ (e x) _ - t • Ω₀ (e x) _
      rw [hβd _ (extChartAt_target_subset_range c (e.map_source hx.1))]
      rfl
    · rw [hαd x, if_neg hx, if_neg hx, smul_zero, sub_zero,
        hθ0 x fun h => hx (hKV h)]
  by_cases hwall : ∃ z ∈ openBox a b ∩ range (𝓡∂ n), z 0 = 0
  · obtain ⟨z₀, hz₀, hz₀0⟩ := hwall
    have ha0 : a 0 < 0 := hz₀0 ▸ (hz₀.1 0).1
    have hb0 : 0 < b 0 := hz₀0 ▸ (hz₀.1 0).2
    have hl : l 0 = 0 := hl0 ha0 hb0
    by_cases hfree : e.symm z₀ ∈ R
    · -- the wall of the box lies in `R`
      have hallR : ∀ z ∈ openBox a b ∩ range (𝓡∂ n), z 0 = 0 → e.symm z ∈ R := fun z hz hz0 =>
        symm_mem_of_convex hRc hRo ((convex_openBox a b).inter (𝓡∂ n).convex_range) hOt hz₀ hz₀0
          hz hz0 hfree
      obtain ⟨Ω₀, hΩ0, hΩ⟩ := CompactPoincare.exists_primitive_tangential (l := l) (r := r)
        (fun i => (hlr i).2.1) hl k
      refine ⟨fun x => if x ∈ V then chartForm (𝓡∂ n) c Ω₀ x else 0, fun h => ?_,
        fun ⟨z, hz, hz0, hzR⟩ => absurd (hallR z hz hz0) hzR, fun θ hθ hθ0 => ?_⟩
      · funext x
        show (if x ∈ V then chartForm (𝓡∂ n) c Ω₀ x else 0) = 0
        rw [hΩ0 h]
        split_ifs <;> rfl
      obtain ⟨τ, hτ, hτd, hτs, hτw, hτO, hτθ⟩ := exists_boxReading hOt hRb hθ hK hKV hθ0
        fun x hx => hbox _ (mem_image_of_mem e hx)
      obtain ⟨t, β, hβ, hβs, hβw, hβd⟩ := hΩ τ (hS ▸ hτ) (hS ▸ hτd) (fun z _ => hτs z (mem_univ z))
        fun z hz0 v hv => by
          by_cases hzO : z ∈ openBox a b ∩ range (𝓡∂ n)
          · exact hτw z hzO hz0 (hallR z hzO hz0) v hv
          · rw [hτO z hzO]
            rfl
      obtain ⟨α, hα, hαd⟩ := hfinish Ω₀ θ τ t β hθ0 hτθ (hS ▸ hβ) (hS ▸ hβs)
        (fun z _ hz0 _ => hβw z hz0) (hS ▸ hβd)
      exact ⟨t, α, hα, hαd⟩
    · -- the wall of the box misses `R`
      have hnone : ∀ z ∈ openBox a b ∩ range (𝓡∂ n), z 0 = 0 → e.symm z ∉ R :=
        fun z hz hz0 hzR => hfree (symm_mem_of_convex hRc hRo
          ((convex_openBox a b).inter (𝓡∂ n).convex_range) hOt hz hz0 hz₀ hz₀0 hzR)
      refine ⟨0, fun _ => rfl, fun _ => rfl, fun θ hθ hθ0 => ?_⟩
      obtain ⟨τ, hτ, hτd, hτs, -, -, hτθ⟩ := exists_boxReading hOt hRb hθ hK hKV hθ0
        fun x hx => hbox _ (mem_image_of_mem e hx)
      obtain ⟨β, hβ, hβs, hβd⟩ := CompactPoincare.exists_primitive_halfSpace (l := l) (r := r) hl
        (hl ▸ (hlr 0).2.1.le) (hS ▸ hτ) (hS ▸ hτd) (fun z _ => hτs z (mem_univ z))
      obtain ⟨α, hα, hαd⟩ := hfinish 0 θ τ 0 β hθ0 hτθ (hS ▸ hβ) (hS ▸ hβs)
        (fun z hz hz0 hzR => absurd hzR (hnone z hz hz0))
        (fun z hz => by
          rw [zero_smul, sub_zero, hS]
          exact hβd z (hS ▸ hz))
      exact ⟨0, α, hα, fun x => by simpa using hαd x⟩
  · -- the box misses the wall
    push Not at hwall
    obtain ⟨Ω₀, -, hΩ0, hΩ⟩ := CompactPoincare.exists_isExactInBox_sub_smul (l := l) (r := r)
      (fun i => (hlr i).2.1) 0 (k + 1) (Nat.zero_le n)
    refine ⟨fun x => if x ∈ V then chartForm (𝓡∂ n) c Ω₀ x else 0, fun h => ?_,
      fun ⟨z, hz, hz0, _⟩ => absurd hz0 (hwall z hz), fun θ hθ hθ0 => ?_⟩
    · funext x
      show (if x ∈ V then chartForm (𝓡∂ n) c Ω₀ x else 0) = 0
      rw [hΩ0 (by simpa using h)]
      split_ifs <;> rfl
    obtain ⟨τ, hτ, hτd, hτs, -, hτO, hτθ⟩ := exists_boxReading hOt hRb hθ hK hKV hθ0
      fun x hx => hbox _ (mem_image_of_mem e hx)
    -- the box lies in the interior
    set C : Set (EuclideanSpace ℝ (Fin n)) := e '' K
    have hC : IsCompact C :=
      hK.image_of_continuousOn ((continuousOn_extChartAt c).mono (hKV.trans inter_subset_left))
    have hCpos : ∀ z ∈ C, 0 < z 0 := by
      rintro _ ⟨x, hx, rfl⟩
      have hr := extChartAt_target_subset_range c (e.map_source (hKV hx).1)
      exact lt_of_le_of_ne ((hSmem _).1 hr) (Ne.symm (hwall _ ⟨(hKV hx).2, hr⟩))
    have hτC : ∀ z ∉ C, τ z = 0 := fun z hz => by
      by_cases hzO : z ∈ openBox a b ∩ range (𝓡∂ n)
      · have hx : e.symm z ∈ V :=
          ⟨e.map_target (hOt hzO), by rw [mem_preimage, e.right_inv (hOt hzO)]; exact hzO.1⟩
        have hxK : e.symm z ∉ K := fun h => hz ⟨_, h, e.right_inv (hOt hzO)⟩
        have h1 := hτθ _ hx
        rw [hθ0 _ hxK] at h1
        have h2 : formInChartB (𝓡∂ n) c (chartForm (𝓡∂ n) c τ) z = τ z :=
          formInChartB_chartForm c τ (hOt hzO)
        rw [← h2]
        show (chartForm (𝓡∂ n) c τ (e.symm z)).compContinuousLinearMap _ = 0
        rw [h1]
        rfl
      · exact hτO z hzO
    have hτg : ContDiff ℝ ∞ τ := contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ C
      · exact hτ.contDiffAt (by rw [hS]; exact CompactPoincare.coordHalfSpace_mem_nhds (hCpos z hz))
      · exact contDiffAt_const.congr_of_eventuallyEq
          (eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hz) hτC)
    have hτdg : ∀ z, _root_.extDeriv τ z = 0 := fun z => by
      by_cases hz : z ∈ C
      · have hn : range (𝓡∂ n) ∈ 𝓝 z := by
          rw [hS]; exact CompactPoincare.coordHalfSpace_mem_nhds (hCpos z hz)
        have h := hτd z (mem_of_mem_nhds hn)
        rwa [extDerivWithin, fderivWithin_of_mem_nhds hn] at h
      · have hev : τ =ᶠ[𝓝 z] fun _ => 0 :=
          eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hz) hτC
        rw [hev.extDeriv_eq]
        exact CompactPoincare.extDeriv_zero_form z
    obtain ⟨t, β, hβ, hβs, hβd⟩ := hΩ τ hτg hτdg hτs fun _ _ _ _ i hi => absurd hi (by omega)
    obtain ⟨α, hα, hαd⟩ := hfinish Ω₀ θ τ t β hθ0 hτθ hβ.contDiffOn (fun z _ => hβs z (mem_univ z))
      (fun z hz hz0 => absurd hz0 (hwall z hz)) fun z hz => by
        rw [extDerivWithin, (hβ.differentiable (by simp) z).fderivWithin
          ((𝓡∂ n).uniqueDiffOn z hz)]
        exact congrFun hβd z
    exact ⟨t, α, hα, hαd⟩

include hOt hRb hRc hRo hab in
/-- Below the top degree, the closed forms with compact support in the preimage of a box are
exterior derivatives of such forms. -/
theorem mem_compactCoboundariesIn_of_lt {k : ℕ} (hk : k + 1 ≠ n)
    {θ : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hθ : θ ∈ compactCocyclesIn (I := 𝓡∂ n) (tangentialZero R)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b) (k + 1)) :
    θ ∈ compactCoboundariesIn (I := 𝓡∂ n) (tangentialZero R)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b) (k + 1) := by
  obtain ⟨⟨-, K, hK, hKV, h0⟩, hθc⟩ := hθ
  obtain ⟨Ω, hΩ, -, hall⟩ := exists_smul_sub_exact hOt hRb hRc hRo hab (k := k) hK hKV
  obtain ⟨t, α, hα, hαd⟩ := hall θ hθc h0
  exact ⟨α, hα, fun x => by rw [hαd x, hΩ hk]; simp⟩

include hOt hRb hRc hRo hab in
/-- If the box meets the wall outside `R`, the closed forms with compact support in its preimage
are exterior derivatives of such forms. -/
theorem mem_compactCoboundariesIn_of_wall {k : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ openBox a b ∩ range (𝓡∂ n)) (hz0 : z 0 = 0)
    (hzR : (extChartAt (𝓡∂ n) c).symm z ∉ R)
    {θ : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hθ : θ ∈ compactCocyclesIn (I := 𝓡∂ n) (tangentialZero R)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b) (k + 1)) :
    θ ∈ compactCoboundariesIn (I := 𝓡∂ n) (tangentialZero R)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b) (k + 1) := by
  obtain ⟨⟨-, K, hK, hKV, h0⟩, hθc⟩ := hθ
  obtain ⟨Ω, -, hΩ, hall⟩ := exists_smul_sub_exact hOt hRb hRc hRo hab (k := k) hK hKV
  obtain ⟨t, α, hα, hαd⟩ := hall θ hθc h0
  exact ⟨α, hα, fun x => by rw [hαd x, hΩ ⟨z, hz, hz0, hzR⟩]; simp⟩

include hOt hRb hRc hRo hab in
/-- The closed forms with compact support in the preimage of a box are multiples of any one of
them which is not exact, up to exterior derivatives of such forms. -/
theorem exists_smul_sub_mem_compactCoboundariesIn {k : ℕ}
    {θ θ₀ : (x : M) → TangentSpace (𝓡∂ n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hθ : θ ∈ compactCocyclesIn (I := 𝓡∂ n) (tangentialZero R)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b) (k + 1))
    (hθ₀ : θ₀ ∈ compactCocyclesIn (I := 𝓡∂ n) (tangentialZero R)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b) (k + 1))
    (hne : θ₀ ∉ compactCoboundariesIn (I := 𝓡∂ n) (tangentialZero R)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b) (k + 1)) :
    ∃ t : ℝ, θ - t • θ₀ ∈ compactCoboundariesIn (I := 𝓡∂ n) (tangentialZero R)
      ((extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' openBox a b) (k + 1) := by
  obtain ⟨⟨-, K, hK, hKV, h0⟩, hθc⟩ := hθ
  obtain ⟨⟨-, L, hL, hLV, hL0⟩, hθ₀c⟩ := hθ₀
  obtain ⟨Ω, -, -, hall⟩ := exists_smul_sub_exact hOt hRb hRc hRo hab (k := k) (hK.union hL)
    (union_subset hKV hLV)
  obtain ⟨s, α, hα, hαd⟩ := hall θ hθc fun x hx => h0 x fun h => hx (Or.inl h)
  obtain ⟨s₀, α₀, hα₀, hα₀d⟩ := hall θ₀ hθ₀c fun x hx => hL0 x fun h => hx (Or.inr h)
  have hs₀ : s₀ ≠ 0 := fun h => hne ⟨α₀, hα₀, fun x => by rw [hα₀d x, h]; simp⟩
  refine ⟨s / s₀, α - (s / s₀) • α₀, Submodule.sub_mem _ hα (Submodule.smul_mem _ _ hα₀),
    fun x => ?_⟩
  rw [extDeriv_sub_apply hα.1 (Submodule.smul_mem _ _ hα₀.1) (mem_univ x), extDeriv_smul_apply,
    hαd x, hα₀d x]
  show θ x - s • Ω x - (s / s₀) • (θ₀ x - s₀ • Ω x) = θ x - (s / s₀) • θ₀ x
  rw [smul_sub, smul_smul, div_mul_cancel₀ s hs₀]
  abel

end Box

end Manifold.LocalCohomology
