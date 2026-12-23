/-
The representatives of a glued manifold made smooth across the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedSides
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.LeafChange

/-!
# Leaves of the joined representatives

The representatives joined from those of two pieces are determined off the seam only; with their
limits as values there they are regular along the seam.  Squashed across it they are smooth forms on
the glued manifold with the same differential matrix, and a change of width alters them by an
exact form and the same matrix applied to the integrals along the change.

## Main results

* `QuantisationTheory.BVBFV.exists_isSeamValued`: joined forms with the values on the seam.
* `QuantisationTheory.BVBFV.exists_isLeafRegular_joined`: their regularity along the seam.
* `QuantisationTheory.BVBFV.squash_joined_leaf`: the squashed leaves.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- **Joined forms with the values on the seam exist.** -/
theorem exists_isSeamValued (p : P.M → G.S) :
    ∃ chi chiDual eta,
      IsJoinedForms G c₁ c₂ chi chiDual eta ∧ IsSeamValued G c₁ c₂ p chi chiDual := by
  classical
  obtain ⟨chi, chiDual, eta, h⟩ := exists_isJoinedForms G c₁ c₂
  have h₁ : ∀ x, x ∉ range (seamPointFst G) → G.fold (Sum.inl x) ∉ range G.seam :=
    fun x hx => inl_notMem_preimage_seam G hx
  have h₂ : ∀ x, x ∉ range (seamPointSnd G) → G.fold (Sum.inr x) ∉ range G.seam :=
    fun x hx => inr_notMem_preimage_seam G hx
  refine ⟨fun R y => if y ∈ range G.seam then
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡 n) p (joinedFaceA G c₁ c₂ R) y else chi R y,
    fun R y => if y ∈ range G.seam then
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡 n) p (joinedFaceB G c₁ c₂ R) y else chiDual R y,
    eta, ⟨h.eta_fst, h.eta_snd, h.eta_cross, h.eta_opposite,
      fun r x hx => ?_, fun r x hx => ?_, fun r x hx => ?_, fun r x hx => ?_, fun r x hx => ?_,
      fun r x hx => ?_, fun r x hx => ?_, fun r x hx => ?_⟩,
    fun R s => if_pos ⟨s, rfl⟩, fun R s => if_pos ⟨s, rfl⟩⟩
  · rw [if_neg (h₁ x hx)]; exact h.chi_fst r x hx
  · rw [if_neg (h₂ x hx)]; exact h.chi_cross r x hx
  · rw [if_neg (h₂ x hx)]; exact h.chi_snd r x hx
  · rw [if_neg (h₁ x hx)]; exact h.chi_opposite r x hx
  · rw [if_neg (h₁ x hx)]; exact h.chiDual_fst r x hx
  · rw [if_neg (h₂ x hx)]; exact h.chiDual_opposite r x hx
  · rw [if_neg (h₂ x hx)]; exact h.chiDual_snd r x hx
  · rw [if_neg (h₁ x hx)]; exact h.chiDual_cross r x hx

variable {G c₁ c₂} {ι : Type*} {deg : ι → ℕ}
  {χ : (i : ι) → (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (deg i)]→L[ℝ] ℝ}

omit G c₁ c₂ in
/-- A member with renamed degree is a combination. -/
theorem castForm_mem_formSpan {i : ι} (h : deg i = q) : castForm h (χ i) ∈ formSpan χ q := by
  subst h
  exact Submodule.subset_span ⟨i, rfl, rfl⟩

omit G c₁ c₂ in
/-- A combination of the next degree is one. -/
theorem sum_castForm_mem_formSpan [Fintype ι] (a : ι → ℝ) :
    (fun y => ∑ i, if h : deg i = q then a i • castForm h (χ i) y else 0) ∈ formSpan χ q := by
  have : (fun y => ∑ i, if h : deg i = q then a i • castForm h (χ i) y else 0) =
      ∑ i, if h : deg i = q then a i • castForm h (χ i) else 0 := funext fun y => by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  rw [this]
  refine Submodule.sum_mem _ fun i _ => ?_
  split_ifs with h
  · exact Submodule.smul_mem _ _ (castForm_mem_formSpan h)
  · exact Submodule.zero_mem _

variable {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {t : P.M → ℝ} {δ δo : ℝ}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

/-- **The joined representatives are regular along the seam.** -/
theorem exists_isLeafRegular_joined
    (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
      (EuclideanSpace.single 0 1))
    (hneg : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
      (EuclideanSpace.single 0 1) < 0)
    (hflux : HasUnitFlux G B gf₁ gf₂) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hval : IsSeamValued G c₁ c₂ p chi chiDual) :
    ∃ δ₁, 0 < δ₁ ∧ δ₁ ≤ δ ∧ IsSeamCollar (k := n) G.seam (V ∩ {y | |t y| < δ₁}) B p t δ₁ ∧
      (∀ R, IsLeafRegular G.seam (V ∩ {y | |t y| < δ₁}) p t δ₁ (chi R) fun y =>
        ∑ K, if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
          chiDifferential G c₁ c₂ R K • castForm h (chi K) y else 0) ∧
      ∀ R, IsLeafRegular G.seam (V ∩ {y | |t y| < δ₁}) p t δ₁ (chiDual R) fun y =>
        ∑ K, if h : n + 1 - joinedDegree c₁ c₂ K = n + 1 - joinedDegree c₁ c₂ R + 1 then
          chiDualDifferential G c₁ c₂ R K • castForm h (chiDual K) y else 0 := by
  choose D hD using fun s₀ =>
    exists_seamCharts_joined G c₁ c₂ hC hpos hneg hflux hJ hval (δo := 1 / 4) (by norm_num) s₀
  let dd : (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) ⊕ (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℕ :=
    Sum.elim (joinedDegree c₁ c₂) fun R => n + 1 - joinedDegree c₁ c₂ R
  let all : (i : (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) ⊕ (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) →
      (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (dd i)]→L[ℝ] ℝ
    | .inl R => chi R
    | .inr R => chiDual R
  obtain ⟨δ₁, h0, hle, hcollar, hreg⟩ := exists_isLeafRegular_formSpan (χ := all) hC
    (by norm_num) (by norm_num) fun s₀ => ⟨D s₀, fun i => match i with
      | .inl R => (hD s₀).1 R
      | .inr R => (hD s₀).2 R⟩
  have hA : ∀ q, formSpan chi q ≤ formSpan all q := fun q => Submodule.span_mono <| by
    rintro _ ⟨i, h, rfl⟩; exact ⟨.inl i, h, rfl⟩
  have hB : ∀ q, formSpan chiDual q ≤ formSpan all q := fun q => Submodule.span_mono <| by
    rintro _ ⟨i, h, rfl⟩; exact ⟨.inr i, h, rfl⟩
  exact ⟨δ₁, h0, hle, hcollar,
    fun R => hreg _ _ (hA _ (Submodule.subset_span ⟨R, rfl, rfl⟩))
      (hA _ (sum_castForm_mem_formSpan _)) (hJ.isSmoothFormOn_chi R)
      fun _ hy => hJ.extDeriv_chi R hy,
    fun R => hreg _ _ (hB _ (Submodule.subset_span ⟨R, rfl, rfl⟩))
      (hB _ (sum_castForm_mem_formSpan _)) (hJ.isSmoothFormOn_chiDual R)
      fun _ hy => hJ.extDeriv_chiDual R hy⟩

variable [Fintype ι] {c : ι → ι → ℝ} {ε ε' : ℝ}

omit c₁ c₂ in
/-- **The squashed leaves** of a family regular along the seam with a differential matrix: they are
smooth with that matrix, and a change of width alters them by an exact form and the matrix applied
to the integrals along the change. -/
theorem squash_joined_leaf (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (hχ : ∀ i, IsLeafRegular G.seam V p t δ (χ i) fun y =>
      ∑ j, if h : deg j = deg i + 1 then c i j • castForm h (χ j) y else 0)
    (hε : ε ∈ Ioo 0 (δ / 8)) (hε' : ε' ∈ Ioo 0 (δ / 8)) (i : ι) :
    Manifold.IsSmoothForm (𝓡∂ (n + 1))
        (Manifold.pullback _ _ (seamSquash V B p t ε) (χ i)) ∧
      Manifold.extDeriv (𝓡∂ (n + 1))
          (Manifold.pullback (𝓡∂ (n + 1)) _ (seamSquash V B p t ε) (χ i)) =
        (fun y => ∑ j, if h : deg j = deg i + 1 then
          c i j • castForm h (Manifold.pullback _ _ (seamSquash V B p t ε) (χ j)) y else 0) ∧
      Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod 𝓘(ℝ))
        (Manifold.pullback _ _ (leafFamily V B p t ε ε') fun y =>
          ∑ j, if h : deg j = deg i + 1 then c i j • castForm h (χ j) y else 0) := by
  obtain ⟨h1, h2⟩ := hC.isSmoothForm_pullback_seamSquash (hχ i) hε
  obtain ⟨h3, h4⟩ := hC.isSmoothForm_pullback_leafFamily (hχ i) hε hε'
  exact ⟨h1, h2.trans (funext fun y => pullback_sum_castForm _ _ _ y),
    h4 ▸ h3.extDeriv⟩

end QuantisationTheory.BVBFV

end
