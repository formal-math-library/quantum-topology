/-
Sets of the upper half-plane that inject into a quotient of finite area.
-/
import Canon.Lemmas.Teichmuller.Moebius
import Canon.Teichmuller.Uniformization
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Sets that inject into a hyperbolic surface of finite area

A hyperbolic surface `ℍ / Δ` has finite area when a set of finite area maps onto it. A
measurable set of the upper half-plane that injects into the surface then has at most this area.
The rectangles `(l, r) × (0, δ)`, which reach the real axis, have infinite area.

* `Teichmuller.IsUniformization.countable`: the group is countable.
* `Teichmuller.IsUniformization.smul_eq_of_fix`: an element with a fixed point acts trivially.
* `Teichmuller.IsUniformization.volume_le`: the bound on the area.
* `Teichmuller.volume_rectangle_eq_top`: the rectangles that reach the real axis.
-/

open UpperHalfPlane Topology MeasureTheory
open scoped MatrixGroups ENNReal Pointwise

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}

/-- The group of a uniformisation is countable. -/
theorem IsUniformization.countable (hu : IsUniformization Δ p) : Countable Δ := by
  have := hu.1
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have : SecondCountableTopology SL(2, ℝ) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology Δ := TopologicalSpace.Subtype.secondCountableTopology _
  exact countable_of_Lindelof_of_discrete

/-- Points in one orbit have the same image. -/
theorem IsUniformization.apply_smul (hu : IsUniformization Δ p) {g : SL(2, ℝ)} (hg : g ∈ Δ)
    (z : ℍ) : p (g • z) = p z :=
  ((hu.2.2.2 z (g • z)).2 ⟨g, hg, rfl⟩).symm

/-- An element of the group that fixes a point is `1` or `-1`. -/
theorem IsUniformization.eq_one_or_eq_neg_one (hu : IsUniformization Δ p) {g : SL(2, ℝ)}
    (hg : g ∈ Δ) {z : ℍ} (hz : g • z = z) : g = 1 ∨ g = -1 :=
  sl2_eq_one_or_neg_one_of_isLocalHomeomorph p hu.2.2.1 g (hu.apply_smul hg) z hz

/-- An element of the group that fixes a point fixes every point. -/
theorem IsUniformization.smul_eq_of_fix (hu : IsUniformization Δ p) {g : SL(2, ℝ)} (hg : g ∈ Δ)
    {z : ℍ} (hz : g • z = z) (w : ℍ) : g • w = w := by
  rcases hu.eq_one_or_eq_neg_one hg hz with rfl | rfl
  · exact one_smul _ w
  · exact neg_one_smul_eq w

/-- Two elements of the group that move one point alike move every point alike. -/
theorem IsUniformization.smul_eq_smul (hu : IsUniformization Δ p) {g g' : SL(2, ℝ)} (hg : g ∈ Δ)
    (hg' : g' ∈ Δ) {z : ℍ} (hz : g • z = g' • z) (w : ℍ) : g • w = g' • w := by
  have h : (g'⁻¹ * g) • z = z := by rw [mul_smul, hz, inv_smul_smul]
  have := hu.smul_eq_of_fix (Δ.mul_mem (Δ.inv_mem hg') hg) h w
  rwa [mul_smul, inv_smul_eq_iff] at this

/-- The area is invariant under `SL(2, ℝ)`. -/
instance : SMulInvariantMeasure SL(2, ℝ) ℍ volume :=
  ⟨fun g _ hs => (SMulInvariantMeasure.measure_preimage_smul (μ := (volume : Measure ℍ)) (g : GL (Fin 2) ℝ) hs :)⟩

instance : MeasurableConstSMul SL(2, ℝ) ℍ := ⟨fun g => (continuous_const_smul g).measurable⟩

/-- A measurable set in which no two points lie in one orbit has at most the area of a
measurable set that maps onto the surface. -/
theorem IsUniformization.volume_le (hu : IsUniformization Δ p) {D A : Set ℍ}
    (hD : MeasurableSet D) (hDsurj : p '' D = Set.univ) (hA : MeasurableSet A)
    (hinj : Set.InjOn p A) : volume A ≤ volume D := by
  classical
  have := hu.countable
  -- one element of the group for each Möbius map
  let T := Set.range fun g : Δ => (fun z : ℍ => (g : SL(2, ℝ)) • z)
  have : Countable T := (Set.countable_range _).to_subtype
  choose γ hγ using fun σ : T => σ.2
  let A' : T → Set ℍ := fun σ => (fun z => ((γ σ : Δ) : SL(2, ℝ)) • z) ⁻¹' A ∩ D
  have hAmeas : ∀ σ, MeasurableSet (A' σ) := fun σ =>
    ((measurable_const_smul _) hA).inter hD
  have hcov : A ⊆ ⋃ σ, (fun z => ((γ σ : Δ) : SL(2, ℝ))⁻¹ • z) ⁻¹' A' σ := by
    intro z hz
    obtain ⟨d, hd, hdz⟩ : ∃ d ∈ D, p d = p z := by
      have : p z ∈ p '' D := hDsurj ▸ Set.mem_univ _
      simpa using this
    obtain ⟨g, hg, hgd⟩ := (hu.2.2.2 d z).1 hdz
    let σ : T := ⟨_, ⟨g, hg⟩, rfl⟩
    refine Set.mem_iUnion.2 ⟨σ, ?_⟩
    have e : ((γ σ : Δ) : SL(2, ℝ)) • d = z := (congrFun (hγ σ) d).trans hgd
    have e' : ((γ σ : Δ) : SL(2, ℝ))⁻¹ • z = d := by rw [← e, inv_smul_smul]
    refine ⟨?_, ?_⟩
    · show ((γ σ : Δ) : SL(2, ℝ)) • ((γ σ : Δ) : SL(2, ℝ))⁻¹ • z ∈ A
      rwa [smul_inv_smul]
    · show ((γ σ : Δ) : SL(2, ℝ))⁻¹ • z ∈ D
      rwa [e']
  have hdisj : Pairwise (Function.onFun Disjoint A') := by
    intro σ τ hne
    refine Set.disjoint_left.2 fun z hσ hτ => hne ?_
    have e : ((γ σ : Δ) : SL(2, ℝ)) • z = ((γ τ : Δ) : SL(2, ℝ)) • z :=
      hinj hσ.1 hτ.1 (by rw [hu.apply_smul (γ σ).2, hu.apply_smul (γ τ).2])
    exact Subtype.ext ((hγ σ).symm.trans
      ((funext fun w => hu.smul_eq_smul (γ σ).2 (γ τ).2 e w).trans (hγ τ)))
  calc volume A ≤ ∑' σ, volume ((fun z => ((γ σ : Δ) : SL(2, ℝ))⁻¹ • z) ⁻¹' A' σ) :=
        (measure_mono hcov).trans (measure_iUnion_le _)
    _ = ∑' σ, volume (A' σ) := by
        congr 1
        ext σ
        exact SMulInvariantMeasure.measure_preimage_smul _ (hAmeas σ)
    _ = volume (⋃ σ, A' σ) := (measure_iUnion hdisj hAmeas).symm
    _ ≤ volume D := measure_mono (Set.iUnion_subset fun σ => Set.inter_subset_right)

/-- A rectangle that reaches the real axis is measurable. -/
theorem measurableSet_rectangle (l r δ : ℝ) :
    MeasurableSet {z : ℍ | z.re ∈ Set.Ioo l r ∧ z.im < δ} :=
  ((isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im continuous_const)).measurableSet

/-- A rectangle that reaches the real axis has infinite area. -/
theorem volume_rectangle_eq_top {l r δ : ℝ} (hlr : l < r) (hδ : 0 < δ) :
    volume {z : ℍ | z.re ∈ Set.Ioo l r ∧ z.im < δ} = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun M => ?_
  obtain ⟨t, ht, htδ, htM⟩ : ∃ t : ℝ, 0 < t ∧ 2 * t ≤ δ ∧ (M : ℝ) ≤ (r - l) / (4 * t) := by
    refine ⟨min (δ / 2) ((r - l) / (4 * (M + 1))), lt_min (by linarith)
      (div_pos (by linarith) (by positivity)), ?_, ?_⟩
    · linarith [min_le_left (δ / 2) ((r - l) / (4 * (M + 1)))]
    · have h := min_le_right (δ / 2) ((r - l) / (4 * ((M : ℝ) + 1)))
      have h0 : 0 < min (δ / 2) ((r - l) / (4 * ((M : ℝ) + 1))) :=
        lt_min (by linarith) (div_pos (by linarith) (by positivity))
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((M : ℝ) + 1))).1 h
      nlinarith [M.2]
  let B : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Set.Ioo l r ×ˢ Set.Ioo t (2 * t))
  have hB : volume B = ENNReal.ofReal ((r - l) * t) := by
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    ring_nf
  have hsub : B ⊆ (↑) '' {z : ℍ | z.re ∈ Set.Ioo l r ∧ z.im < δ} := by
    intro w hw
    have h1 : w.re ∈ Set.Ioo l r := hw.1
    have h2 : w.im ∈ Set.Ioo t (2 * t) := hw.2
    exact ⟨⟨w, ht.trans h2.1⟩, ⟨h1, h2.2.trans_le htδ⟩, rfl⟩
  have hlow : ∀ w ∈ B, ENNReal.ofReal (1 / (4 * t ^ 2)) ≤ ((1 / ‖w.im‖₊) ^ 2 : NNReal) := by
    intro w hw
    have h2 : w.im ∈ Set.Ioo t (2 * t) := hw.2
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 < w.im := ht.trans h2.1
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos hpos, one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [h2.2]
  calc (M : ℝ≥0∞) = ENNReal.ofReal M := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal ((r - l) / (4 * t)) := ENNReal.ofReal_le_ofReal htM
    _ = ENNReal.ofReal (1 / (4 * t ^ 2)) * volume B := by
        rw [hB, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ = ∫⁻ _ in B, ENNReal.ofReal (1 / (4 * t ^ 2)) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ w in B, ((1 / ‖w.im‖₊) ^ 2 : NNReal) :=
        setLIntegral_mono' (Complex.measurableEquivRealProd.measurable
          (measurableSet_Ioo.prod measurableSet_Ioo)) hlow
    _ ≤ _ := by
        rw [UpperHalfPlane.volume_eq_lintegral]
        exact lintegral_mono_set hsub

end Teichmuller
