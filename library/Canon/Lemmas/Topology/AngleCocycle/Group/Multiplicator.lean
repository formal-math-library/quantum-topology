/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Topology.AngleCocycle.Product
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Multiplicators of cocycles on a simply connected compact group

A cocycle in degree one on a compact, simply connected, locally path connected group `G` pulls
back along the multiplication to the sum of its pullbacks along the two projections, up to a
coboundary.  A choice of that coboundary is a multiplicator; averaging makes it associative, so
that it defines a central extension of `G` by the circle.

## Main results

* `AngleCocycle.exists_isMultiplicator`: multiplicators exist.
* `AngleCocycle.exists_isMultiplicator_associative`: associative multiplicators exist.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace AngleCocycle

variable {ι G : Type} [Group G] [TopologicalSpace G]

/-- The pairs whose factors and product lie in the members of the given indices. -/
def pairMember (U : ι → Set G) (k : ι × ι × ι) : Set (G × G) :=
  {p | p.1 ∈ U k.1 ∧ p.2 ∈ U k.2.1 ∧ p.1 * p.2 ∈ U k.2.2}

/-- A multiplicator of a cocycle `z`: functions on the pairs, changing with the indices as the
sum of `z` at the factors minus `z` at the product. -/
def IsMultiplicator (U : ι → Set G) (z : ι → ι → G → UnitAddCircle)
    (F : ι × ι × ι → G × G → UnitAddCircle) : Prop :=
  (∀ k, ContinuousOn (F k) (pairMember U k)) ∧ ∀ k k', ∀ p ∈ pairMember U k ∩ pairMember U k',
    F k' p = F k p +
      (z k.1 k'.1 p.1 + z k.2.1 k'.2.1 p.2 - z k.2.2 k'.2.2 (p.1 * p.2))

/-- The multiplication of phases defined by a multiplicator and a choice of indices. -/
def phaseFactor (F : ι × ι × ι → G × G → UnitAddCircle) (a : G → ι) (x y : G) : UnitAddCircle :=
  F (a x, a y, a (x * y)) (x, y)

variable {U : ι → Set G} {z : ι → ι → G → UnitAddCircle}

omit [Group G] in
/-- The diagonal of a cocycle vanishes. -/
theorem IsCocycle₁.apply_self (hz : IsCocycle₁ U z) {a : ι} {x : G} (hx : x ∈ U a) :
    z a a x = 0 := by
  simpa using hz.2 a a a x ⟨⟨hx, hx⟩, hx⟩

variable [IsTopologicalGroup G]

/-- The members of the cover of the pairs are open. -/
theorem isOpen_pairMember (hU : ∀ a, IsOpen (U a)) (k : ι × ι × ι) : IsOpen (pairMember U k) :=
  ((hU k.1).preimage continuous_fst).inter
    (((hU k.2.1).preimage continuous_snd).inter ((hU k.2.2).preimage continuous_mul))

variable [CompactSpace G] [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]

/-- **Multiplicators exist.** -/
theorem exists_isMultiplicator [Fintype ι] (hU : ∀ a, IsOpen (U a))
    (hcov : ∀ x, ∃ a, x ∈ U a) (hz : IsCocycle₁ U z) : ∃ F, IsMultiplicator U z F := by
  classical
  choose a ha using hcov
  let Z : ι × ι × ι → ι × ι × ι → G × G → UnitAddCircle := fun k k' p =>
    z k.1 k'.1 p.1 + z k.2.1 k'.2.1 p.2 - z k.2.2 k'.2.2 (p.1 * p.2)
  have hW := isOpen_pairMember (U := U) hU
  have hWcov : ∀ p : G × G, ∃ k, p ∈ pairMember U k := fun p =>
    ⟨(a p.1, a p.2, a (p.1 * p.2)), ha _, ha _, ha _⟩
  have hZ : IsCocycle₁ (pairMember U) Z := by
    refine ⟨fun k k' => ?_, fun k k' k'' p hp => ?_⟩
    · exact (((hz.1 _ _).comp continuousOn_fst fun p hp => ⟨hp.1.1, hp.2.1⟩).add
        ((hz.1 _ _).comp continuousOn_snd fun p hp => ⟨hp.1.2.1, hp.2.2.1⟩)).sub
        ((hz.1 _ _).comp continuous_mul.continuousOn fun p hp => ⟨hp.1.2.2, hp.2.2.2⟩)
    · have e₁ := hz.2 k.1 k'.1 k''.1 p.1 ⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2.1⟩
      have e₂ := hz.2 k.2.1 k'.2.1 k''.2.1 p.2 ⟨⟨hp.1.1.2.1, hp.1.2.2.1⟩, hp.2.2.1⟩
      have e₃ := hz.2 k.2.2 k'.2.2 k''.2.2 (p.1 * p.2) ⟨⟨hp.1.1.2.2, hp.1.2.2.2⟩, hp.2.2.2⟩
      simp only [Z, ← e₁, ← e₂, ← e₃]
      abel
  have h₁ : IsTrivial₁ (fun k => (fun y => (y, (1 : G))) ⁻¹' pairMember U k)
      fun k k' y => Z k k' (y, 1) := by
    refine ⟨fun k y => z (a 1) k.2.1 1 - z k.1 k.2.2 y, fun k => ?_, fun k k' y hy => ?_⟩
    · exact continuousOn_const.sub ((hz.1 _ _).mono fun y hy => ⟨hy.1, by simpa using hy.2.2⟩)
    · obtain ⟨⟨hy₁, hy₂, hy₃⟩, hy₁', hy₂', hy₃'⟩ := hy
      rw [mul_one] at hy₃ hy₃'
      have e₁ := hz.2 k.1 k'.1 k'.2.2 y ⟨⟨hy₁, hy₁'⟩, hy₃'⟩
      have e₂ := hz.2 k.1 k.2.2 k'.2.2 y ⟨⟨hy₁, hy₃⟩, hy₃'⟩
      have e₃ := hz.2 (a 1) k.2.1 k'.2.1 1 ⟨⟨ha 1, hy₂⟩, hy₂'⟩
      rw [← e₂] at e₁
      simp only [Z, mul_one]
      linear_combination (norm := abel) e₁ + e₃
  obtain ⟨F, hF, hFZ, -⟩ := exists_isTrivial₁_extends (Y := G) (V := G) hW hWcov hZ
    (isTrivial₁_slice hW hWcov hZ h₁) 1
    (g := fun k v => z (a 1) k.1 1 - z k.2.1 k.2.2 v) (fun k => continuousOn_const.sub
      ((hz.1 _ _).mono fun v hv => ⟨hv.2.1, by simpa using hv.2.2⟩))
    (fun k k' v hv => by
      obtain ⟨⟨hv₁, hv₂, hv₃⟩, hv₁', hv₂', hv₃'⟩ := hv
      rw [one_mul] at hv₃ hv₃'
      have e₁ := hz.2 k.2.1 k'.2.1 k'.2.2 v ⟨⟨hv₂, hv₂'⟩, hv₃'⟩
      have e₂ := hz.2 k.2.1 k.2.2 k'.2.2 v ⟨⟨hv₂, hv₃⟩, hv₃'⟩
      have e₃ := hz.2 (a 1) k.1 k'.1 1 ⟨⟨ha 1, hv₁⟩, hv₁'⟩
      rw [← e₂] at e₁
      simp only [Z, one_mul]
      linear_combination (norm := abel) e₁ + e₃)
  refine ⟨F, hF, fun k k' p hp => ?_⟩
  have h := hFZ k k' p hp
  simp only [Z] at h
  rw [h]
  abel

omit [CompactSpace G] [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] in
/-- The associativity defect of a multiplicator is continuous. -/
theorem continuous_phaseFactor_defect (hU : ∀ a, IsOpen (U a)) {a : G → ι}
    (ha : ∀ x, x ∈ U (a x)) {F : ι × ι × ι → G × G → UnitAddCircle}
    (hF : IsMultiplicator U z F) :
    Continuous fun q : G × G × G => phaseFactor F a q.1 q.2.1 +
      phaseFactor F a (q.1 * q.2.1) q.2.2 - phaseFactor F a q.2.1 q.2.2 -
      phaseFactor F a q.1 (q.2.1 * q.2.2) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  let i := a q₀.1
  let j := a q₀.2.1
  let k := a q₀.2.2
  let g := a (q₀.1 * q₀.2.1)
  let h := a (q₀.2.1 * q₀.2.2)
  let l := a (q₀.1 * (q₀.2.1 * q₀.2.2))
  let N : Set (G × G × G) := {q | q.1 ∈ U i ∧ q.2.1 ∈ U j ∧ q.2.2 ∈ U k ∧ q.1 * q.2.1 ∈ U g ∧
    q.2.1 * q.2.2 ∈ U h ∧ q.1 * (q.2.1 * q.2.2) ∈ U l}
  have hN : N ∈ 𝓝 q₀ := by
    refine IsOpen.mem_nhds ?_ ⟨ha _, ha _, ha _, ha _, ha _, ha _⟩
    exact ((hU i).preimage (by fun_prop)).inter (((hU j).preimage (by fun_prop)).inter
      (((hU k).preimage (by fun_prop)).inter (((hU g).preimage (by fun_prop)).inter
        (((hU h).preimage (by fun_prop)).inter ((hU l).preimage (by fun_prop))))))
  let f : G × G × G → UnitAddCircle := fun q => F (i, j, g) (q.1, q.2.1) +
    F (g, k, l) (q.1 * q.2.1, q.2.2) - F (j, k, h) (q.2.1, q.2.2) -
    F (i, h, l) (q.1, q.2.1 * q.2.2)
  have hf : ContinuousOn f N := by
    refine ((((hF.1 (i, j, g)).comp (Continuous.continuousOn (by fun_prop)) ?_).add
      ((hF.1 (g, k, l)).comp (Continuous.continuousOn (by fun_prop)) ?_)).sub
      ((hF.1 (j, k, h)).comp (Continuous.continuousOn (by fun_prop)) ?_)).sub
      ((hF.1 (i, h, l)).comp (Continuous.continuousOn (by fun_prop)) ?_)
    · exact fun q hq => ⟨hq.1, hq.2.1, hq.2.2.2.1⟩
    · exact fun q hq => ⟨hq.2.2.2.1, hq.2.2.1, by simpa [mul_assoc] using hq.2.2.2.2.2⟩
    · exact fun q hq => ⟨hq.2.1, hq.2.2.1, hq.2.2.2.2.1⟩
    · exact fun q hq => ⟨hq.1, hq.2.2.2.2.1, hq.2.2.2.2.2⟩
  refine (hf.continuousAt hN).congr ?_
  filter_upwards [hN] with q ⟨hi, hj, hk, hg, hh, hl⟩
  have hl' : q.1 * q.2.1 * q.2.2 ∈ U l := by rwa [mul_assoc]
  have e₁ := hF.2 (i, j, g) (a q.1, a q.2.1, a (q.1 * q.2.1)) (q.1, q.2.1)
    ⟨⟨hi, hj, hg⟩, ha _, ha _, ha _⟩
  have e₂ := hF.2 (g, k, l) (a (q.1 * q.2.1), a q.2.2, a (q.1 * q.2.1 * q.2.2))
    (q.1 * q.2.1, q.2.2) ⟨⟨hg, hk, hl'⟩, ha _, ha _, ha _⟩
  have e₃ := hF.2 (j, k, h) (a q.2.1, a q.2.2, a (q.2.1 * q.2.2)) (q.2.1, q.2.2)
    ⟨⟨hj, hk, hh⟩, ha _, ha _, ha _⟩
  have e₄ := hF.2 (i, h, l) (a q.1, a (q.2.1 * q.2.2), a (q.1 * (q.2.1 * q.2.2)))
    (q.1, q.2.1 * q.2.2) ⟨⟨hi, hh, hl⟩, ha _, ha _, ha _⟩
  simp only [phaseFactor, f, mul_assoc] at e₁ e₂ e₃ e₄ ⊢
  rw [e₁, e₂, e₃, e₄]
  abel

/-- **Associative multiplicators exist.** -/
theorem exists_isMultiplicator_associative [Fintype ι] (hU : ∀ a, IsOpen (U a))
    (hz : IsCocycle₁ U z) {a : G → ι} (ha : ∀ x, x ∈ U (a x)) :
    ∃ F, IsMultiplicator U z F ∧ ∀ x y w, phaseFactor F a x y + phaseFactor F a (x * y) w =
      phaseFactor F a y w + phaseFactor F a x (y * w) := by
  obtain ⟨F, hF⟩ := exists_isMultiplicator hU (fun x => ⟨a x, ha x⟩) hz
  let φ := phaseFactor F a
  let D : G × G × G → UnitAddCircle := fun q =>
    φ q.1 q.2.1 + φ (q.1 * q.2.1) q.2.2 - φ q.2.1 q.2.2 - φ q.1 (q.2.1 * q.2.2)
  have : SimplyConnectedSpace (G × G) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace (G × G × G) := SimplyConnectedSpace.prod
  obtain ⟨r, hrc, hr₁, hr⟩ := UnitAddCircle.exists_continuous_lift
    (f := D) (continuous_phaseFactor_defect hU ha hF) ((1, 1, 1) : G × G × G) 0
    (by simp [D])
  let δ : G × G × G × G → ℝ := fun q =>
    r (q.2.1, q.2.2.1, q.2.2.2) - r (q.1 * q.2.1, q.2.2.1, q.2.2.2) +
      r (q.1, q.2.1 * q.2.2.1, q.2.2.2) - r (q.1, q.2.1, q.2.2.1 * q.2.2.2) +
      r (q.1, q.2.1, q.2.2.1)
  have hδ : δ = fun _ => 0 := by
    refine UnitAddCircle.lift_unique (by fun_prop) continuous_const (fun q => ?_)
      (a₀ := (1, 1, 1, 1)) (by simp [δ, hr₁])
    obtain ⟨x, y, w, v⟩ := q
    simp only [δ, AddCircle.coe_add, AddCircle.coe_sub, hr, D, AddCircle.coe_zero, mul_assoc]
    abel
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  let b : G × G → ℝ := fun p => ∫ k, r (p.1, p.2, k) ∂μ
  have hb : Continuous b := by
    let R : C(G × G, C(G, ℝ)) :=
      ContinuousMap.curry ⟨fun q : (G × G) × G => r (q.1.1, q.1.2, q.2), by fun_prop⟩
    refine ((continuous_integral (μ := μ)).comp
      ((ContinuousMap.toLp (E := ℝ) 1 μ ℝ).continuous.comp R.continuous)).congr fun p => ?_
    exact integral_congr_ae (ContinuousMap.coeFn_toLp (E := ℝ) (p := 1) (𝕜 := ℝ) μ (R p))
  have hint : ∀ s : G → ℝ, Continuous s → Integrable s μ := fun s hs =>
    hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrb : ∀ x y w, r (x, y, w) = b (x, y) + b (x * y, w) - b (y, w) - b (x, y * w) := by
    intro x y w
    have i₁ := hint (fun k => r (y, w, k)) (by fun_prop)
    have i₂ := hint (fun k => r (x * y, w, k)) (by fun_prop)
    have i₃ := hint (fun k => r (x, y * w, k)) (by fun_prop)
    have i₄ := hint (fun k => r (x, y, w * k)) (by fun_prop)
    have h : ∫ k, (r (y, w, k) - r (x * y, w, k) + r (x, y * w, k) - r (x, y, w * k) +
        r (x, y, w)) ∂μ = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun k => ?_)
      exact congrFun hδ (x, y, w, k)
    have i₅ := hint (fun _ => r (x, y, w)) continuous_const
    have i₁₂ : Integrable (fun k => r (y, w, k) - r (x * y, w, k)) μ := i₁.sub i₂
    have i₁₃ : Integrable (fun k => r (y, w, k) - r (x * y, w, k) + r (x, y * w, k)) μ :=
      i₁₂.add i₃
    have i₁₄ : Integrable (fun k => r (y, w, k) - r (x * y, w, k) + r (x, y * w, k) -
        r (x, y, w * k)) μ := i₁₃.sub i₄
    rw [integral_add i₁₄ i₅, integral_sub i₁₃ i₄, integral_add i₁₂ i₃, integral_sub i₁ i₂,
      integral_mul_left_eq_self (fun k => r (x, y, k)) w, integral_const, probReal_univ,
      one_smul] at h
    simp only [b]
    linarith
  refine ⟨fun k p => F k p - (b p : UnitAddCircle), ⟨fun k => (hF.1 k).sub
    ((AddCircle.continuous_mk' 1).comp hb).continuousOn, fun k k' p hp => ?_⟩, fun x y w => ?_⟩
  · dsimp only
    rw [hF.2 k k' p hp]
    abel
  · have h : D (x, y, w) = (r (x, y, w) : UnitAddCircle) := (hr _).symm
    rw [hrb x y w] at h
    simp only [AddCircle.coe_add, AddCircle.coe_sub, D, φ, phaseFactor] at h
    simp only [phaseFactor]
    linear_combination (norm := abel) h

end AngleCocycle
