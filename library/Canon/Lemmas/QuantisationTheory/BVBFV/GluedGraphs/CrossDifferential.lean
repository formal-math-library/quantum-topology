/-
The differential of the propagator between the pieces of a glued manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Contraction
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.LeafDifferentialDual

/-!
# The differential of the propagator between the pieces

The differential passes under the integral over the seam point and falls on one of the two
propagators joined there.  The differential of each is a sum of products of representatives; the
one at the point leaves the integral, which makes the other propagator and the representative at
the seam point a representative carried across the seam.

## Main definitions

* `QuantisationTheory.BVBFV.crossTermA`, `QuantisationTheory.BVBFV.crossTermB`: the two integrands.

## Main results

* `QuantisationTheory.BVBFV.wedgeValue_cons_pairFrame`, `wedgeValue_pair_cons_pairFrame`: a factor
  of the base leaves the contraction with a frame of the fibre.
* `QuantisationTheory.BVBFV.extDeriv_crossReading`: the differential at interior points.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Algebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {p q N D : ℕ}

/-- A factor of the base in front leaves the contraction with a frame of the fibre. -/
theorem wedgeValue_cons_pairFrame (a : X [⋀^Fin p]→L[ℝ] ℝ) (A : List (HomForm (E × U)))
    (pr : X →L[ℝ] E) (hq : p + q = D) (w : Fin D → X) (f : Fin N → U) :
    wedgeValue (HomForm.comp ⟨p, a⟩ (ContinuousLinearMap.fst ℝ X U) ::
        A.map (·.comp ((pr.comp (ContinuousLinearMap.fst ℝ X U)).prod
          (ContinuousLinearMap.snd ℝ X U)))) (pairFrame w f) =
      wedgeValue [⟨p, a⟩,
        ⟨q, (secondSlot (wedgeForm (q + N) A) f).compContinuousLinearMap pr⟩] w := by
  refine (wedgeValue_append_frame [⟨p, a⟩] A pr
    (show degreeSum [(⟨p, a⟩ : HomForm X)] + q = D by simpa [degreeSum] using hq) w f).trans ?_
  rw [wedgeValue_pair _ _ hq]
  have h1 : ∀ {d : ℕ} (hd : d = p) (θ : X [⋀^Fin d]→L[ℝ] ℝ),
      (∀ z : Fin p → X, θ (z ∘ Fin.cast hd) = a z) → ∀ (h' : d + q = D),
      Manifold.wedgeAt θ ((secondSlot (wedgeForm (q + N) A) f).compContinuousLinearMap pr)
          (w ∘ Fin.cast h') =
        Manifold.wedgeAt a ((secondSlot (wedgeForm (q + N) A) f).compContinuousLinearMap pr)
          (w ∘ Fin.cast hq) := by
    rintro d rfl θ hθ h'
    rw [show θ = a from ContinuousAlternatingMap.ext fun z => hθ z]
  refine h1 (by simp [degreeSum]) _ (fun z => ?_) _
  rw [wedgeForm_apply, ← wedgeValue_congr_cast, wedgeValue_singleton_apply]

/-- A factor of the base behind two factors leaves the contraction with a frame of the fibre, with
the sign of passing the frame. -/
theorem wedgeValue_pair_cons_pairFrame (a₁ a₂ : HomForm (E × U)) (b : X [⋀^Fin p]→L[ℝ] ℝ)
    (pr : X →L[ℝ] E) (hq : q + p = D) (hN : a₁.1 + a₂.1 = q + N) (w : Fin D → X)
    (f : Fin N → U) :
    wedgeValue [a₁.comp ((pr.comp (ContinuousLinearMap.fst ℝ X U)).prod
          (ContinuousLinearMap.snd ℝ X U)),
        a₂.comp ((pr.comp (ContinuousLinearMap.fst ℝ X U)).prod (ContinuousLinearMap.snd ℝ X U)),
        HomForm.comp ⟨p, b⟩ (ContinuousLinearMap.fst ℝ X U)] (pairFrame w f) =
      (-1 : ℝ) ^ (N * p) * wedgeValue
        [⟨q, (secondSlot (wedgeForm (q + N) [a₁, a₂]) f).compContinuousLinearMap pr⟩, ⟨p, b⟩]
        w := by
  set L := (pr.comp (ContinuousLinearMap.fst ℝ X U)).prod (ContinuousLinearMap.snd ℝ X U)
  set b' : HomForm (X × U) := HomForm.comp ⟨p, b⟩ (ContinuousLinearMap.fst ℝ X U)
  rw [show ([a₁.comp L, a₂.comp L, b'] : List (HomForm (X × U))) =
      [] ++ a₁.comp L :: a₂.comp L :: [b'] from rfl,
    wedgeValue_merge [] [b'] _ _ (show (a₁.comp L).1 + (a₂.comp L).1 = q + N from hN),
    List.nil_append, wedgeValue_swap,
    show ([b', ⟨q + N, wedgeForm (q + N) [a₁.comp L, a₂.comp L]⟩] : List (HomForm (X × U))) =
      [b'] ++ ⟨q + N, wedgeForm (q + N) [a₁.comp L, a₂.comp L]⟩ :: [] from rfl,
    ← wedgeValue_merge [b'] [] _ _ (show (a₁.comp L).1 + (a₂.comp L).1 = q + N from hN)]
  have h := wedgeValue_cons_pairFrame b [a₁, a₂] pr (q := q) (by omega) w f
  rw [List.map_cons, List.map_cons, List.map_nil] at h
  rw [List.singleton_append, h, wedgeValue_swap, ← mul_assoc, ← pow_add]
  refine congrArg (· * _) ?_
  show (-1 : ℝ) ^ ((q + N) * p + p * q) = _
  rw [show (q + N) * p + p * q = N * p + 2 * (q * p) by ring, pow_add,
    pow_mul (-1 : ℝ) 2, neg_one_sq, one_pow, mul_one]

end Algebra

/-- The value of an external product is continuous linear in each of the two forms. -/
theorem exists_continuousLinearMap_crossValue {n p q N : ℕ} (h : p + q = N)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    (∀ a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ,
      ∃ Λ : (EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] ℝ,
        ∀ b, crossValue a b w = Λ b) ∧
    ∀ b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ,
      ∃ Λ : (EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ,
        ∀ a, crossValue a b w = Λ a := by
  obtain ⟨W, hW⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt
    (E := EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) (A := ℝ) (p := p)
    (q := q)
  let T₁ : (EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] _ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.fst ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
  let T₂ : (EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] _ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.snd ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))))
  let ev := ContinuousAlternatingMap.apply ℝ
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ℝ (w ∘ Fin.cast h)
  exact ⟨fun a => ⟨ev.comp ((W (T₁ a)).comp T₂), fun b =>
      (wedgeValue_pair _ _ h w).trans (congrArg (fun θ => θ (w ∘ Fin.cast h)) (hW _ _).symm)⟩,
    fun b => ⟨ev.comp ((W.flip (T₂ b)).comp T₁), fun a =>
      (wedgeValue_pair _ _ h w).trans (congrArg (fun θ => θ (w ∘ Fin.cast h)) (hW _ _).symm)⟩⟩

/-- A product pulled back along a map is the product of the factors pulled back. -/
theorem wedgeForm_compContinuousLinearMap {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (N : ℕ) (l : List (HomForm V)) (A : W →L[ℝ] V) :
    (wedgeForm N l).compContinuousLinearMap A = wedgeForm N (l.map (·.comp A)) :=
  ContinuousAlternatingMap.ext fun r => by
    rw [wedgeForm_apply, wedgeValue_map_comp]
    exact wedgeForm_apply _ _

/-- The term of two representatives at the point of the second piece and the seam point. -/
theorem wedgeValue_crossTermSnd {n p q : ℕ} (hk : p + q = n + 1)
    (a : PointVector n [⋀^Fin p]→L[ℝ] ℝ) (ψ : SeamVector n [⋀^Fin q]→L[ℝ] ℝ)
    (B : (SeamVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ)
    (v : Fin (n + 1) → PointVector n × PointVector n) (e : Fin n → SeamVector n) :
    wedgeValue [(⟨n + 1, (wedgeForm (n + 1)
          [HomForm.comp ⟨p, a⟩ (ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n)),
            HomForm.comp ⟨q, ψ⟩ (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))]
          ).compContinuousLinearMap pairVectorSnd⟩ :
          HomForm ((PointVector n × PointVector n) × SeamVector n)),
        ⟨n, B.compContinuousLinearMap pairVectorFst⟩] (pairFrame v e) =
      crossValue a (secondSlot (wedgeForm (q + n)
        [HomForm.comp ⟨q, ψ⟩ (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)),
          ⟨n, B.compContinuousLinearMap leafFlip⟩]) e) v := by
  rw [wedgeForm_compContinuousLinearMap]
  simp only [List.map_cons, List.map_nil]
  exact (wedgeValue_merge [] [_] _ _ hk _).symm.trans (wedgeValue_cons_pairFrame
    (a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ (PointVector n) (PointVector n)))
    [HomForm.comp ⟨q, ψ⟩ (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)),
      ⟨n, B.compContinuousLinearMap leafFlip⟩]
    (ContinuousLinearMap.snd ℝ (PointVector n) (PointVector n)) hk v e)

/-- The term of two representatives at the seam point and the point of the first piece. -/
theorem wedgeValue_crossTermFst {n p q : ℕ} (hk : p + q = n + 1)
    (A : (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ)
    (ψ : SeamVector n [⋀^Fin p]→L[ℝ] ℝ) (b : PointVector n [⋀^Fin q]→L[ℝ] ℝ)
    (v : Fin (n + 1) → PointVector n × PointVector n) (e : Fin n → SeamVector n) :
    wedgeValue [(⟨n, A.compContinuousLinearMap pairVectorSnd⟩ :
          HomForm ((PointVector n × PointVector n) × SeamVector n)),
        ⟨n + 1, (wedgeForm (n + 1)
          [HomForm.comp ⟨p, ψ⟩ (ContinuousLinearMap.fst ℝ (SeamVector n) (PointVector n)),
            HomForm.comp ⟨q, b⟩ (ContinuousLinearMap.snd ℝ (SeamVector n) (PointVector n))]
          ).compContinuousLinearMap pairVectorFst⟩] (pairFrame v e) =
      (-1 : ℝ) ^ (n * q) * crossValue (secondSlot (wedgeForm (p + n) [(⟨n, A⟩ :
          HomForm (PointVector n × SeamVector n)),
        HomForm.comp ⟨p, ψ⟩ (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))]) e) b
          v := by
  rw [wedgeForm_compContinuousLinearMap]
  simp only [List.map_cons, List.map_nil]
  exact (wedgeValue_merge [_] [] _ _ hk _).symm.trans (wedgeValue_pair_cons_pairFrame
    (⟨n, A⟩ : HomForm (PointVector n × SeamVector n))
    (HomForm.comp ⟨p, ψ⟩ (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)))
    (b.compContinuousLinearMap (ContinuousLinearMap.snd ℝ (PointVector n) (PointVector n)))
    (ContinuousLinearMap.fst ℝ (PointVector n) (PointVector n)) hk (add_comm n p) v e)

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- Vectors of the two points followed by the coordinate vectors of the seam point. -/
theorem sumElim_appendSlots_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (v : Fin (q + 1) → E) (h : q + 1 + n = q + n + 1) :
    Sum.elim (ContinuousLinearMap.inl ℝ E (SeamVector n) ∘ v)
        (fun a => (0, EuclideanSpace.single a 1)) ∘ (ContinuousAlternatingMap.appendSlots h).symm =
      pairFrame v (fun a => EuclideanSpace.single a 1) ∘ Fin.cast h.symm := by
  funext i
  obtain ⟨j, rfl⟩ := (ContinuousAlternatingMap.appendSlots h).surjective i
  rcases j with j | j <;>
    simp [ContinuousAlternatingMap.appendSlots, pairFrame, Fin.cast_cast]

/-- A linear function of the integral over the seam point is the integral over it. -/
theorem apply_seamFibre_eq_sum {q : ℕ} (F : G.S → List (HomForm (PointVector n × SeamVector n)))
    (hF : ∀ c : G.S, ContinuousOn (seamReading q F c) (extChartAt (𝓡 n) c).target)
    (Λ : (PointVector n [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] ℝ) :
    (∀ c : G.S, Integrable fun z => (extChartAt (𝓡 n) c).target.indicator (fun z =>
      seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) *
        Λ (secondSlot (seamReading q F c z) fun a => EuclideanSpace.single a 1)) z) ∧
    Λ (seamFibre G.seamOrientation q F) = ∑ c ∈ seamCharts (n := n), ∫ z,
      (extChartAt (𝓡 n) c).target.indicator (fun z =>
        seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) *
          Λ (secondSlot (seamReading q F c z) fun a => EuclideanSpace.single a 1)) z := by
  have he : ∀ c : G.S, (fun z => (extChartAt (𝓡 n) c).target.indicator (fun z =>
      seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) *
        Λ (secondSlot (seamReading q F c z) fun a => EuclideanSpace.single a 1)) z) =
      fun z => Λ (seamDensity G.seamOrientation q F c z) := fun c => funext fun z => by
    by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
    · simp only [seamDensity, indicator_of_mem hz, map_smul, smul_eq_mul]
    · simp only [seamDensity, indicator_of_notMem hz, map_zero]
  refine ⟨fun c => (he c) ▸ Λ.integrable_comp (integrable_seamDensity (hF c)), ?_⟩
  rw [seamFibre_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun c _ => (Λ.integral_comp_comm
    (integrable_seamDensity (hF c))).symm.trans (congrArg _ (he c).symm)

/-- The integrand of a representative of the second piece and a dual leaf. -/
def crossTermB (k : c₂.gaugeData.Res) (x₀ : P₂.M) (y₀ : P₁.M) (u w : PointVector n)
    (v : Fin (n + 1) → PointVector n × PointVector n) (c : G.S) (z : SeamVector n) : ℝ :=
  crossValue (Manifold.formInChartB (𝓡∂ (n + 1)) x₀ (c₂.gaugeData.chi k) u)
    (secondSlot (seamReading (n + 1 - c₂.gaugeData.deg k) (leafReadingB G c₁ c₂ k y₀ w) c z)
      fun a => EuclideanSpace.single a 1) v

/-- The integrand of a leaf and a dual representative of the first piece. -/
def crossTermA (k : c₁.gaugeData.Res) (x₀ : P₂.M) (y₀ : P₁.M) (u w : PointVector n)
    (v : Fin (n + 1) → PointVector n × PointVector n) (c : G.S) (z : SeamVector n) : ℝ :=
  crossValue (secondSlot (seamReading (c₁.gaugeData.deg k) (leafReadingA G c₁ c₂ k x₀ u) c z)
      fun a => EuclideanSpace.single a 1)
    (Manifold.formInChartB (𝓡∂ (n + 1)) y₀ (c₁.gaugeData.chiDual k) w) v

/-- Its integral is the product of the representative and the dual leaf. -/
theorem integral_crossTermB (k : c₂.gaugeData.Res) (x₀ : P₂.M) {y₀ : P₁.M} (u : PointVector n)
    {w : PointVector n} (hw : w ∈ (extChartAt (𝓡∂ (n + 1)) y₀).target ∩
      (extChartAt (𝓡∂ (n + 1)) y₀).symm ⁻¹' (range (seamPointFst G))ᶜ)
    (v : Fin (n + 1) → PointVector n × PointVector n) :
    (∀ c : G.S, Integrable fun z => (extChartAt (𝓡 n) c).target.indicator (fun z =>
      seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) *
        crossTermB G c₁ c₂ k x₀ y₀ u w v c z) z) ∧
    crossValue (Manifold.formInChartB (𝓡∂ (n + 1)) x₀ (c₂.gaugeData.chi k) u)
      (Manifold.formInChartB (𝓡∂ (n + 1)) y₀ (leafFormB G c₁ c₂ k) w) v =
    ∑ c ∈ seamCharts (n := n), ∫ z, (extChartAt (𝓡 n) c).target.indicator (fun z =>
      seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) *
        crossTermB G c₁ c₂ k x₀ y₀ u w v c z) z := by
  have hk : c₂.gaugeData.deg k + (n + 1 - c₂.gaugeData.deg k) = n + 1 := by
    have := k.1.2
    show (k.1 : ℕ) + (n + 1 - (k.1 : ℕ)) = n + 1
    omega
  obtain ⟨Λ, hΛ⟩ := (exists_continuousLinearMap_crossValue hk v).1
    (Manifold.formInChartB (𝓡∂ (n + 1)) x₀ (c₂.gaugeData.chi k) u)
  have hc : ∀ c : G.S, ContinuousOn (seamReading (n + 1 - c₂.gaugeData.deg k)
      (leafReadingB G c₁ c₂ k y₀ w) c) (extChartAt (𝓡 n) c).target := fun c => by
    have h := (contDiffOn_seamReading_leafReadingB G c₁ c₂ k y₀ c (s := {w})
      (singleton_subset_iff.2 hw)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (f := fun z : SeamVector n => (w, z)) (s := (extChartAt (𝓡 n) c).target)
      fun z hz => ⟨rfl, hz⟩
    exact h
  rw [formInChartB_leafFormB G c₁ c₂ k y₀ hw.2]
  simp only [crossTermB, hΛ]
  exact apply_seamFibre_eq_sum G _ hc Λ

/-- Its integral is the product of the leaf and the dual representative. -/
theorem integral_crossTermA (k : c₁.gaugeData.Res) {x₀ : P₂.M} (y₀ : P₁.M) {u : PointVector n}
    (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∩
      (extChartAt (𝓡∂ (n + 1)) x₀).symm ⁻¹' (range (seamPointSnd G))ᶜ)
    (w : PointVector n) (v : Fin (n + 1) → PointVector n × PointVector n) :
    (∀ c : G.S, Integrable fun z => (extChartAt (𝓡 n) c).target.indicator (fun z =>
      seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) *
        crossTermA G c₁ c₂ k x₀ y₀ u w v c z) z) ∧
    crossValue (Manifold.formInChartB (𝓡∂ (n + 1)) x₀ (leafFormA G c₁ c₂ k) u)
      (Manifold.formInChartB (𝓡∂ (n + 1)) y₀ (c₁.gaugeData.chiDual k) w) v =
    ∑ c ∈ seamCharts (n := n), ∫ z, (extChartAt (𝓡 n) c).target.indicator (fun z =>
      seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) *
        crossTermA G c₁ c₂ k x₀ y₀ u w v c z) z := by
  have hk : c₁.gaugeData.deg k + (n + 1 - c₁.gaugeData.deg k) = n + 1 := by
    have := k.1.2
    show (k.1 : ℕ) + (n + 1 - (k.1 : ℕ)) = n + 1
    omega
  obtain ⟨Λ, hΛ⟩ := (exists_continuousLinearMap_crossValue hk v).2
    (Manifold.formInChartB (𝓡∂ (n + 1)) y₀ (c₁.gaugeData.chiDual k) w)
  have hc : ∀ c : G.S, ContinuousOn (seamReading (c₁.gaugeData.deg k)
      (leafReadingA G c₁ c₂ k x₀ u) c) (extChartAt (𝓡 n) c).target := fun c => by
    have h := (contDiffOn_seamReading_leafReadingA G c₁ c₂ k x₀ c (s := {u})
      (singleton_subset_iff.2 hu)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (f := fun z : SeamVector n => (u, z)) (s := (extChartAt (𝓡 n) c).target)
      fun z hz => ⟨rfl, hz⟩
    exact h
  rw [formInChartB_leafFormA G c₁ c₂ k x₀ hu.2]
  simp only [crossTermA, hΛ]
  exact apply_seamFibre_eq_sum G _ hc Λ

/-- The two propagators are smooth as fields of forms of both points and the seam point. -/
theorem contDiffOn_pairLegs (x₀ : P₂.M) (y₀ : P₁.M) (c : G.S) :
    ContDiffOn ℝ ∞ (fun p : (PointVector n × PointVector n) × SeamVector n =>
        (legSnd G c₂ x₀ c (pairVectorSnd p)).compContinuousLinearMap pairVectorSnd)
      ((interiorTarget x₀ ×ˢ interiorTarget y₀) ×ˢ (extChartAt (𝓡 n) c).target) ∧
    ContDiffOn ℝ ∞ (fun p : (PointVector n × PointVector n) × SeamVector n =>
        (legFst G c₁ y₀ c (pairVectorFst p)).compContinuousLinearMap pairVectorFst)
      ((interiorTarget x₀ ×ˢ interiorTarget y₀) ×ˢ (extChartAt (𝓡 n) c).target) :=
  ⟨(ContinuousAlternatingMap.compContinuousLinearMapCLM pairVectorSnd).contDiff.comp_contDiffOn
    ((contDiffOn_legSnd G c₂ x₀ c).comp pairVectorSnd.contDiff.contDiffOn
      fun p (hp : p ∈ (interiorTarget x₀ ×ˢ interiorTarget y₀) ×ˢ (extChartAt (𝓡 n) c).target) =>
        ⟨hp.1.1, hp.2⟩),
  (ContinuousAlternatingMap.compContinuousLinearMapCLM pairVectorFst).contDiff.comp_contDiffOn
    ((contDiffOn_legFst G c₁ y₀ c).comp pairVectorFst.contDiff.contDiffOn
      fun p (hp : p ∈ (interiorTarget x₀ ×ˢ interiorTarget y₀) ×ˢ (extChartAt (𝓡 n) c).target) =>
        ⟨hp.2, hp.1.2⟩)⟩

/-- The differential of the product of the two propagators in coordinates, on vectors of the two
points and the coordinate vectors of the seam point. -/
theorem extDeriv_seamReading_crossEdgesInChart (x₀ : P₂.M) (y₀ : P₁.M) {u w : PointVector n}
    (hu : u ∈ interiorTarget x₀) (hw : w ∈ interiorTarget y₀)
    (v : Fin (n + 1) → PointVector n × PointVector n) (c : G.S) {z : SeamVector n}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    extDeriv (fun p : (PointVector n × PointVector n) × SeamVector n =>
        seamReading n (crossEdgesInChart G c₁ c₂ x₀ y₀ p.1) c p.2) ((u, w), z)
        (Sum.elim (ContinuousLinearMap.inl ℝ (PointVector n × PointVector n) (SeamVector n) ∘ v)
          (fun a => (0, EuclideanSpace.single a 1)) ∘ (ContinuousAlternatingMap.appendSlots
            (show n + 1 + n = n + n + 1 by omega)).symm) =
      (∑ k : c₂.gaugeData.Res, (-1 : ℝ) ^ (n + (n + 1) * c₂.gaugeData.deg k) *
        crossTermB G c₁ c₂ k x₀ y₀ u w v c z) +
      ∑ k : c₁.gaugeData.Res, (-1 : ℝ) ^ (n + (n + 1) * c₁.gaugeData.deg k) *
        ((-1 : ℝ) ^ (n * (c₁.gaugeData.deg k + 1)) * crossTermA G c₁ c₂ k x₀ y₀ u w v c z) := by
  set U := interiorTarget x₀ ×ˢ interiorTarget y₀
  have hU : IsOpen U := (isOpen_interiorTarget x₀).prod (isOpen_interiorTarget y₀)
  have hu' : u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∩
      (extChartAt (𝓡∂ (n + 1)) x₀).symm ⁻¹' (range (seamPointSnd G))ᶜ :=
    ⟨hu.1, fun ⟨s, hs⟩ => symm_ne_incl hu _ hs.symm⟩
  have hw' : w ∈ (extChartAt (𝓡∂ (n + 1)) y₀).target ∩
      (extChartAt (𝓡∂ (n + 1)) y₀).symm ⁻¹' (range (seamPointFst G))ᶜ :=
    ⟨hw.1, fun ⟨s, hs⟩ => symm_ne_incl hw _ hs.symm⟩
  set e : Fin n → SeamVector n := fun a => EuclideanSpace.single a (1 : ℝ)
  -- the two propagators as fields of forms of both points and the seam point
  let fA : (c : G.S) → (PointVector n × PointVector n) × SeamVector n →
      ((PointVector n × PointVector n) × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ :=
    fun c p => (legSnd G c₂ x₀ c (pairVectorSnd p)).compContinuousLinearMap pairVectorSnd
  let fB : (c : G.S) → (PointVector n × PointVector n) × SeamVector n →
      ((PointVector n × PointVector n) × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ :=
    fun c p => (legFst G c₁ y₀ c (pairVectorFst p)).compContinuousLinearMap pairVectorFst
  have hread : ∀ c : G.S, ∀ p ∈ U ×ˢ (extChartAt (𝓡 n) c).target,
      seamReading n (crossEdgesInChart G c₁ c₂ x₀ y₀ p.1) c p.2 =
        wedgeForm (n + n) [(⟨n, fA c p⟩ : HomForm ((PointVector n × PointVector n) ×
          SeamVector n)), ⟨n, fB c p⟩] := fun c p hp =>
    seamReading_crossEdgesInChart G c₁ c₂ x₀ y₀ c hp.1.1.1 hp.1.2.1 hp.2
  let L : List (FormField ((PointVector n × PointVector n) × SeamVector n)) :=
    [⟨n, fA c⟩, ⟨n, fB c⟩]
  have hn' := (hU.prod (isOpen_extChartAt_target (I := 𝓡 n) c)).mem_nhds
    (show ((u, w), z) ∈ U ×ˢ (extChartAt (𝓡 n) c).target from ⟨⟨hu, hw⟩, hz⟩)
  rw [Filter.EventuallyEq.extDeriv_eq (ω₂ := fun p => wedgeForm (n + n)
    (L.map fun a => a.at' p)) (eventually_of_mem hn' fun p hp => hread c p hp),
    ← extDerivWithin_univ]
  refine (congrArg _ (sumElim_appendSlots_pair v (by omega))).trans ?_
  rw [extDerivWithin_wedgeForm L uniqueDiffWithinAt_univ (fun a ha => ?_)
    (show totalDegree L = n + n by simp [L, totalDegree])]
  swap
  · refine DifferentiableAt.differentiableWithinAt ?_
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ((contDiffOn_pairLegs G c₁ c₂ x₀ y₀ c).1.contDiffAt hn').differentiableAt (by simp)
    · exact ((contDiffOn_pairLegs G c₁ c₂ x₀ y₀ c).2.contDiffAt hn').differentiableAt (by simp)
  have hr : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
  have hdA : extDeriv (fA c) ((u, w), z) =
      (extDeriv (legSnd G c₂ x₀ c) (u, z)).compContinuousLinearMap pairVectorSnd := by
    have hd : DifferentiableAt ℝ (legSnd G c₂ x₀ c) (pairVectorSnd ((u, w), z)) :=
      ((contDiffOn_legSnd G c₂ x₀ c).contDiffAt
        ((isOpen_interiorTarget x₀).prod (isOpen_extChartAt_target c) |>.mem_nhds
          ⟨hu, hz⟩)).differentiableAt (by simp)
    have hfun : fA c = fun p => (legSnd G c₂ x₀ c (pairVectorSnd p)).compContinuousLinearMap
        (fderiv ℝ pairVectorSnd p) := funext fun p => by rw [ContinuousLinearMap.fderiv]
    rw [hfun, _root_.extDeriv_pullback (r := ∞) hd pairVectorSnd.contDiff.contDiffAt hr,
      ContinuousLinearMap.fderiv]
    rfl
  have hdB : extDeriv (fB c) ((u, w), z) =
      (extDeriv (legFst G c₁ y₀ c) (z, w)).compContinuousLinearMap pairVectorFst := by
    have hd : DifferentiableAt ℝ (legFst G c₁ y₀ c) (pairVectorFst ((u, w), z)) :=
      ((contDiffOn_legFst G c₁ y₀ c).contDiffAt
        ((isOpen_extChartAt_target c).prod (isOpen_interiorTarget y₀) |>.mem_nhds
          ⟨hz, hw⟩)).differentiableAt (by simp)
    have hfun : fB c = fun p => (legFst G c₁ y₀ c (pairVectorFst p)).compContinuousLinearMap
        (fderiv ℝ pairVectorFst p) := funext fun p => by rw [ContinuousLinearMap.fderiv]
    rw [hfun, _root_.extDeriv_pullback (r := ∞) hd pairVectorFst.contDiff.contDiffAt hr,
      ContinuousLinearMap.fderiv]
    rfl
  refine (Fin.sum_univ_two _).trans ?_
  simp only [L, List.set_cons_zero, List.set_cons_succ, List.map_cons, List.map_nil,
    FormField.derivWithin, FormField.at', extDerivWithin_univ, hdA, hdB,
    extDeriv_legSnd G c₂ x₀ c hu hz, extDeriv_legFst G c₁ y₀ c hw hz,
    List.get_eq_getElem, List.getElem_cons_zero,
    List.getElem_cons_succ, Fin.val_zero, Fin.val_one, List.take_zero, List.take_succ_cons,
    pow_zero, one_mul, totalDegree, List.sum_nil, List.sum_cons, add_zero]
  simp only [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum, map_smul]
  have hle : ∀ {d : ℕ}, d < n + 2 → d + (n + 1 - d) = n + 1 := fun h => by omega
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [wedgeValue_cons_finsetSum]
    refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) ?_
    rw [← wedgeValue_congr_cast, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
    refine (wedgeValue_crossTermSnd (hle k.1.2) _ _ _ v e).trans ?_
    simp only [crossTermB, seamReading_leafReadingB G c₁ c₂ k y₀ c hw'.1 hz]
    rfl
  · -- the sum is moved to the front and each term back
    have hswap : ∀ θ : ((PointVector n × PointVector n) × SeamVector n)
        [⋀^Fin (n + 1)]→L[ℝ] ℝ, ∀ {M : ℕ} (r : Fin M → (PointVector n × PointVector n) ×
          SeamVector n), wedgeValue [(⟨n, fA c ((u, w), z)⟩ : HomForm _), ⟨n + 1, θ⟩] r =
        wedgeValue [⟨n + 1, θ⟩, ⟨n, fA c ((u, w), z)⟩] r := fun θ _ r => by
      rw [wedgeValue_swap, Even.neg_one_pow (Nat.even_mul_succ_self n), one_mul]
    rw [hswap, wedgeValue_cons_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hswap, ← wedgeValue_congr_cast,
      ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, mul_left_comm]
    refine congrArg (_ * ·) ((congrArg (_ * ·)
      (wedgeValue_crossTermFst (hle k.1.2) _ _ _ v e)).trans ?_)
    have hd : (k.1 : ℕ) ≤ n + 1 := Nat.lt_succ_iff.1 k.1.2
    rw [← mul_assoc, ← pow_add]
    refine congrArg₂ (· * ·) (neg_one_pow_congr ?_) ?_
    · simp only [show c₁.gaugeData.deg k = (k.1 : ℕ) from rfl, Nat.even_mul, Nat.even_add,
        Nat.even_sub hd, Nat.not_even_one, iff_false]
      tauto
    · simp only [crossTermA, seamReading_leafReadingA G c₁ c₂ k x₀ c hu'.1 hz]
      rfl

/-- **The differential of the propagator between the pieces**, at interior points in
coordinates. -/
theorem extDeriv_crossReading (x₀ : P₂.M) (y₀ : P₁.M) {u w : PointVector n}
    (hu : u ∈ interiorTarget x₀) (hw : w ∈ interiorTarget y₀)
    (v : Fin (n + 1) → PointVector n × PointVector n) :
    extDeriv (crossReading G c₁ c₂ x₀ y₀) (u, w) v =
      (∑ k : c₂.gaugeData.Res, (-1 : ℝ) ^ (n + (n + 1) * c₂.gaugeData.deg k) *
        crossValue (Manifold.formInChartB (𝓡∂ (n + 1)) x₀ (c₂.gaugeData.chi k) u)
          (Manifold.formInChartB (𝓡∂ (n + 1)) y₀ (leafFormB G c₁ c₂ k) w) v) +
      ∑ k : c₁.gaugeData.Res, (-1 : ℝ) ^ (n + (n + 1) * c₁.gaugeData.deg k) *
        ((-1 : ℝ) ^ (n * (c₁.gaugeData.deg k + 1)) *
          crossValue (Manifold.formInChartB (𝓡∂ (n + 1)) x₀ (leafFormA G c₁ c₂ k) u)
            (Manifold.formInChartB (𝓡∂ (n + 1)) y₀ (c₁.gaugeData.chiDual k) w) v) := by
  set U := interiorTarget x₀ ×ˢ interiorTarget y₀
  have hU : IsOpen U := (isOpen_interiorTarget x₀).prod (isOpen_interiorTarget y₀)
  have hu' : u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∩
      (extChartAt (𝓡∂ (n + 1)) x₀).symm ⁻¹' (range (seamPointSnd G))ᶜ :=
    ⟨hu.1, fun ⟨s, hs⟩ => symm_ne_incl hu _ hs.symm⟩
  have hw' : w ∈ (extChartAt (𝓡∂ (n + 1)) y₀).target ∩
      (extChartAt (𝓡∂ (n + 1)) y₀).symm ⁻¹' (range (seamPointFst G))ᶜ :=
    ⟨hw.1, fun ⟨s, hs⟩ => symm_ne_incl hw _ hs.symm⟩
  show extDeriv (fun ζ => seamFibre G.seamOrientation n (crossEdgesInChart G c₁ c₂ x₀ y₀ ζ))
    (u, w) v = _
  rw [extDeriv_seamFibre hU (fun c => (contDiffOn_wedgeForm (fun _ : Bool => n)
    (fun b p => bif b then
        (legSnd G c₂ x₀ c (pairVectorSnd p)).compContinuousLinearMap pairVectorSnd
      else (legFst G c₁ y₀ c (pairVectorFst p)).compContinuousLinearMap pairVectorFst)
    (N := n + n) [true, false] fun b _ => by
      cases b
      · exact (contDiffOn_pairLegs G c₁ c₂ x₀ y₀ c).2
      · exact (contDiffOn_pairLegs G c₁ c₂ x₀ y₀ c).1).congr fun p hp => by
        rw [seamReading_crossEdgesInChart G c₁ c₂ x₀ y₀ c hp.1.1.1 hp.1.2.1 hp.2]
        simp only [List.map_cons, List.map_nil, cond_true, cond_false]
        rfl) (show (u, w) ∈ U from ⟨hu, hw⟩) v]
  calc _ = ∑ c ∈ seamCharts (n := n), ∫ z,
        ((∑ k : c₂.gaugeData.Res, (-1 : ℝ) ^ (n + (n + 1) * c₂.gaugeData.deg k) *
          (extChartAt (𝓡 n) c).target.indicator (fun z =>
            seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) *
              crossTermB G c₁ c₂ k x₀ y₀ u w v c z) z) +
        ∑ k : c₁.gaugeData.Res, (-1 : ℝ) ^ (n + (n + 1) * c₁.gaugeData.deg k) *
          ((-1 : ℝ) ^ (n * (c₁.gaugeData.deg k + 1)) *
            (extChartAt (𝓡 n) c).target.indicator (fun z =>
              seamPointWeight G.seamOrientation c ((extChartAt (𝓡 n) c).symm z) *
                crossTermA G c₁ c₂ k x₀ y₀ u w v c z) z)) := by
        refine Finset.sum_congr rfl fun c _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
        · simp only [indicator_of_mem hz]
          refine (congrArg (_ * ·)
            (extDeriv_seamReading_crossEdgesInChart G c₁ c₂ x₀ y₀ hu hw v c hz)).trans ?_
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => by ring)
            (Finset.sum_congr rfl fun k _ => by ring)
        · simp only [indicator_of_notMem hz, mul_zero, Finset.sum_const_zero, add_zero]
    _ = _ := by
        have hiY := fun c k => ((integral_crossTermB G c₁ c₂ k x₀ u hw' v).1 c).const_mul
          ((-1 : ℝ) ^ (n + (n + 1) * c₂.gaugeData.deg k))
        have hiZ := fun c k => (((integral_crossTermA G c₁ c₂ k y₀ hu' w v).1 c).const_mul
          ((-1 : ℝ) ^ (n * (c₁.gaugeData.deg k + 1)))).const_mul
          ((-1 : ℝ) ^ (n + (n + 1) * c₁.gaugeData.deg k))
        rw [Finset.sum_congr rfl fun c _ => integral_add
          (integrable_finsetSum _ fun k _ => hiY c k) (integrable_finsetSum _ fun k _ => hiZ c k),
          Finset.sum_add_distrib]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [Finset.sum_congr rfl fun c _ => integral_finsetSum _ fun k _ => hiY c k,
            Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(integral_crossTermB G c₁ c₂ k x₀ u hw' v).2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _
        · rw [Finset.sum_congr rfl fun c _ => integral_finsetSum _ fun k _ => hiZ c k,
            Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(integral_crossTermA G c₁ c₂ k y₀ hu' w v).2, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => (integral_const_mul _ _).trans
            (congrArg _ (integral_const_mul _ _))

end QuantisationTheory.BVBFV
