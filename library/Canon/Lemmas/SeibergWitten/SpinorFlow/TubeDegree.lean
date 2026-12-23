/-
Degrees of sections of a line bundle of spinors whose zeros lie near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingFamilies
import Canon.Lemmas.SeibergWitten.SpinorFlow.ContinuousDegree
import Canon.Lemmas.SeibergWitten.SpinorFlow.InnerNorm
import Canon.Lemmas.SeibergWitten.SpinorFlow.RegularSection
import Canon.Lemmas.SeibergWitten.SpinorFlow.SectionZeros
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Degrees of sections with zeros near closed orbits

Let `v` and `n` be unit fields on a framed three-manifold. The spinors `a` with `v a = a n` and the
spinors `b` with `v b = -b n` form two complex line bundles. Let `A` be a section of the first one
without zeros off some tubes, and let `β` be a section of the second one over the tubes, without
zeros. The sum of `A` and of a continuation of `β` has no zeros, and its degree does not depend on
the continuation.

## Main definitions

* `SeibergWitten.SpinorFlow.IsTubeSection`: the sections `β`.
* `SeibergWitten.SpinorFlow.HasTubeDegree`: the degree, and the turns of `A` along the tubes.

## Main results

* `SeibergWitten.SpinorFlow.IsTubeSection.exists_hasTubeDegree`: they exist.
* `SeibergWitten.SpinorFlow.HasTubeDegree.of_homotopy`: they do not change if `A` is deformed.
-/

open Complex EmbeddedContact Manifold Set
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} (e : OrientedFrame o) {ι : Type*}
  (T : ι → LinearTube e.toFun) (v n : Y → Fin 3 → ℝ)

/-- The spinors `β` are over the tubes a section of the line bundle `v β = - β n`, without zeros. -/
def IsTubeSection (β : Y → ℍ[ℝ]) : Prop :=
  ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ β ∧ ∀ i, ∀ y ∈ (T i).image (T i).radius,
    β y ≠ 0 ∧ imQ (v y) * β y = -(β y * imQ (n y))

variable {e T v n} {β A A' : Y → ℍ[ℝ]}

/-- A section without zeros off the tubes and a continuation of `β` have no common zeros. -/
theorem IsTubeSection.add_ne_zero (hβ : IsTubeSection e T v n β) (hn : ∀ y, n y ⬝ᵥ n y = 1)
    (hA : ∀ y, imQ (v y) * A y = A y * imQ (n y))
    (h0 : ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) → A y ≠ 0) {E : Y → ℍ[ℝ]}
    (hE : ∀ y, imQ (v y) * E y = -(E y * imQ (n y)))
    (hT : ∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → E (T i p) = β (T i p)) (y : Y) : A y + E y ≠ 0 := by
  intro h
  have h1 := eq_zero_of_add_eq_zero (hn y) (hA y) (hE y) h
  by_cases hy : ∀ i, y ∉ (T i).image ((T i).radius / 4)
  · exact h0 y hy h1
  · push Not at hy
    obtain ⟨i, p, hp, rfl⟩ := hy
    have hp' : ‖p.2‖ ≤ (T i).radius / 2 :=
      (show ‖p.2‖ < _ from hp).le.trans (by linarith [(T i).radius_pos])
    rw [h1, zero_add, hT i p hp'] at h
    exact (hβ.2 i _ ⟨p, lt_of_le_of_lt hp' (half_lt_self (T i).radius_pos), rfl⟩).1 h

/-- The points at one third of the radius of a tube lie off the smaller tubes. -/
theorem notMem_image_div_four
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (i j : ι) (t : ℝ) : T i (t, ((T i).radius / 3 : ℝ)) ∉ (T j).image ((T j).radius / 4) := by
  have hi := (T i).radius_pos
  have hj := (T j).radius_pos
  have h1 : ‖((t, ((T i).radius / 3 : ℝ)) : ℝ × ℂ).2‖ = (T i).radius / 3 := by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
  have h2 : ‖((t, ((T i).radius / 3 : ℝ)) : ℝ × ℂ).2‖ < (T i).radius := by linarith
  intro hy
  rcases eq_or_ne j i with rfl | hne
  · rw [(T j).apply_mem_image h2 (by linarith), h1] at hy
    linarith
  · obtain ⟨q, hq, hqy⟩ := hy
    exact disjoint_left.1 (hd hne) ⟨q, lt_trans (show ‖q.2‖ < _ from hq) (by linarith), hqy⟩
      ⟨_, h2, rfl⟩

/-- The product of a section of the second line bundle with a fixed spinor. -/
theorem imQ_mul_orbitSpinor_mul {v n : Fin 3 → ℝ} (hv : v = ![1, 0, 0]) {b : ℍ[ℝ]}
    (hb : imQ v * b = -(b * imQ n)) :
    imQ v * (orbitSpinor 1 * b) = orbitSpinor 1 * b * imQ n := by
  have h1 : imQ v * orbitSpinor 1 = -(orbitSpinor 1 * imQ v) := by
    have h2 : imQ ![-1, 0, 0] = -imQ ![1, 0, 0] := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [hv, imQ_mul_orbitSpinor, h2, mul_neg]
  rw [← mul_assoc, h1, neg_mul, mul_assoc, hb, mul_neg, neg_neg, mul_assoc]

/-- The closed curve at one third of the radius of a tube. -/
theorem continuous_apply_div_three (i : ι) :
    Continuous (fun t => T i (t, ((T i).radius / 3 : ℝ))) ∧
      T i ((T i).period, ((T i).radius / 3 : ℝ)) = T i (0, ((T i).radius / 3 : ℝ)) := by
  have hi := (T i).radius_pos
  have h1 (t : ℝ) : ‖((t, ((T i).radius / 3 : ℝ)) : ℝ × ℂ).2‖ < (T i).radius := by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  exact ⟨(T i).contMDiffOn.continuousOn.comp_continuous (by fun_prop) h1,
    ((T i).eq_iff _ _ (h1 _) (h1 _)).2 ⟨rfl, -1, by push_cast; ring⟩⟩

/-- The length of the product of a section with the fixed one. -/
theorem IsTubeSection.norm_spinorInner (hβ : IsTubeSection e T v n β)
    (hT : ∀ i, ∀ y ∈ (T i).image (T i).radius, v y = ![1, 0, 0]) (hn : ∀ y, n y ⬝ᵥ n y = 1)
    (hA : ∀ y, imQ (v y) * A y = A y * imQ (n y)) (i : ι) (t : ℝ) :
    ‖spinorInner (n (T i (t, ((T i).radius / 3 : ℝ)))) (A (T i (t, ((T i).radius / 3 : ℝ))))
      (orbitSpinor 1 * β (T i (t, ((T i).radius / 3 : ℝ))))‖ =
        ‖A (T i (t, ((T i).radius / 3 : ℝ)))‖ * ‖β (T i (t, ((T i).radius / 3 : ℝ)))‖ ∧
      β (T i (t, ((T i).radius / 3 : ℝ))) ≠ 0 := by
  have hy : T i (t, ((T i).radius / 3 : ℝ)) ∈ (T i).image (T i).radius := by
    have hi := (T i).radius_pos
    refine ⟨_, ?_, rfl⟩
    show ‖((t, ((T i).radius / 3 : ℝ)) : ℝ × ℂ).2‖ < _
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine ⟨?_, (hβ.2 i _ hy).1⟩
  rw [norm_spinorInner_eq (hn _) (hA _) (imQ_mul_orbitSpinor_mul (hT i _ hy) (hβ.2 i _ hy).2),
    norm_mul, norm_orbitSpinor, norm_one, one_mul]

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

variable (e T v n) in
/-- The section `A` of the line bundle `v A = A n` has no zeros off smaller tubes. Along the `i`-th
tube it turns `χ i` times, seen from `β`, and its sum with the continuations of `β` has the degree
`k`. -/
structure HasTubeDegree (β A : Y → ℍ[ℝ]) (χ : ι → ℤ) (k : ℝ) : Prop where
  continuous : Continuous A
  imQ_mul (y : Y) : imQ (v y) * A y = A y * imQ (n y)
  ne_zero (y : Y) : (∀ i, y ∉ (T i).image ((T i).radius / 4)) → A y ≠ 0
  hasWinding (i : ι) : Ends.HasWinding (fun t => spinorInner
    (n (T i (t, ((T i).radius / 3 : ℝ)))) (A (T i (t, ((T i).radius / 3 : ℝ))))
      (orbitSpinor 1 * β (T i (t, ((T i).radius / 3 : ℝ))))) (T i).period (χ i)
  exists_hasDegree : ∃ E : Y → ℍ[ℝ], Continuous E ∧ (∀ y, imQ (v y) * E y = -(E y * imQ (n y))) ∧
    (∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → E (T i p) = β (T i p)) ∧ HasDegree e (fun y => A y + E y) k

variable {χ χ' : ι → ℤ} {k k' : ℝ}

/-- The degree does not depend on the continuation of `β`. -/
theorem HasTubeDegree.hasDegree_add (h : HasTubeDegree e T v n β A χ k)
    (hβ : IsTubeSection e T v n β) (hn : ∀ y, n y ⬝ᵥ n y = 1) {E : Y → ℍ[ℝ]} (hEc : Continuous E)
    (hE : ∀ y, imQ (v y) * E y = -(E y * imQ (n y)))
    (hT : ∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → E (T i p) = β (T i p)) :
    HasDegree e (fun y => A y + E y) k := by
  obtain ⟨E', hc', hE', hT', hk⟩ := h.exists_hasDegree
  have hA := h.continuous
  have h2 := HasDegree.of_homotopy (e := e) (k := k)
    (Φ := fun τ y => A y + ((1 - τ) • E' y + τ • E y)) (by simpa using hk) (by fun_prop)
    fun τ _ => hβ.add_ne_zero hn h.imQ_mul h.ne_zero (fun y => ?_) fun i p hp => ?_
  · simpa using h2
  · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hE, hE', smul_neg, neg_add]
  · simp only [hT i p hp, hT' i p hp]
    module

/-- The degree and the turns are unique. -/
theorem HasTubeDegree.unique (h : HasTubeDegree e T v n β A χ k)
    (h' : HasTubeDegree e T v n β A χ' k') (hβ : IsTubeSection e T v n β)
    (hn : ∀ y, n y ⬝ᵥ n y = 1) : χ = χ' ∧ k = k' := by
  obtain ⟨E, hc, hE, hT, hk⟩ := h'.exists_hasDegree
  exact ⟨funext fun i => (h.hasWinding i).unique (h'.hasWinding i),
    (h.hasDegree_add hβ hn hc hE hT).unique hk⟩

variable (hT : ∀ i, ∀ y ∈ (T i).image (T i).radius, v y = ![1, 0, 0])
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
include hT hd

/-- **Degrees of sections with zeros in the tubes** exist. -/
theorem IsTubeSection.exists_hasTubeDegree [Finite ι] (hβ : IsTubeSection e T v n β)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hAc : Continuous A)
    (hA : ∀ y, imQ (v y) * A y = A y * imQ (n y))
    (h0 : ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) → A y ≠ 0) :
    ∃ χ k, HasTubeDegree e T v n β A χ k := by
  obtain ⟨b, hb, hbv, hbT, -⟩ := exists_section_regular e (K := Empty) (α := 0) (ψ := 0)
    (u := fun k => k.elim) hv hn hv1 hn1 (fun k => k.elim)
    (finite_empty.subset fun q hq => hq fun a => a.1.elim) hβ.1 hβ.1 hβ.2 hβ.2
  have hE := fun i p hp => (hbT i p hp 1).2 le_rfl
  obtain ⟨k, hk⟩ := exists_hasDegree (e := e) (φ := fun y => A y + b (1, y))
    (hAc.add (hb.continuous.comp (by fun_prop)))
    (hβ.add_ne_zero hn1 hA h0 (E := fun y => b (1, y)) (fun y => hbv (1, y)) hE)
  have hχ (i : ι) := Ends.exists_hasWinding (T := (T i).period)
    (f := fun t => spinorInner (n (T i (t, ((T i).radius / 3 : ℝ))))
      (A (T i (t, ((T i).radius / 3 : ℝ)))) (orbitSpinor 1 * β (T i (t, ((T i).radius / 3 : ℝ)))))
    ((hn.continuous.comp (continuous_apply_div_three i).1).spinorInner
      (hAc.comp (continuous_apply_div_three i).1) (continuous_const.mul
        (hβ.1.continuous.comp (continuous_apply_div_three i).1)))
    (fun t => norm_pos_iff.1 (by
      obtain ⟨h1, h2⟩ := hβ.norm_spinorInner hT hn1 hA i t
      rw [h1]
      exact mul_pos (norm_pos_iff.2 (h0 _ fun j => notMem_image_div_four hd i j t))
        (norm_pos_iff.2 h2)))
    (by simp only [(continuous_apply_div_three i).2])
  choose χ hχ using hχ
  exact ⟨χ, k, hAc, hA, h0, hχ, _, hb.continuous.comp (by fun_prop), fun y => hbv (1, y), hE, hk⟩

/-- **Deformations** of the section do not change its degree. -/
theorem HasTubeDegree.of_homotopy {A : ℝ → Y → ℍ[ℝ]} (h : HasTubeDegree e T v n β (A 0) χ k)
    (hβ : IsTubeSection e T v n β) (hnc : Continuous n) (hn : ∀ y, n y ⬝ᵥ n y = 1)
    (hAc : Continuous fun q : ℝ × Y => A q.1 q.2)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, imQ (v y) * A t y = A t y * imQ (n y))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) → A t y ≠ 0) :
    HasTubeDegree e T v n β (A 1) χ k := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨hAc.comp (.prodMk_right 1), hA 1 h1, h0 1 h1, fun i => ?_, ?_⟩
  · have hi := (T i).radius_pos
    have h2 (t : ℝ) : ‖((t, ((T i).radius / 3 : ℝ)) : ℝ × ℂ).2‖ < (T i).radius := by
      rw [norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have h3 (t : ℝ) : T i (t + (T i).period, ((T i).radius / 3 : ℝ)) =
        T i (t, ((T i).radius / 3 : ℝ)) :=
      ((T i).eq_iff _ _ (h2 _) (h2 _)).2 ⟨rfl, -1, by push_cast; ring⟩
    have h4 := (continuous_apply_div_three (T := T) i).1
    refine Ends.HasWinding.of_isPreconnected isPreconnected_Icc (F := fun q => spinorInner
      (n (T i (q.2, ((T i).radius / 3 : ℝ)))) (A q.1 (T i (q.2, ((T i).radius / 3 : ℝ))))
        (orbitSpinor 1 * β (T i (q.2, ((T i).radius / 3 : ℝ))))) ?_ (fun s hs t => ?_)
      (T i).period_pos (fun s _ t => ?_) (left_mem_Icc.2 zero_le_one) h1 (h.hasWinding i)
    · have h5 := h4.comp (continuous_snd (X := ℝ) (Y := ℝ))
      exact ((hnc.comp h5).spinorInner (hAc.comp (continuous_fst.prodMk h5))
        (continuous_const.mul (hβ.1.continuous.comp h5))).continuousOn
    · obtain ⟨h5, h6⟩ := hβ.norm_spinorInner hT hn (hA s hs) i t
      exact norm_pos_iff.1 (h5 ▸ mul_pos
        (norm_pos_iff.2 (h0 s hs _ fun j => notMem_image_div_four hd i j t)) (norm_pos_iff.2 h6))
    · simp only [h3]
  · obtain ⟨E, hc, hE, hT, hk⟩ := h.exists_hasDegree
    exact ⟨E, hc, hE, hT, HasDegree.of_homotopy (e := e) (k := k) (Φ := fun s y => A s y + E y) hk
      (by fun_prop) fun s hs => hβ.add_ne_zero hn (hA s hs) (h0 s hs) hE hT⟩

/-- **Near sections** have the same degree. -/
theorem HasTubeDegree.of_segment (h : HasTubeDegree e T v n β A χ k) (hβ : IsTubeSection e T v n β)
    (hnc : Continuous n) (hn : ∀ y, n y ⬝ᵥ n y = 1) (hAc : Continuous A')
    (hA : ∀ y, imQ (v y) * A' y = A' y * imQ (n y))
    (h0 : ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) → (0 : ℍ[ℝ]) ∉ segment ℝ (A y) (A' y)) :
    HasTubeDegree e T v n β A' χ k := by
  have h1 := h.continuous
  simpa using HasTubeDegree.of_homotopy (A := fun t y => (1 - t) • A y + t • A' y) (χ := χ) (k := k)
    hT hd (by simpa using h) hβ hnc hn (by fun_prop)
    (fun t _ y => by simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h.imQ_mul, hA])
    fun t ht y hy h2 => h0 y hy ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel _ _, h2⟩

end SeibergWitten.SpinorFlow
