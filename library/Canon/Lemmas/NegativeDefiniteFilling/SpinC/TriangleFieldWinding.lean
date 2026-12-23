/-
The winding of a field along a Whitney triangle from the zeros of a quartic section.
-/
import Canon.Lemmas.FloerAnalysis.IND.FieldWinding
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.EdgeBox
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TriangleSelfIncidence
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TurnJumps

/-!
# The field along a triangle

On the circle the fourth power of the glued product of a field over the points of a triangle is
the glued product of a quartic section times the ratios at the points.  So four times its winding
is the signed winding about the zeros plus the increments of the ratio along the edges, and
between two triangles with the same vertices the latter changes linearly in the turns.

## Main results

* `FloerAnalysis.Increment.increment_add_turns`: whole turns added at the end.
* `FloerAnalysis.IND.four_mul_winding_field_triangle`: the winding of the field.
* `FloerAnalysis.IND.exists_field_shift`: its change.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Metric HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology Real

namespace Increment

/-- The increment of a finite product is the sum of the increments. -/
theorem increment_prod {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ I, ContinuousOn (f i) (uIcc a b)) (h0 : ∀ i ∈ I, ∀ x ∈ uIcc a b, f i x ≠ 0) :
    increment (fun x => ∏ i ∈ I, f i x) a b = ∑ i ∈ I, increment (f i) a b := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [increment_eq (L := fun _ => (0 : ℂ)) continuousOn_const fun _ _ => Complex.exp_zero,
      sub_self]
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [increment_mul (hf i (Finset.mem_insert_self i I)) (h0 i (Finset.mem_insert_self i I))
      (continuousOn_finsetProd _ fun j hj => hf j (Finset.mem_insert_of_mem hj))
      fun x hx => Finset.prod_ne_zero_iff.2 fun j hj => h0 j (Finset.mem_insert_of_mem hj) x hx,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        fun j hj => h0 j (Finset.mem_insert_of_mem hj)]

/-- Whole turns added at the end of a periodic function add as often the increment of one turn. -/
theorem increment_add_turns {h : ℝ → ℂ} (hc : Continuous h) (h0 : ∀ t, h t ≠ 0)
    (hper : ∀ t, h (t + 2 * π) = h t) (a b : ℝ) (m : ℤ) :
    increment h a (b + m * (2 * π)) = increment h a b + m * increment h a (a + 2 * π) := by
  have hadd : ∀ p q r : ℝ, increment h p q + increment h q r = increment h p r := fun p q r =>
    increment_add hc.continuousOn (fun x _ => h0 x) (p := -(|p| + |q| + |r|))
      (q := |p| + |q| + |r|)
      (abs_le.1 (by linarith [abs_nonneg q, abs_nonneg r]))
      (abs_le.1 (by linarith [abs_nonneg p, abs_nonneg r]))
      (abs_le.1 (by linarith [abs_nonneg p, abs_nonneg q]))
  have hshift : ∀ p q : ℝ, increment h (p + 2 * π) (q + 2 * π) = increment h p q := fun p q => by
    rw [← increment_comp (α := fun t => t + 2 * π) (p := min p q + 2 * π) (q := max p q + 2 * π)
      (by fun_prop) (fun t ht => ?_) hc.continuousOn fun x _ => h0 x]
    · exact increment_congr fun t _ => hper t
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have step : ∀ n : ℤ, increment h a (b + (n + 1 : ℤ) * (2 * π)) =
      increment h a (b + n * (2 * π)) + increment h a (a + 2 * π) := fun n => by
    rw [← hadd a (a + 2 * π) (b + (n + 1 : ℤ) * (2 * π)),
      show b + ((n + 1 : ℤ) : ℝ) * (2 * π) = b + n * (2 * π) + 2 * π by push_cast; ring, hshift]
    ring
  induction m with
  | zero => simp
  | succ n ih => rw [step, ih]; push_cast; ring
  | pred n ih =>
    have h := step (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    push_cast at h ⊢
    linear_combination -h

end Increment

namespace IND

open SymmetricProductSpace Increment TransverseField

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {V σ : S → ℂ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- The ratio of the fourth power of a field to a quartic section without zeros on a set is
continuous there. -/
theorem continuousOn_fieldRatio (hV : IsContinuousField V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {C : Set S} (h0 : ∀ p ∈ C, σ p ≠ 0) : ContinuousOn (fun p => V p ^ 4 / σ p) C := by
  intro x hx
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hs := mem_chart_source ℂ x
  have hnhds := (chartAt ℂ x).open_source.mem_nhds hs
  have hd : ∀ p ∈ (chartAt ℂ x).source,
      deriv (chartAt ℂ x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := fun p hp =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hm (mem_chart_source ℂ _) hp
  have hq0 : quarticComponent σ (chartAt ℂ x) x ≠ 0 := mul_ne_zero (pow_ne_zero _ (hd x hs)) (h0 x hx)
  refine (((((hV _ hm).continuousAt hnhds).pow 4).div ((hσ _ hm).continuousAt hnhds)
    hq0).congr ?_).continuousWithinAt
  filter_upwards [hnhds] with p hp
  show component V (chartAt ℂ x) p ^ 4 / quarticComponent σ (chartAt ℂ x) p = _
  rw [component, quarticComponent, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (hd p hp))]

variable [Nonempty S]

/-- **Four times the winding of the field along a triangle** is the signed winding about the zeros
of a quartic section plus the increments of the ratio along the three edges. -/
theorem four_mul_winding_field_triangle (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hV : IsContinuousField V) (hVa : ∀ k t, V (a k t) ≠ 0)
    (hVb : ∀ k t, V (b k t) ≠ 0) (hVc : ∀ k t, V (c k t) ≠ 0)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hCZ : ∀ q ∈ Z, q ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {va vc vb : Fin d → ℝ → ℝ}
    (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) (hvc : IsBoundaryLift c u (π / 2) π vc)
    (hvb : IsBoundaryLift b u π (3 * π / 2) vb) {n : S → ℤ}
    (hn : ∀ q ∈ Z, HasWindingAt q u (n q)) {FH : ℂ → ℂ} {sH : Chart S → ℂ → ℂ}
    (hH : ∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
      ContinuousWithinAt (sH φ) (closedBall 0 1) e ∧ sH φ e ≠ 0)
    (hHg : ∀ φ ψ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
      e ∈ pointsIn (diskExtension u) ψ → sH φ e = sH ψ e *
        pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (diskExtension u e))
    (hFH : ∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
      FH e = sH φ e * fieldProd V φ.1 (diskExtension u e))
    {nH : ℤ} (hnH : HasWinding FH nH) :
    ((4 * nH : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((∑ q ∈ Z, sgn q * n q : ℤ) : ℂ) * (2 * π * Complex.I) +
      ((∑ k, increment (fun t => V (a k (Circle.exp t)) ^ 4 / σ (a k (Circle.exp t)))
          (va k (-(π / 2))) (va k (π / 2))) +
        (∑ k, increment (fun t => V (c k (Circle.exp t)) ^ 4 / σ (c k (Circle.exp t)))
          (vc k (π / 2)) (vc k π)) +
        ∑ k, increment (fun t => V (b k (Circle.exp t)) ^ 4 / σ (b k (Circle.exp t)))
          (vb k π) (vb k (3 * π / 2))) := by
  classical
  set C : Set S := (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) with hCdef
  have hC : IsClosed C :=
    (isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed).union
      ((isClosed_iUnion_of_finite fun k => (isCompact_range (hb.continuous k)).isClosed).union
        (isClosed_iUnion_of_finite fun k => (isCompact_range (hc.continuous k)).isClosed))
  set g : S → ℂ := fun p => V p ^ 4 / σ p
  have hσ0 : ∀ p ∈ C, σ p ≠ 0 := fun p hp h => hCZ p ((hzero p).1 h) hp
  have hVC : ∀ p ∈ C, V p ≠ 0 := by
    rintro p (h | h | h) <;> obtain ⟨k, t, rfl⟩ := mem_iUnion.1 h
    exacts [hVa k t, hVb k t, hVc k t]
  have hg0 : ∀ p ∈ C, g p ≠ 0 := fun p hp => div_ne_zero (pow_ne_zero 4 (hVC p hp)) (hσ0 p hp)
  have hgc : ContinuousOn g C := continuousOn_fieldRatio hV hσ hσ0
  have hgC : ∀ {e : Circle → S}, Continuous e → range e ⊆ C →
      Continuous fun t : ℝ => g (e (Circle.exp t)) := fun he hsub =>
    hgc.comp_continuous (he.comp Circle.exp.continuous) fun t => hsub (mem_range_self _)
  have huC : ∀ z : ℂ, ‖z‖ = 1 → ∀ p ∈ points (diskExtension u z), p ∈ C := fun z hz p hp =>
    mem_circles_of_triangle hu hz hp
  obtain ⟨Hσ, hHσw, hHσ⟩ := exists_winding_section hH hHg hσ hzero hsgn hC hCZ huC hn
  -- the functions of the parameter
  set e : ℝ → ℂ := fun t => Complex.exp (t * Complex.I) with he
  have hen : ∀ t, ‖e t‖ = 1 := fun t => by simp [he, Complex.norm_exp_ofReal_mul_I]
  have hec : Continuous e := by fun_prop
  set P : ℂ → ℂ := fun z => pointsProd g (diskExtension u z) with hP
  have hrel : ∀ z : ℂ, ‖z‖ = 1 → FH z ^ 4 = Hσ z * P z ∧ P z ≠ 0 := fun z hz => by
    obtain ⟨φ, hφ, hH'⟩ := hHσ z hz
    obtain ⟨p, -, hp, -⟩ := exists_lift_of_triangle ha hb hc hu hz
    have hpC : ∀ k, p k ∈ C := fun k => huC z hz _ (hp ▸ mem_points_mk.2 ⟨k, rfl⟩)
    refine ⟨?_, ?_⟩
    · rw [hH', hFH φ z (mem_closedBall_zero_iff.2 hz.le) hφ]
      simp only [hP, ← hp, fieldProd, pointsProd_mk]
      rw [mul_pow, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
      refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
      simp only [g]
      rw [component, quarticComponent, mul_pow, mul_assoc, mul_div_cancel₀ _ (hσ0 _ (hpC k))]
    · simp only [hP, ← hp, pointsProd_mk]
      exact Finset.prod_ne_zero_iff.2 fun k _ => hg0 _ (hpC k)
  have hball : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hFc : ContinuousOn FH (sphere 0 1) := by
    intro z hz
    have hzK := hball hz
    set φ := pointsChart (diskExtension u z)
    have hφ : z ∈ pointsIn (diskExtension u) φ := mem_pointsChart _
    have hf := MultiplicityUnique.continuousOn_diskExtension u
    have h : ContinuousWithinAt (fun w => sH φ w * fieldProd V φ.1 (diskExtension u w))
        (closedBall 0 1) z :=
      (hH φ z hzK hφ).1.mul (continuousWithinAt_comp_points hf φ.1.open_source
        (continuousOn_fieldProd hV φ) hzK hφ)
    refine (h.congr_of_eventuallyEq ?_ (hFH φ z hzK hφ)).mono hball
    filter_upwards [eventually_mem_nhdsWithin, pointsIn_mem_nhdsWithin hf φ hzK hφ]
      with w hw hwφ
    exact hFH φ w hw hwφ
  have hw4 : ∀ z : ℂ, ‖z‖ = 1 → FH z ≠ 0 := fun z hz => hnH.ne_zero hz
  have hFe : Continuous fun t => FH (e t) :=
    hFc.comp_continuous hec fun t => mem_sphere_zero_iff_norm.2 (hen t)
  -- the product along an edge
  have harc : ∀ {e₁ : Fin d → Circle → S} {t₀ t₁ : ℝ} {w : Fin d → ℝ → ℝ},
      IsCurveFamily e₁ → (∀ k, range (e₁ k) ⊆ C) → t₀ ≤ t₁ → IsBoundaryLift e₁ u t₀ t₁ w →
      ContinuousOn (fun t => P (e t)) (Icc t₀ t₁) ∧ increment (fun t => P (e t)) t₀ t₁ =
        ∑ k, increment (fun t => g (e₁ k (Circle.exp t))) (w k t₀) (w k t₁) := by
    intro e₁ t₀ t₁ w he₁ hsub h hw
    have hPe : EqOn (fun t => P (e t)) (fun t => ∏ k, g (e₁ k (Circle.exp (w k t))))
        (Icc t₀ t₁) := fun t ht => by
      simp only [hP, he, ← hw.2 t ht, pointsProd_mk]
    have hkc : ∀ k, ContinuousOn (fun t => g (e₁ k (Circle.exp (w k t)))) (Icc t₀ t₁) :=
      fun k => (hgC (he₁.continuous k) (hsub k)).comp_continuousOn (hw.1 k)
    refine ⟨(continuousOn_finsetProd _ fun k _ => hkc k).congr hPe, ?_⟩
    rw [increment_congr (g := fun t => ∏ k, g (e₁ k (Circle.exp (w k t))))
        (by rwa [uIcc_of_le h]),
      increment_prod _ (fun k _ => by rw [uIcc_of_le h]; exact hkc k)
        fun k _ t _ => hg0 _ (hsub k (mem_range_self _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hwk := isCompact_Icc.image_of_continuousOn (hw.1 k)
    obtain ⟨lo, hlo⟩ := hwk.bddBelow
    obtain ⟨hi, hhi⟩ := hwk.bddAbove
    exact increment_comp (f := fun t => g (e₁ k (Circle.exp t))) (p := lo) (q := hi)
      (by rw [uIcc_of_le h]; exact hw.1 k)
      (fun t ht => by
        rw [uIcc_of_le h] at ht
        exact ⟨hlo ⟨t, ht, rfl⟩, hhi ⟨t, ht, rfl⟩⟩)
      (hgC (he₁.continuous k) (hsub k)).continuousOn fun t _ => hg0 _ (hsub k (mem_range_self _))
  have h01 : -(π / 2) ≤ π / 2 := neg_pi_div_two_le_pi_div_two
  have h12 : π / 2 ≤ π := by linarith [Real.pi_pos]
  have h23 : π ≤ 3 * π / 2 := by linarith [Real.pi_pos]
  obtain ⟨cA, eA⟩ := harc ha (fun k _ h => Or.inl (mem_iUnion.2 ⟨k, h⟩)) h01 hva
  obtain ⟨cC, eC⟩ := harc hc (fun k _ h => Or.inr (Or.inr (mem_iUnion.2 ⟨k, h⟩))) h12 hvc
  obtain ⟨cB, eB⟩ := harc hb (fun k _ h => Or.inr (Or.inl (mem_iUnion.2 ⟨k, h⟩))) h23 hvb
  have hPc : ContinuousOn (fun t => P (e t)) (Icc (-(π / 2)) (3 * π / 2)) := by
    rw [← Icc_union_Icc_eq_Icc (h01.trans h12) h23, ← Icc_union_Icc_eq_Icc h01 h12]
    exact (cA.union_of_isClosed cC isClosed_Icc isClosed_Icc).union_of_isClosed cB
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  have hP0 : ∀ t ∈ Icc (-(π / 2)) (3 * π / 2), P (e t) ≠ 0 := fun t _ => (hrel _ (hen t)).2
  have hm : ∀ t, t ∈ uIcc (-(π / 2)) (3 * π / 2) → t ∈ Icc (-(π / 2)) (3 * π / 2) := fun t ht => by
    rwa [uIcc_of_le (h01.trans (h12.trans h23))] at ht
  -- the section
  have hHc : ContinuousOn (fun t => Hσ (e t)) (uIcc (-(π / 2)) (3 * π / 2)) :=
    (((hFe.pow 4).continuousOn.div (hPc.mono fun t ht => hm t ht)
      fun t ht => hP0 t (hm t ht))).congr fun t _ => by
        obtain ⟨h, h'⟩ := hrel _ (hen t)
        rw [Pi.div_apply, Pi.pow_apply, h, mul_div_cancel_right₀ _ h']
  have hH0 : ∀ t, Hσ (e t) ≠ 0 := fun t => hHσw.ne_zero (hen t)
  have hHs : ContinuousOn Hσ (sphere 0 1) := by
    have hPs : ContinuousOn P (sphere 0 1) := by
      refine (continuousOn_pointsProd (U := (Z : Set S)ᶜ) Z.finite_toSet.isClosed.isOpen_compl
        (continuousOn_fieldRatio hV hσ fun p hp h => hp ((hzero p).1 h))).comp
        ((MultiplicityUnique.continuousOn_diskExtension u).mono hball) fun z hz p hp hpZ =>
          hCZ p hpZ (huC z (mem_sphere_zero_iff_norm.1 hz) p hp)
    refine ((hFc.pow 4).div hPs fun z hz => (hrel z (mem_sphere_zero_iff_norm.1 hz)).2).congr
      fun z hz => ?_
    obtain ⟨h, h'⟩ := hrel z (mem_sphere_zero_iff_norm.1 hz)
    rw [Pi.div_apply, Pi.pow_apply, h, mul_div_cancel_right₀ _ h']
  have hI4 : increment (fun t => FH (e t) ^ 4) (-(π / 2)) (3 * π / 2) =
      4 * increment (fun t => FH (e t)) (-(π / 2)) (3 * π / 2) := by
    have h := increment_prod (Finset.univ : Finset (Fin 4)) (f := fun _ t => FH (e t))
      (a := -(π / 2)) (b := 3 * π / 2) (fun _ _ => hFe.continuousOn)
      fun _ _ t _ => hw4 _ (hen t)
    simpa using h
  have hI : increment (fun t => FH (e t) ^ 4) (-(π / 2)) (3 * π / 2) =
      increment (fun t => Hσ (e t)) (-(π / 2)) (3 * π / 2) +
        increment (fun t => P (e t)) (-(π / 2)) (3 * π / 2) := by
    rw [← increment_mul hHc (fun t _ => hH0 t) (hPc.mono fun t ht => hm t ht)
      fun t ht => hP0 t (hm t ht)]
    exact increment_congr fun t _ => (hrel _ (hen t)).1
  have m₀ : -(π / 2) ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨le_rfl, by linarith⟩
  have m₁ : π / 2 ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨h01, by linarith⟩
  have m₂ : π ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨by linarith, h23⟩
  have m₃ : 3 * π / 2 ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨by linarith, le_rfl⟩
  rw [← increment_add hPc hP0 m₀ m₂ m₃, ← increment_add hPc hP0 m₀ m₁ m₂, eA, eC, eB] at hI
  rw [hI4, show increment (fun t => FH (e t)) (-(π / 2)) (3 * π / 2) = _ from
    increment_circle hnH hFc, show increment (fun t => Hσ (e t)) (-(π / 2)) (3 * π / 2) = _ from
    increment_circle hHσw hHs] at hI
  push_cast at hI ⊢
  linear_combination hI

/-- **The change of the winding of the field** from a triangle to another one with the same
vertices is a quarter of the change of the signed windings about the zeros plus a value linear in
the turns. -/
theorem exists_field_shift (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hV : IsContinuousField V) (hVa : ∀ k t, V (a k t) ≠ 0) (hVb : ∀ k t, V (b k t) ≠ 0)
    (hVc : ∀ k t, V (c k t) ≠ 0)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hCZ : ∀ q ∈ Z, q ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    (va vc vb : Fin d → ℝ → ℝ) :
    ∃ βa βb βc : Fin d → ℂ, ∀ (u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
      IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) x y v u →
      IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) x y v u' →
      ∀ (va' vc' vb' : Fin d → ℝ → ℝ) (ma mb mc : Fin d → ℤ),
      HasTurnedLifts a b c u u' va vc vb va' vc' vb' ma mb mc → ∀ n n' : S → ℤ,
      (∀ q ∈ Z, HasWindingAt q u (n q) ∧ HasWindingAt q u' (n' q)) →
      ∀ (FH FH' : ℂ → ℂ) (sH sH' : Chart S → ℂ → ℂ) (nH nH' : ℤ),
      (∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
        ContinuousWithinAt (sH φ) (closedBall 0 1) e ∧ sH φ e ≠ 0) →
      (∀ φ ψ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
        e ∈ pointsIn (diskExtension u) ψ → sH φ e = sH ψ e *
          pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (diskExtension u e)) →
      (∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
        FH e = sH φ e * fieldProd V φ.1 (diskExtension u e)) → HasWinding FH nH →
      (∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u') φ →
        ContinuousWithinAt (sH' φ) (closedBall 0 1) e ∧ sH' φ e ≠ 0) →
      (∀ φ ψ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u') φ →
        e ∈ pointsIn (diskExtension u') ψ → sH' φ e = sH' ψ e *
          pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (diskExtension u' e)) →
      (∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u') φ →
        FH' e = sH' φ e * fieldProd V φ.1 (diskExtension u' e)) → HasWinding FH' nH' →
      ((4 * (nH' - nH) : ℤ) : ℂ) * (2 * π * Complex.I) =
        ((∑ q ∈ Z, sgn q * (n' q - n q) : ℤ) : ℂ) * (2 * π * Complex.I) +
          (∑ k, (ma k : ℂ) * βa k + ∑ k, (mb k : ℂ) * βb k + ∑ k, (mc k : ℂ) * βc k) := by
  refine ⟨fun k => increment (fun t => V (a k (Circle.exp t)) ^ 4 / σ (a k (Circle.exp t)))
      (va k (-(π / 2))) (va k (-(π / 2)) + 2 * π),
    fun k => increment (fun t => V (b k (Circle.exp t)) ^ 4 / σ (b k (Circle.exp t)))
      (vb k π) (vb k π + 2 * π),
    fun k => increment (fun t => V (c k (Circle.exp t)) ^ 4 / σ (c k (Circle.exp t)))
      (vc k (π / 2)) (vc k (π / 2) + 2 * π), ?_⟩
  intro u u' hu hu' va' vc' vb' ma mb mc H n n' hn FH FH' sH sH' nH nH' hH hHg hFH hnH
    hH' hHg' hFH' hnH'
  have e₀ := four_mul_winding_field_triangle ha hb hc hV hVa hVb hVc hσ hzero hsgn hCZ hu H.first
    H.third H.second (fun q hq => (hn q hq).1) hH hHg hFH hnH
  have e₁ := four_mul_winding_field_triangle ha hb hc hV hVa hVb hVc hσ hzero hsgn hCZ hu' H.first'
    H.third' H.second' (fun q hq => (hn q hq).2) hH' hHg' hFH' hnH'
  have hσ0 : ∀ {e : Circle → S}, range e ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪
      ⋃ k, range (c k)) → ∀ t, σ (e t) ≠ 0 := fun {e} he t h =>
    hCZ _ ((hzero _).1 h) (he (mem_range_self t))
  have hturn : ∀ {e : Circle → S}, Continuous e → (∀ t, V (e t) ≠ 0) → (∀ t, σ (e t) ≠ 0) →
      ∀ (p q : ℝ) (m : ℤ),
      increment (fun t => V (e (Circle.exp t)) ^ 4 / σ (e (Circle.exp t))) p (q + m * (2 * π)) =
        increment (fun t => V (e (Circle.exp t)) ^ 4 / σ (e (Circle.exp t))) p q +
          m * increment (fun t => V (e (Circle.exp t)) ^ 4 / σ (e (Circle.exp t))) p
            (p + 2 * π) := by
    intro e hec hVe hσe p q m
    refine increment_add_turns ?_ (fun t => div_ne_zero (pow_ne_zero 4 (hVe _)) (hσe _))
      (fun t => by simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]) p q m
    exact (continuousOn_fieldRatio hV hσ (C := {p | σ p ≠ 0}) fun p hp => hp).comp_continuous
      (hec.comp Circle.exp.continuous) fun t => hσe _
  simp only [H.first_start, H.third_start, H.second_start, H.first_end, H.third_end,
    H.second_end] at e₁
  simp only [hturn (ha.continuous _) (hVa _) (hσ0 fun p h => Or.inl (mem_iUnion.2 ⟨_, h⟩)),
    hturn (hb.continuous _) (hVb _) (hσ0 fun p h => Or.inr (Or.inl (mem_iUnion.2 ⟨_, h⟩))),
    hturn (hc.continuous _) (hVc _) (hσ0 fun p h => Or.inr (Or.inr (mem_iUnion.2 ⟨_, h⟩))),
    Finset.sum_add_distrib] at e₁
  simp only [mul_sub, Finset.sum_sub_distrib]
  push_cast at e₀ e₁ ⊢
  linear_combination e₁ - e₀

end IND

end FloerAnalysis

end
