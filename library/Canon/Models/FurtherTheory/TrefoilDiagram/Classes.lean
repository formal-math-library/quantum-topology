/-
The classes of discs of the diagram of the trefoil and their multiplicities.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Models.FurtherTheory.TrefoilDiagram.Lens

/-!
# One class for each pair of crossings

A disc lifts to the plane of centred coordinates with its arcs on the two graphs, so it ends at the
lift in the centred square and any two discs with the same ends are homotopic.  Juxtaposition
then gives every multiplicity from those of the two lenses.

## Main results

* `FurtherTheory.TrefoilDiagram.subsingleton_whitneyClass`: one class for each pair.
* `FurtherTheory.TrefoilDiagram.multiplicity_wPoint_iff`,
  `FurtherTheory.TrefoilDiagram.multiplicity_zPoint_iff`,
  `FurtherTheory.TrefoilDiagram.multiplicity_outerPoint_iff`: the multiplicities.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Complex Metric Set Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel FloerAnalysis
open scoped Manifold ContDiff Real

/-- The centred angle `t` is a whole turn when `t` is one. -/
theorem exp_eq_one_of_eq_mul {t : ℝ} {n : ℤ} (h : t = n * (2 * π)) : Circle.exp t = 1 :=
  h ▸ Circle.exp_int_mul_two_pi n

/-- **A lift of a disc between two crossings to the plane of centred coordinates.** -/
theorem exists_planeLift {i j : Fin 3}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hv : IsWhitneyDisk (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
      (gen i).1 (gen j).1 v) :
    ∃ X Y : C(closedBall (0 : ℂ) 1, ℝ), (∀ z, v z = single (pt (X z) (Y z))) ∧
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → X z = cornerCoord i ∧ Y z = -cornerCoord i) ∧
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = I → X z = cornerCoord j ∧ Y z = -cornerCoord j) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
        Y z = -(4 / 3 * Real.sin (X z))) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
        X z = -(4 / 3 * Real.sin (Y z)) := by
  obtain ⟨p, hp⟩ := SineBigon.exists_point v
  set z₀ := circlePt (-(π / 2))
  have hz₀ : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I → z = z₀ := fun z hz =>
    Subtype.ext (hz.trans coe_circlePt_neg_pi_div_two.symm)
  have hp₀ : p z₀ = crossing i :=
    SineBigon.single_injective ((hp z₀).symm.trans (hv.1 z₀ coe_circlePt_neg_pi_div_two))
  obtain ⟨θ₁, h₁⟩ := SineBigon.exists_argument ⟨fun z => (p z).1,
    AngleTorus.continuous_fst.comp p.continuous⟩
  obtain ⟨θ₂, h₂⟩ := SineBigon.exists_argument ⟨fun z => (p z).2,
    AngleTorus.continuous_snd.comp p.continuous⟩
  set X : C(closedBall (0 : ℂ) 1, ℝ) := θ₁ - ContinuousMap.const _ (θ₁ z₀ - cornerCoord i)
  set Y : C(closedBall (0 : ℂ) 1, ℝ) := θ₂ - ContinuousMap.const _ (θ₂ z₀ + cornerCoord i)
  have hX₀ : X z₀ = cornerCoord i := by simp [X]
  have hY₀ : Y z₀ = -cornerCoord i := by simp [Y]
  have hpt : ∀ z, p z = pt (X z) (Y z) := fun z => by
    refine Prod.ext ?_ ?_
    · rw [show (p z).1 = Circle.exp (θ₁ z) from (h₁ z).symm]
      have h0 : Circle.exp (θ₁ z₀) = Circle.exp (π + cornerCoord i) :=
        (h₁ z₀).trans (congrArg Prod.fst hp₀)
      show _ = Circle.exp (π + X z)
      rw [show π + X z = π + cornerCoord i + (θ₁ z - θ₁ z₀) by simp [X]; ring, Circle.exp_add,
        Circle.exp_sub, h0, mul_div_cancel]
    · rw [show (p z).2 = Circle.exp (θ₂ z) from (h₂ z).symm]
      have h0 : Circle.exp (θ₂ z₀) = Circle.exp (π + -cornerCoord i) :=
        (h₂ z₀).trans (congrArg Prod.snd hp₀)
      show _ = Circle.exp (π + Y z)
      rw [show π + Y z = π + -cornerCoord i + (θ₂ z - θ₂ z₀) by simp [Y]; ring, Circle.exp_add,
        Circle.exp_sub, h0, mul_div_cancel]
  have hvz : ∀ z, v z = single (pt (X z) (Y z)) := fun z => (hp z).trans (congrArg single (hpt z))
  have hr : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
      Y z = -(4 / 3 * Real.sin (X z)) := by
    intro z hz hre
    obtain ⟨t, ht, rfl⟩ := SineBigon.exists_circlePt_of_re_nonneg hz hre
    refine eq_neg_of_add_eq_zero_left (SineBigon.eq_zero_of_exp_eq_one
      (f := fun t => Y (circlePt t) + 4 / 3 * Real.sin (X (circlePt t)))
      ((Y.continuous.comp continuous_circlePt).add (continuous_const.mul
        (Real.continuous_sin.comp (X.continuous.comp continuous_circlePt)))).continuousOn
      (fun s hs => ?_) (left_mem_Icc.2 (by linarith [Real.pi_pos])) ?_ ht)
    · have h := hv.2.2.1 (circlePt s) (norm_circlePt s)
        (by rw [re_circlePt]; exact cos_nonneg_of_mem hs)
      rw [hvz] at h
      obtain ⟨n, hn⟩ := pt_mem_range_lowerCurve_iff.1 (SineBigon.single_mem_torus_iff.1 h)
      exact exp_eq_one_of_eq_mul hn
    · show Y z₀ + 4 / 3 * Real.sin (X z₀) = 0
      rw [hX₀, hY₀, four_thirds_sin_cornerCoord]
      ring
  have hl : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      X z = -(4 / 3 * Real.sin (Y z)) := by
    intro z hz hre
    obtain ⟨t, ht, rfl⟩ := SineBigon.exists_circlePt_of_re_nonpos hz hre
    refine eq_neg_of_add_eq_zero_left (SineBigon.eq_zero_of_exp_eq_one
      (f := fun t => X (circlePt t) + 4 / 3 * Real.sin (Y (circlePt t)))
      ((X.continuous.comp continuous_circlePt).add (continuous_const.mul
        (Real.continuous_sin.comp (Y.continuous.comp continuous_circlePt)))).continuousOn
      (fun s hs => ?_) (right_mem_Icc.2 (by linarith [Real.pi_pos])) ?_ ht)
    · have h := hv.2.2.2 (circlePt s) (norm_circlePt s)
        (by rw [re_circlePt]; exact cos_nonpos_of_mem hs)
      rw [hvz] at h
      obtain ⟨n, hn⟩ := pt_mem_range_upperCurve_iff.1 (SineBigon.single_mem_torus_iff.1 h)
      exact exp_eq_one_of_eq_mul hn
    · show X (circlePt (3 * π / 2)) + 4 / 3 * Real.sin (Y (circlePt (3 * π / 2))) = 0
      rw [hz₀ _ coe_circlePt_three_pi_div_two, hX₀, hY₀, Real.sin_neg, mul_neg,
        four_thirds_sin_cornerCoord]
      ring
  refine ⟨X, Y, hvz, fun z hz => hz₀ z hz ▸ ⟨hX₀, hY₀⟩, fun z hz => ?_, hr, hl⟩
  have h1 := hr z (by simp [hz]) (by simp [hz])
  have h2 := hl z (by simp [hz]) (by simp [hz])
  have hc := abs_cornerCoord_lt j
  have hπ := Real.pi_gt_three
  have hb : ∀ t : ℝ, |4 / 3 * Real.sin t| ≤ 4 / 3 := fun t => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    linarith [Real.abs_sin_le_one t]
  refine eq_of_pt_eq ?_ ?_ (SineBigon.single_injective ((hvz z).symm.trans (hv.2.1 z hz))) <;>
    refine lt_of_le_of_lt (abs_sub _ _) ?_
  · rw [h2, abs_neg]
    linarith [hb (Y z)]
  · rw [h1, abs_neg, abs_neg]
    linarith [hb (X z)]

/-- **Two discs with the same ends have one class.** -/
theorem subsingleton_whitneyClass (i j : Fin 3) : Subsingleton
    (WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
      (gen i).1 (gen j).1) := by
  refine ⟨fun φ ψ => ?_⟩
  induction φ using Quot.ind with | _ v₀ => ?_
  induction ψ using Quot.ind with | _ v₁ => ?_
  obtain ⟨v₀, hv₀⟩ := v₀
  obtain ⟨v₁, hv₁⟩ := v₁
  obtain ⟨X₀, Y₀, hz₀, ha₀, hb₀, hr₀, hl₀⟩ := exists_planeLift hv₀
  obtain ⟨X₁, Y₁, hz₁, ha₁, hb₁, hr₁, hl₁⟩ := exists_planeLift hv₁
  set Xs : unitInterval × closedBall (0 : ℂ) 1 → ℝ :=
    fun p => (1 - (p.1 : ℝ)) * X₀ p.2 + p.1 * X₁ p.2 with hXs
  set Ys : unitInterval × closedBall (0 : ℂ) 1 → ℝ :=
    fun p => (1 - (p.1 : ℝ)) * Y₀ p.2 + p.1 * Y₁ p.2 with hYs
  set DY : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun p => -(4 / 3 * Real.sin (Xs p)) +
    (1 - (p.1 : ℝ)) * (4 / 3 * Real.sin (X₀ p.2)) + p.1 * (4 / 3 * Real.sin (X₁ p.2)) with hDY
  set DX : unitInterval × closedBall (0 : ℂ) 1 → ℝ := fun p => -(4 / 3 * Real.sin (Ys p)) +
    (1 - (p.1 : ℝ)) * (4 / 3 * Real.sin (Y₀ p.2)) + p.1 * (4 / 3 * Real.sin (Y₁ p.2)) with hDX
  have hXc : Continuous Xs := by fun_prop
  have hYc : Continuous Ys := by fun_prop
  have hDYc : Continuous DY := by fun_prop
  have hDXc : Continuous DX := by fun_prop
  have hcorner : ∀ p : unitInterval × closedBall (0 : ℂ) 1,
      (p.2 : ℂ) = I ∨ (p.2 : ℂ) = -I → DX p = 0 ∧ DY p = 0 := by
    rintro p (h | h)
    · obtain ⟨hx0, hy0⟩ := hb₀ _ h
      obtain ⟨hx1, hy1⟩ := hb₁ _ h
      constructor <;> simp only [hDX, hDY, hXs, hYs, hx0, hy0, hx1, hy1] <;> ring_nf
    · obtain ⟨hx0, hy0⟩ := ha₀ _ h
      obtain ⟨hx1, hy1⟩ := ha₁ _ h
      constructor <;> simp only [hDX, hDY, hXs, hYs, hx0, hy0, hx1, hy1] <;> ring_nf
  have hend : ∀ p : unitInterval × closedBall (0 : ℂ) 1, ¬ 0 < 1 - (p.2 : ℂ).im ^ 2 →
      DX p = 0 ∧ DY p = 0 := fun p hp => hcorner p (SineBigon.eq_corner hp)
  set X : unitInterval × closedBall (0 : ℂ) 1 → ℝ :=
    fun p => Xs p + SineBigon.share (p.2 : ℂ) * DX p with hX
  set Y : unitInterval × closedBall (0 : ℂ) 1 → ℝ :=
    fun p => Ys p + (DY p - SineBigon.share (p.2 : ℂ) * DY p) with hY
  have hXcont : Continuous X :=
    hXc.add (SineBigon.continuous_share_mul hDXc fun p hp => (hend p hp).1)
  have hYcont : Continuous Y :=
    hYc.add (hDYc.sub (SineBigon.continuous_share_mul hDYc fun p hp => (hend p hp).2))
  have hmid : ∀ p : unitInterval × closedBall (0 : ℂ) 1, ‖(p.2 : ℂ)‖ = 1 → (p.2 : ℂ).re = 0 →
      DX p = 0 ∧ DY p = 0 := fun p hp h0 => hend p (by
    have := Complex.normSq_eq_norm_sq (p.2 : ℂ)
    rw [hp, Complex.normSq_apply, h0] at this
    nlinarith)
  have hright : ∀ p : unitInterval × closedBall (0 : ℂ) 1, ‖(p.2 : ℂ)‖ = 1 → 0 ≤ (p.2 : ℂ).re →
      Y p = -(4 / 3 * Real.sin (X p)) := by
    intro p hp hre
    have hs : SineBigon.share (p.2 : ℂ) * DX p = 0 ∧ SineBigon.share (p.2 : ℂ) * DY p = 0 := by
      rcases hre.eq_or_lt with h | h
      · simp [hmid p hp h.symm]
      · simp [SineBigon.share_of_norm_eq_one hp h.ne', h]
    simp only [hX, hY, hs.1, hs.2, add_zero, sub_zero]
    simp only [hDY, hYs, hr₀ _ hp hre, hr₁ _ hp hre]
    ring
  have hleft : ∀ p : unitInterval × closedBall (0 : ℂ) 1, ‖(p.2 : ℂ)‖ = 1 → (p.2 : ℂ).re ≤ 0 →
      X p = -(4 / 3 * Real.sin (Y p)) := by
    intro p hp hre
    have hs : SineBigon.share (p.2 : ℂ) * DX p = DX p ∧
        SineBigon.share (p.2 : ℂ) * DY p = DY p := by
      rcases hre.eq_or_lt with h | h
      · simp [hmid p hp h]
      · simp [SineBigon.share_of_norm_eq_one hp h.ne, not_lt.2 hre]
    simp only [hX, hY, hs.1, hs.2, sub_self, add_zero]
    simp only [hDX, hXs, hl₀ _ hp hre, hl₁ _ hp hre]
    ring
  refine Quot.sound ⟨⟨⟨⟨fun p => single (pt (X p) (Y p)), ?_⟩, fun z => ?_, fun z => ?_⟩,
    fun t => ⟨fun z hz => ?_, fun z hz => ?_, fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩⟩⟩
  · exact SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun _ =>
      continuous_pt.comp (hXcont.prodMk hYcont))
  · simp [hz₀, hX, hY, hXs, hYs, hDX, hDY]
  · simp [hz₁, hX, hY, hXs, hYs, hDX, hDY]
  · obtain ⟨h1, h2⟩ := hcorner (t, z) (Or.inr hz)
    show single (pt (X (t, z)) (Y (t, z))) = single (crossing i)
    simp only [hX, hY, h1, h2, mul_zero, add_zero, sub_zero]
    simp only [hXs, hYs, (ha₀ z hz).1, (ha₀ z hz).2, (ha₁ z hz).1, (ha₁ z hz).2, crossing]
    ring_nf
  · obtain ⟨h1, h2⟩ := hcorner (t, z) (Or.inl hz)
    show single (pt (X (t, z)) (Y (t, z))) = single (crossing j)
    simp only [hX, hY, h1, h2, mul_zero, add_zero, sub_zero]
    simp only [hXs, hYs, (hb₀ z hz).1, (hb₀ z hz).2, (hb₁ z hz).1, (hb₁ z hz).2, crossing]
    ring_nf
  · exact SineBigon.single_mem_torus_iff.2
      (pt_mem_range_lowerCurve_iff.2 ⟨0, by simp [hright (t, z) h1 h2]⟩)
  · exact SineBigon.single_mem_torus_iff.2
      (pt_mem_range_upperCurve_iff.2 ⟨0, by simp [hleft (t, z) h1 h2]⟩)

/-- A disc from the middle crossing to every crossing. -/
theorem exists_class_from_middle (j : Fin 3) : Nonempty
    (WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
      (gen 1).1 (gen j).1) := by
  fin_cases j
  · exact ⟨lensClass abs_one lens_one_I⟩
  · exact ⟨Quot.mk _ ⟨ContinuousMap.const _ (gen 1).1, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => (gen 1).2.1, fun _ _ _ => (gen 1).2.2⟩⟩
  · exact ⟨lensClass (by norm_num) lens_neg_one_I⟩

/-- **The multiplicities at a point off the waves** come from those of the two lenses. -/
theorem multiplicity_iff {p : AngleTorus}
    (hp : p ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) (N : Fin 3 → ℤ) (hN : N 1 = 0)
    (h₀ : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
      p (lensClass abs_one lens_one_I) (N 0))
    (h₂ : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
      p (lensClass (s := -1) (by norm_num) lens_neg_one_I) (N 2))
    {i j : Fin 3}
    (φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
      (gen i).1 (gen j).1) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
      p φ n ↔ n = N j - N i := by
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hp
  have huniq : ∀ {x y : SymmetricProductSpace AngleTorus 1}
      {ψ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) x y} {n n' : ℤ},
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
        p ψ n →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
        p ψ n' → n = n' :=
    fun h h' => DiagramClasses.hasClassMultiplicity_unique hpa hpb h h'
  have hexists := fun {x y : SymmetricProductSpace AngleTorus 1}
      (ψ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) x y) =>
    (CLS.existsUnique_hasClassMultiplicity hpa hpb ψ).exists
  have hadd : ∀ {i j k : Fin 3}
      {α : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
        (gen i).1 (gen j).1}
      {β : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
        (gen j).1 (gen k).1}
      (γ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
        (gen i).1 (gen k).1) {a b c : ℤ},
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
        p α a →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
        p β b →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
        p γ c → c = a + b := by
    intro i j k α β γ a b c ha hb hc
    have := subsingleton_whitneyClass i k
    rw [Subsingleton.elim γ (juxtapose α β)] at hc
    exact huniq hc (isClassMultiplicity_juxtapose hp (gen i).2 (gen j).2 (gen k).2 ha hb)
  have hbase : ∀ (j : Fin 3) (ψ : WhitneyClass (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve)) (gen 1).1 (gen j).1),
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
        p ψ (N j) := by
    intro j ψ
    have := subsingleton_whitneyClass 1 j
    fin_cases j
    · rwa [Subsingleton.elim ψ (lensClass abs_one lens_one_I)]
    · obtain ⟨n, hn⟩ := hexists ψ
      have := hadd ψ hn hn hn
      show HasClassMultiplicity SymmetricProductSpace.mk _ _ p ψ (N 1)
      rwa [hN, show (0 : ℤ) = n by omega]
    · rwa [Subsingleton.elim ψ (lensClass (s := -1) (by norm_num) lens_neg_one_I)]
  obtain ⟨β⟩ := exists_class_from_middle i
  obtain ⟨γ⟩ := exists_class_from_middle j
  obtain ⟨m, hm⟩ := hexists φ
  have hm' : m = N j - N i := by linarith [hadd γ (hbase i β) hm (hbase j γ)]
  exact ⟨fun h => (huniq h hm).trans hm', fun h => h ▸ hm' ▸ hm⟩

/-- A lens has multiplicity one inside. -/
theorem multiplicity_lensClass_one {s : ℝ} (hs : |s| = 1) {j : Fin 3}
    (hj : lens s I = crossing j) {q : AngleTorus}
    (hq : q ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve))
    (hm : q ∈ lens s '' ball 0 1) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
      q (lensClass hs hj) 1 := by
  obtain ⟨f, hf, h1, -⟩ := exists_domain_lens hs hj
  exact (hf q hq 1).2 (h1 q hq hm).symm

/-- A lens has multiplicity zero outside. -/
theorem multiplicity_lensClass_zero {s : ℝ} (hs : |s| = 1) {j : Fin 3}
    (hj : lens s I = crossing j) {q : AngleTorus} (hm : q ∉ lens s '' closedBall 0 1) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
      q (lensClass hs hj) 0 :=
  ⟨lensDisk s, isWhitneyDisk_lensDisk hs hj, rfl, hasMultiplicity_lensDisk_zero s hm⟩

variable {i j : Fin 3}
  (φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) (gen i).1 (gen j).1)
  (n : ℤ)

/-- **The multiplicity at the first basepoint.** -/
theorem multiplicity_wPoint_iff :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
      wPoint φ n ↔ n = (![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] i := by
  have hp := mem_offCurves_of_mem_markedPoints (q := wPoint) (Or.inl rfl)
  exact multiplicity_iff hp _ rfl (multiplicity_lensClass_one _ _ hp wPoint_mem_lens)
    (multiplicity_lensClass_zero _ _ wPoint_notMem_lens) φ n

/-- **The multiplicity at the second basepoint.** -/
theorem multiplicity_zPoint_iff :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
      zPoint φ n ↔ n = (![0, 0, 1] : Fin 3 → ℤ) j - ![0, 0, 1] i := by
  have hp := mem_offCurves_of_mem_markedPoints (q := zPoint) (Or.inr (Or.inl rfl))
  exact multiplicity_iff hp _ rfl (multiplicity_lensClass_zero _ _ zPoint_notMem_lens)
    (multiplicity_lensClass_one _ _ hp zPoint_mem_lens) φ n

/-- **The multiplicity at the centre of the outer region is zero.** -/
theorem multiplicity_outerPoint_iff :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
      outerPoint φ n ↔ n = 0 := by
  have hp := mem_offCurves_of_mem_markedPoints (q := outerPoint) (Or.inr (Or.inr rfl))
  simpa using multiplicity_iff hp (fun _ => 0) rfl
    (multiplicity_lensClass_zero _ _ (outerPoint_notMem_lens abs_one))
    (multiplicity_lensClass_zero _ _ (outerPoint_notMem_lens (by norm_num))) φ n

end FurtherTheory.TrefoilDiagram
