/-
The observables of the gauged translations of the plane are not locally constant on balls.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.Criterion
import Canon.Lemmas.RefinedNotions.LocalConstancy.GaugedExactness
import Canon.Lemmas.RefinedNotions.LocalConstancy.HolomorphicCycles
import Canon.Lemmas.RefinedNotions.LocalConstancy.PointValues
import Canon.Lemmas.RefinedNotions.LocalConstancy.TranslationAction

/-!
# Observables that are not locally constant

In the theory of gauged translations there is a closed observable on the disc of radius `2` whose
second derivative in the directions of the two constant ghosts is the product of the chiral field at
two points outside of the unit disc.  Differentials have second derivatives that vanish on the
exponentials of `HolomorphicCycles`, and some of these tend to zero on the unit disc but not at the
two points.  So up to a differential the closed observable is not one on the unit disc.

## Main definitions

* `RefinedNotions.LocalConstancy.ghostDerivative`: the derivative in the direction of a constant ghost.

## Main results

* `RefinedNotions.LocalConstancy.exists_closed_ghostProduct`: the closed observable.
* `RefinedNotions.LocalConstancy.not_isLocallyConstantOnBalls`: local constancy fails.
-/

open BVTheory Complex Filter Metric Set
open FurtherTheory.BVExamples (euclideanBundle)
open scoped ContDiff Manifold Topology

noncomputable section

namespace BVTheory

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} (v : EuclideanSpace ℝ (Fin n))

/-- The derivative of a constant field is zero. -/
theorem partialFamily_insertField (u : Fin E.size → ℝ) : ∀ (q : ℕ) {s : Kernel E q},
    IsSmoothKernel s → partialFamily v (1 + q) (insertField (fun _ => u) s) = 0
  | 0, _, hs => funext fun x => funext fun _ =>
    congrFun (congrFun (RefinedNotions.LocalConstancy.slotDeriv_insertField_castAdd hs u v) _) _
  | q + 1, s, _ => by
    have h0 : ∀ m, m = q + 2 → ∀ t : Kernel E m, partialFamily v m t = 0 := by
      rintro _ rfl t
      rfl
    exact h0 _ (by omega) _

/-- **Infinitesimal translations commute with the derivative in the direction of a constant
field.** -/
theorem coderivation_constantField_partialFamily (hE : ∀ x, E.proj x = 1)
    {U : Set (EuclideanSpace ℝ (Fin n))} {d f : ℤ} {u : Fin E.size → ℝ}
    (hu : ∀ k, IsInsertion f (constantField (E := E) (fun _ => u) k)) {O : Jet E}
    (hO : IsClassicalObservable U d O) :
    coderivation f (constantField fun _ => u) (coderivation 0 (partialFamily v) O) =
      coderivation 0 (partialFamily v) (coderivation f (constantField fun _ => u) O) := by
  have h := coderivation_commutator (isInsertion_partialFamily v hE) hu
    (exists_compact_partialFamily v U) exists_compact_constantField (R := fun _ => 0)
    (fun k => isInsertion_zero (0 + f) k) (fun q s hs => by
      rw [compositeFamily_constantField (isInsertion_partialFamily v hE),
        compositeFamily_constantField_left, partialFamily_insertField v u q hs]
      simp) hO
  rw [coderivation_zero_family _ hO] at h
  simpa [sub_eq_zero] using h

end BVTheory

namespace RefinedNotions.LocalConstancy

variable {U : Set (EuclideanSpace ℝ (Fin 2))} {d : ℤ} {k : ℕ} {O : Jet (euclideanBundle 2 degree)}

theorem single_ghost_of_ne (i : Fin 2) {b : Fin 24} (hb : degree b ≠ -1) :
    (Pi.single (ghost i 0) (-1) : Fin 24 → ℝ) b = 0 :=
  Pi.single_eq_of_ne (by
    rintro rfl
    exact hb (by fin_cases i <;> rfl)) _

theorem contMDiff_ghost (i : Fin 2) :
    ContMDiff (𝓡 2) 𝓘(ℝ, Fin (euclideanBundle 2 degree).size → ℝ) ∞
      fun _ : EuclideanSpace ℝ (Fin 2) => (Pi.single (ghost i 0) (-1) : Fin 24 → ℝ) :=
  contMDiff_const

/-- The derivative of observables in the direction of a constant ghost. -/
def ghostDerivative (i : Fin 2) :
    Jet (euclideanBundle 2 degree) →ₗ[ℝ] Jet (euclideanBundle 2 degree) :=
  coderivationLinear (-1) (constantField fun _ => Pi.single (ghost i 0) (-1))

theorem ghostDerivative_mem (hO : IsClassicalObservable U d O) (i : Fin 2) :
    IsClassicalObservable U (d - 1) (ghostDerivative i O) :=
  coderivation_mem (isInsertion_ghost i) exists_compact_constantField hO

/-- **The two derivatives of a differential vanish on exponentials.** -/
theorem ghostDerivative_ceDifferential_wave (hO : IsClassicalObservable U d O) (c : ℂ)
    {a : Fin k → ℂ} (ha : ∑ i, a i = 0) : ghostDerivative 0 (ghostDerivative 1
      (gaugedTranslations.ceDifferential O)) k (wave c a) = 0 := by
  have h1 : ghostDerivative 1 (gaugedTranslations.ceDifferential O) = _ :=
    eq_sub_of_add_eq' (ceDifferential_add_ghost 1 hO)
  have h0 : ghostDerivative 0 (gaugedTranslations.ceDifferential (ghostDerivative 1 O)) = _ :=
    eq_sub_of_add_eq' (ceDifferential_add_ghost 0 (ghostDerivative_mem hO 1))
  have h2 : ghostDerivative 0 (coderivation 0 (partialFamily (EuclideanSpace.single 1 1)) O) = _ :=
    coderivation_constantField_partialFamily _ (fun _ => rfl) (isInsertion_ghost 0) hO
  have h3 := ghostDerivative_mem hO
  refine (congrFun (congrFun ((congrArg (ghostDerivative 0) h1).trans ((map_sub _ _ _).trans
    (congrArg₂ (· - ·) h2 h0))) k) _).trans ((congrArg₂ (· - ·)
    (coderivation_partialFamily_wave (h3 0) _ c ha) (congrArg₂ (· - ·)
      (coderivation_partialFamily_wave (h3 1) _ c ha)
      (ceDifferential_wave (ghostDerivative_mem (h3 1) 0) c a))).trans ?_)
  simp

/-- The derivative of an observable in one degree depends on its coefficient in the next. -/
theorem ghostDerivative_congr {O' : Jet (euclideanBundle 2 degree)}
    (hO : IsClassicalObservable U d O) (hO' : IsClassicalObservable U d O') (i : Fin 2) {m : ℕ}
    (h : O (1 + m) = O' (1 + m)) :
    ghostDerivative i O m = ghostDerivative i O' m :=
  coderivation_constantField_congr (contMDiff_ghost i) (fun _ _ => single_ghost_of_ne i)
    (projectField_of_proj_eq_one (fun _ => rfl) _) hO hO' h

/-- The derivative of a component in the direction of a constant ghost. -/
theorem ghostDerivative_pointValue (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (b : Fin 24) :
    ghostDerivative i (pointValue x b) =
      (Pi.single (ghost i 0) (-1) : Fin 24 → ℝ) b • observableOne (euclideanBundle 2 degree) :=
  coderivation_pointValue (contMDiff_ghost i) (fun _ _ => single_ghost_of_ne i)
    (projectField_of_proj_eq_one (fun _ => rfl) _) x b

/-- The derivative of a product with a component in the direction of a constant ghost. -/
theorem ghostDerivative_pointValue_mul (i : Fin 2) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U)
    (b : Fin 24)
    (hO : IsClassicalObservable U d O) :
    ghostDerivative i (observableMul (pointValue x b) O) =
      (Pi.single (ghost i 0) (-1) : Fin 24 → ℝ) b • O +
        (-1 * -degree b).negOnePow • observableMul (pointValue x b) (ghostDerivative i O) :=
  coderivation_observableMul_pointValue (contMDiff_ghost i) (fun _ _ => single_ghost_of_ne i)
    (projectField_of_proj_eq_one (fun _ => rfl) _) hx b hO

/-- The product of the real parts of the chiral field at two points. -/
def fieldProduct (x y : EuclideanSpace ℝ (Fin 2)) : Jet (euclideanBundle 2 degree) :=
  observableMul (pointValue x (8 : Fin 24)) (pointValue y (8 : Fin 24))

/-- The product of the two ghosts at a point and the real parts of the chiral field at two. -/
def ghostProduct (x y : EuclideanSpace ℝ (Fin 2)) : Jet (euclideanBundle 2 degree) :=
  observableMul (pointValue x (4 : Fin 24)) (observableMul (pointValue x (0 : Fin 24))
    (fieldProduct x y))

theorem pointValue_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (b : Fin 24) {d : ℤ}
    (hb : -degree b = d) :
    IsClassicalObservable U d (pointValue (E := euclideanBundle 2 degree) x b) :=
  hb ▸ isClassicalObservable_pointValue (E := euclideanBundle 2 degree) hx b

theorem fieldProduct_mem {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (hy : y ∈ U) :
    IsClassicalObservable U 0 (fieldProduct x y) :=
  observableMul_mem (pointValue_mem hx 8 rfl) (pointValue_mem hy 8 rfl)

theorem ghostProduct_mem {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (hy : y ∈ U) :
    IsClassicalObservable U 2 (ghostProduct x y) :=
  observableMul_mem (pointValue_mem hx 4 rfl)
    (observableMul_mem (pointValue_mem hx 0 rfl) (fieldProduct_mem hx hy))

theorem ghostDerivative_fieldProduct (i : Fin 2) (x y : EuclideanSpace ℝ (Fin 2)) :
    ghostDerivative i (fieldProduct x y) = 0 := by
  have h : (Pi.single (ghost i 0) (-1) : Fin 24 → ℝ) 8 = 0 := single_ghost_of_ne i (by decide)
  refine (ghostDerivative_pointValue_mul i (mem_univ x) 8
    (isClassicalObservable_pointValue (mem_univ y) _)).trans ?_
  rw [ghostDerivative_pointValue, h, zero_smul, zero_smul, zero_add,
    observableMul_zero_right (pointValue_mem (mem_univ x) 8 rfl), smul_zero]

/-- The two derivatives of the product with two ghosts. -/
theorem ghostDerivative_ghostProduct (x y : EuclideanSpace ℝ (Fin 2)) :
    ghostDerivative 0 (ghostDerivative 1 (ghostProduct x y)) = fieldProduct x y := by
  have hx := mem_univ x
  have hB := fieldProduct_mem hx (mem_univ y)
  have h0 : ∀ i, ghostDerivative i (observableMul (pointValue x (0 : Fin 24)) (fieldProduct x y)) =
      (Pi.single (ghost i 0) (-1) : Fin 24 → ℝ) 0 • fieldProduct x y := fun i => by
    rw [ghostDerivative_pointValue_mul i hx 0 hB, ghostDerivative_fieldProduct,
      observableMul_zero_right (pointValue_mem hx 0 rfl), smul_zero, add_zero]
  have h1 : ghostDerivative 1 (ghostProduct x y) =
      -observableMul (pointValue x (0 : Fin 24)) (fieldProduct x y) := by
    refine (ghostDerivative_pointValue_mul 1 hx 4
      (observableMul_mem (pointValue_mem hx 0 rfl) hB)).trans ?_
    rw [h0, show (Pi.single (ghost 1 0) (-1) : Fin 24 → ℝ) 0 = 0 from rfl, zero_smul,
      observableMul_zero_right (pointValue_mem hx 4 rfl), smul_zero, add_zero,
      show (Pi.single (ghost 1 0) (-1) : Fin 24 → ℝ) 4 = -1 from rfl, neg_one_smul]
  rw [h1, map_neg, h0]
  simp [ghost]

/-- An exponential of two points that is concentrated where the difference of their coordinates has
real part at least `3`. -/
def testWave (t : ℕ) : Kernel (euclideanBundle 2 degree) 2 :=
  wave (exp (-3 * t)) ![(t : ℂ), -t]

/-- The points with coordinates `3 / 2` and `-3 / 2`. -/
def farPoint (ε : ℝ) : EuclideanSpace ℝ (Fin 2) := coordinate.symm (ε * (3 / 2))

theorem isSmoothKernel_testWave (t : ℕ) : IsSmoothKernel (testWave t) :=
  isSmoothKernel_iff_contDiff.2 (contDiff_wave _ _)

/-- The exponential at two points. -/
theorem testWave_apply (t : ℕ) (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (α : Fin 2 → Fin 24) :
    testWave t x α =
      ((∏ i, chiralPart (α i)) * exp (t * (coordinate (x 0) - coordinate (x 1) - 3))).re := by
  rw [testWave, wave, chiralForm_apply, combination_apply, Fin.sum_univ_two, ← exp_add]
  refine congrArg (fun z => (_ * exp z).re) ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem fieldProduct_testWave (t : ℕ) :
    fieldProduct (farPoint 1) (farPoint (-1)) 2 (testWave t) = 1 + Real.exp (-(6 * t)) := by
  refine (observableMul_pointValue (fun _ => rfl) _ _ _ _ (isSmoothKernel_testWave t)).trans ?_
  rw [testWave_apply, testWave_apply]
  have h : (exp ((t : ℂ) * (-(3 / 2) - 3 / 2 - 3))).re = Real.exp (-(6 * t)) := by
    rw [← exp_ofReal_re]
    push_cast
    ring_nf
  simp [chiralPart, farPoint, h, show degree 8 = 0 from rfl]

/-- On the unit disc the exponentials tend to zero with all derivatives. -/
theorem tendstoUniformlyOn_testWave (i : ℕ) {L : Set (Fin 2 → EuclideanSpace ℝ (Fin 2))}
    (hL : L ⊆ univ.pi fun _ => ball 0 1) :
    TendstoUniformlyOn (fun t x => iteratedFDeriv ℝ i (testWave t) x) 0 atTop L := by
  set K := ‖combination ![1, -1]‖
  have hK : ∀ t : ℕ, ‖combination ![(t : ℂ), -t]‖ = t * K := fun t => by
    rw [← Real.norm_natCast, ← norm_smul]
    congr 1
    ext x
    simp [combination_apply]
  have hlim : Tendsto (fun t : ℕ => ‖chiralForm 2‖ * K ^ i * ((t : ℝ) ^ i * Real.exp (-t)))
      atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i).comp
      tendsto_natCast_atTop_atTop).const_mul (‖chiralForm 2‖ * K ^ i)
  refine tendstoUniformlyOn_iff.2 fun ε hε => (hlim.eventually (gt_mem_nhds hε)).mono
    fun t ht x hx => ?_
  rw [Pi.zero_apply, dist_zero_left]
  refine (norm_iteratedFDeriv_wave_le _ _ i x).trans_lt (lt_of_le_of_lt ?_ ht)
  have hb : ‖exp (-3 * t) * exp (combination ![(t : ℂ), -t] x)‖ ≤ Real.exp (-t) := by
    have h : ∀ j, |(coordinate (x j)).re| < 1 := fun j =>
      (abs_re_le_norm _).trans_lt (by simpa using hL hx j trivial)
    rw [← exp_add, norm_exp, Real.exp_le_exp, combination_apply]
    have h0 := (abs_lt.1 (h 0)).2
    have h1 := (abs_lt.1 (h 1)).1
    simp
    nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]
  rw [hK, mul_pow]
  calc _ ≤ ‖chiralForm 2‖ * Real.exp (-t) * (t ^ i * K ^ i) := by gcongr
    _ = _ := by ring

/-- A closed observable on an open disc with the product of the two ghosts and the chiral field as
its first coefficient. -/
theorem exists_closed_ghostProduct {r : ℝ} {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball 0 r)
    (hy : y ∈ ball 0 r) : ∃ O : Jet gaugedTranslations.bundle,
      IsClassicalObservable (ball 0 r) 2 O ∧ gaugedTranslations.ceDifferential O = 0 ∧
        O 4 = ghostProduct x y 4 := by
  have hc : ∀ c : Fin 24, linearTable c = [] → ∀ (x : EuclideanSpace ℝ (Fin 2))
      (u : EuclideanSpace ℝ (Fin 2) → Fin 24 → ℝ),
      (gaugedTranslations.bracket 1).toFieldOp u x c = 0 := fun c hc x u => by
    show ((linearTable c).map _).sum = 0
    rw [hc, List.map_nil, List.sum_nil]
  have h8 := gaugedTranslations.observableMul_pointValue_eq_zero hx (c := (8 : Fin 24))
    (fun u _ => hc 8 rfl x u) (pointValue_mem hy 8 rfl) (i := 1)
    (fun j hj => pointValue_of_ne _ _ hj.ne)
    fun j hj => gaugedTranslations.ceDifferential_pointValue y (fun u _ => hc 8 rfl y u) hj
  have h0 := gaugedTranslations.observableMul_pointValue_eq_zero hx (c := (0 : Fin 24))
    (fun u _ => hc 0 rfl x u) (fieldProduct_mem hx hy) h8.1 h8.2
  have h4 := gaugedTranslations.observableMul_pointValue_eq_zero hx (c := (4 : Fin 24))
    (fun u _ => hc 4 rfl x u) (observableMul_mem (pointValue_mem hx 0 rfl) (fieldProduct_mem hx hy))
    h0.1 h0.2
  obtain ⟨O, hO, -, hO4, hdO⟩ := exists_closed_observable (U := ⟨ball 0 r, isOpen_ball⟩)
    (convex_ball 0 r) hx ((ghostProduct_mem hx hy).coeff 4)
    ((gaugedTranslations.ceDifferential_leading (ghostProduct_mem hx hy) h4.1).symm.trans
      (h4.2 4 (by omega)))
  exact ⟨O, hO, hdO, hO4⟩

/-- **The observables of the gauged translations are not locally constant on balls.** -/
theorem not_isLocallyConstantOnBalls {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin 2))}
    {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet gaugedTranslations.bundle}
    (hF : gaugedTranslations.IsObservablesAlgebra F e) : ¬F.IsLocallyConstantOnBalls := by
  intro hloc
  have hx : ∀ ε : ℝ, |ε| = 1 → farPoint ε ∈ ball 0 2 := fun ε hε => by
    rw [mem_ball_zero_iff, farPoint, LinearIsometryEquiv.norm_map, norm_mul, norm_real,
      Real.norm_eq_abs, hε]
    norm_num
  obtain ⟨O, hO, hdO, hO4⟩ := exists_closed_ghostProduct (hx 1 (by simp)) (hx (-1) (by simp))
  obtain ⟨O', P, hO', hP, hOP⟩ := exists_eq_add_ceDifferential hF hloc one_pos two_pos
    (ball_subset_ball one_le_two) (q := 1) (p := 2) rfl hO hdO
  have h1 : ∀ t, ghostDerivative 0 (ghostDerivative 1 O) 2 (testWave t) =
      1 + Real.exp (-(6 * t)) := fun t => by
    rw [← fieldProduct_testWave, ← ghostDerivative_ghostProduct]
    have hG := ghostProduct_mem (hx 1 (by simp)) (hx (-1) (by simp))
    exact congrFun (ghostDerivative_congr (ghostDerivative_mem hO 1) (ghostDerivative_mem hG 1) 0
      (ghostDerivative_congr hO hG 1 hO4)) _
  have h2 : ∀ t, ghostDerivative 0 (ghostDerivative 1 O') 2 (testWave t) =
      1 + Real.exp (-(6 * t)) := fun t => by
    have hd := ghostDerivative_ceDifferential_wave hP (exp (-3 * t)) (a := ![(t : ℂ), -t]) (by simp)
    have hs : ghostDerivative 0 (ghostDerivative 1 O) = _ := (congrArg (ghostDerivative 0)
      ((congrArg (ghostDerivative 1) hOP).trans (map_add _ _ _))).trans (map_add _ _ _)
    exact ((congrFun (congrFun hs 2) _).trans (add_eq_left.2 hd)).symm.trans (h1 t)
  have hD := ghostDerivative_mem (ghostDerivative_mem hO' 1) 0
  have hlim := tendsto_apply (hD.isDistribution 2) isOpen_ball (hD.hasCompactSupportIn 2)
    isSmoothKernel_testWave fun L hL _ i => tendstoUniformlyOn_testWave i hL
  refine absurd (ge_of_tendsto' hlim fun t => ?_) (not_le.2 one_pos)
  rw [h2]
  exact le_add_of_nonneg_right (Real.exp_nonneg _)

end RefinedNotions.LocalConstancy
