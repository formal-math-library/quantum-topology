/-
Curves on the standard closed surface of genus two.
-/
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Surface.Curve
import Canon.Knot.Ambient

/-!
# Curves on the standard surface of genus two

The standard closed surface of genus two, `z² = (1 - x² - y²) E₀ E₁` with
`Eᵢ = (x ± 1/2)² + y² - 1/36`, is the double of the unit disc with two round holes.  This file
studies four simple closed curves on it: the boundary circles of the two holes
(`Surface.holeLoop 2 i`), the outer seam, which is the unit circle of the plane `z = 0`
(`Surface.GenusTwo.outerLoop`), and the section by the plane `x = 0`, which separates the two
handles (`Surface.GenusTwo.sepLoop`).

## Main results

* `Surface.GenusTwo.not_ambientIsotopic_of_comp`: a map to the circle that is essential along one
  loop and inessential along another shows that the two loops are not ambient isotopic.
* `Surface.GenusTwo.not_isContractibleCurve_range_outerLoop`,
  `Surface.GenusTwo.not_isContractibleCurve_range_holeLoop`: the outer seam and the boundary
  circles of the holes are essential.
* `Surface.GenusTwo.not_nullhomotopic_sepLoop`: the section `x = 0` is essential, although every
  map from the surface to the circle is inessential along it.
* `Surface.GenusTwo.not_isPreconnected_compl_range_sepLoop`: the section `x = 0` separates the
  surface.
* `Surface.GenusTwo.not_ambientIsotopic_range_holeLoop`,
  `Surface.GenusTwo.not_ambientIsotopic_range_outerLoop_holeLoop`,
  `Surface.GenusTwo.not_ambientIsotopic_range_holeLoop_sepLoop`: the curves are pairwise not
  ambient isotopic.
* `Surface.GenusTwo.reflect`: the reflection `(x, y, z) ↦ (-x, y, z)`, which exchanges the
  boundary circles of the two holes.

This file contains lemmas only; the definitions are auxiliary constructions for them.
-/

open Topology Set

noncomputable section

namespace Surface.GenusTwo

/-! ### Two general facts on loops -/

section General

variable {X : Type*} [TopologicalSpace X]

/-- A map homotopic to a null-homotopic map is null-homotopic. -/
theorem nullhomotopic_of_homotopic {Y : Type*} [TopologicalSpace Y] {f f' : C(Y, X)}
    (h : f.Homotopic f') (hf' : f'.Nullhomotopic) : f.Nullhomotopic := by
  obtain ⟨y, hy⟩ := hf'
  exact ⟨y, h.trans hy⟩

/-- **A criterion against isotopy.**  Let `γ` be a loop and `δ` an embedded loop of a space, and
let `r` be a map from the space to the circle such that `r ∘ γ` is not null-homotopic and `r ∘ δ`
is null-homotopic.  Then the image of `γ` is not ambient isotopic to the image of `δ`. -/
theorem not_ambientIsotopic_of_comp (γ δ : C(Circle, X)) (hδ : IsEmbedding δ) (r : C(X, Circle))
    (hγ : ¬ (r.comp γ).Nullhomotopic) (hδr : (r.comp δ).Nullhomotopic) :
    ¬ Knot.AmbientIsotopic (range γ) (range δ) := by
  intro h
  obtain ⟨γ', hγ', hh⟩ :=
    (IsotopicB.of_ambientIsotopic h).exists_homotopic γ fun z => mem_range_self z
  -- the loop `γ'` runs in the image of `δ`, so it factors through `δ`
  let φ : C(Circle, Circle) :=
    ⟨fun z => hδ.toHomeomorph.symm ⟨γ' z, hγ' z⟩,
      hδ.toHomeomorph.symm.continuous.comp (γ'.continuous.subtype_mk _)⟩
  have hφ : γ' = δ.comp φ := by
    ext z
    have : ((hδ.toHomeomorph (hδ.toHomeomorph.symm ⟨γ' z, hγ' z⟩) : range δ) : X) = γ' z := by
      rw [Homeomorph.apply_symm_apply]
    exact this.symm
  refine hγ (nullhomotopic_of_homotopic (f' := r.comp γ') ?_ ?_)
  · exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl r) hh
  · rw [hφ, ← ContinuousMap.comp_assoc]
    exact hδr.comp_left φ

end General

section Direction

variable {Y : Type*} [TopologicalSpace Y]

/-- The direction `w / ‖w‖` of a nowhere vanishing complex function, as a map to the circle. -/
def dirMap (w : C(Y, ℂ)) (hw : ∀ y, w y ≠ 0) : C(Y, Circle) :=
  Circle.ofNonzero.comp ⟨fun y => ⟨w y, hw y⟩, w.continuous.subtype_mk _⟩

/-- The value of the direction map, as a complex number. -/
theorem coe_dirMap (w : C(Y, ℂ)) (hw : ∀ y, w y ≠ 0) (y : Y) :
    (dirMap w hw y : ℂ) = w y / ‖w y‖ := rfl

/-- The directions of the two ends of a family of nowhere vanishing functions are homotopic. -/
theorem dirMap_homotopic_of_family (W : C(unitInterval × Y, ℂ)) (hW : ∀ p, W p ≠ 0) :
    (dirMap (W.comp ⟨fun y => (0, y), by fun_prop⟩) fun y => hW _).Homotopic
      (dirMap (W.comp ⟨fun y => (1, y), by fun_prop⟩) fun y => hW _) :=
  ⟨{ toFun := dirMap W hW
     continuous_toFun := (dirMap W hW).continuous
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl }⟩

/-- If the segment between the values of two nowhere vanishing functions never meets the
origin, their directions are homotopic. -/
theorem dirMap_homotopic (w₀ w₁ : C(Y, ℂ)) (h₀ : ∀ y, w₀ y ≠ 0) (h₁ : ∀ y, w₁ y ≠ 0)
    (hseg : ∀ (t : unitInterval) (y : Y), (1 - (t : ℝ)) • w₀ y + (t : ℝ) • w₁ y ≠ 0) :
    (dirMap w₀ h₀).Homotopic (dirMap w₁ h₁) := by
  let W : C(unitInterval × Y, ℂ) :=
    ⟨fun p => (1 - (p.1 : ℝ)) • w₀ p.2 + (p.1 : ℝ) • w₁ p.2, by fun_prop⟩
  have hW : ∀ p, W p ≠ 0 := fun p => hseg p.1 p.2
  have key := dirMap_homotopic_of_family W hW
  have e₀ : dirMap (W.comp ⟨fun y => (0, y), by fun_prop⟩) (fun y => hW _) = dirMap w₀ h₀ := by
    ext y
    simp [coe_dirMap, W]
  have e₁ : dirMap (W.comp ⟨fun y => (1, y), by fun_prop⟩) (fun y => hW _) = dirMap w₁ h₁ := by
    ext y
    simp [coe_dirMap, W]
  rwa [e₀, e₁] at key

/-- The direction of a constant function is a constant map. -/
theorem dirMap_const_nullhomotopic (c : ℂ) (hc : c ≠ 0) :
    (dirMap (ContinuousMap.const Y c) fun _ => hc).Nullhomotopic :=
  ⟨Circle.ofNonzero ⟨c, hc⟩, ContinuousMap.Homotopic.refl _⟩

/-- The direction of the inclusion of the circle into the plane is the identity. -/
theorem dirMap_coe :
    dirMap (⟨fun z : Circle => (z : ℂ), by fun_prop⟩ : C(Circle, ℂ)) (fun z => z.coe_ne_zero) =
      ContinuousMap.id Circle := by
  ext z
  show (z : ℂ) / ‖(z : ℂ)‖ = z
  rw [Circle.norm_coe]
  simp

end Direction

section Loops

/-- The centre of the left hole of the surface of genus two is `(-1/2, 0)`. -/
theorem holeCentre_zero : holeCentre 2 0 = -1 / 2 := by
  simp [holeCentre]; norm_num

/-- The centre of the right hole of the surface of genus two is `(1/2, 0)`. -/
theorem holeCentre_one : holeCentre 2 1 = 1 / 2 := by
  simp [holeCentre]; norm_num

/-- The holes of the surface of genus two have radius `1/6`. -/
theorem holeRadius_two : holeRadius 2 = 1 / 6 := by
  simp [holeRadius]; norm_num

/-- The equation of the standard surface of genus two. -/
theorem mem_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ standard 2 ↔ q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) *
      (((q 0 + 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36) * ((q 0 - 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36)) := by
  rw [mem_standard_iff, Fin.prod_univ_two, holeCentre_zero, holeCentre_one, holeRadius_two]
  constructor <;> intro h <;> rw [h] <;> ring

/-- The point `(Re z, Im z, 0)` of the outer seam of the standard surface of genus two. -/
def outerParam (z : Circle) : EuclideanSpace ℝ (Fin 3) := !₂[(z : ℂ).re, (z : ℂ).im, 0]

/-- The coordinates of a point of the unit circle. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  nlinarith [h]

/-- The unit circle of the plane `z = 0` lies on the surface. -/
theorem outerParam_mem (z : Circle) : outerParam z ∈ standard 2 := by
  rw [mem_iff]
  have hz := re_sq_add_im_sq z
  show (0 : ℝ) ^ 2 = (1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) * _
  have : 1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 = 0 := by linarith
  rw [this]
  ring

/-- A point of `ℝ³` with continuous coordinates depends continuously on the parameter. -/
theorem continuous_vec3 {Y : Type*} [TopologicalSpace Y] {a b c : Y → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) :
    Continuous fun y => (!₂[a y, b y, c y] : EuclideanSpace ℝ (Fin 3)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  fin_cases k
  · simpa using ha
  · simpa using hb
  · simpa using hc

/-- The outer seam of the standard surface of genus two, the unit circle of the plane `z = 0`,
parametrised by the unit circle. -/
def outerLoop : C(Circle, standard 2) :=
  ⟨fun z => ⟨outerParam z, outerParam_mem z⟩,
    (continuous_vec3 (by fun_prop) (by fun_prop) continuous_const).subtype_mk _⟩

/-- The parametrisation of the outer seam is injective. -/
theorem outerLoop_injective : Function.Injective outerLoop := by
  intro z w h
  have h' : outerParam z = outerParam w := congrArg Subtype.val h
  have h0 : (z : ℂ).re = (w : ℂ).re :=
    congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) h') 0
  have h1 : (z : ℂ).im = (w : ℂ).im :=
    congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) h') 1
  exact Circle.ext (Complex.ext h0 h1)

/-- The outer seam is an embedded circle. -/
theorem isEmbedding_outerLoop : IsEmbedding outerLoop :=
  (outerLoop.continuous.isClosedEmbedding outerLoop_injective).isEmbedding

/-- The point `(0, Re z, Im z ((Re z)² + 2/9))` of the section of the standard surface of genus
two by the plane `x = 0`. -/
def sepParam (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, (z : ℂ).re, (z : ℂ).im * ((z : ℂ).re ^ 2 + 2 / 9)]

/-- The parametrised section by the plane `x = 0` lies on the surface. -/
theorem sepParam_mem (z : Circle) : sepParam z ∈ standard 2 := by
  rw [mem_iff]
  have hz := re_sq_add_im_sq z
  show ((z : ℂ).im * ((z : ℂ).re ^ 2 + 2 / 9)) ^ 2 = (1 - (0 : ℝ) ^ 2 - (z : ℂ).re ^ 2) *
    ((((0 : ℝ) + 1 / 2) ^ 2 + (z : ℂ).re ^ 2 - 1 / 36) *
      (((0 : ℝ) - 1 / 2) ^ 2 + (z : ℂ).re ^ 2 - 1 / 36))
  have : (z : ℂ).im ^ 2 = 1 - (z : ℂ).re ^ 2 := by linarith
  rw [mul_pow, this]
  ring

/-- The section of the standard surface of genus two by the plane `x = 0`, which separates its
two handles, parametrised by the unit circle. -/
def sepLoop : C(Circle, standard 2) :=
  ⟨fun z => ⟨sepParam z, sepParam_mem z⟩,
    (continuous_vec3 continuous_const (by fun_prop) (by fun_prop)).subtype_mk _⟩

/-- The parametrisation of the section `x = 0` is injective. -/
theorem sepLoop_injective : Function.Injective sepLoop := by
  intro z w h
  have h' : sepParam z = sepParam w := congrArg Subtype.val h
  have h1 : (z : ℂ).re = (w : ℂ).re :=
    congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) h') 1
  have h2 : (z : ℂ).im * ((z : ℂ).re ^ 2 + 2 / 9) = (w : ℂ).im * ((w : ℂ).re ^ 2 + 2 / 9) :=
    congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) h') 2
  rw [h1] at h2
  have hpos : (0 : ℝ) < (w : ℂ).re ^ 2 + 2 / 9 := by positivity
  exact Circle.ext (Complex.ext h1 (mul_right_cancel₀ hpos.ne' h2))

/-- The section `x = 0` is an embedded circle. -/
theorem isEmbedding_sepLoop : IsEmbedding sepLoop :=
  (sepLoop.continuous.isClosedEmbedding sepLoop_injective).isEmbedding

end Loops

section Angles

/-- The position of a point of the surface relative to the centre of a hole, as a continuous
map. -/
def holeVec (i : Fin 2) : C(standard 2, ℂ) := ⟨holeVector 2 i, continuous_holeVector 2 i⟩

/-- The angle around a hole along a map into the surface is the direction of the position
relative to the centre of the hole. -/
theorem holeAngle_comp {Y : Type*} [TopologicalSpace Y] (i : Fin 2) (γ : C(Y, standard 2)) :
    (holeAngle 2 i).comp γ =
      dirMap ((holeVec i).comp γ) fun y => holeVector_ne_zero 2 i (γ y) := rfl

/-- Both holes of the surface of genus two have their centres at distance `1/2` from the
origin. -/
theorem holeCentre_sq (i : Fin 2) : holeCentre 2 i ^ 2 = 1 / 4 := by
  fin_cases i
  · show holeCentre 2 0 ^ 2 = 1 / 4
    rw [holeCentre_zero]; norm_num
  · show holeCentre 2 1 ^ 2 = 1 / 4
    rw [holeCentre_one]; norm_num

/-- The centres of the two holes are at distance `1` from each other. -/
theorem holeCentre_sub_sq {i j : Fin 2} (hij : i ≠ j) :
    (holeCentre 2 j - holeCentre 2 i) ^ 2 = 1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  · show (holeCentre 2 1 - holeCentre 2 0) ^ 2 = 1
    rw [holeCentre_zero, holeCentre_one]; norm_num
  · show (holeCentre 2 0 - holeCentre 2 1) ^ 2 = 1
    rw [holeCentre_zero, holeCentre_one]; norm_num

/-- The angle around either hole is not null-homotopic along the outer seam. -/
theorem not_nullhomotopic_holeAngle_comp_outerLoop (i : Fin 2) :
    ¬ ((holeAngle 2 i).comp outerLoop).Nullhomotopic := by
  intro hn
  have hc := holeCentre_sq i
  have key : ((holeAngle 2 i).comp outerLoop).Homotopic (ContinuousMap.id Circle) := by
    rw [holeAngle_comp, ← dirMap_coe]
    refine dirMap_homotopic _ _ _ _ fun t z h => ?_
    have hz := re_sq_add_im_sq z
    have ht0 := t.2.1
    have ht1 := t.2.2
    have h' : (1 - (t : ℝ)) • holeVector 2 i (outerLoop z) + (t : ℝ) • (z : ℂ) = 0 := h
    have hre : (1 - (t : ℝ)) * ((z : ℂ).re - holeCentre 2 i) + (t : ℝ) * (z : ℂ).re = 0 := by
      simpa [holeVector, outerLoop, outerParam] using congrArg Complex.re h'
    have him : (1 - (t : ℝ)) * (z : ℂ).im + (t : ℝ) * (z : ℂ).im = 0 := by
      simpa [holeVector, outerLoop, outerParam] using congrArg Complex.im h'
    have him' : (z : ℂ).im = 0 := by linarith
    have hre' : (z : ℂ).re = (1 - (t : ℝ)) * holeCentre 2 i := by linarith
    rw [him', hre'] at hz
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) ht0]
  exact Circle.not_nullhomotopic_id (nullhomotopic_of_homotopic key.symm hn)

/-- The angle around a hole is null-homotopic along the boundary circle of the other hole. -/
theorem nullhomotopic_holeAngle_comp_holeLoop {i j : Fin 2} (hij : i ≠ j) :
    ((holeAngle 2 i).comp (holeLoop 2 j)).Nullhomotopic := by
  have hc := holeCentre_sub_sq hij
  have hne : ((holeCentre 2 j - holeCentre 2 i : ℝ) : ℂ) ≠ 0 := by
    intro h
    have : holeCentre 2 j - holeCentre 2 i = 0 := by exact_mod_cast h
    rw [this] at hc
    norm_num at hc
  rw [holeAngle_comp]
  refine nullhomotopic_of_homotopic ?_ (dirMap_const_nullhomotopic _ hne)
  refine dirMap_homotopic _ _ _ _ fun t z h => ?_
  have hz := re_sq_add_im_sq z
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hre : (1 - (t : ℝ)) * (holeCentre 2 j + holeRadius 2 * (z : ℂ).re - holeCentre 2 i) +
      (t : ℝ) * (holeCentre 2 j - holeCentre 2 i) = 0 := by
    simpa [holeVec, holeVector, holeLoop, holeParam] using congrArg Complex.re h
  have him : (1 - (t : ℝ)) * (holeRadius 2 * (z : ℂ).im) = 0 := by
    simpa [holeVec, holeVector, holeLoop, holeParam] using congrArg Complex.im h
  rw [holeRadius_two] at hre him
  have hd : holeCentre 2 j - holeCentre 2 i = -((1 - (t : ℝ)) * (1 / 6 * (z : ℂ).re)) := by
    linarith
  rw [hd] at hc
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) ht0, sq_nonneg ((z : ℂ).im),
    sq_nonneg ((1 - (t : ℝ)) * (z : ℂ).re), sq_nonneg (z : ℂ).re]

/-- The angle around either hole is null-homotopic along the section `x = 0`. -/
theorem nullhomotopic_holeAngle_comp_sepLoop (i : Fin 2) :
    ((holeAngle 2 i).comp sepLoop).Nullhomotopic := by
  have hc := holeCentre_sq i
  have hne : ((-holeCentre 2 i : ℝ) : ℂ) ≠ 0 := by
    intro h
    have : -holeCentre 2 i = 0 := by exact_mod_cast h
    have h0 : holeCentre 2 i = 0 := by linarith
    rw [h0] at hc
    norm_num at hc
  rw [holeAngle_comp]
  refine nullhomotopic_of_homotopic ?_ (dirMap_const_nullhomotopic _ hne)
  refine dirMap_homotopic _ _ _ _ fun t z h => ?_
  have hre : (1 - (t : ℝ)) * (0 - holeCentre 2 i) + (t : ℝ) * (-holeCentre 2 i) = 0 := by
    simpa [holeVec, holeVector, sepLoop, sepParam] using congrArg Complex.re h
  have h0 : holeCentre 2 i = 0 := by linarith
  rw [h0] at hc
  norm_num at hc

end Angles

section Separating

/-- The argument of a nonzero complex number is a logarithm of its direction. -/
theorem exp_arg {w : ℂ} (hw : w ≠ 0) : Circle.exp (Complex.arg w) = Circle.ofNonzero ⟨w, hw⟩ := by
  apply Circle.ext
  show (Circle.exp (Complex.arg w) : ℂ) = w / ‖w‖
  rw [Circle.coe_exp, eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hw), mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- A number with positive imaginary part has positive argument. -/
theorem arg_pos_of_im_pos {w : ℂ} (h : 0 < w.im) : 0 < Complex.arg w := by
  rcases (Complex.arg_nonneg_iff.2 h.le).lt_or_eq with h' | h'
  · exact h'
  · exact absurd (Complex.arg_eq_zero_iff.1 h'.symm).2 h.ne'

/-- A convex combination of two numbers of the same strict sign is not zero. -/
theorem combo_ne_zero {a b : ℝ} (t : unitInterval) (h : 0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0) :
    (1 - (t : ℝ)) * a + (t : ℝ) * b ≠ 0 := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have : 0 < (1 - (t : ℝ)) * a + (t : ℝ) * b := by
      rcases ht0.lt_or_eq with h0 | h0
      · nlinarith [mul_nonneg (sub_nonneg.2 ht1) ha.le, mul_pos h0 hb]
      · rw [← h0]; simpa using ha
    exact this.ne'
  · have : (1 - (t : ℝ)) * a + (t : ℝ) * b < 0 := by
      rcases ht0.lt_or_eq with h0 | h0
      · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (neg_pos.2 ha).le, mul_pos h0 (neg_pos.2 hb)]
      · rw [← h0]; simpa using ha
    exact this.ne

/-- The position of a point of the surface, folded onto the half `x ≤ 0`, relative to the centre
of the left hole. -/
def foldVec : C(standard 2, ℂ) :=
  ⟨fun q => ⟨1 / 2 - |(q : EuclideanSpace ℝ (Fin 3)) 0|, (q : EuclideanSpace ℝ (Fin 3)) 1⟩, by
    have h0 : Continuous fun q : standard 2 => 1 / 2 - |(q : EuclideanSpace ℝ (Fin 3)) 0| := by
      fun_prop
    have h1 : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)⟩

/-- The folded position of a point of the surface is not zero: no point of the surface lies
over the centre of a hole. -/
theorem foldVec_ne_zero (q : standard 2) : foldVec q ≠ 0 := by
  intro h
  have hre : 1 / 2 - |(q : EuclideanSpace ℝ (Fin 3)) 0| = 0 := congrArg Complex.re h
  have him : (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 := congrArg Complex.im h
  rcases abs_cases ((q : EuclideanSpace ℝ (Fin 3)) 0) with ⟨ha, -⟩ | ⟨ha, -⟩
  · exact standard_ne_holeCentre (1 : Fin 2) q.2 ⟨by rw [holeCentre_one]; linarith, him⟩
  · exact standard_ne_holeCentre (0 : Fin 2) q.2 ⟨by rw [holeCentre_zero]; linarith, him⟩

/-- A function of a point of the surface whose real part is positive near the outer seam and
negative near the boundary circles of the holes, and whose imaginary part is the height. -/
def heightVec : C(standard 2, ℂ) :=
  ⟨fun q => ⟨((|(q : EuclideanSpace ℝ (Fin 3)) 0| - 1 / 2) ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 - 1 / 36) -
      (1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 - (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2),
      (q : EuclideanSpace ℝ (Fin 3)) 2⟩, by
    have h0 : Continuous fun q : standard 2 =>
        ((|(q : EuclideanSpace ℝ (Fin 3)) 0| - 1 / 2) ^ 2 +
          (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 - 1 / 36) -
        (1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 - (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) := by
      fun_prop
    have h1 : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)⟩

/-- On the surface, where the height vanishes the point lies on the outer seam or on the
boundary circle of a hole, and never on both. -/
theorem seam_cases {x y z : ℝ} (h : z ^ 2 = (1 - x ^ 2 - y ^ 2) *
    (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36))) (hz : z = 0) :
    (1 - x ^ 2 - y ^ 2 = 0 ∧ 0 < (|x| - 1 / 2) ^ 2 + y ^ 2 - 1 / 36) ∨
      ((|x| - 1 / 2) ^ 2 + y ^ 2 - 1 / 36 = 0 ∧ 0 < 1 - x ^ 2 - y ^ 2) := by
  rw [hz] at h
  have hprod : (1 - x ^ 2 - y ^ 2) * (((|x| - 1 / 2) ^ 2 + y ^ 2 - 1 / 36) *
      ((|x| + 1 / 2) ^ 2 + y ^ 2 - 1 / 36)) = 0 := by
    rcases abs_cases x with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] <;> nlinarith [h]
  have hpos : 0 < (|x| + 1 / 2) ^ 2 + y ^ 2 - 1 / 36 := by nlinarith [abs_nonneg x, sq_nonneg y]
  have habs : |x| ^ 2 = x ^ 2 := sq_abs x
  rcases mul_eq_zero.1 hprod with h1 | h1
  · refine Or.inl ⟨h1, ?_⟩
    by_contra hcon
    nlinarith [abs_nonneg x, sq_nonneg y, sq_nonneg (|x| - 2 / 3)]
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · refine Or.inr ⟨h2, ?_⟩
      nlinarith [abs_nonneg x, sq_nonneg y, sq_nonneg (|x| - 2 / 3)]
    · exact absurd h2 hpos.ne'

/-- The height function does not vanish on the surface. -/
theorem heightVec_ne_zero (q : standard 2) : heightVec q ≠ 0 := by
  intro h
  have hre : ((|(q : EuclideanSpace ℝ (Fin 3)) 0| - 1 / 2) ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 - 1 / 36) -
      (1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 - (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) = 0 :=
    congrArg Complex.re h
  have him : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 := congrArg Complex.im h
  rcases seam_cases ((mem_iff _).1 q.2) him with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-- No point of the surface has both its folded position and its height function on the
positive real axis. -/
theorem not_foldVec_heightVec_pos (q : standard 2) :
    ¬ ((foldVec q).im = 0 ∧ 0 < (foldVec q).re ∧ (heightVec q).im = 0 ∧ 0 < (heightVec q).re) := by
  rintro ⟨h1, h2, h3, h4⟩
  have h1' : (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 := h1
  have h2' : 0 < 1 / 2 - |(q : EuclideanSpace ℝ (Fin 3)) 0| := h2
  have h3' : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 := h3
  have h4' : 0 < ((|(q : EuclideanSpace ℝ (Fin 3)) 0| - 1 / 2) ^ 2 +
        (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 - 1 / 36) -
      (1 - (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 - (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) := h4
  have habs : |(q : EuclideanSpace ℝ (Fin 3)) 0| ^ 2 = (q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 :=
    sq_abs _
  rcases seam_cases ((mem_iff _).1 q.2) h3' with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · rw [h1'] at h5
    nlinarith [abs_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 0)]
  · linarith

/-- A nonzero complex number whose direction is `1` lies on the positive real axis. -/
theorem pos_of_ofNonzero_eq_one {w : ℂ} (hw : w ≠ 0) (h : Circle.ofNonzero ⟨w, hw⟩ = 1) :
    w.im = 0 ∧ 0 < w.re := by
  have h' : w / ‖w‖ = 1 := congrArg (fun z : Circle => (z : ℂ)) h
  have hn : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw
  have hw' : w = ‖w‖ := by
    rw [div_eq_one_iff_eq (by exact_mod_cast hn.ne')] at h'
    exact h'
  constructor
  · rw [hw']; simp
  · rw [hw']; simpa using hn

end Separating

section SeparatingLoop

/-- A real function on the circle whose exponential is constant is constant. -/
theorem eq_of_exp_eq {f : Circle → ℝ} (hf : Continuous f)
    (h : ∀ z, Circle.exp (f z) = Circle.exp (f 1)) (z : Circle) : f z = f 1 := by
  have key := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := f) (g₂ := fun _ => f 1) hf
    continuous_const (funext fun z => h z) 1 rfl
  exact congrFun key z

/-- The folded position along the section `x = 0`. -/
theorem foldVec_sepLoop (z : Circle) : foldVec (sepLoop z) = ⟨1 / 2, (z : ℂ).re⟩ := by
  apply Complex.ext
  · show 1 / 2 - |(0 : ℝ)| = 1 / 2
    simp
  · rfl

/-- The height function along the section `x = 0`. -/
theorem heightVec_sepLoop (z : Circle) :
    heightVec (sepLoop z) =
      ⟨2 * (z : ℂ).re ^ 2 - 7 / 9, (z : ℂ).im * ((z : ℂ).re ^ 2 + 2 / 9)⟩ := by
  apply Complex.ext
  · show ((|(0 : ℝ)| - 1 / 2) ^ 2 + (z : ℂ).re ^ 2 - 1 / 36) -
      (1 - (0 : ℝ) ^ 2 - (z : ℂ).re ^ 2) = 2 * (z : ℂ).re ^ 2 - 7 / 9
    rw [abs_zero]
    ring
  · rfl

/-- Along the section `x = 0` the height function avoids the non-positive real axis. -/
theorem heightVec_sepLoop_mem_slitPlane (z : Circle) :
    heightVec (sepLoop z) ∈ Complex.slitPlane := by
  rw [heightVec_sepLoop, Complex.mem_slitPlane_iff]
  have hz := re_sq_add_im_sq z
  by_cases him : (z : ℂ).im = 0
  · left
    show 0 < 2 * (z : ℂ).re ^ 2 - 7 / 9
    rw [him] at hz
    nlinarith
  · right
    show (z : ℂ).im * ((z : ℂ).re ^ 2 + 2 / 9) ≠ 0
    exact mul_ne_zero him (by positivity)

/-- **The section `x = 0` of the standard surface of genus two is not null-homotopic.**  The
surface, folded onto its left half, maps to the torus by the angle around the left hole and by
the direction of the height function, and this map misses the point `(1, 1)`.  Lifted to the
plane, a null-homotopy of the section would contract, in the complement of the origin, a loop
that goes once around the origin. -/
theorem not_nullhomotopic_sepLoop : ¬ sepLoop.Nullhomotopic := by
  rintro ⟨c, ⟨H⟩⟩
  -- the two coordinates of the map to the torus, along the homotopy
  let A : C(standard 2, Circle) := dirMap foldVec foldVec_ne_zero
  let B : C(standard 2, Circle) := dirMap heightVec heightVec_ne_zero
  let KA : C(unitInterval × Circle, Circle) := A.comp H.toContinuousMap
  let KB : C(unitInterval × Circle, Circle) := B.comp H.toContinuousMap
  -- their logarithms at the start
  have ha₀ : Continuous fun z : Circle => Complex.arg (foldVec (sepLoop z)) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    refine (Complex.continuousAt_arg ?_).comp
      (foldVec.continuous.comp sepLoop.continuous).continuousAt
    rw [foldVec_sepLoop, Complex.mem_slitPlane_iff]
    left
    show (0 : ℝ) < 1 / 2
    norm_num
  have hb₀ : Continuous fun z : Circle => Complex.arg (heightVec (sepLoop z)) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    refine (Complex.continuousAt_arg ?_).comp
      (heightVec.continuous.comp sepLoop.continuous).continuousAt
    exact heightVec_sepLoop_mem_slitPlane z
  let a₀ : C(Circle, ℝ) := ⟨_, ha₀⟩
  let b₀ : C(Circle, ℝ) := ⟨_, hb₀⟩
  have KA0 : ∀ z, KA (0, z) = Circle.exp (a₀ z) := by
    intro z
    show A (H (0, z)) = Circle.exp (Complex.arg (foldVec (sepLoop z)))
    rw [H.apply_zero, exp_arg (foldVec_ne_zero _)]
    rfl
  have KB0 : ∀ z, KB (0, z) = Circle.exp (b₀ z) := by
    intro z
    show B (H (0, z)) = Circle.exp (Complex.arg (heightVec (sepLoop z)))
    rw [H.apply_zero, exp_arg (heightVec_ne_zero _)]
    rfl
  let LA := Circle.isCoveringMap_exp.liftHomotopy KA a₀ KA0
  let LB := Circle.isCoveringMap_exp.liftHomotopy KB b₀ KB0
  have hLA : ∀ p, Circle.exp (LA p) = KA p := fun p =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts KA a₀ KA0) p
  have hLB : ∀ p, Circle.exp (LB p) = KB p := fun p =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts KB b₀ KB0) p
  have hLA0 : ∀ z, LA (0, z) = a₀ z := Circle.isCoveringMap_exp.liftHomotopy_zero KA a₀ KA0
  have hLB0 : ∀ z, LB (0, z) = b₀ z := Circle.isCoveringMap_exp.liftHomotopy_zero KB b₀ KB0
  -- the lifted family misses the origin
  let W : C(unitInterval × Circle, ℂ) :=
    ⟨fun p => (LA p : ℂ) + (LB p : ℂ) * Complex.I, by fun_prop⟩
  have hWre : ∀ p, (W p).re = LA p := fun p => by simp [W]
  have hWim : ∀ p, (W p).im = LB p := fun p => by simp [W]
  have hW : ∀ p, W p ≠ 0 := by
    intro p h
    have h1 : LA p = 0 := by rw [← hWre, h]; rfl
    have h2 : LB p = 0 := by rw [← hWim, h]; rfl
    have hA : A (H p) = 1 := by
      have := hLA p
      rw [h1, Circle.exp_zero] at this
      exact this.symm
    have hB : B (H p) = 1 := by
      have := hLB p
      rw [h2, Circle.exp_zero] at this
      exact this.symm
    obtain ⟨e1, e2⟩ := pos_of_ofNonzero_eq_one (foldVec_ne_zero (H p)) hA
    obtain ⟨e3, e4⟩ := pos_of_ofNonzero_eq_one (heightVec_ne_zero (H p)) hB
    exact not_foldVec_heightVec_pos (H p) ⟨e1, e2, e3, e4⟩
  have key := dirMap_homotopic_of_family W hW
  -- at the end the lifted family is constant
  have hend : (dirMap (W.comp ⟨fun y => (1, y), by fun_prop⟩) fun y => hW _).Nullhomotopic := by
    refine ⟨Circle.ofNonzero ⟨W (1, 1), hW _⟩, ?_⟩
    have hA1 : ∀ z : Circle, LA (1, z) = LA (1, 1) := by
      refine eq_of_exp_eq (f := fun z => LA (1, z)) (by fun_prop) fun z => ?_
      rw [hLA, hLA]
      show A (H (1, z)) = A (H (1, 1))
      rw [H.apply_one, H.apply_one]
      rfl
    have hB1 : ∀ z : Circle, LB (1, z) = LB (1, 1) := by
      refine eq_of_exp_eq (f := fun z => LB (1, z)) (by fun_prop) fun z => ?_
      rw [hLB, hLB]
      show B (H (1, z)) = B (H (1, 1))
      rw [H.apply_one, H.apply_one]
      rfl
    have hconst : dirMap (W.comp ⟨fun y => (1, y), by fun_prop⟩) (fun y => hW _) =
        ContinuousMap.const Circle (Circle.ofNonzero ⟨W (1, 1), hW _⟩) := by
      ext z
      have hWz : W (1, z) = W (1, 1) := by
        apply Complex.ext
        · rw [hWre, hWre, hA1]
        · rw [hWim, hWim, hB1]
      show (W (1, z)) / ‖W (1, z)‖ = (W (1, 1)) / ‖W (1, 1)‖
      rw [hWz]
    rw [hconst]
  -- at the start it is homotopic to the inclusion of the circle
  have hstart : (ContinuousMap.id Circle).Homotopic
      (dirMap (W.comp ⟨fun y => (0, y), by fun_prop⟩) fun y => hW _) := by
    rw [← dirMap_coe]
    refine dirMap_homotopic _ _ _ _ fun t z h => ?_
    have h' : (1 - (t : ℝ)) • (z : ℂ) + (t : ℝ) • W (0, z) = 0 := h
    have hz := re_sq_add_im_sq z
    have hre : (1 - (t : ℝ)) * (z : ℂ).re + (t : ℝ) * Complex.arg (foldVec (sepLoop z)) = 0 := by
      have := congrArg Complex.re h'
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, hWre, hLA0] at this
      exact this
    have him : (1 - (t : ℝ)) * (z : ℂ).im + (t : ℝ) * Complex.arg (heightVec (sepLoop z)) = 0 := by
      have := congrArg Complex.im h'
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im, hWim, hLB0] at this
      exact this
    -- the arguments have the signs of the coordinates of `z`
    rcases lt_trichotomy (z : ℂ).re 0 with hx | hx | hx
    · refine combo_ne_zero t (Or.inr ⟨hx, ?_⟩) hre
      refine Complex.arg_neg_iff.2 ?_
      rw [foldVec_sepLoop]
      exact hx
    · have hv : (z : ℂ).im ≠ 0 := by
        intro hv
        rw [hx, hv] at hz
        norm_num at hz
      have hk : (0 : ℝ) < (z : ℂ).re ^ 2 + 2 / 9 := by positivity
      rcases lt_or_gt_of_ne hv with hv | hv
      · refine combo_ne_zero t (Or.inr ⟨hv, ?_⟩) him
        refine Complex.arg_neg_iff.2 ?_
        rw [heightVec_sepLoop]
        exact mul_neg_of_neg_of_pos hv hk
      · refine combo_ne_zero t (Or.inl ⟨hv, ?_⟩) him
        refine arg_pos_of_im_pos ?_
        rw [heightVec_sepLoop]
        exact mul_pos hv hk
    · refine combo_ne_zero t (Or.inl ⟨hx, ?_⟩) hre
      refine arg_pos_of_im_pos ?_
      rw [foldVec_sepLoop]
      exact hx
  exact Circle.not_nullhomotopic_id
    (nullhomotopic_of_homotopic (hstart.trans key) hend)

end SeparatingLoop

section Curves

/-- The boundary circle of a hole is a simple closed curve. -/
theorem isSimpleClosedCurve_range_holeLoop (i : Fin 2) :
    IsSimpleClosedCurve (range (holeLoop 2 i)) :=
  ⟨holeLoop 2 i, isEmbedding_holeLoop 2 i, rfl⟩

/-- The outer seam is a simple closed curve. -/
theorem isSimpleClosedCurve_range_outerLoop : IsSimpleClosedCurve (range outerLoop) :=
  ⟨outerLoop, isEmbedding_outerLoop, rfl⟩

/-- The section `x = 0` is a simple closed curve. -/
theorem isSimpleClosedCurve_range_sepLoop : IsSimpleClosedCurve (range sepLoop) :=
  ⟨sepLoop, isEmbedding_sepLoop, rfl⟩

/-- The boundary circles of the holes are essential. -/
theorem not_isContractibleCurve_range_holeLoop (i : Fin 2) :
    ¬ IsContractibleCurve (range (holeLoop 2 i)) :=
  not_isContractibleCurve_of_retraction (holeLoop 2 i) (isEmbedding_holeLoop 2 i) (holeAngle 2 i)
    (holeAngle_holeLoop 2 i)

/-- The outer seam is essential. -/
theorem not_isContractibleCurve_range_outerLoop : ¬ IsContractibleCurve (range outerLoop) := by
  intro h
  have hn := ((isContractibleCurve_iff_forall_parametrisation _).1 h).2 outerLoop
    isEmbedding_outerLoop rfl
  exact not_nullhomotopic_holeAngle_comp_outerLoop 0 (hn.comp_right _)

/-- The section `x = 0` is essential. -/
theorem not_isContractibleCurve_range_sepLoop : ¬ IsContractibleCurve (range sepLoop) := fun h =>
  not_nullhomotopic_sepLoop
    (((isContractibleCurve_iff_forall_parametrisation _).1 h).2 sepLoop isEmbedding_sepLoop rfl)

/-- The first coordinate of a point of the boundary circle of a hole. -/
theorem holeLoop_coord_zero (i : Fin 2) (z : Circle) :
    (holeLoop 2 i z : EuclideanSpace ℝ (Fin 3)) 0 = holeCentre 2 i + 1 / 6 * (z : ℂ).re := by
  rw [← holeRadius_two]
  rfl

/-- The second coordinate of a point of the boundary circle of a hole. -/
theorem holeLoop_coord_one (i : Fin 2) (z : Circle) :
    (holeLoop 2 i z : EuclideanSpace ℝ (Fin 3)) 1 = 1 / 6 * (z : ℂ).im := by
  rw [← holeRadius_two]
  rfl

/-- The boundary circles of the two holes are disjoint. -/
theorem disjoint_range_holeLoop {i j : Fin 2} (hij : i ≠ j) :
    Disjoint (range (holeLoop 2 i)) (range (holeLoop 2 j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, h⟩
  have h0 : (holeLoop 2 j w : EuclideanSpace ℝ (Fin 3)) 0 =
      (holeLoop 2 i z : EuclideanSpace ℝ (Fin 3)) 0 := by rw [h]
  rw [holeLoop_coord_zero, holeLoop_coord_zero] at h0
  have hc := holeCentre_sub_sq hij
  have hz := re_sq_add_im_sq z
  have hw := re_sq_add_im_sq w
  have hd : holeCentre 2 j - holeCentre 2 i = 1 / 6 * ((z : ℂ).re - (w : ℂ).re) := by linarith
  rw [hd] at hc
  nlinarith [sq_nonneg ((z : ℂ).re + (w : ℂ).re), sq_nonneg (z : ℂ).im, sq_nonneg (w : ℂ).im]

/-- The outer seam is disjoint from the boundary circles of the holes. -/
theorem disjoint_range_outerLoop_holeLoop (i : Fin 2) :
    Disjoint (range outerLoop) (range (holeLoop 2 i)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, h⟩
  have h0 : (holeLoop 2 i w : EuclideanSpace ℝ (Fin 3)) 0 = (z : ℂ).re := by rw [h]; rfl
  have h1 : (holeLoop 2 i w : EuclideanSpace ℝ (Fin 3)) 1 = (z : ℂ).im := by rw [h]; rfl
  rw [holeLoop_coord_zero] at h0
  rw [holeLoop_coord_one] at h1
  have hc := holeCentre_sq i
  have hz := re_sq_add_im_sq z
  have hw := re_sq_add_im_sq w
  rw [← h0, ← h1] at hz
  nlinarith [sq_nonneg (holeCentre 2 i - (w : ℂ).re), sq_nonneg (w : ℂ).im]

/-- The section `x = 0` is disjoint from the boundary circles of the holes. -/
theorem disjoint_range_sepLoop_holeLoop (i : Fin 2) :
    Disjoint (range sepLoop) (range (holeLoop 2 i)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, h⟩
  have h0 : (holeLoop 2 i w : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by rw [h]; rfl
  rw [holeLoop_coord_zero] at h0
  have hc := holeCentre_sq i
  have hw := re_sq_add_im_sq w
  have hd : holeCentre 2 i = -(1 / 6 * (w : ℂ).re) := by linarith
  rw [hd] at hc
  nlinarith [sq_nonneg (w : ℂ).im]

/-- The angle around a hole is not null-homotopic along the boundary circle of that hole. -/
theorem not_nullhomotopic_holeAngle_comp_holeLoop (i : Fin 2) :
    ¬ ((holeAngle 2 i).comp (holeLoop 2 i)).Nullhomotopic := by
  rw [show (holeAngle 2 i).comp (holeLoop 2 i) = ContinuousMap.id Circle from
    ContinuousMap.ext (holeAngle_holeLoop 2 i)]
  exact Circle.not_nullhomotopic_id

/-- The boundary circles of the two holes are not isotopic. -/
theorem not_ambientIsotopic_range_holeLoop {i j : Fin 2} (hij : i ≠ j) :
    ¬ Knot.AmbientIsotopic (range (holeLoop 2 i)) (range (holeLoop 2 j)) :=
  not_ambientIsotopic_of_comp (holeLoop 2 i) (holeLoop 2 j) (isEmbedding_holeLoop 2 j)
    (holeAngle 2 i) (not_nullhomotopic_holeAngle_comp_holeLoop i)
    (nullhomotopic_holeAngle_comp_holeLoop hij)

/-- The outer seam is not isotopic to the boundary circle of a hole. -/
theorem not_ambientIsotopic_range_outerLoop_holeLoop (j : Fin 2) :
    ¬ Knot.AmbientIsotopic (range outerLoop) (range (holeLoop 2 j)) := by
  obtain ⟨i, hij⟩ : ∃ i : Fin 2, i ≠ j := by
    fin_cases j
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  exact not_ambientIsotopic_of_comp outerLoop (holeLoop 2 j) (isEmbedding_holeLoop 2 j)
    (holeAngle 2 i) (not_nullhomotopic_holeAngle_comp_outerLoop i)
    (nullhomotopic_holeAngle_comp_holeLoop hij)

/-- The boundary circle of a hole is not isotopic to the section `x = 0`. -/
theorem not_ambientIsotopic_range_holeLoop_sepLoop (j : Fin 2) :
    ¬ Knot.AmbientIsotopic (range (holeLoop 2 j)) (range sepLoop) :=
  not_ambientIsotopic_of_comp (holeLoop 2 j) sepLoop isEmbedding_sepLoop (holeAngle 2 j)
    (not_nullhomotopic_holeAngle_comp_holeLoop j) (nullhomotopic_holeAngle_comp_sepLoop j)

end Curves

section Symmetry

/-- The point of the circle with given coordinates. -/
def circleMk (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Circle :=
  ⟨⟨a, b⟩, by
    show (⟨a, b⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply]
    show a * a + b * b = 1 ^ 2
    nlinarith⟩

/-- Two points of `ℝ³` with the same coordinates are equal. -/
theorem vec3_ext {p q : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The image of the loop `sepLoop` is the whole section of the surface by the plane `x = 0`. -/
theorem range_sepLoop :
    range sepLoop = {q : standard 2 | (q : EuclideanSpace ℝ (Fin 3)) 0 = 0} := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro hq
    have hq' : (q : EuclideanSpace ℝ (Fin 3)) 0 = 0 := hq
    have hm := (mem_iff _).1 q.2
    rw [hq'] at hm
    set y := (q : EuclideanSpace ℝ (Fin 3)) 1 with hy
    set z := (q : EuclideanSpace ℝ (Fin 3)) 2 with hz
    have hk : (0 : ℝ) < y ^ 2 + 2 / 9 := by positivity
    have hm' : z ^ 2 = (1 - y ^ 2) * (y ^ 2 + 2 / 9) ^ 2 := by rw [hm]; ring
    have hv : y ^ 2 + (z / (y ^ 2 + 2 / 9)) ^ 2 = 1 := by
      rw [div_pow, hm']
      field_simp
      ring
    refine ⟨circleMk y (z / (y ^ 2 + 2 / 9)) hv, Subtype.ext (vec3_ext ?_ ?_ ?_)⟩
    · exact hq'.symm
    · rfl
    · show z / (y ^ 2 + 2 / 9) * (y ^ 2 + 2 / 9) = z
      field_simp

/-- **The section `x = 0` separates the surface of genus two.** -/
theorem not_isPreconnected_compl_range_sepLoop : ¬ IsPreconnected (range sepLoop)ᶜ := by
  intro h
  have hc : Continuous fun q : standard 2 => (q : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
  have hU : IsOpen {q : standard 2 | (q : EuclideanSpace ℝ (Fin 3)) 0 < 0} :=
    isOpen_lt hc continuous_const
  have hV : IsOpen {q : standard 2 | 0 < (q : EuclideanSpace ℝ (Fin 3)) 0} :=
    isOpen_lt continuous_const hc
  have hsub : (range sepLoop)ᶜ ⊆ {q : standard 2 | (q : EuclideanSpace ℝ (Fin 3)) 0 < 0} ∪
      {q : standard 2 | 0 < (q : EuclideanSpace ℝ (Fin 3)) 0} := by
    intro q hq
    rw [range_sepLoop] at hq
    exact lt_or_gt_of_ne hq
  have hz0 : ((1 : Circle) : ℂ).re = 1 := by simp
  have h0 : (holeLoop 2 0 1 : EuclideanSpace ℝ (Fin 3)) 0 < 0 := by
    rw [holeLoop_coord_zero, holeCentre_zero, hz0]; norm_num
  have h1 : 0 < (holeLoop 2 1 1 : EuclideanSpace ℝ (Fin 3)) 0 := by
    rw [holeLoop_coord_zero, holeCentre_one, hz0]; norm_num
  obtain ⟨q, -, hq1, hq2⟩ := h _ _ hU hV hsub
    ⟨holeLoop 2 0 1, by rw [range_sepLoop]; exact h0.ne, h0⟩
    ⟨holeLoop 2 1 1, by rw [range_sepLoop]; exact h1.ne', h1⟩
  have hq1' : (q : EuclideanSpace ℝ (Fin 3)) 0 < 0 := hq1
  have hq2' : 0 < (q : EuclideanSpace ℝ (Fin 3)) 0 := hq2
  exact lt_asymm hq1' hq2'

/-- The mirror image of a point of the surface in the plane `x = 0` lies on the surface. -/
theorem reflect_mem (q : standard 2) :
    (!₂[-(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1,
      (q : EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) ∈ standard 2 := by
  have hm := (mem_iff _).1 q.2
  rw [mem_iff]
  show (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = (1 - (-(q : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 -
    (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) * (((-(q : EuclideanSpace ℝ (Fin 3)) 0 + 1 / 2) ^ 2 +
      (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 - 1 / 36) *
      ((-(q : EuclideanSpace ℝ (Fin 3)) 0 - 1 / 2) ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 -
        1 / 36))
  rw [hm]
  ring

/-- The reflection `(x, y, z) ↦ (-x, y, z)` of the standard surface of genus two, which exchanges
its two handles. -/
def reflect : standard 2 ≃ₜ standard 2 where
  toFun q := ⟨_, reflect_mem q⟩
  invFun q := ⟨_, reflect_mem q⟩
  left_inv q := Subtype.ext (vec3_ext (neg_neg _) rfl rfl)
  right_inv q := Subtype.ext (vec3_ext (neg_neg _) rfl rfl)
  continuous_toFun := (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).subtype_mk _
  continuous_invFun := (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).subtype_mk _

/-- The reflection carries the boundary circle of the left hole onto that of the right hole. -/
theorem reflect_image_range_holeLoop :
    reflect '' range (holeLoop 2 0) = range (holeLoop 2 1) := by
  have key : ∀ z : Circle, reflect (holeLoop 2 0 z) =
      holeLoop 2 1 (circleMk (-(z : ℂ).re) (z : ℂ).im (by
        have := re_sq_add_im_sq z; nlinarith)) := by
    intro z
    refine Subtype.ext (vec3_ext ?_ ?_ rfl)
    · show -(holeLoop 2 0 z : EuclideanSpace ℝ (Fin 3)) 0 =
        (holeLoop 2 1 _ : EuclideanSpace ℝ (Fin 3)) 0
      rw [holeLoop_coord_zero, holeLoop_coord_zero, holeCentre_zero, holeCentre_one]
      show -(-1 / 2 + 1 / 6 * (z : ℂ).re) = 1 / 2 + 1 / 6 * -(z : ℂ).re
      ring
    · show (holeLoop 2 0 z : EuclideanSpace ℝ (Fin 3)) 1 =
        (holeLoop 2 1 _ : EuclideanSpace ℝ (Fin 3)) 1
      rw [holeLoop_coord_one, holeLoop_coord_one]
      rfl
  ext q
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, (key z).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨_, ⟨circleMk (-(w : ℂ).re) (w : ℂ).im (by
      have := re_sq_add_im_sq w; nlinarith), rfl⟩, ?_⟩
    rw [key]
    congr 1
    apply Circle.ext
    apply Complex.ext
    · show -(-(w : ℂ).re) = (w : ℂ).re
      ring
    · rfl

end Symmetry


end Surface.GenusTwo
