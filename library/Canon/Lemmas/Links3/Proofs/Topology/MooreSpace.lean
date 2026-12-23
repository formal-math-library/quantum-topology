import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Links3.Proofs.SingularHomology.PowerGluing
import Canon.Lemmas.Links3.Proofs.Topology.MooreSpace.Cells
import Canon.Lemmas.SingularHomology.ReducedValues
import Canon.Lemmas.Topology.CWComplex.Sphere
import Canon.Topology.MooreSpace

/-!
# Moore spaces of cyclic groups

A proof of the library takes the Moore space of `ℤ/m` to be the closed disc whose boundary points
with the same `m`-th power are identified. For `m ≥ 1` it is a Moore space `M(ℤ/m, 1)` in the
official sense, for `m = 0`, where the boundary becomes a point, a Moore space `M(ℤ, 2)`.

## Main results

* `Published3.Links.MooreSpace.isMooreSpace`: finite cyclic groups.
* `Published3.Links.MooreSpace.isMooreSpace_zero`: the integers.
-/

noncomputable section

open AlgebraicTopology Canon Canon.LinkHomology CategoryTheory Metric Set Topology unitInterval

namespace Published3.Links.MooreSpace

variable {m : ℕ}

/-- The direction of a complex number other than zero. -/
def direct (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℝ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)])⟩

/-- The direction is continuous. -/
theorem continuous_direct {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ} (hf : Continuous f)
    (h0 : ∀ y, f y ≠ 0) : Continuous fun y => direct (f y) (h0 y) :=
  (hf.div₀ (Complex.continuous_ofReal.comp hf.norm)
    fun y => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 y))).subtype_mk _

/-- A self-map of a set of points is homotopic to the identity if it arises from it by a radial
change. -/
theorem homotopic_id {S : Set (mooreSpace m)} {f : C(S, S)} {a b : I × S → ℝ} (ha : Continuous a)
    (hb : Continuous b) (ha0 : ∀ q, 0 ≤ a q) (ha1 : ∀ q, a q * ‖rep q.2.1‖ ≤ 1)
    (hab : ∀ q, 1 - a q * ‖rep q.2.1‖ = b q * (1 - ‖rep q.2.1‖))
    (hS : ∀ q, point m (a q * rep q.2.1) ∈ S) (h0 : ∀ x, point m (a (0, x) * rep x.1) = f x)
    (h1 : ∀ x, a (1, x) = 1) : f.Homotopic (ContinuousMap.id S) :=
  ⟨⟨⟨fun q => ⟨point m (a q * rep q.2.1), hS q⟩, (continuous_point_mul_rep
    (continuous_subtype_val.comp continuous_snd) ha hb ha0 ha1 hab).subtype_mk _⟩,
      fun x => Subtype.ext (h0 x), fun x => Subtype.ext (by simp [h1, point_rep])⟩⟩

variable (m)

/-- The direction of the points off the centre and the circle. -/
def annulusDirection : C(↥(offCentre m ∩ offCircle m), Circle) :=
  ⟨fun x => direct (rep x.1) (norm_pos_iff.1 x.2.1),
    continuous_direct ((continuous_rep_offCircle m).comp
      (continuous_subtype_val.subtype_mk fun x => x.2.2)) _⟩

/-- Half a point of the circle has radius one half. -/
theorem norm_half_mul (w : Circle) : ‖((1 / 2 : ℝ) : ℂ) * w‖ = 1 / 2 := by
  rw [norm_mul, Circle.norm_coe, Complex.norm_real]
  norm_num

/-- The circle of radius one half in the Moore space. -/
def halfCircle : C(Circle, ↥(offCentre m ∩ offCircle m)) :=
  ⟨fun w => ⟨point m ((1 / 2 : ℝ) * w),
    point_mem_offCentre m (by rw [norm_half_mul]; norm_num) (by rw [norm_half_mul]; norm_num),
    point_mem_offCircle m (by rw [norm_half_mul]; norm_num)⟩,
      ((continuous_point m).comp (by fun_prop)).subtype_mk _⟩

/-- The points off the centre and the circle are equivalent to the circle, by their direction. -/
def annulusEquiv : ContinuousMap.HomotopyEquiv ↥(offCentre m ∩ offCircle m) Circle where
  toFun := annulusDirection m
  invFun := halfCircle m
  left_inv := by
    have hr : ∀ q : I × ↥(offCentre m ∩ offCircle m), 0 < ‖rep q.2.1‖ := fun q => q.2.2.1
    have hr' : ∀ q : I × ↥(offCentre m ∩ offCircle m), ‖rep q.2.1‖ < 1 := fun q => q.2.2.2
    have ha : ∀ q : I × ↥(offCentre m ∩ offCircle m),
        0 ≤ (q.1 : ℝ) + (1 - q.1) / (2 * ‖rep q.2.1‖) := fun q =>
      add_nonneg q.1.2.1 (div_nonneg (sub_nonneg.2 q.1.2.2) (by linarith [hr q]))
    have hmul : ∀ q : I × ↥(offCentre m ∩ offCircle m),
        ((q.1 : ℝ) + (1 - q.1) / (2 * ‖rep q.2.1‖)) * ‖rep q.2.1‖ =
          q.1 * ‖rep q.2.1‖ + (1 - q.1) / 2 := fun q => by
      have := (hr q).ne'
      field_simp
    have hlt : ∀ q : I × ↥(offCentre m ∩ offCircle m),
        0 < (q.1 : ℝ) * ‖rep q.2.1‖ + (1 - q.1) / 2 ∧
          q.1 * ‖rep q.2.1‖ + (1 - q.1) / 2 < 1 := fun q => by
      have h1 := hr q
      have h2 := hr' q
      have h3 := q.1.2.1
      have h4 := q.1.2.2
      constructor <;> nlinarith
    have hn : ∀ q : I × ↥(offCentre m ∩ offCircle m),
        ‖(((q.1 : ℝ) + (1 - q.1) / (2 * ‖rep q.2.1‖) : ℝ) : ℂ) * rep q.2.1‖ =
          q.1 * ‖rep q.2.1‖ + (1 - q.1) / 2 := fun q => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha q), hmul]
    have hc : Continuous fun q : I × ↥(offCentre m ∩ offCircle m) => ‖rep q.2.1‖ :=
      continuous_norm_rep.comp (by fun_prop)
    have hca : Continuous fun q : I × ↥(offCentre m ∩ offCircle m) =>
        (q.1 : ℝ) + (1 - q.1) / (2 * ‖rep q.2.1‖) :=
      (by fun_prop : Continuous fun q : I × ↥(offCentre m ∩ offCircle m) => (q.1 : ℝ)).add
        ((by fun_prop : Continuous fun q : I × ↥(offCentre m ∩ offCircle m) =>
          1 - (q.1 : ℝ)).div₀ (continuous_const.mul hc) fun q => by linarith [hr q])
    refine homotopic_id (a := fun q => (q.1 : ℝ) + (1 - q.1) / (2 * ‖rep q.2.1‖))
      (b := fun q => (1 - ((q.1 : ℝ) + (1 - q.1) / (2 * ‖rep q.2.1‖)) * ‖rep q.2.1‖) /
        (1 - ‖rep q.2.1‖)) hca ((continuous_const.sub (hca.mul hc)).div₀ (continuous_const.sub hc)
          fun q => (sub_pos.2 (hr' q)).ne') ha (fun q => by rw [hmul]; exact (hlt q).2.le)
      (fun q => (div_mul_cancel₀ _ (sub_pos.2 (hr' q)).ne').symm) (fun q => ?_) (fun x => ?_)
      fun x => by simp
    · exact ⟨point_mem_offCentre m ((hn q).trans_le (hlt q).2.le) ((hlt q).1.trans_eq (hn q).symm),
        point_mem_offCircle m ((hn q).trans_lt (hlt q).2)⟩
    · refine congrArg (point m) ?_
      show _ = ((1 / 2 : ℝ) : ℂ) * (rep x.1 / (‖rep x.1‖ : ℝ))
      simp
      field_simp
  right_inv := by
    have key : ∀ w : Circle, (w : ℂ) =
        rep (point m ((1 / 2 : ℝ) * w)) / (‖rep (point m ((1 / 2 : ℝ) * w))‖ : ℝ) := fun w => by
      rw [rep_point (by rw [norm_half_mul]; norm_num), norm_half_mul]
      simp
      ring
    exact ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id Circle)).cast
      (ContinuousMap.ext fun w => Circle.ext (key w)) rfl⟩

/-- A root of a point of the circle. -/
def root (w : Circle) : ℂ := Complex.exp ((Complex.arg w / m : ℝ) * Complex.I)

/-- The root lies on the circle. -/
theorem norm_root (w : Circle) : ‖root m w‖ = 1 := Complex.norm_exp_ofReal_mul_I _

variable [NeZero m]

/-- The power of the root is the point. -/
theorem root_pow (w : Circle) : root m w ^ m = w := by
  rw [root, ← Complex.exp_nat_mul]
  have hm : (m : ℂ) ≠ 0 := NeZero.ne _
  have : (m : ℂ) * ((Complex.arg w / m : ℝ) * Complex.I) = Complex.arg w * Complex.I := by
    push_cast
    field_simp
  rw [this]
  have h := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
  rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h

/-- The power of the direction of the points off the centre. -/
def powerDirection : C(offCentre m, Circle) :=
  ⟨fun x => direct (rep x.1 ^ m) (pow_ne_zero _ (norm_pos_iff.1 x.2)),
    continuous_direct (continuous_rep_pow.comp continuous_subtype_val) _⟩

/-- The circle of the roots in the Moore space. -/
def rootCircle : C(Circle, offCentre m) :=
  ⟨fun w => ⟨point m (root m w), point_mem_offCentre m (norm_root m w).le (by
      rw [norm_root]
      exact one_pos)⟩, by
    refine Continuous.subtype_mk (continuous_iff.2 ?_) _
    simp only [coordinates_point (norm_root m _).le, norm_root, root_pow]
    simp only [sub_self, Complex.ofReal_zero, zero_mul]
    fun_prop⟩

/-- The points off the centre are equivalent to the circle, by the power of the direction. -/
def offCentreEquiv : ContinuousMap.HomotopyEquiv (offCentre m) Circle where
  toFun := powerDirection m
  invFun := rootCircle m
  left_inv := by
    have hr : ∀ q : I × offCentre m, 0 < ‖rep q.2.1‖ := fun q => q.2.2
    have ha : ∀ q : I × offCentre m, 0 ≤ (q.1 : ℝ) + (1 - q.1) / ‖rep q.2.1‖ := fun q =>
      add_nonneg q.1.2.1 (div_nonneg (sub_nonneg.2 q.1.2.2) (hr q).le)
    have hmul : ∀ q : I × offCentre m, ((q.1 : ℝ) + (1 - q.1) / ‖rep q.2.1‖) * ‖rep q.2.1‖ =
        1 - q.1 * (1 - ‖rep q.2.1‖) := fun q => by
      have := (hr q).ne'
      field_simp
      ring
    have hle : ∀ q : I × offCentre m,
        ((q.1 : ℝ) + (1 - q.1) / ‖rep q.2.1‖) * ‖rep q.2.1‖ ≤ 1 := fun q => by
      rw [hmul]
      exact sub_le_self _ (mul_nonneg q.1.2.1 (sub_nonneg.2 (norm_rep_le _)))
    have hn : ∀ q : I × offCentre m,
        ‖(((q.1 : ℝ) + (1 - q.1) / ‖rep q.2.1‖ : ℝ) : ℂ) * rep q.2.1‖ =
          1 - q.1 * (1 - ‖rep q.2.1‖) := fun q => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha q), hmul]
    refine homotopic_id (a := fun q => (q.1 : ℝ) + (1 - q.1) / ‖rep q.2.1‖) (b := fun q => q.1)
      ?_ (by fun_prop) ha hle (fun q => by rw [hmul]; ring) (fun q => ?_) (fun x => ?_)
      fun x => by simp
    · exact (by fun_prop : Continuous fun q : I × offCentre m => (q.1 : ℝ)).add
        ((by fun_prop : Continuous fun q : I × offCentre m => 1 - (q.1 : ℝ)).div₀
          (continuous_norm_rep.comp (by fun_prop)) fun q => (hr q).ne')
    · refine point_mem_offCentre m ((hn q).trans_le ((hmul q).symm.trans_le (hle q))) ?_
      rw [hn]
      have h1 := hr q
      have h2 := norm_rep_le q.2.1
      have h3 := q.1.2.1
      have h4 := q.1.2.2
      nlinarith
    · refine point_eq_point ((hn (0, x)).trans (by simp)) (norm_root m _) ?_
      refine Eq.trans ?_ (root_pow m _).symm
      show _ = rep x.1 ^ m / (‖rep x.1 ^ m‖ : ℝ)
      rw [mul_pow]
      simp
      field_simp
  right_inv := by
    have key : ∀ w : Circle, (w : ℂ) =
        rep (point m (root m w)) ^ m / (‖rep (point m (root m w)) ^ m‖ : ℝ) := fun w => by
      rw [rep_point_pow (norm_root m w).le, root_pow, Circle.norm_coe]
      simp
    exact ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id Circle)).cast
      (ContinuousMap.ext fun w => Circle.ext (key w)) rfl⟩


/-- **Moore spaces of finite cyclic groups.** The disc whose boundary points with the same `m`-th
power are identified is, for `m ≥ 1`, a Moore space `M(ℤ/m, 1)` in the official sense. -/
theorem isMooreSpace : IsMooreSpace (ZMod m) 1 (mooreSpace m) := by
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  have : PathConnectedSpace (mooreSpace m) :=
    Quot.mk_surjective.pathConnectedSpace continuous_quot_mk
  obtain ⟨⟨e⟩, h⟩ := PowerGluing.homology_of_cover (union_eq_univ m) (offCentreEquiv m)
    (annulusEquiv m) (k := m) (fun x => by
      show rep x.1 ^ m / (‖rep x.1 ^ m‖ : ℝ) = (rep x.1 / (‖rep x.1‖ : ℝ)) ^ m
      rw [norm_pow, div_pow]
      push_cast
      rfl)
  -- the coefficients may be lifted to another universe
  let c : ∀ n, PowerGluing.homology n (mooreSpace m) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (mooreSpace m)) := fun n =>
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso ULift.moduleEquiv.toModuleIso).app _
  refine ⟨inferInstance, inferInstance, nonempty_cwComplex m,
    ⟨(TopCat.reducedSingularHomologySuccLinearEquiv ℤ (TopCat.of (mooreSpace m)) 0).toAddEquiv.trans
      ((c 1).symm.toLinearEquiv.toAddEquiv.trans e)⟩, fun k hk => ?_,
    fun h => absurd h (lt_irrefl 1)⟩
  cases k with
  | zero =>
    exact TopCat.subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace ℤ (mooreSpace m)
  | succ k =>
    have := ModuleCat.isZero_iff_subsingleton.1 ((h (k + 1) (by omega)).of_iso (c (k + 1)).symm)
    exact (TopCat.reducedSingularHomologySuccLinearEquiv ℤ
      (TopCat.of (mooreSpace m)) k).toEquiv.subsingleton

/-- **The Moore space of the integers.** The disc whose boundary is a single point is a Moore space
`M(ℤ, 2)` in the official sense. -/
theorem isMooreSpace_zero : IsMooreSpace ℤ 2 (mooreSpace 0) := by
  let L : (Fin 2 → ℝ) ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Complex.finrank_real_complex]; simp)
  let e : (Fin 2 → ℝ) ≃ₜ offCircle 0 :=
    L.toHomeomorph.trans (Homeomorph.unitBall.trans (offCircleHomeomorph 0).symm)
  have h : range (Subtype.val ∘ e) = {point 0 1}ᶜ := by
    rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
    ext x
    refine ⟨fun hx h => ?_, fun hx => (norm_rep_le x).lt_of_ne fun h => hx ?_⟩
    · have h1 : ‖rep x‖ < 1 := hx
      rw [h, norm_rep_point (by simp)] at h1
      simp at h1
    · exact (point_rep x).symm.trans (point_eq_point h (by simp) (by simp))
  let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ mooreSpace 0 :=
    (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := Fin 2 → ℝ) (by simp)).symm.trans
      (OnePoint.equivOfIsEmbeddingOfRangeEq (point 0 1) (Subtype.val ∘ e)
        (IsEmbedding.subtypeVal.comp e.isEmbedding) h)
  obtain ⟨g⟩ := TopCat.nonempty_reducedSingularHomology_sphere_linearEquiv ℤ 2
  refine ⟨⟨point 0 1⟩, inferInstance,
    nonempty_cwComplex_of_homeomorph (EuclideanSpace.nonempty_cwComplex_sphere 2) f,
    ⟨((TopCat.reducedSingularHomologyLinearEquivOfHomeomorph ℤ f 2).symm.trans g).toAddEquiv⟩,
    fun k hk => ?_, fun _ => ?_⟩
  · have := TopCat.subsingleton_reducedSingularHomology_sphere ℤ hk
    exact (TopCat.reducedSingularHomologyLinearEquivOfHomeomorph ℤ f k).symm.toEquiv.subsingleton
  · have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    exact f.symm.toHomotopyEquiv.simplyConnectedSpace

end Published3.Links.MooreSpace
