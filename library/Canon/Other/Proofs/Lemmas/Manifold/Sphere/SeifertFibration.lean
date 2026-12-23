import Canon.Other.Proofs.Lemmas.Knot.StandardTube
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.Fibration

/-!
# The Seifert fibrations of the three-sphere

For coprime positive `p` and `q` the orbits of `u • (z₁, z₂) = (u ^ q z₁, u ^ p z₂)` form a
Seifert fibration of the sphere, assembled from two fibred solid tori.
-/

noncomputable section

open Set Topology

namespace Canon

namespace SphereThree

/-- The first complex coordinate of a point of the sphere. -/
def firstCoord (x : SphereThree) : ℂ := ⟨x.1 0, x.1 1⟩

/-- The second complex coordinate of a point of the sphere. -/
def secondCoord (x : SphereThree) : ℂ := ⟨x.1 2, x.1 3⟩

lemma continuous_firstCoord : Continuous firstCoord :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (f := fun x : SphereThree => x.1 0) (by fun_prop) (by fun_prop))

lemma continuous_secondCoord : Continuous secondCoord :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (f := fun x : SphereThree => x.1 2) (by fun_prop) (by fun_prop))

lemma normSq_firstCoord_add (x : SphereThree) :
    Complex.normSq (firstCoord x) + Complex.normSq (secondCoord x) = 1 := by
  simp only [Complex.normSq_apply, firstCoord, secondCoord]
  linear_combination sq_sum_eq_one x

lemma ext_coord {x y : SphereThree} (h₁ : firstCoord x = firstCoord y)
    (h₂ : secondCoord x = secondCoord y) : x = y := by
  simp only [firstCoord, secondCoord, Complex.mk.injEq] at h₁ h₂
  ext i
  fin_cases i
  exacts [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The point with the given complex coordinates. -/
def ofCoords (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) : SphereThree :=
  mk' !₂[a.re, a.im, b.re, b.im] (by
    simp only [Matrix.cons_val]
    rw [Complex.normSq_apply, Complex.normSq_apply] at h
    linear_combination h)

@[simp] lemma firstCoord_ofCoords (a b : ℂ) (h) : firstCoord (ofCoords a b h) = a := by
  simp [firstCoord, ofCoords, mk']

@[simp] lemma secondCoord_ofCoords (a b : ℂ) (h) : secondCoord (ofCoords a b h) = b := by
  simp [secondCoord, ofCoords, mk']

/-- The sphere with its two complex coordinates exchanged. -/
def swapCoords (x : SphereThree) : SphereThree :=
  ofCoords (secondCoord x) (firstCoord x) (by rw [add_comm]; exact normSq_firstCoord_add x)

lemma continuous_swapCoords : Continuous swapCoords := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp [firstCoord, secondCoord] <;> fun_prop

lemma swapCoords_swapCoords (x : SphereThree) : swapCoords (swapCoords x) = x :=
  ext_coord (by simp [swapCoords]) (by simp [swapCoords])

/-- The circle action of weights `(q, p)` on the two coordinates. -/
def weightedRotation (p : ℤ) (q : ℕ) (u : Circle) (x : SphereThree) : SphereThree :=
  ofCoords ((u ^ q : Circle) * firstCoord x) ((u ^ p : Circle) * secondCoord x) (by
    simp [Complex.normSq_mul, normSq_firstCoord_add])

/-- The orbit of a point under that action. -/
def weightedOrbit (p : ℤ) (q : ℕ) (x : SphereThree) : Set SphereThree :=
  range fun u => weightedRotation p q u x

lemma mem_weightedOrbit {p : ℤ} {q : ℕ} {x y : SphereThree} :
    y ∈ weightedOrbit p q x ↔ ∃ u : Circle, ((u ^ q : Circle) : ℂ) * firstCoord x = firstCoord y ∧
      ((u ^ p : Circle) : ℂ) * secondCoord x = secondCoord y := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, by simp [weightedRotation], by simp [weightedRotation]⟩
  · rintro ⟨u, h₁, h₂⟩
    exact ⟨u, ext_coord (by simpa [weightedRotation] using h₁)
      (by simpa [weightedRotation] using h₂)⟩

lemma self_mem_weightedOrbit (p : ℤ) (q : ℕ) (x : SphereThree) : x ∈ weightedOrbit p q x :=
  mem_weightedOrbit.2 ⟨1, by simp, by simp⟩

lemma weightedOrbit_eq_of_mem {p : ℤ} {q : ℕ} {x y : SphereThree}
    (h : y ∈ weightedOrbit p q x) : weightedOrbit p q y = weightedOrbit p q x := by
  obtain ⟨u, h₁, h₂⟩ := mem_weightedOrbit.1 h
  ext z
  rw [mem_weightedOrbit, mem_weightedOrbit]
  constructor
  · rintro ⟨v, e₁, e₂⟩
    exact ⟨v * u, by rw [mul_pow, Circle.coe_mul, mul_assoc, h₁, e₁],
      by rw [mul_zpow, Circle.coe_mul, mul_assoc, h₂, e₂]⟩
  · rintro ⟨v, e₁, e₂⟩
    refine ⟨v * u⁻¹, ?_, ?_⟩
    · rw [← h₁, ← mul_assoc, ← Circle.coe_mul, ← mul_pow, inv_mul_cancel_right, e₁]
    · rw [← h₂, ← mul_assoc, ← Circle.coe_mul, ← mul_zpow, inv_mul_cancel_right, e₂]

lemma isPartition_weightedOrbit (p : ℤ) (q : ℕ) :
    Setoid.IsPartition (range (weightedOrbit p q)) := by
  refine ⟨?_, fun x => ⟨_, ⟨⟨x, rfl⟩, self_mem_weightedOrbit p q x⟩, ?_⟩⟩
  · rintro ⟨x, hx⟩
    exact (hx ▸ self_mem_weightedOrbit p q x : x ∈ (∅ : Set SphereThree))
  · rintro C ⟨⟨y, rfl⟩, hy⟩
    exact (weightedOrbit_eq_of_mem hy).symm

lemma swapCoords_image_weightedOrbit (p q : ℕ) (x : SphereThree) :
    swapCoords '' weightedOrbit p q x = weightedOrbit q p (swapCoords x) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨u, h₁, h₂⟩ := mem_weightedOrbit.1 hz
    refine mem_weightedOrbit.2 ⟨u, ?_, ?_⟩
    · simpa [swapCoords] using h₂
    · simpa [swapCoords] using h₁
  · intro hy
    obtain ⟨u, h₁, h₂⟩ := mem_weightedOrbit.1 hy
    refine ⟨swapCoords y, mem_weightedOrbit.2 ⟨u, ?_, ?_⟩, swapCoords_swapCoords y⟩
    · simpa [swapCoords] using h₂
    · simpa [swapCoords] using h₁

/-- The solid torus laid along the first coordinate circle, with the disc scaled by two. -/
def wideTube (s : SolidTorus) : SphereThree := standardTubeMap (s.1, 2 * (s.2 : ℂ))

lemma firstCoord_standardTubeMap (s : Circle × ℂ) :
    firstCoord (standardTubeMap s) = (s.1 : ℂ) / (Real.sqrt (1 + Complex.normSq s.2) : ℂ) := by
  apply Complex.ext <;>
    simp [firstCoord, standardTubeMap, mk', Complex.div_ofReal_re, Complex.div_ofReal_im]

lemma secondCoord_standardTubeMap (s : Circle × ℂ) :
    secondCoord (standardTubeMap s) = s.2 / (Real.sqrt (1 + Complex.normSq s.2) : ℂ) := by
  apply Complex.ext <;>
    simp [secondCoord, standardTubeMap, mk', Complex.div_ofReal_re, Complex.div_ofReal_im]

lemma isEmbedding_wideTube : IsEmbedding wideTube := by
  have hc : Continuous wideTube := continuous_standardTubeMap.comp
    (continuous_fst.prodMk (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  refine (hc.isClosedEmbedding fun a b h => ?_).isEmbedding
  have := isOpenEmbedding_standardTubeMap.injective h
  simp only [Prod.mk.injEq, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at this
  exact Prod.ext this.1 (Subtype.ext this.2)

lemma mem_range_wideTube {x : SphereThree} (h : ‖secondCoord x‖ ≤ 2 * ‖firstCoord x‖)
    (h0 : firstCoord x ≠ 0) : x ∈ range wideTube := by
  set a := firstCoord x
  set b := secondCoord x
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 h0
  have hw : ‖b / (2 * ‖a‖ : ℝ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_one (by positivity)]
    exact h
  refine ⟨(⟨a / (‖a‖ : ℝ), mem_sphere_zero_iff_norm.2 ?_⟩,
    ⟨b / (2 * ‖a‖ : ℝ), mem_closedBall_zero_iff.2 hw⟩), ?_⟩
  · simp [hpos.ne']
  have hc : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hN : Real.sqrt (1 + Complex.normSq (2 * (b / ((2 * ‖a‖ : ℝ) : ℂ)))) = ‖a‖⁻¹ := by
    rw [Real.sqrt_eq_iff_eq_sq (by linarith [Complex.normSq_nonneg (2 * (b / ((2 * ‖a‖ : ℝ) : ℂ)))])
      (by positivity)]
    have h1 := normSq_firstCoord_add x
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
    rw [Complex.normSq_eq_norm_sq, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0:ℝ) < 2 * ‖a‖), Complex.norm_ofNat]
    field_simp
    linear_combination h1
  refine ext_coord ?_ ?_
  · show firstCoord (standardTubeMap _) = a
    rw [firstCoord_standardTubeMap]
    dsimp only
    rw [hN]
    push_cast
    field_simp
  · show secondCoord (standardTubeMap _) = b
    rw [secondCoord_standardTubeMap]
    dsimp only
    rw [hN]
    push_cast
    field_simp

lemma wideTube_image_fiber (p : ℤ) (q : ℕ) (s : SolidTorus) :
    wideTube '' fibredSolidTorusFiber (-p) q s = weightedOrbit p q (wideTube s) := by
  have key : ∀ u : Circle, wideTube (u ^ q * s.1, rotateDisc (u ^ (- -p)) s.2) =
      weightedRotation p q u (wideTube s) := fun u => by
    refine ext_coord ?_ ?_ <;>
      simp [weightedRotation, wideTube, firstCoord_standardTubeMap, secondCoord_standardTubeMap,
        coe_rotateDisc, Complex.normSq_mul] <;> ring
  rw [fibredSolidTorusFiber, ← range_comp, weightedOrbit]
  exact congrArg range (funext key)

theorem isSeifertFibration_weightedOrbit {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : IsCoprime (p : ℤ) (q : ℤ)) :
    IsSeifertFibration (range (weightedOrbit (p : ℤ) q)) := by
  refine isSeifertFibration_of_charts (isPartition_weightedOrbit _ _) ?_
  rintro C ⟨x, rfl⟩
  by_cases hx : ‖secondCoord x‖ < 2 * ‖firstCoord x‖
  · refine ⟨-p, q, wideTube, hq, hpq.neg_left, isEmbedding_wideTube, ?_,
      fun s => ⟨_, (wideTube_image_fiber p q s).symm⟩⟩
    refine Filter.mem_of_superset ((isOpen_lt continuous_secondCoord.norm
      (continuous_const.mul continuous_firstCoord.norm)).mem_nhdsSet.2 ?_)
      (fun y (hy : ‖secondCoord y‖ < 2 * ‖firstCoord y‖) => mem_range_wideTube hy.le
        fun h => by simp [h] at hy; linarith [norm_nonneg (secondCoord y)])
    intro y hy
    obtain ⟨u, h₁, h₂⟩ := mem_weightedOrbit.1 hy
    show ‖secondCoord y‖ < 2 * ‖firstCoord y‖
    simpa [← h₁, ← h₂, Circle.norm_coe] using hx
  · have hx' : ‖firstCoord x‖ < 2 * ‖secondCoord x‖ := by
      rcases (norm_nonneg (firstCoord x)).lt_or_eq with h | h
      · push Not at hx; linarith
      · have := normSq_firstCoord_add x
        rw [Complex.normSq_eq_norm_sq, ← h] at this
        rw [← h]
        nlinarith [Complex.normSq_eq_norm_sq (secondCoord x), norm_nonneg (secondCoord x)]
    let e : SphereThree ≃ₜ SphereThree :=
      { toFun := swapCoords
        invFun := swapCoords
        left_inv := swapCoords_swapCoords
        right_inv := swapCoords_swapCoords
        continuous_toFun := continuous_swapCoords
        continuous_invFun := continuous_swapCoords }
    refine ⟨-q, p, swapCoords ∘ wideTube, hp, hpq.symm.neg_left,
      e.isEmbedding.comp isEmbedding_wideTube, ?_, fun s => ⟨swapCoords (wideTube s), ?_⟩⟩
    · refine Filter.mem_of_superset ((isOpen_lt continuous_firstCoord.norm
        (continuous_const.mul continuous_secondCoord.norm)).mem_nhdsSet.2 ?_)
        (fun y (hy : ‖firstCoord y‖ < 2 * ‖secondCoord y‖) => ?_)
      · intro y hy
        obtain ⟨u, h₁, h₂⟩ := mem_weightedOrbit.1 hy
        show ‖firstCoord y‖ < 2 * ‖secondCoord y‖
        simpa [← h₁, ← h₂, Circle.norm_coe] using hx'
      · obtain ⟨s, hs⟩ := mem_range_wideTube (x := swapCoords y) (by simpa [swapCoords] using hy.le)
          (by intro h; simp [swapCoords] at h; simp [h] at hy; linarith [norm_nonneg (firstCoord y)])
        exact ⟨s, by simp [hs, swapCoords_swapCoords]⟩
    · rw [image_comp, wideTube_image_fiber, swapCoords_image_weightedOrbit]

end SphereThree

end Canon
