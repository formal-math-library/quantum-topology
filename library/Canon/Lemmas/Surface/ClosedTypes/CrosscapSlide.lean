/-
A sphere with one crosscap and one tube does not depend on the direction of the tube.
-/
import Canon.Lemmas.Surface.ClosedTypes.Uniqueness

/-!
# Sliding a foot of a tube through a crosscap

The round sphere with the open hemisphere `20 x + 21 z < 0` and the open caps `z > 4/5`,
`x > 4/5` removed, its great circle folded antipodally and the two small circles glued, is a
model of the sphere with one crosscap and one tube.  The reflection `(x, y, z) ↦ (x, y, -z)`,
followed by the antipodal map where it leaves the domain, exchanges the two directions in which
the small circles can be glued.

* `Surface.IsClosedGluing.nonempty_homeomorph_slide`: any two spheres with one crosscap and one
  tube are homeomorphic.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

namespace CrosscapSlide

/-- Euclidean three-space, in which the round sphere lies. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The coefficient of `x` in the heights of the three removed discs. -/
def coeffX : Fin 3 → ℝ := ![20 / 29, 0, -1]

/-- The coefficient of `z` in the heights of the three removed discs. -/
def coeffZ : Fin 3 → ℝ := ![21 / 29, -1, 0]

/-- The height of a point with respect to one of the three removed discs. -/
def height (k : Fin 3) (q : standard 0) : ℝ :=
  coeffX k * (q : R3) 0 + coeffZ k * (q : R3) 2

/-- The removed disc `k` is where the height `k` is below this level. -/
def level : Fin 3 → ℝ := ![0, -4 / 5, -4 / 5]

/-- The stereographic radius of the disc of the level `k`. -/
def radius : Fin 3 → ℝ := ![1, 1 / 3, 1 / 3]

/-- The Euclidean radius of the circle of the level `k`. -/
def circleRadius : Fin 3 → ℝ := ![1, 3 / 5, 3 / 5]

/-- The coefficients of each height form a unit vector. -/
theorem coeff_sq (k : Fin 3) : coeffX k ^ 2 + coeffZ k ^ 2 = 1 := by
  fin_cases k <;> simp [coeffX, coeffZ]
  norm_num

/-- The radius of a circle and its level make a point of the unit circle. -/
theorem circleRadius_sq (k : Fin 3) : circleRadius k ^ 2 + level k ^ 2 = 1 := by
  fin_cases k <;> simp [circleRadius, level] <;> norm_num

/-- The reflection of the sphere which takes the pole `(0, 0, 1)` to the direction `k`. -/
def turnFun (k : Fin 3) (q : standard 0) : standard 0 :=
  ⟨point₃ (-coeffZ k * (q : R3) 0 + coeffX k * (q : R3) 2) ((q : R3) 1)
    (coeffX k * (q : R3) 0 + coeffZ k * (q : R3) 2), point₃_mem_standard_zero (by
      linear_combination ((q : R3) 0 ^ 2 + (q : R3) 2 ^ 2) * coeff_sq k + mem_standard_zero.1 q.2)⟩

/-- The reflection is an involution. -/
theorem turnFun_turnFun (k : Fin 3) (q : standard 0) : turnFun k (turnFun k q) = q := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  have := coeff_sq k
  fin_cases i <;> simp [turnFun]
  · linear_combination (q : R3) 0 * this
  · linear_combination (q : R3) 2 * this

/-- The reflection as a homeomorphism. -/
def turn (k : Fin 3) : standard 0 ≃ₜ standard 0 where
  toFun := turnFun k
  invFun := turnFun k
  left_inv := turnFun_turnFun k
  right_inv := turnFun_turnFun k
  continuous_toFun := Continuous.subtype_mk (continuous_point₃ (by fun_prop) (by fun_prop)
    (by fun_prop)) _
  continuous_invFun := Continuous.subtype_mk (continuous_point₃ (by fun_prop) (by fun_prop)
    (by fun_prop)) _

/-- The reflection takes the height `k` to the third coordinate. -/
theorem turn_two (k : Fin 3) (q : standard 0) : (turn k q : R3) 2 = height k q := rfl

/-- The reflection takes the third coordinate to the height `k`. -/
theorem height_turn (k : Fin 3) (q : standard 0) : height k (turn k q) = (q : R3) 2 := by
  rw [← turn_two]
  exact congrArg (fun w : standard 0 => (w : R3) 2) (turnFun_turnFun k q)

/-- The removed disc `k`. -/
def disc (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) : standard 0 :=
  turn k (stereoPlane (radius k • v))

/-- The removed discs are open embeddings of the plane. -/
theorem isOpenEmbedding_disc (k : Fin 3) : IsOpenEmbedding (disc k) :=
  (turn k).isOpenEmbedding.comp (isOpenEmbedding_stereoPlane.comp
    (Homeomorph.smulOfNeZero (radius k) (by fin_cases k <;> simp [radius])).isOpenEmbedding)

/-- Open disc, circle and closed disc are where the height is below, at, and at most the level. -/
theorem height_disc (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    (height k (disc k v) < level k ↔ ‖v‖ < 1) ∧ (height k (disc k v) ≤ level k ↔ ‖v‖ ≤ 1) := by
  have hR : level k = (radius k ^ 2 - 1) / (radius k ^ 2 + 1) ∧ 0 < radius k := by
    fin_cases k <;> simp [level, radius] <;> norm_num
  have hv : ‖radius k • v‖ = radius k * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hR.2.le]
  rw [disc, height_turn, stereoPlane, stereo_two, hv, hR.1,
    div_lt_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h0 := norm_nonneg v
  have h2 : 0 < radius k ^ 2 := by nlinarith [hR.2]
  constructor <;> constructor <;> intro h <;>
    nlinarith [mul_pos hR.2 hR.2, h2, mul_le_mul_of_nonneg_left h0 h2.le]

/-- A point of height at most the level lies on the closed disc. -/
theorem exists_disc_eq {k : Fin 3} {q : standard 0} (h : height k q ≤ level k) :
    ∃ v, disc k v = q := by
  have h1 : (turn k q : R3) 2 ≠ 1 := by
    rw [turn_two]
    have : level k < 1 := by fin_cases k <;> simp [level] <;> norm_num
    linarith
  obtain ⟨x, hx, -⟩ := exists_stereo_eq (fun _ => mem_standard_zero) h1
  refine ⟨(radius k)⁻¹ • x, ?_⟩
  rw [disc, smul_inv_smul₀ (by fin_cases k <;> simp [radius]), stereoPlane, hx]
  exact turnFun_turnFun k q

/-- The domain: the sphere without the three open discs. -/
abbrev Domain : Type := ↥(⋃ k, disc k '' ball 0 1)ᶜ

/-- The domain is where all heights are at least their levels. -/
theorem mem_domain_iff {q : standard 0} :
    q ∈ (⋃ k, disc k '' ball 0 1)ᶜ ↔ ∀ k, level k ≤ height k q := by
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  refine forall_congr' fun k => ⟨fun h => ?_, fun h hq => ?_⟩
  · by_contra hlt
    obtain ⟨v, rfl⟩ := exists_disc_eq (not_le.1 hlt).le
    exact h ⟨v, mem_ball_zero_iff.2 ((height_disc k v).1.1 (not_le.1 hlt)), rfl⟩
  · obtain ⟨v, hv, rfl⟩ := hq
    exact absurd ((height_disc k v).1.2 (mem_ball_zero_iff.1 hv)) (not_lt.2 h)

/-- The three closed discs are pairwise disjoint: at most one height is at most its level. -/
theorem eq_of_height_le {k l : Fin 3} {q : standard 0} (hk : height k q ≤ level k)
    (hl : height l q ≤ level l) : k = l := by
  have h := mem_standard_zero.1 q.2
  fin_cases k <;> fin_cases l <;> simp [height, level, coeffX, coeffZ] at hk hl ⊢ <;>
    nlinarith [sq_nonneg ((q : R3) 1), sq_nonneg ((q : R3) 0), sq_nonneg ((q : R3) 2)]

/-- The boundary circle `k`, as a point of the sphere. -/
def circlePoint (k : Fin 3) (u : Circle) : standard 0 :=
  turn k ⟨point₃ (circleRadius k * (u : ℂ).re) (circleRadius k * (u : ℂ).im) (level k),
    point₃_mem_standard_zero (by
      have h : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe u
        rw [Complex.normSq_apply] at this
        linarith
      linear_combination circleRadius k ^ 2 * h + circleRadius_sq k)⟩

/-- The boundary circle `k` is at the level `k`. -/
theorem height_circlePoint (k : Fin 3) (u : Circle) : height k (circlePoint k u) = level k :=
  height_turn k _

/-- The boundary circle `k`. -/
def circle (k : Fin 3) (u : Circle) : Domain :=
  ⟨circlePoint k u, mem_domain_iff.2 fun l => by
    by_contra h
    obtain rfl := eq_of_height_le (height_circlePoint k u).le (not_le.1 h).le
    exact h (height_circlePoint k u).ge⟩

/-- The coordinates of a boundary circle. -/
theorem coord_circle (k : Fin 3) (u : Circle) :
    ((circle k u : standard 0) : R3) 0 =
        -coeffZ k * (circleRadius k * (u : ℂ).re) + coeffX k * level k ∧
      ((circle k u : standard 0) : R3) 1 = circleRadius k * (u : ℂ).im ∧
      ((circle k u : standard 0) : R3) 2 =
        coeffX k * (circleRadius k * (u : ℂ).re) + coeffZ k * level k :=
  ⟨rfl, rfl, rfl⟩

/-- Opposite parameters of the great circle give opposite points. -/
theorem coord_circle_zero_neg (u : Circle) (i : Fin 3) :
    ((circle 0 (-u) : standard 0) : R3) i = -((circle 0 u : standard 0) : R3) i := by
  obtain ⟨h0, h1, h2⟩ := coord_circle 0 u
  obtain ⟨g0, g1, g2⟩ := coord_circle 0 (-u)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, g0, g1, g2] <;>
    simp [level]

/-- The boundary circles are continuous. -/
theorem continuous_circle (k : Fin 3) : Continuous (circle k) :=
  ((turn k).continuous.comp (Continuous.subtype_mk
    (continuous_point₃ (by fun_prop) (by fun_prop) continuous_const) _)).subtype_mk _

/-- The boundary circles are embedded. -/
theorem injective_circle (k : Fin 3) : Injective (circle k) := by
  intro u u' h
  have h1 := congrArg Subtype.val ((turn k).injective (congrArg Subtype.val h))
  have hne : circleRadius k ≠ 0 := by fin_cases k <;> simp [circleRadius]
  refine Circle.ext (Complex.ext ?_ ?_)
  · simpa [hne] using congrArg (fun w : R3 => w 0) h1
  · simpa [hne] using congrArg (fun w : R3 => w 1) h1

/-- The boundary circles are pairwise disjoint. -/
theorem disjoint_circle {k l : Fin 3} (h : k ≠ l) :
    Disjoint (range (circle k)) (range (circle l)) := by
  refine disjoint_left.2 ?_
  rintro x ⟨u, rfl⟩ ⟨w, hw⟩
  refine h (eq_of_height_le (q := circlePoint k u) (height_circlePoint k u).le ?_)
  rw [show circlePoint k u = circlePoint l w from congrArg Subtype.val hw.symm]
  exact (height_circlePoint l w).le

/-- The boundary circles consist of points that are not planar. -/
theorem not_isPlanarAt_circle (k : Fin 3) (u : Circle) : ¬ IsPlanarAt (circle k u) := by
  refine (not_isPlanarAt_compl_iUnion_iff (StandardModel.exists_chart 0)
    (fun j => (isOpenEmbedding_disc j).continuous) _).2 ?_
  obtain ⟨v, hv⟩ := exists_disc_eq (height_circlePoint k u).le
  have h : height k (disc k v) = level k := by rw [hv, height_circlePoint]
  refine mem_iUnion.2 ⟨k, v, mem_sphere_zero_iff_norm.2 (le_antisymm ((height_disc k v).2.1 h.le)
    (not_lt.1 fun hlt => ((height_disc k v).1.2 hlt).ne h)), hv⟩

/-- The domain is a sphere with three discs removed. -/
theorem isOfType_domain : IsOfType Domain 0 3 0 := by
  refine ⟨disc, ∅, isOpenEmbedding_disc, fun i j hij => ?_, fun j => by simp, rfl,
    ⟨Homeomorph.setCongr (by simp)⟩⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
  exact hij (eq_of_height_le ((height_disc i v).2.2 (mem_closedBall_zero_iff.1 hv))
    (hwv ▸ (height_disc j w).2.2 (mem_closedBall_zero_iff.1 hw)))

/-- The domain is compact. -/
theorem compactSpace_domain : CompactSpace Domain := isOfType_domain.compactSpace

/-- The fibres of the gluing with direction `s` of the tube. -/
def Rel (s : ℤˣ) (x y : Domain) : Prop :=
  x = y ∨ (∃ u, x = circle 0 u ∧ y = circle 0 (-u)) ∨
    (∃ u, x = circle 1 u ∧ y = circle 2 (u ^ (s : ℤ))) ∨
    ∃ u, y = circle 1 u ∧ x = circle 2 (u ^ (s : ℤ))

/-- One of two points is the other reflected in the plane `z = 0`, or the antipode of that. -/
def Mirror (p a : Domain) : Prop :=
  (((a : standard 0) : R3) 0 = ((p : standard 0) : R3) 0 ∧
    ((a : standard 0) : R3) 1 = ((p : standard 0) : R3) 1 ∧
    ((a : standard 0) : R3) 2 = -((p : standard 0) : R3) 2) ∨
  (((a : standard 0) : R3) 0 = -((p : standard 0) : R3) 0 ∧
    ((a : standard 0) : R3) 1 = -((p : standard 0) : R3) 1 ∧
    ((a : standard 0) : R3) 2 = ((p : standard 0) : R3) 2)

/-- The relation between a point and its image is symmetric. -/
theorem Mirror.symm {p a : Domain} (h : Mirror p a) : Mirror a p := by
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Or.inl ⟨h0.symm, h1.symm, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith, h2.symm⟩

/-- A glued space does not separate two images of one point. -/
theorem apply_eq_of_mirror {X : Type*} {q : Domain → X} {t : ℤˣ}
    (hq : ∀ x y, q x = q y ↔ Rel t x y) {p a b : Domain} (ha : Mirror p a) (hb : Mirror p b) :
    q a = q b := by
  obtain h | h : a = b ∨ (((b : standard 0) : R3) 0 = -((a : standard 0) : R3) 0 ∧
      ((b : standard 0) : R3) 1 = -((a : standard 0) : R3) 1 ∧
      ((b : standard 0) : R3) 2 = -((a : standard 0) : R3) 2) := by
    rcases ha with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;> rcases hb with ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩
    · exact Or.inl (Subtype.ext (Subtype.ext (PiLp.ext fun i => by
        fin_cases i <;> simp [a0, a1, a2, b0, b1, b2])))
    · exact Or.inr ⟨by rw [a0, b0], by rw [a1, b1], by rw [a2, b2, neg_neg]⟩
    · exact Or.inr ⟨by rw [a0, b0, neg_neg], by rw [a1, b1, neg_neg], by rw [a2, b2]⟩
    · exact Or.inl (Subtype.ext (Subtype.ext (PiLp.ext fun i => by
        fin_cases i <;> simp [a0, a1, a2, b0, b1, b2])))
  · rw [h]
  -- both points lie on the great circle
  have hha := mem_domain_iff.1 a.2 0
  have hhb := mem_domain_iff.1 b.2 0
  have hopp : height 0 b = -height 0 a := by
    simp only [height, h.1, h.2.2]
    ring
  have hl : level 0 = 0 := rfl
  rw [hopp] at hhb
  have hz : (turn 0 (a : standard 0) : R3) 2 = 0 := by
    rw [turn_two]
    linarith
  have hn : ((turn 0 (a : standard 0) : R3) 0) ^ 2 +
      ((turn 0 (a : standard 0) : R3) 1) ^ 2 = 1 := by
    have := mem_standard_zero.1 (turn 0 (a : standard 0)).2
    rw [hz] at this
    linarith
  let u : Circle := ⟨⟨(turn 0 (a : standard 0) : R3) 0, (turn 0 (a : standard 0) : R3) 1⟩, by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hn, Real.sqrt_one]⟩
  have hu : circle 0 u = a := by
    refine Subtype.ext ?_
    refine Eq.trans (congrArg (turn 0) (Subtype.ext (PiLp.ext fun i => ?_)))
      (turnFun_turnFun 0 _)
    fin_cases i <;> simp [u, circleRadius, level, turn_two, hz.symm] <;> rfl
  refine (hq _ _).2 (Or.inr (Or.inl ⟨u, hu.symm, ?_⟩))
  refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
  rw [coord_circle_zero_neg, hu]
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

/-- Membership of the domain from two coordinates. -/
theorem mem_domain {q : standard 0} (h : 0 ≤ 20 * (q : R3) 0 + 21 * (q : R3) 2)
    (hx : (q : R3) 0 ≤ 4 / 5) (hz : (q : R3) 2 ≤ 4 / 5) : q ∈ (⋃ k, disc k '' ball 0 1)ᶜ := by
  refine mem_domain_iff.2 fun k => ?_
  fin_cases k <;> simp [height, level, coeffX, coeffZ] <;> linarith

/-- The domain lies between the planes `x = ± 4/5` and between the planes `z = ± 4/5`. -/
theorem coord_bounds (p : Domain) :
    |((p : standard 0) : R3) 0| ≤ 4 / 5 ∧ |((p : standard 0) : R3) 2| ≤ 4 / 5 := by
  have h := mem_standard_zero.1 p.1.2
  have h0 := mem_domain_iff.1 p.2 0
  have h1 := mem_domain_iff.1 p.2 1
  have h2 := mem_domain_iff.1 p.2 2
  simp [height, level, coeffX, coeffZ] at h0 h1 h2
  refine ⟨abs_le.2 ⟨?_, by linarith⟩, abs_le.2 ⟨?_, by linarith⟩⟩ <;>
    nlinarith [sq_nonneg (((p : standard 0) : R3) 1)]

/-- **The slide.**  Two gluings of the domain with opposite directions of the tube are related by
a continuous map which is the reflection on representatives. -/
theorem exists_slide {X X' : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace X']
    [T2Space X'] {q : Domain → X} (hqc : Continuous q) (hqs : Surjective q) {s : ℤˣ}
    (hq : ∀ x y, q x = q y ↔ Rel s x y) {q' : Domain → X'} (hq'c : Continuous q')
    (hq' : ∀ x y, q' x = q' y ↔ Rel (-s) x y) :
    ∃ K : X → X', Continuous K ∧ (∀ p a, Mirror p a → K (q p) = q' a) ∧
      ∀ p : Domain, ∃ a, Mirror p a := by
  classical
  have hupm : ∀ p : Domain,
      0 ≤ 20 * ((p : standard 0) : R3) 0 - 21 * ((p : standard 0) : R3) 2 →
      mirrorZero (p : standard 0) ∈ (⋃ k, disc k '' ball 0 1)ᶜ := fun p hp => by
    obtain ⟨hx, hz⟩ := coord_bounds p
    refine mem_domain ?_ (le_of_abs_le hx) ?_ <;>
      simp only [mirrorZero_two] <;> [skip; linarith [(abs_le.1 hz).1]]
    show 0 ≤ 20 * ((p : standard 0) : R3) 0 + 21 * -((p : standard 0) : R3) 2
    linarith
  have hneg : ∀ p : standard 0, point₃ (-(p : R3) 0) (-(p : R3) 1) ((p : R3) 2) ∈ standard 0 :=
    fun p => point₃_mem_standard_zero (by linarith [mem_standard_zero.1 p.2])
  have hdnm : ∀ p : Domain,
      20 * ((p : standard 0) : R3) 0 - 21 * ((p : standard 0) : R3) 2 ≤ 0 →
      (⟨_, hneg p.1⟩ : standard 0) ∈ (⋃ k, disc k '' ball 0 1)ᶜ := fun p hp => by
    obtain ⟨hx, hz⟩ := coord_bounds p
    refine mem_domain ?_ ?_ ?_ <;> simp only [point₃_zero, point₃_two]
    · linarith
    · linarith [(abs_le.1 hx).1]
    · linarith [(abs_le.1 hz).2]
  let k : Domain → X' := fun p =>
    if h : 0 ≤ 20 * ((p : standard 0) : R3) 0 - 21 * ((p : standard 0) : R3) 2 then
      q' ⟨_, hupm p h⟩ else q' ⟨_, hdnm p (not_le.1 h).le⟩
  have hup : ∀ p h, Mirror p (⟨_, hupm p h⟩ : Domain) := fun p h =>
    Or.inl ⟨rfl, rfl, rfl⟩
  have hdn : ∀ p h, Mirror p (⟨_, hdnm p h⟩ : Domain) := fun p h =>
    Or.inr ⟨rfl, rfl, rfl⟩
  have hk : ∀ p a, Mirror p a → k p = q' a := fun p a ha => by
    simp only [k]
    split_ifs with h
    · exact apply_eq_of_mirror hq' (hup p h) ha
    · exact apply_eq_of_mirror hq' (hdn p (not_le.1 h).le) ha
  have hex : ∀ p : Domain, ∃ a, Mirror p a := fun p => by
    rcases le_total 0 (20 * ((p : standard 0) : R3) 0 - 21 * ((p : standard 0) : R3) 2) with h | h
    exacts [⟨_, hup p h⟩, ⟨_, hdn p h⟩]
  have hkc : Continuous k := by
    have hf : Continuous fun p : Domain =>
        20 * ((p : standard 0) : R3) 0 - 21 * ((p : standard 0) : R3) 2 := by fun_prop
    have h1 := isClosed_le continuous_const hf (f := fun _ => (0 : ℝ))
    have h2 := isClosed_le hf continuous_const (g := fun _ => (0 : ℝ))
    refine continuousOn_univ.1 ((ContinuousOn.union_of_isClosed ?_ ?_ h1 h2).mono
      (fun p _ => le_total (0 : ℝ) _))
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hq'c.comp ((mirrorZero.continuous.comp (continuous_subtype_val.comp
        continuous_subtype_val)).subtype_mk fun p => hupm p.1 p.2)).congr fun p => ?_
      exact (hk _ _ (hup p.1 p.2)).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hq'c.comp ((Continuous.subtype_mk (continuous_point₃ (by fun_prop) (by fun_prop)
        (by fun_prop)) fun p => hneg _).subtype_mk fun p => hdnm p.1 p.2)).congr fun p => ?_
      exact (hk _ _ (hdn p.1 p.2)).symm
  have hN : ∀ u, Mirror (circle 1 u) (circle 1 (-u)) := fun u => by
    obtain ⟨h0, h1, h2⟩ := coord_circle 1 u
    obtain ⟨g0, g1, g2⟩ := coord_circle 1 (-u)
    refine Or.inr ⟨?_, ?_, ?_⟩ <;>
      simp [h0, h1, h2, g0, g1, g2, coeffX, coeffZ, circleRadius, level]
  have hE : ∀ v, Mirror (circle 2 v) (circle 2 (-v⁻¹)) := fun v => by
    obtain ⟨h0, h1, h2⟩ := coord_circle 2 v
    obtain ⟨g0, g1, g2⟩ := coord_circle 2 (-v⁻¹)
    refine Or.inl ⟨?_, ?_, ?_⟩ <;>
      simp [h0, h1, h2, g0, g1, g2, coeffX, coeffZ, circleRadius, level]
  have hfold : ∀ u, k (circle 0 u) = k (circle 0 (-u)) := fun u => by
    obtain ⟨a, ha⟩ := hex (circle 0 u)
    rw [hk _ _ ha]
    refine (hk _ _ ?_).symm
    rcases ha with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact Or.inr ⟨by rw [h0, coord_circle_zero_neg, neg_neg],
        by rw [h1, coord_circle_zero_neg, neg_neg], by rw [h2, coord_circle_zero_neg]⟩
    · exact Or.inl ⟨by rw [h0, coord_circle_zero_neg], by rw [h1, coord_circle_zero_neg],
        by rw [h2, coord_circle_zero_neg, neg_neg]⟩
  have htube : ∀ u, k (circle 1 u) = k (circle 2 (u ^ (s : ℤ))) := fun u => by
    rw [hk _ _ (hN u), hk _ _ (hE (u ^ (s : ℤ)))]
    refine (hq' _ _).2 (Or.inr (Or.inr (Or.inl ⟨-u, rfl, congrArg (circle 2) ?_⟩)))
    rw [neg_zpow_units, Units.val_neg, zpow_neg]
  have hresp : ∀ x y, q x = q y → k x = k y := fun x y h => by
    rcases (hq x y).1 h with rfl | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
    exacts [rfl, hfold u, htube u, (htube u).symm]
  choose r hr using hqs
  have := compactSpace_domain
  have hqq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc fun x => ⟨r x, hr x⟩
  have hKq : ∀ p, k (r (q p)) = k p := fun p => hresp _ _ (hr _)
  refine ⟨fun x => k (r x), hqq.continuous_iff.2 ?_, fun p a ha => ?_, hex⟩
  · exact hkc.congr fun p => (hKq p).symm
  · exact (hKq p).trans (hk p a ha)

/-- Every sphere with one crosscap and one tube is a gluing of the domain. -/
theorem exists_model {Y : Type*} [TopologicalSpace Y] (hY : IsClosedGluing Y 0 1 1) :
    ∃ (q : Domain → Y) (s : ℤˣ), Continuous q ∧ Surjective q ∧ ∀ x y, q x = q y ↔ Rel s x y := by
  obtain ⟨P, _, _, _, γf, γt, r, hP, hr, hrs⟩ := hY
  let k : Fin 3 → Fin 1 ⊕ (Fin 1 × Bool) ⊕ Fin 0 :=
    ![Sum.inl 0, Sum.inr (Sum.inl (0, false)), Sum.inr (Sum.inl (0, true))]
  have hk : Injective k := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [k]
  obtain ⟨H, ε, hH⟩ := (show IsOfType P 0 3 0 from hP).exists_homeomorph_of_circles
    isOfType_domain
    (γ := fun i => gluingCircles γf γt (fun i : Fin 0 => i.elim0) (k i))
    (fun i => hr.continuous_circle _) (fun i => hr.injective_circle _)
    (fun i z => hr.not_isPlanarAt _ z) (fun i j h => hr.pairwise_disjoint fun h' => h (hk h'))
    continuous_circle injective_circle not_isPlanarAt_circle fun i j h => disjoint_circle h
  have hc : ∀ i z, H.symm (circle i z) =
      gluingCircles γf γt (fun i : Fin 0 => i.elim0) (k i) (z ^ (ε i : ℤ)) := fun i z => by
    rw [Homeomorph.symm_apply_eq, hH, zpow_units_zpow_units]
  have hs : ∀ (w : Circle), (w ^ ((ε 1 * ε 2 : ℤˣ) : ℤ)) ^ (ε 2 : ℤ) = w ^ (ε 1 : ℤ) :=
    fun w => by rw [← zpow_mul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
  refine ⟨r ∘ H.symm, ε 1 * ε 2, hr.continuous.comp H.symm.continuous,
    hrs.comp H.symm.surjective, fun x y => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, hr.eq_iff]
  have hf : ∀ z, H.symm (circle 0 z) = γf 0 (z ^ (ε 0 : ℤ)) := fun z => hc 0 z
  have hn : ∀ z, H.symm (circle 1 z) = γt 0 false (z ^ (ε 1 : ℤ)) := fun z => hc 1 z
  have he : ∀ z, H.symm (circle 2 z) = γt 0 true (z ^ (ε 2 : ℤ)) := fun z => hc 2 z
  constructor
  · rintro (h | ⟨i, z, h₁, h₂⟩ | ⟨i, b, z, h₁, h₂⟩)
    · exact Or.inl (H.symm.injective h)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      refine Or.inr (Or.inl ⟨z ^ (ε 0 : ℤ), H.symm.injective ?_, H.symm.injective ?_⟩)
      · rw [hf, zpow_units_zpow_units, h₁]
      · rw [hf, neg_zpow_units, zpow_units_zpow_units, h₂]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      cases b
      · refine Or.inr (Or.inr (Or.inl
          ⟨z ^ (ε 1 : ℤ), H.symm.injective ?_, H.symm.injective ?_⟩))
        · rw [hn, zpow_units_zpow_units, h₁]
        · rw [he, hs, zpow_units_zpow_units, h₂]
          rfl
      · refine Or.inr (Or.inr (Or.inr
          ⟨z ^ (ε 1 : ℤ), H.symm.injective ?_, H.symm.injective ?_⟩))
        · rw [hn, zpow_units_zpow_units, h₂]
          rfl
        · rw [he, hs, zpow_units_zpow_units, h₁]
  · rintro (rfl | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨0, _, hf u, by rw [hf, neg_zpow_units]⟩)
    · exact Or.inr (Or.inr ⟨0, false, _, hn u, by rw [he, hs]; rfl⟩)
    · exact Or.inr (Or.inr ⟨0, true, _, by rw [he, hs], hn u⟩)

end CrosscapSlide

open CrosscapSlide in
/-- **The slide of a tube through a crosscap.**  Any two spheres with one crosscap and one tube
are homeomorphic. -/
theorem IsClosedGluing.nonempty_homeomorph_slide {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] (hX : IsClosedGluing X 0 1 1) (hY : IsClosedGluing Y 0 1 1) :
    Nonempty (X ≃ₜ Y) := by
  obtain ⟨q, s, hqc, hqs, hq⟩ := exists_model hX
  obtain ⟨q', t, hq'c, hq's, hq'⟩ := exists_model hY
  have := compactSpace_domain
  rcases eq_or_ne s t with rfl | hst
  · obtain ⟨e, -⟩ := exists_homeomorph_of_fibres_eq hqc hqs hq'c hq's
      fun x y => (hq x y).trans (hq' x y).symm
    exact ⟨e⟩
  obtain rfl : t = -s := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp_all
  obtain ⟨K, hKc, hK, hex⟩ := exists_slide hqc hqs hq hq'c hq'
  obtain ⟨K', hK'c, hK', -⟩ := exists_slide hq'c hq's hq' hqc (by rwa [neg_neg])
  refine ⟨⟨⟨K, K', fun x => ?_, fun y => ?_⟩, hKc, hK'c⟩⟩
  · obtain ⟨p, rfl⟩ := hqs x
    obtain ⟨a, ha⟩ := hex p
    rw [hK p a ha, hK' a p ha.symm]
  · obtain ⟨a, rfl⟩ := hq's y
    obtain ⟨p, hp⟩ := hex a
    rw [hK' a p hp, hK p a hp.symm]

end Surface
