/-
The sphere of self-intersection minus one in two successive cobordisms of the surgery triangle.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.HandleOrientation
import Canon.Lemmas.FloerAnalysis.CobordismMaps.HandleCoordinates
import Canon.Lemmas.Supplements.IntersectionSign

/-!
# The sphere in two successive cobordisms of the surgery triangle

Let `W₀` be the two-handle cobordism of a framed knot and `W₁` that of the dual knot with the
framing that continues the surgery triangle.  In their composite the cocore of the first handle
and the core of the second one are the two hemispheres of a sphere.  Turning the cocore half way
round and pushing the core off itself gives a second sphere, homotopic to the first, that meets it
in one point, with sign `-1`.

## Main definitions

* `Supplements.SurgerySphere.IsHandle W T c h`: the handle of a two-handle cobordism in complex
  coordinates.
* `Supplements.SurgerySphere.sphereMap`: the family of spheres.

## Main results

* `Supplements.SurgerySphere.exists_intersectionNumber_eq_neg_one`: the sphere of square `-1`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Supplements.SurgerySphere

open FloerAnalysis

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}

/-- The vector of the plane with the given complex coordinate. -/
abbrev planeVec : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- In complex coordinates, the map `h` is the handle of the two-handle cobordism `W` along the
tube `T`, glued to the top of the cylinder `c`. -/
structure IsHandle (W : BasedCobordism X X') (T : Knot.Tube K)
    (c : X.carrier × unitInterval → W.bordism.carrier) (h : ℂ × ℂ → W.bordism.carrier) : Prop where
  /-- The cylinder is embedded. -/
  isClosedEmbedding : Topology.IsClosedEmbedding c
  /-- The bottom of the cylinder is the incoming end. -/
  inEnd_eq : ∀ x, W.bordism.inEnd x = c (x, 0)
  /-- The handle is continuous. -/
  continuousOn : ContinuousOn h {q | ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1}
  /-- The handle is injective. -/
  injOn : InjOn h {q | ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1}
  /-- The cylinder and the handle fill the cobordism. -/
  union_eq_univ : range c ∪ h '' {q | ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1} = univ
  /-- The handle is glued to the top of the cylinder along the tube. -/
  apply_attach : ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ ≤ 1 → h q = c (attach T q, 1)
  /-- The handle meets the cylinder only there. -/
  norm_eq_one : ∀ z, ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 → c z = h q → ‖q.1‖ = 1

/-- A two-handle cobordism has a handle in complex coordinates. -/
theorem isHandle_of_isTraceWith {W : BasedCobordism X X'} {T : Knot.Tube K}
    {c : X.carrier × unitInterval → W.bordism.carrier}
    {S : Manifold.FramedSphere.Embedding X.orientation 1 2}
    {h : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → W.bordism.carrier}
    (hS : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : ℝ),
        u.1 0 = Real.cos t → u.1 1 = Real.sin t →
          S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩))
    (htr : S.IsTraceWith X'.orientation W.bordism.orientation
        (Sum.elim W.bordism.inEnd W.bordism.outEnd) c h) :
    IsHandle W T c fun q => h (planeVec q.1, planeVec q.2) := by
  obtain ⟨hc, hcont, hinj, hfill, hatt, hmeet, -, -, hin, -⟩ := htr
  have hmem : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 → (planeVec q.1, planeVec q.2) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun q hq => by
    simpa [mem_prod, mem_closedBall_zero_iff] using hq
  refine ⟨hc, hin, ?_, ?_, eq_univ_of_forall fun y => (hfill.ge (mem_univ y)).imp_right ?_, ?_, ?_⟩
  · exact hcont.comp (by fun_prop) hmem
  · intro q hq q' hq' he
    have := hinj (hmem q hq) (hmem q' hq') he
    rw [Prod.mk.injEq] at this
    exact Prod.ext (planeVec.injective this.1) (planeVec.injective this.2)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(planeVec.symm v.1, planeVec.symm v.2), ?_,
      congrArg h (Prod.ext (planeVec.apply_symm_apply _) (planeVec.apply_symm_apply _))⟩
    simpa only [mem_ofPred, planeVec.symm.norm_map, mem_prod, mem_closedBall_zero_iff] using hv
  · intro q h1 h2
    have h1' : planeVec q.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simpa using h1
    have h2' : planeVec q.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simpa using h2
    refine (hatt (⟨_, h1'⟩, ⟨_, h2'⟩)).trans ?_
    have hq0 : q.1 ≠ 0 := fun e => by simp [e] at h1
    rw [hS ⟨_, h1'⟩ ⟨_, h2'⟩ (Complex.arg q.1)]
    · refine congrArg (fun w => c (T 0 (Complex.arg q.1, w), 1)) ?_
      apply Complex.ext <;> simp
    · rw [Complex.cos_arg hq0, h1]; simp
    · rw [Complex.sin_arg, h1]; simp
  · intro z q h1 h2 he
    simpa using hmeet z _ (hmem q ⟨h1, h2⟩) he

/-- The belt circle of a two-handle is the curve of the dual tube at radius one. -/
theorem outEnd_dualTube {K' : Knot.Link (𝓡 3) X'.carrier 1} {W : BasedCobordism X X'}
    {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {T' : Knot.Tube K'}
    (hc : Continuous c) (hd : W.IsDualTube T c T') (t θ : ℝ) :
    W.bordism.outEnd (T' 0 (t, Complex.exp ((θ : ℂ) * Complex.I))) =
      c (T 0 (θ - t, Complex.exp (((-t : ℝ) : ℂ) * Complex.I)), 1) := by
  have h1 : ∀ θ : ℝ, Tendsto (fun u : ℝ => Complex.exp (Complex.exp u + (θ : ℂ) * Complex.I)) atBot
      (𝓝 (Complex.exp ((θ : ℂ) * Complex.I))) := fun θ => by
    refine (Complex.continuous_exp.tendsto _).comp ?_
    have h2 : Tendsto (fun u : ℝ => Complex.exp u) atBot (𝓝 0) := by
      simpa [comp_def] using (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
    simpa using h2.add_const ((θ : ℂ) * Complex.I)
  refine tendsto_nhds_unique (f := fun u : ℝ => W.bordism.outEnd
    (T' 0 (t, Complex.exp (Complex.exp u + (θ : ℂ) * Complex.I)))) (l := atBot) ?_ ?_
  · exact ((W.bordism.outEnd.continuous.comp (T'.continuous 0)).tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (h1 θ))
  · refine Tendsto.congr (fun u => (hd t u θ).symm) ?_
    exact ((hc.tendsto _).comp (((T.continuous 0).tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (h1 (-t))) |>.prodMk_nhds tendsto_const_nhds))

/-! ### The sphere -/

/-- The unit sphere of three-space. -/
abbrev TwoSphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The horizontal part of a vector of three-space. -/
def horizontal : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 1)

/-- The real part of the horizontal part is the first coordinate. -/
theorem re_horizontal (v : EuclideanSpace ℝ (Fin 3)) : (horizontal v).re = v 0 := by
  simp [horizontal]

/-- The imaginary part of the horizontal part is the second coordinate. -/
theorem im_horizontal (v : EuclideanSpace ℝ (Fin 3)) : (horizontal v).im = v 1 := by
  simp [horizontal]

/-- The horizontal part of a point of the sphere. -/
def planar (x : TwoSphere) : ℂ := horizontal x

/-- The horizontal part of a point of the sphere depends continuously on it. -/
theorem continuous_planar : Continuous planar :=
  horizontal.continuous.comp continuous_subtype_val

/-- The horizontal part and the height have squares with sum one. -/
theorem norm_planar_sq (x : TwoSphere) : ‖planar x‖ ^ 2 + x.1 2 ^ 2 = 1 := by
  have h : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [planar, Complex.sq_norm, Complex.normSq_apply, re_horizontal, im_horizontal]
  linarith [sq (x.1 0), sq (x.1 1)]

/-- The horizontal part of a point of the sphere has norm at most one. -/
theorem norm_planar_le (x : TwoSphere) : ‖planar x‖ ≤ 1 := by
  nlinarith [norm_planar_sq x, sq_nonneg (x.1 2), norm_nonneg (planar x)]

/-- Points of the same hemisphere with the same horizontal part agree. -/
theorem eq_of_planar_eq {x y : TwoSphere} (h : planar x = planar y)
    (hs : 0 ≤ x.1 2 * y.1 2) : x = y := by
  have h0 : x.1 0 = y.1 0 := by simpa [planar, re_horizontal] using congrArg Complex.re h
  have h1 : x.1 1 = y.1 1 := by simpa [planar, im_horizontal] using congrArg Complex.im h
  have hx := norm_planar_sq x
  have hy := norm_planar_sq y
  rw [h] at hx
  have h2 : x.1 2 = y.1 2 := by
    have hsq : x.1 2 ^ 2 = y.1 2 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · have : x.1 2 * y.1 2 = -(y.1 2) ^ 2 := by rw [h]; ring
      have hy0 : y.1 2 = 0 := by
        have : y.1 2 ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [h, hy0, neg_zero]
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The unit complex number after the time `s` of a half turn. -/
def halfTurn (s : ℝ) : ℂ := Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I)

/-- The size of the fibre coordinate. -/
def fibreSize (s r : ℝ) : ℝ := s + (1 - s) * max 0 (2 * r - 1)

/-- The fibre coordinate. -/
def fibre (s : ℝ) (a : ℂ) : ℂ := fibreSize s ‖a‖ • conj (halfTurn s * a)

/-- A turned unit number has norm one. -/
theorem norm_halfTurn (s : ℝ) : ‖halfTurn s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The half turn starts at one. -/
theorem halfTurn_zero : halfTurn 0 = 1 := by simp [halfTurn]

/-- The half turn ends at minus one. -/
theorem halfTurn_one : halfTurn 1 = -1 := by simp [halfTurn]

/-- The half turn is continuous. -/
theorem continuous_halfTurn : Continuous halfTurn := by
  unfold halfTurn
  fun_prop

/-- The fibre coordinate is continuous. -/
theorem continuous_fibre : Continuous fun p : ℝ × ℂ => fibre p.1 p.2 := by
  unfold fibre fibreSize halfTurn
  have := Complex.continuous_conj
  fun_prop

/-- On the equator the fibre coordinate has norm one. -/
theorem fibreSize_one (s : ℝ) : fibreSize s 1 = 1 := by
  rw [fibreSize]
  norm_num

/-- The size is constant for the last sphere. -/
theorem fibreSize_one_left (r : ℝ) : fibreSize 1 r = 1 := by
  rw [fibreSize, sub_self, zero_mul, add_zero]

/-- In the second handle the size of the fibre coordinate is the time. -/
theorem fibreSize_of_le {s r : ℝ} (h : 2 * r ≤ 1) : fibreSize s r = s := by
  rw [fibreSize, max_eq_left (by linarith), mul_zero, add_zero]

/-- The size of the fibre coordinate is not negative. -/
theorem fibreSize_nonneg {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ fibreSize s r :=
  add_nonneg hs.1 (mul_nonneg (by linarith [hs.2]) (le_max_left _ _))

/-- In the second handle the fibre coordinate has norm at most one. -/
theorem norm_fibre_le {s : ℝ} {a : ℂ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : 2 * ‖a‖ ≤ 1) :
    ‖fibre s a‖ ≤ 1 := by
  rw [fibre, norm_smul, Complex.norm_conj, norm_mul, norm_halfTurn, one_mul, fibreSize_of_le ha,
    Real.norm_of_nonneg hs.1]
  nlinarith [hs.2, norm_nonneg a, hs.1]

/-- Near the north pole the first sphere is the core of the handle. -/
theorem fibre_zero_left {a : ℂ} (ha : 2 * ‖a‖ ≤ 1) : fibre 0 a = (0 : ℝ) • conj a := by
  rw [fibre, fibreSize_of_le ha, zero_smul, zero_smul]

/-- The fibre coordinate of the last sphere. -/
theorem fibre_one_left (a : ℂ) : fibre 1 a = (-1 : ℝ) • conj a := by
  rw [fibre, fibreSize_one_left, halfTurn_one, one_smul, map_mul, map_neg, map_one, neg_smul,
    one_smul, neg_mul, one_mul]

section Family

variable {X₀ X₁ : BasedThreeManifold} {T : Knot.Tube K}
  {K₀ : Knot.Link (𝓡 3) X₀.carrier 1} {T₀ : Knot.Tube K₀}
  {W₀ : BasedCobordism X X₀} {W₁ : BasedCobordism X₀ X₁} {W : BasedCobordism X X₁}
  {c₀ : X.carrier × unitInterval → W₀.bordism.carrier}
  {c₁ : X₀.carrier × unitInterval → W₁.bordism.carrier}
  {h₀ : ℂ × ℂ → W₀.bordism.carrier} {h₁ : ℂ × ℂ → W₁.bordism.carrier}
  {j₀ : W₀.bordism.carrier → W.bordism.carrier} {j₁ : W₁.bordism.carrier → W.bordism.carrier}

/-- The family of spheres: the lower hemisphere is a cocore of the first handle, the upper one the
core of the second handle together with an annulus in the cylinder below it. -/
def sphereMap (T₀ : Knot.Tube K₀) (c₁ : X₀.carrier × unitInterval → W₁.bordism.carrier)
    (h₀ : ℂ × ℂ → W₀.bordism.carrier) (h₁ : ℂ × ℂ → W₁.bordism.carrier)
    (j₀ : W₀.bordism.carrier → W.bordism.carrier) (j₁ : W₁.bordism.carrier → W.bordism.carrier)
    (p : ℝ × TwoSphere) : W.bordism.carrier :=
  if p.2.1 2 ≤ 0 then j₀ (h₀ (halfTurn p.1, planar p.2))
  else if 2 * ‖planar p.2‖ ≤ 1 then j₁ (h₁ (2 * planar p.2, fibre p.1 (planar p.2)))
  else j₁ (c₁ (attach T₀ (2 * planar p.2, fibre p.1 (planar p.2)),
    projIcc 0 1 zero_le_one (2 - 2 * ‖planar p.2‖)))

/-- The lower hemisphere. -/
theorem sphereMap_lower {s : ℝ} {x : TwoSphere} (hx : x.1 2 ≤ 0) :
    sphereMap T₀ c₁ h₀ h₁ j₀ j₁ (s, x) = j₀ (h₀ (halfTurn s, planar x)) :=
  if_pos hx

/-- The cap of the upper hemisphere in the second handle. -/
theorem sphereMap_handle {s : ℝ} {x : TwoSphere} (hx : 0 ≤ x.1 2) (hp : 2 * ‖planar x‖ ≤ 1) :
    sphereMap T₀ c₁ h₀ h₁ j₀ j₁ (s, x) = j₁ (h₁ (2 * planar x, fibre s (planar x))) := by
  have h : ¬ x.1 2 ≤ 0 := fun h => by
    have h0 : x.1 2 = 0 := le_antisymm h hx
    have := norm_planar_sq x
    rw [h0] at this
    nlinarith [norm_nonneg (planar x)]
  exact (if_neg h).trans (if_pos hp)

/-- The annulus of the upper hemisphere in the cylinder, with both of its boundary circles. -/
theorem sphereMap_cylinder (H₀ : IsHandle W₀ T c₀ h₀) (H₁ : IsHandle W₁ T₀ c₁ h₁)
    (hd : W₀.IsDualTube T c₀ T₀) (hg : BordismB.IsGluing W₀.bordism W₁.bordism W.bordism j₀ j₁)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : TwoSphere} (hx : 0 ≤ x.1 2) (hp : 1 ≤ 2 * ‖planar x‖) :
    sphereMap T₀ c₁ h₀ h₁ j₀ j₁ (s, x) =
      j₁ (c₁ (attach T₀ (2 * planar x, fibre s (planar x)),
        projIcc 0 1 zero_le_one (2 - 2 * ‖planar x‖))) := by
  by_cases h : x.1 2 ≤ 0
  · -- on the equator the two hemispheres meet along the belt circle
    have hn : ‖planar x‖ = 1 := by
      have h0 : x.1 2 = 0 := le_antisymm h hx
      have := norm_planar_sq x
      rw [h0] at this
      nlinarith [norm_nonneg (planar x)]
    have ha : planar x = Complex.exp ((Complex.arg (planar x) : ℂ) * Complex.I) := by
      simpa [hn] using (Complex.norm_mul_exp_arg_mul_I (planar x)).symm
    have harg : Complex.arg (halfTurn s) = Real.pi * s := by
      rw [halfTurn, Complex.arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> nlinarith [Real.pi_pos, hs.1, hs.2]
    have hfib : conj (fibre s (planar x)) =
        Complex.exp (((Real.pi * s + Complex.arg (planar x) : ℝ) : ℂ) * Complex.I) := by
      rw [fibre, hn, fibreSize_one, one_smul, Complex.conj_conj]
      nth_rewrite 1 [ha]
      rw [halfTurn, ← Complex.exp_add]
      push_cast
      ring_nf
    have hconj : conj (planar x) =
        Complex.exp (((-Complex.arg (planar x) : ℝ) : ℂ) * Complex.I) := by
      nth_rewrite 1 [ha]
      rw [← Complex.exp_conj]
      simp
    have hout : W₀.bordism.outEnd (attach T₀ (2 * planar x, fibre s (planar x))) =
        h₀ (halfTurn s, planar x) := by
      have h2 : Complex.arg (2 * planar x) = Complex.arg (planar x) := by
        simpa using Complex.arg_real_mul (planar x) (r := 2) two_pos
      rw [H₀.apply_attach _ (norm_halfTurn s) hn.le, attach, attach, hfib, h2,
        outEnd_dualTube H₀.isClosedEmbedding.continuous hd, harg, add_sub_cancel_right, hconj]
    rw [sphereMap_lower h, ← hout, hn, mul_one, sub_self, projIcc_left]
    refine ((hg.eq_iff _ _).2 ⟨_, rfl, ?_⟩)
    exact (H₁.inEnd_eq _).symm
  · by_cases h2 : 2 * ‖planar x‖ ≤ 1
    · rw [sphereMap_handle hx h2, H₁.apply_attach _ (by simp; linarith) (norm_fibre_le hs h2)]
      have : (2 - 2 * ‖planar x‖ : ℝ) = 1 := by linarith
      rw [this, projIcc_right]
      rfl
    · exact (if_neg h).trans (if_neg h2)

/-- The height of a point of the sphere is continuous. -/
theorem continuous_height : Continuous fun p : ℝ × TwoSphere => p.2.1 2 := by fun_prop

/-- The horizontal part is continuous on the family. -/
theorem continuous_planar_snd : Continuous fun p : ℝ × TwoSphere => planar p.2 :=
  continuous_planar.comp continuous_snd

/-- The fibre coordinate is continuous on the family. -/
theorem continuous_fibre_planar : Continuous fun p : ℝ × TwoSphere => fibre p.1 (planar p.2) :=
  continuous_fibre.comp (continuous_fst.prodMk continuous_planar_snd)

/-- The lower hemispheres form a continuous family. -/
theorem continuousOn_lower (H₀ : IsHandle W₀ T c₀ h₀) :
    ContinuousOn (fun p : ℝ × TwoSphere => h₀ (halfTurn p.1, planar p.2)) univ :=
  H₀.continuousOn.comp (f := fun p : ℝ × TwoSphere => (halfTurn p.1, planar p.2))
    ((continuous_halfTurn.comp continuous_fst).prodMk continuous_planar_snd).continuousOn
    fun _ _ => ⟨(norm_halfTurn _).le, norm_planar_le _⟩

/-- The caps in the second handle form a continuous family. -/
theorem continuousOn_handle (H₁ : IsHandle W₁ T₀ c₁ h₁) :
    ContinuousOn (fun p : ℝ × TwoSphere => h₁ (2 * planar p.2, fibre p.1 (planar p.2)))
      {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ 2 * ‖planar p.2‖ ≤ 1} :=
  H₁.continuousOn.comp (f := fun p : ℝ × TwoSphere => (2 * planar p.2, fibre p.1 (planar p.2)))
    ((continuous_const.mul continuous_planar_snd).prodMk continuous_fibre_planar).continuousOn
    fun _ hp => ⟨by simpa using hp.2, norm_fibre_le hp.1 hp.2⟩

/-- The annuli in the cylinder form a continuous family. -/
theorem continuousOn_cylinder (H₁ : IsHandle W₁ T₀ c₁ h₁) :
    ContinuousOn (fun p : ℝ × TwoSphere => c₁ (attach T₀ (2 * planar p.2,
        fibre p.1 (planar p.2)), projIcc 0 1 zero_le_one (2 - 2 * ‖planar p.2‖)))
      {p | 1 ≤ 2 * ‖planar p.2‖} := by
  intro p hp
  have h0 : (2 * planar p.2, fibre p.1 (planar p.2)).1 ≠ 0 := by
    have h1 : (1 : ℝ) ≤ 2 * ‖planar p.2‖ := hp
    intro e
    have h2 : planar p.2 = 0 := by simpa using e
    rw [h2, norm_zero] at h1
    linarith
  have h1 : ContinuousAt (fun p : ℝ × TwoSphere =>
      attach T₀ (2 * planar p.2, fibre p.1 (planar p.2))) p :=
    ContinuousAt.comp (f := fun p : ℝ × TwoSphere => (2 * planar p.2, fibre p.1 (planar p.2)))
      (contMDiffAt_attach T₀ h0).continuousAt
      ((continuous_const.mul continuous_planar_snd).prodMk continuous_fibre_planar).continuousAt
  have h2 : ContinuousAt (fun p : ℝ × TwoSphere =>
      projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * ‖planar p.2‖)) p :=
    (continuous_projIcc.comp
      (continuous_const.sub (continuous_const.mul continuous_planar_snd.norm))).continuousAt
  exact (ContinuousAt.comp (f := fun p : ℝ × TwoSphere =>
    (attach T₀ (2 * planar p.2, fibre p.1 (planar p.2)),
      projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * ‖planar p.2‖)))
    H₁.isClosedEmbedding.continuous.continuousAt (h1.prodMk h2)).continuousWithinAt

/-- The family of spheres is continuous. -/
theorem continuousOn_sphereMap (H₀ : IsHandle W₀ T c₀ h₀) (H₁ : IsHandle W₁ T₀ c₁ h₁)
    (hd : W₀.IsDualTube T c₀ T₀) (hg : BordismB.IsGluing W₀.bordism W₁.bordism W.bordism j₀ j₁) :
    ContinuousOn (sphereMap T₀ c₁ h₀ h₁ j₀ j₁) {p | p.1 ∈ Icc (0 : ℝ) 1} := by
  have hn : Continuous fun p : ℝ × TwoSphere => 2 * ‖planar p.2‖ :=
    continuous_const.mul continuous_planar_snd.norm
  have hcl : IsClosed {p : ℝ × TwoSphere | p.1 ∈ Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage continuous_fst
  have hA : IsClosed {p : ℝ × TwoSphere | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.1 2 ≤ 0} :=
    hcl.inter (isClosed_le continuous_height continuous_const)
  have hB : IsClosed {p : ℝ × TwoSphere |
      (p.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ p.2.1 2) ∧ 2 * ‖planar p.2‖ ≤ 1} :=
    (hcl.inter (isClosed_le continuous_const continuous_height)).inter
      (isClosed_le hn continuous_const)
  have hC : IsClosed {p : ℝ × TwoSphere |
      (p.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ p.2.1 2) ∧ 1 ≤ 2 * ‖planar p.2‖} :=
    (hcl.inter (isClosed_le continuous_const continuous_height)).inter
      (isClosed_le continuous_const hn)
  have cA := ((hg.continuous_left.comp_continuousOn (continuousOn_lower H₀)).mono
    (subset_univ {p : ℝ × TwoSphere | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.1 2 ≤ 0})).congr
      (g := sphereMap T₀ c₁ h₀ h₁ j₀ j₁) fun p hp => sphereMap_lower hp.2
  have cB := ((hg.continuous_right.comp_continuousOn (continuousOn_handle H₁)).mono
    (show {p : ℝ × TwoSphere | (p.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ p.2.1 2) ∧ 2 * ‖planar p.2‖ ≤ 1} ⊆ _ from
      fun p hp => ⟨hp.1.1, hp.2⟩)).congr
      (g := sphereMap T₀ c₁ h₀ h₁ j₀ j₁) fun p hp => sphereMap_handle hp.1.2 hp.2
  have cC := ((hg.continuous_right.comp_continuousOn (continuousOn_cylinder H₁)).mono
    (show {p : ℝ × TwoSphere | (p.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ p.2.1 2) ∧ 1 ≤ 2 * ‖planar p.2‖} ⊆ _ from
      fun p hp => hp.2)).congr
      (g := sphereMap T₀ c₁ h₀ h₁ j₀ j₁) fun p hp =>
        sphereMap_cylinder H₀ H₁ hd hg hp.1.1 hp.1.2 hp.2
  refine (((cA.union_of_isClosed cB hA hB).union_of_isClosed cC (hA.union hB) hC)).mono
    fun p hp => ?_
  rcases le_total (p.2.1 2) 0 with h | h
  · exact Or.inl (Or.inl ⟨hp, h⟩)
  · rcases le_total (2 * ‖planar p.2‖) 1 with h' | h'
    · exact Or.inl (Or.inr ⟨⟨hp, h⟩, h'⟩)
    · exact Or.inr ⟨⟨hp, h⟩, h'⟩

/-- A point of a cylinder that lies in the handle above it is at the top. -/
theorem IsHandle.eq_one_of_eq {W : BasedCobordism X X'} {T : Knot.Tube K}
    {c : X.carrier × unitInterval → W.bordism.carrier} {h : ℂ × ℂ → W.bordism.carrier}
    (H : IsHandle W T c h) {z : X.carrier × unitInterval} {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 1)
    (h2 : ‖q.2‖ ≤ 1) (he : h q = c z) : z.2 = 1 := by
  have h3 := H.norm_eq_one z q h1 h2 he.symm
  rw [H.apply_attach q h3 h2] at he
  exact (congrArg Prod.snd (H.isClosedEmbedding.injective he)).symm

/-- The open upper hemispheres do not meet the first cobordism. -/
theorem sphereMap_notMem_range (H₀ : IsHandle W₀ T c₀ h₀) (H₁ : IsHandle W₁ T₀ c₁ h₁)
    (hd : W₀.IsDualTube T c₀ T₀) (hg : BordismB.IsGluing W₀.bordism W₁.bordism W.bordism j₀ j₁)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : TwoSphere} (hx : 0 < x.1 2) (w : W₀.bordism.carrier) :
    j₀ w ≠ sphereMap T₀ c₁ h₀ h₁ j₀ j₁ (s, x) := by
  intro he
  rcases le_total (2 * ‖planar x‖) 1 with hp | hp
  · rw [sphereMap_handle hx.le hp] at he
    obtain ⟨y, -, hy⟩ := (hg.eq_iff _ _).1 he
    have h := H₁.eq_one_of_eq (by simpa using hp) (norm_fibre_le hs hp)
      (hy.trans (H₁.inEnd_eq y))
    exact zero_ne_one h
  · rw [sphereMap_cylinder H₀ H₁ hd hg hs hx.le hp] at he
    obtain ⟨y, -, hy⟩ := (hg.eq_iff _ _).1 he
    have h := congrArg (fun z => ((Prod.snd z : unitInterval) : ℝ))
      (H₁.isClosedEmbedding.injective (hy.trans (H₁.inEnd_eq y)))
    have hn := norm_planar_le x
    have hmem : (2 - 2 * ‖planar x‖ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h' : (2 - 2 * ‖planar x‖ : ℝ) = 0 := by
      simpa [projIcc_of_mem zero_le_one hmem] using h
    have := norm_planar_sq x
    rw [show ‖planar x‖ = 1 by linarith] at this
    nlinarith

/-- Common points of two spheres of the family. -/
theorem eq_of_sphereMap_eq (H₀ : IsHandle W₀ T c₀ h₀) (H₁ : IsHandle W₁ T₀ c₁ h₁)
    (hd : W₀.IsDualTube T c₀ T₀) (hg : BordismB.IsGluing W₀.bordism W₁.bordism W.bordism j₀ j₁)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) {x x' : TwoSphere}
    (h : sphereMap T₀ c₁ h₀ h₁ j₀ j₁ (s, x) = sphereMap T₀ c₁ h₀ h₁ j₀ j₁ (s', x')) :
    x = x' ∧ (halfTurn s = halfTurn s' ∨
      fibreSize s ‖planar x‖ • halfTurn s = fibreSize s' ‖planar x‖ • halfTurn s' ∨
        planar x = 0 ∧ 0 < x.1 2) := by
  have key : ∀ a : ℂ, fibre s a = fibre s' a → a ≠ 0 →
      fibreSize s ‖a‖ • halfTurn s = fibreSize s' ‖a‖ • halfTurn s' := fun a he ha => by
    have h1 := congrArg conj he
    simp only [fibre, Complex.real_smul, map_mul, Complex.conj_conj, Complex.conj_ofReal,
      ← mul_assoc] at h1
    rw [Complex.real_smul, Complex.real_smul]
    exact mul_right_cancel₀ ha h1
  rcases le_or_gt (x.1 2) 0 with hx | hx <;> rcases le_or_gt (x'.1 2) 0 with hx' | hx'
  · rw [sphereMap_lower hx, sphereMap_lower hx'] at h
    have h1 := H₀.injOn ⟨(norm_halfTurn s).le, norm_planar_le x⟩
      ⟨(norm_halfTurn s').le, norm_planar_le x'⟩ (hg.injective_left h)
    rw [Prod.mk.injEq] at h1
    exact ⟨eq_of_planar_eq h1.2 (mul_nonneg_of_nonpos_of_nonpos hx hx'), Or.inl h1.1⟩
  · rw [sphereMap_lower hx] at h
    exact absurd h (sphereMap_notMem_range H₀ H₁ hd hg hs' hx' _)
  · rw [sphereMap_lower hx'] at h
    exact absurd h.symm (sphereMap_notMem_range H₀ H₁ hd hg hs hx _)
  · suffices hpl : planar x = planar x' ∧ fibre s (planar x) = fibre s' (planar x') by
      refine ⟨eq_of_planar_eq hpl.1 (mul_nonneg hx.le hx'.le), Or.inr ?_⟩
      by_cases h0 : planar x = 0
      · exact Or.inr ⟨h0, hx⟩
      · exact Or.inl (key _ (hpl.2.trans (by rw [hpl.1])) h0)
    have hne : ∀ {s s' : ℝ} {x x' : TwoSphere}, s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
        0 < x.1 2 → 0 < x'.1 2 → 2 * ‖planar x‖ ≤ 1 → 1 < 2 * ‖planar x'‖ →
        sphereMap T₀ c₁ h₀ h₁ j₀ j₁ (s, x) ≠ sphereMap T₀ c₁ h₀ h₁ j₀ j₁ (s', x') := by
      intro s s' x x' hs hs' hx hx' hp hp' h
      rw [sphereMap_handle hx.le hp, sphereMap_cylinder H₀ H₁ hd hg hs' hx'.le hp'.le] at h
      have h1 := congrArg Subtype.val (H₁.eq_one_of_eq (by simpa using hp) (norm_fibre_le hs hp)
        (hg.injective_right h))
      have hn := norm_planar_le x'
      have hmem : (2 - 2 * ‖planar x'‖ : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h' : (2 - 2 * ‖planar x'‖ : ℝ) = 1 := by
        simpa [projIcc_of_mem zero_le_one hmem] using h1
      linarith
    rcases le_or_gt (2 * ‖planar x‖) 1 with hp | hp <;>
      rcases le_or_gt (2 * ‖planar x'‖) 1 with hp' | hp'
    · rw [sphereMap_handle hx.le hp, sphereMap_handle hx'.le hp'] at h
      have h1 := H₁.injOn ⟨by simpa using hp, norm_fibre_le hs hp⟩
        ⟨by simpa using hp', norm_fibre_le hs' hp'⟩ (hg.injective_right h)
      rw [Prod.mk.injEq] at h1
      exact ⟨by simpa using h1.1, h1.2⟩
    · exact absurd h (hne hs hs' hx hx' hp hp')
    · exact absurd h.symm (hne hs' hs hx' hx hp' hp)
    · rw [sphereMap_cylinder H₀ H₁ hd hg hs hx.le hp.le,
        sphereMap_cylinder H₀ H₁ hd hg hs' hx'.le hp'.le] at h
      have h1 := H₁.isClosedEmbedding.injective (hg.injective_right h)
      rw [Prod.mk.injEq] at h1
      have h2 := congrArg (handleCoord T₀) h1.1
      rw [handleCoord_attach, handleCoord_attach, Prod.mk.injEq] at h2
      refine ⟨?_, h2.2⟩
      have hmem : ∀ x : TwoSphere, 1 < 2 * ‖planar x‖ →
          (2 - 2 * ‖planar x‖ : ℝ) ∈ Icc (0 : ℝ) 1 := fun x hp =>
        ⟨by linarith [norm_planar_le x], by linarith⟩
      have h3 : (2 - 2 * ‖planar x‖ : ℝ) = 2 - 2 * ‖planar x'‖ := by
        have := congrArg Subtype.val h1.2
        rwa [projIcc_of_mem zero_le_one (hmem x hp),
          projIcc_of_mem zero_le_one (hmem x' hp')] at this
      have h4 : ‖2 * planar x‖ = ‖2 * planar x'‖ := by
        rw [norm_mul, norm_mul]
        congr 1
        linarith
      have h5 : 2 * planar x = 2 * planar x' := by
        rw [← Complex.norm_mul_exp_arg_mul_I (2 * planar x),
          ← Complex.norm_mul_exp_arg_mul_I (2 * planar x'), h4, h2.1]
      simpa using h5

end Family

/-! ### The sign of the common point -/

open FloerTheory.NegativeDefinite.TraceSquare (planes planes_apply preservesAt_handle
  handle_notMem_range inEnd_eq)

/-- The north pole of the sphere. -/
def north : TwoSphere := ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The north pole has horizontal part zero. -/
theorem planar_north : planar north = 0 := by
  apply Complex.ext <;> simp [planar, north, re_horizontal, im_horizontal]

/-- The north pole has height one. -/
theorem north_height : north.1 2 = 1 := by simp [north]

/-- The horizontal part is a chart of the sphere near the north pole. -/
theorem bijective_mfderiv_planar :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) planar north ∧
      Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) planar north) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : HasMFDerivAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : TwoSphere → EuclideanSpace ℝ (Fin 3)) north _ :=
    ((contMDiff_coe_sphere (m := 1) (n := 2) north).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hp : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) planar north (horizontal.comp _) :=
    (horizontal.hasMFDerivAt (x := (north : EuclideanSpace ℝ (Fin 3)))).comp north hc
  refine ⟨hp.mdifferentiableAt, ?_⟩
  rw [hp.mfderiv]
  have hinj : Function.Injective (horizontal.comp
      (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : TwoSphere → EuclideanSpace ℝ (Fin 3)) north)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    let w : EuclideanSpace ℝ (Fin 3) :=
      mvfderiv (𝓡 2) ((↑) : TwoSphere → EuclideanSpace ℝ (Fin 3)) north v
    have hv' : horizontal w = 0 := hv
    have hr : w ∈ (ℝ ∙ (north : EuclideanSpace ℝ (Fin 3)))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := 2) north]
      exact ⟨v, rfl⟩
    have h0 : w 0 = 0 := (re_horizontal w).symm.trans (by rw [hv', Complex.zero_re])
    have h1 : w 1 = 0 := (im_horizontal w).symm.trans (by rw [hv', Complex.zero_im])
    have h2 : w 2 = 0 := by
      have := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hr
      rw [north, EuclideanSpace.inner_single_left] at this
      simpa using this
    refine injective_mvfderiv_subtypeVal_sphere (n := 2) north (Eq.trans ?_ (map_zero _).symm)
    show w = 0
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine ⟨hinj, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ from (horizontal.comp
      (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : TwoSphere → EuclideanSpace ℝ (Fin 3)) north)).toLinearMap))
    ?_).1 hinj
  simp

/-- The linear surfaces `a ↦ (2 a, r (conj a))` of four-space. -/
def linearSurface (r : ℝ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => !₂[2 * a.re, 2 * a.im, r * a.re, -(r * a.im)]
      map_add' := fun a b => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun t a => by ext k; fin_cases k <;> simp <;> ring }

/-- The coordinates of the linear surfaces. -/
theorem linearSurface_apply (r : ℝ) (a : ℂ) :
    linearSurface r a = !₂[2 * a.re, 2 * a.im, r * a.re, -(r * a.im)] :=
  rfl

/-- The two complex coordinates of the linear surfaces. -/
theorem planes_linearSurface (r : ℝ) (a : ℂ) :
    planes (linearSurface r a) = (planeVec (2 * a), planeVec (r • conj a)) := by
  rw [planes_apply, linearSurface_apply]
  refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;> simp

/-- The first and the last linear surface have determinant `-4`. -/
theorem det_linearSurface : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
    ![linearSurface 0 1, linearSurface 0 Complex.I, linearSurface (-1) 1,
      linearSurface (-1) Complex.I] < 0 := by
  rw [Module.Basis.det_apply, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Module.Basis.toMatrix, linearSurface_apply]

/-- The fibre coordinate near the north pole of the first and of the last sphere. -/
theorem eventually_fibre_eq : ∀ᶠ x : TwoSphere in 𝓝 north, 0 ≤ x.1 2 ∧ 2 * ‖planar x‖ ≤ 1 := by
  have h1 : ContinuousAt (fun x : TwoSphere => x.1 2) north := by fun_prop
  have h2 : ContinuousAt (fun x : TwoSphere => 2 * ‖planar x‖) north :=
    (continuous_const.mul continuous_planar.norm).continuousAt
  have h3 : (0 : ℝ) < north.1 2 := by
    rw [north_height]
    exact one_pos
  have h4 : 2 * ‖planar north‖ < 1 := by
    rw [planar_north, norm_zero, mul_zero]
    exact one_pos
  exact ((h1.eventually (lt_mem_nhds h3)).and (h2.eventually (gt_mem_nhds h4))).mono
    fun x hx => ⟨hx.1.le, hx.2.le⟩

section Main

variable {X₀ X₁ : BasedThreeManifold} {T : Knot.Tube K} {K₀ : Knot.Link (𝓡 3) X₀.carrier 1}
  {T₀ : Knot.Tube K₀} {W₀ : BasedCobordism X X₀} {W₁ : BasedCobordism X₀ X₁}
  {W : BasedCobordism X X₁} {c₀ : X.carrier × unitInterval → W₀.bordism.carrier}
  {c₁ : X₀.carrier × unitInterval → W₁.bordism.carrier}

/-- **The sphere of square `-1`.**  Let `W₀` be the two-handle cobordism of a framed knot and `W₁`
that of the dual knot with the framing that continues the surgery triangle.  In their composite
there are two homotopic, topologically embedded spheres that meet in one point, with sign
`-1`. -/
theorem exists_intersectionNumber_eq_neg_one (h₀ : W₀.IsTwoHandle T c₀)
    (hd : W₀.IsDualTube T c₀ T₀) (h₁ : W₁.IsTwoHandle T₀ c₁)
    (hW : BasedCobordism.IsComposite W₀ W₁ W) :
    ∃ σ σ' : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, W.bordism.carrier),
      σ.Homotopic σ' ∧ Injective σ ∧ Injective σ' ∧ (∃ x, ∀ a b, σ a = σ' b ↔ a = x ∧ b = x) ∧
      ∀ o : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Manifold.intersectionNumber o o W.bordism.orientation σ σ' = -1 := by
  obtain ⟨-, -, S₀, k₀, -, hS₀, htr₀, -⟩ := h₀
  obtain ⟨-, -, S₁, k₁, -, hS₁, htr₁, -⟩ := h₁
  obtain ⟨j₀, j₁, -, -, hg, -⟩ := hW
  have H₀ := isHandle_of_isTraceWith hS₀ htr₀
  have H₁ := isHandle_of_isTraceWith hS₁ htr₁
  have hF := continuousOn_sphereMap H₀ H₁ hd hg
  set F : ℝ × TwoSphere → W.bordism.carrier := sphereMap T₀ c₁
    (fun q => k₀ (planeVec q.1, planeVec q.2)) (fun q => k₁ (planeVec q.1, planeVec q.2)) j₀ j₁
    with hFdef
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcont : ∀ s ∈ Icc (0 : ℝ) 1, Continuous fun x => F (s, x) := fun s hs =>
    hF.comp_continuous (continuous_const.prodMk continuous_id) fun _ => hs
  have hmeet : ∀ a b, F (0, a) = F (1, b) → a = north ∧ b = north := by
    intro a b hab
    obtain ⟨rfl, h⟩ := eq_of_sphereMap_eq H₀ H₁ hd hg h0 h1 hab
    rw [halfTurn_zero, halfTurn_one, fibreSize_one_left, one_smul] at h
    rcases h with h | h | ⟨h, hpos⟩
    · exact absurd (congrArg Complex.re h) (by norm_num)
    · have h2 := congrArg Complex.re h
      rw [Complex.real_smul, mul_one, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h2
      linarith [fibreSize_nonneg (r := ‖planar a‖) h0]
    · have h2 : a = north := eq_of_planar_eq (h.trans planar_north.symm) (by
        rw [north_height, mul_one]
        exact hpos.le)
      exact ⟨h2, h2⟩
  have hnear : ∀ s, (fun x => F (s, x)) =ᶠ[𝓝 north] fun x =>
      j₁ (k₁ (planeVec (2 * planar x), planeVec (fibre s (planar x)))) := fun s =>
    eventually_fibre_eq.mono fun x hx => sphereMap_handle hx.1 hx.2
  refine ⟨⟨fun x => F (0, x), hcont 0 h0⟩, ⟨fun x => F (1, x), hcont 1 h1⟩,
    ⟨{ toFun := fun p => F (p.1, p.2)
       continuous_toFun := hF.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) fun p => p.1.2
       map_zero_left := fun x => rfl
       map_one_left := fun x => rfl }⟩, ?_, ?_, ⟨north, fun a b => ⟨hmeet a b, ?_⟩⟩, fun o => ?_⟩
  · exact fun a b hab => (eq_of_sphereMap_eq H₀ H₁ hd hg h0 h0 hab).1
  · exact fun a b hab => (eq_of_sphereMap_eq H₀ H₁ hd hg h1 h1 hab).1
  · rintro ⟨rfl, rfl⟩
    refine (hnear 0).self_of_nhds.trans (Eq.trans ?_ (hnear 1).self_of_nhds.symm)
    simp only [planar_north, fibre, mul_zero, map_zero, smul_zero]
  · have hq : planes (0 : EuclideanSpace ℝ (Fin 4)) ∈
        ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [map_zero]
      exact ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩
    obtain ⟨hk, hko⟩ := preservesAt_handle (W := W₁.bordism) htr₁ hq
    have hw : k₁ (planes 0) ∉ W₁.bordism.inCollar '' {p | p.1.1 0 = 0} := by
      rw [W₁.bordism.image_inCollar_zero]
      rintro ⟨y, hy⟩
      exact handle_notMem_range (W := W₁.bordism) htr₁ ⟨hq.1, ball_subset_closedBall hq.2⟩
        ⟨(y, 0), (inEnd_eq (W := W₁.bordism) htr₁ y).symm.trans hy⟩
    have hjd := (hg.isLocalDiffeomorphAt_right _ hw).mdifferentiableAt (by simp)
    refine (Manifold.intersectionNumber_eq_single o o _ north north hmeet).trans
      (intersectionSign_eq_neg_one_of_det_neg o _ bijective_mfderiv_planar.1
        bijective_mfderiv_planar.2 planar_north (Φ := fun y => j₁ (k₁ (planes y)))
        (hjd.comp (0 : EuclideanSpace ℝ (Fin 4)) hk)
        (Manifold.Orientation.PreservesAt.comp (f := fun y => k₁ (planes y)) (g := j₁) (x := 0)
          (hg.preservesAt_right _ hw) hko hjd hk) det_linearSurface ?_ ?_)
    · filter_upwards [hnear 0, eventually_fibre_eq] with x hx hx'
      rw [hx, planes_linearSurface, fibre_zero_left hx'.2]
    · filter_upwards [hnear 1] with x hx
      rw [hx, planes_linearSurface, fibre_one_left]

end Main

end Supplements.SurgerySphere
