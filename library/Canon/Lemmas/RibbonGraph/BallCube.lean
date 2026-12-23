/-
Oriented cubes around a ball of an oriented 3-manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Skein.Module.RibbonCoefficients
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Oriented cubes around a ball

Let `ψ` be a local diffeomorphism from Euclidean space to an oriented 3-manifold which is injective
on the closed unit ball, and let `K` be a closed set which misses one point of the image of the unit
sphere.  An inversion with its centre at that point carries the ball to a half-space, and the part
of `K` in the ball to a bounded set.  So there is an oriented coordinate cube whose lower half is the
part in the cube of the ball, and which contains all of `K` in the ball, close to its axis.

## Main results

* `RibbonGraphB.exists_orientedCube_of_ball`: this cube.
-/

open Set Metric EuclideanGeometry
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace RibbonGraphB

/-! ### The inversion which opens a ball -/

section Inversion

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {s p : F}

/-- The inversion of radius `√2` with its centre on the unit sphere exchanges the sphere and a
plane. -/
theorem norm_sq_inversion_sqrt_two (hs : ‖s‖ = 1) (hp : p ≠ s) :
    ‖inversion s √2 p‖ ^ 2 = 1 + 4 * ⟪s, p⟫ / ‖p - s‖ ^ 2 := by
  have h0 : ‖p - s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hp))
  have h1 : inversion s √2 p = (2 / ‖p - s‖ ^ 2) • (p - s) + s := by
    rw [inversion, dist_eq_norm, div_pow, Real.sq_sqrt zero_le_two, vsub_eq_sub, vadd_eq_add]
  rw [h1, norm_add_sq_real, norm_smul, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    hs, mul_pow, real_inner_comm, Real.norm_eq_abs, sq_abs]
  simp only [conj_trivial]
  field_simp
  ring

/-- The inversion which opens the unit ball carries the points below the plane into the ball. -/
theorem norm_inversion_sqrt_two_lt (hs : ‖s‖ = 1) (hp : p ≠ s) :
    ‖inversion s √2 p‖ < 1 ↔ ⟪s, p⟫ < 0 := by
  have h0 : 0 < ‖p - s‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hp)
    positivity
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_inversion_sqrt_two hs hp, add_lt_iff_neg_left,
    div_lt_iff₀ h0, zero_mul]
  constructor <;> intro h <;> linarith

/-- The inversion which opens the unit ball carries the closed ball below the plane. -/
theorem norm_inversion_sqrt_two_le (hs : ‖s‖ = 1) (hp : p ≠ s) :
    ‖inversion s √2 p‖ ≤ 1 ↔ ⟪s, p⟫ ≤ 0 := by
  have h0 : 0 < ‖p - s‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hp)
    positivity
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_inversion_sqrt_two hs hp, add_le_iff_nonpos_right,
    div_le_iff₀ h0, zero_mul]
  constructor <;> intro h <;> linarith

end Inversion

/-- An increasing function which is `-L` at `0` and zero at `1 / 2`, and stays below `η`. -/
theorem exists_halfHeight {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ StrictMono u ∧ (∀ z, deriv u z ≠ 0) ∧ (∀ z, u z < η) ∧
      u 0 = -L ∧ u (1 / 2) = 0 := by
  have hLη : 0 < L + η := by positivity
  have hk : 0 < 2 * Real.log ((L + η) / η) := by
    refine mul_pos two_pos (Real.log_pos ?_)
    rw [lt_div_iff₀ hη]
    linarith
  generalize hkd : 2 * Real.log ((L + η) / η) = k at hk
  refine ⟨fun z => η - (L + η) * Real.exp (-(k * z)), ?_, fun a b hab => ?_, fun z => ?_,
    fun z => ?_, ?_, ?_⟩
  · fun_prop
  · have := Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left hab hk))
    have := mul_lt_mul_of_pos_left this hLη
    show η - _ < η - _
    linarith
  · have h : HasDerivAt (fun z => η - (L + η) * Real.exp (-(k * z)))
        (-((L + η) * (Real.exp (-(k * z)) * -(k * 1)))) z :=
      ((((hasDerivAt_id z).const_mul k).fun_neg.exp).const_mul (L + η)).const_sub η
    rw [h.deriv]
    have := Real.exp_pos (-(k * z))
    have : 0 < (L + η) * (Real.exp (-(k * z)) * k) := by positivity
    intro h0
    linarith
  · have := mul_pos hLη (Real.exp_pos (-(k * z)))
    show η - _ < η
    linarith
  · simp
  · have h : Real.exp (-(k * (1 / 2))) = η / (L + η) := by
      rw [← hkd, show -(2 * Real.log ((L + η) / η) * (1 / 2)) = -Real.log ((L + η) / η) by ring,
        Real.exp_neg, Real.exp_log (by positivity), inv_div]
    show η - (L + η) * _ = 0
    rw [h, mul_div_cancel₀ _ hLη.ne', sub_self]

/-! ### The cube in Euclidean space -/

/-- A map of space onto a neighbourhood of the closed unit ball without a point `s` of the unit
sphere: the points of height less than `1 / 2` are those which go to the ball, and the points far
from the axis or of height at most zero go near `s`. -/
theorem exists_openedBall {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) {δ r ε : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ g : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g ∧
      Function.Injective g ∧ (∀ x, ‖g x‖ < 1 + δ) ∧ (∀ x, ‖g x‖ < 1 ↔ x.2.2 < 1 / 2) ∧
      (∀ x, g x ∉ ball s r → |x.1 - 1 / 2| < ε ∧ |x.2.1 - 1 / 2| < ε ∧ 0 < x.2.2) ∧
      closedBall 0 1 \ ball s r ⊆ g '' openCube := by
  -- a basis whose last vector is `s`
  obtain ⟨B, hB⟩ : ∃ B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), B 2 = s := by
    have hv : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict fun _ => s) :=
      ⟨fun _ => hs, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
      (by simp)
    exact ⟨B, hB 2 rfl⟩
  let A : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    spaceCoord.toContinuousLinearEquiv.trans
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.trans B.repr.symm.toContinuousLinearEquiv)
  have hA (v : ℝ × ℝ × ℝ) (i : Fin 3) : ⟪B i, A v⟫ = spaceCoord v i := by
    rw [← B.repr_apply_apply]
    show B.repr (B.repr.symm _) i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  -- the coordinates of a point are at most its norm
  have hAn (v : ℝ × ℝ × ℝ) (i : Fin 3) : |spaceCoord v i| ≤ ‖A v‖ := by
    have h := abs_real_inner_le_norm (B i) (A v)
    rwa [hA, B.orthonormal.1 i, one_mul] at h
  have hAs (v : ℝ × ℝ × ℝ) : ⟪s, A v⟫ = v.2.2 := hB ▸ hA v 2
  -- the sizes
  obtain ⟨η, hη, hη2, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 16 * η ≤ δ :=
    ⟨min (1 / 2) (δ / 16), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 2 : ℝ) (δ / 16)]⟩
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ 2 / r < R - 1 :=
    ⟨2 / r + 2, by positivity, by linarith⟩
  obtain ⟨L, hL0, hLR, hLε⟩ : ∃ L : ℝ, 0 < L ∧ R ≤ L ∧ R ≤ 2 * L * ε :=
    ⟨max R (R / (2 * ε)), lt_max_of_lt_left hR0, le_max_left _ _, by
      have h := le_max_right R (R / (2 * ε))
      rw [div_le_iff₀ (by positivity)] at h
      linarith⟩
  obtain ⟨u, hu, humono, hud, huη, hu0, huh⟩ := exists_halfHeight hL0 hη
  let Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (2 * L * x.1 - L, 2 * L * x.2.1 - L, u x.2.2)
  have hne (x : ℝ × ℝ × ℝ) : A (Q x) ≠ s := fun h => by
    have h1 := hAs (Q x)
    rw [h, real_inner_self_eq_norm_sq, hs] at h1
    have h2 : u x.2.2 < η := huη x.2.2
    have h3 : (1 : ℝ) ^ 2 = u x.2.2 := h1
    linarith
  -- far away points go near `s`
  have hfar {p : EuclideanSpace ℝ (Fin 3)} (hp : R ≤ ‖p‖) : inversion s √2 p ∈ ball s r := by
    have h1 : R - 1 ≤ dist p s := by
      have := norm_sub_norm_le p s
      rw [hs, ← dist_eq_norm] at this
      linarith
    have h2 : 0 < dist p s := lt_of_lt_of_le ((by positivity : 0 < 2 / r).trans hR) h1
    rw [mem_ball, dist_inversion_center, Real.sq_sqrt zero_le_two, div_lt_iff₀ h2]
    have h3 := hR.trans_le h1
    rw [div_lt_iff₀ hr] at h3
    linarith
  refine ⟨fun x => inversion s √2 (A (Q x)), fun x => ?_, ?_, fun x => ?_, fun x => ?_,
    fun x hx => ?_, fun b hb => ?_⟩
  · have hQ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Q x := by
      have hd : HasFDerivAt Q (((2 * L) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (((2 * L) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (deriv u x.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) x :=
        ((hasFDerivAt_fst.const_mul (2 * L)).sub_const L).prodMk
          (((hasFDerivAt_snd.fst.const_mul (2 * L)).sub_const L).prodMk
            ((hu.differentiable (by simp) x.2.2).hasDerivAt.comp_hasFDerivAt x
              hasFDerivAt_snd.snd))
      refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (Filter.Eventually.of_forall fun y => ContDiff.contDiffAt (by fun_prop)) hd ?_
      have hL2 : 2 * L ≠ 0 := by positivity
      refine ⟨?inj, LinearMap.surjective_of_injective (f := (ContinuousLinearMap.toLinearMap _))
        ?inj⟩
      exact fun v w h => Prod.ext (mul_left_cancel₀ hL2 (congrArg Prod.fst h))
        (Prod.ext (mul_left_cancel₀ hL2 (congrArg (fun q => q.2.1) h))
          (mul_left_cancel₀ (hud x.2.2) (congrArg (fun q => q.2.2) h)))
    have hAQ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (A ∘ Q) x := hQ.comp _ _ (A.toDiffeomorph.isLocalDiffeomorph _)
    have hJ : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (inversion s √2) (A (Q x)) := by
      refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective ?_
        (hasFDerivAt_inversion (hne x)) ?_
      · filter_upwards [isOpen_ne.mem_nhds (hne x)] with q hq
        exact contDiffAt_const.inversion contDiffAt_const contDiffAt_id hq
      · have hc : (√2 / dist (A (Q x)) s) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (div_ne_zero (by simp) (dist_ne_zero.2 (hne x)))
        exact (MulAction.bijective₀ hc).comp (LinearIsometryEquiv.bijective _)
    exact hAQ.comp _ _ hJ
  · refine (inversion_injective s (by simp)).comp (A.injective.comp fun x y hxy => ?_)
    have h1 : 2 * L * x.1 - L = 2 * L * y.1 - L := congrArg Prod.fst hxy
    have h2 : 2 * L * x.2.1 - L = 2 * L * y.2.1 - L := congrArg (fun q => q.2.1) hxy
    have h3 : u x.2.2 = u y.2.2 := congrArg (fun q => q.2.2) hxy
    have hL2 : 2 * L ≠ 0 := by positivity
    exact Prod.ext (mul_left_cancel₀ hL2 (by linarith))
      (Prod.ext (mul_left_cancel₀ hL2 (by linarith)) (humono.injective h3))
  · have h1 : 1 - u x.2.2 ≤ ‖A (Q x) - s‖ := by
      have h := neg_le_of_abs_le (abs_real_inner_le_norm s (A (Q x) - s))
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hAs, hs] at h
      linarith
    have h2 : u x.2.2 < η := huη x.2.2
    have h3 : (1 / 2) ^ 2 ≤ ‖A (Q x) - s‖ ^ 2 := by
      refine pow_le_pow_left₀ (by norm_num) (by linarith) 2
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [norm_sq_inversion_sqrt_two hs (hne x), hAs]
    have h4 : 4 * u x.2.2 / ‖A (Q x) - s‖ ^ 2 < 16 * η := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    show 1 + 4 * u x.2.2 / ‖A (Q x) - s‖ ^ 2 < _
    nlinarith
  · rw [norm_inversion_sqrt_two_lt hs (hne x), hAs, ← huh]
    exact humono.lt_iff_lt
  · have h (i : Fin 3) : |spaceCoord (Q x) i| < R := by
      by_contra! hi
      exact hx (hfar (hi.trans (hAn _ i)))
    have hε' {a : ℝ} (ha : |2 * L * a - L| < R) : |a - 1 / 2| < ε := by
      refine lt_of_mul_lt_mul_left (lt_of_lt_of_le ?_ hLε) (by positivity)
      rwa [← abs_of_pos (show 0 < 2 * L by positivity), ← abs_mul,
        show 2 * L * (a - 1 / 2) = 2 * L * a - L by ring]
    refine ⟨hε' (h 0), hε' (h 1), ?_⟩
    by_contra! hz
    have h1 := humono.monotone hz
    have h2 : |u x.2.2| < R := h 2
    rw [hu0] at h1
    linarith [neg_le_abs (u x.2.2)]
  · have hbs : b ≠ s := fun h => hb.2 (h ▸ mem_ball_self hr)
    obtain ⟨v, hv⟩ := A.surjective (inversion s √2 b)
    have hvb : inversion s √2 (A v) = b := by
      rw [hv, inversion_inversion s (by simp)]
    have hvs : A v ≠ s := by
      rw [hv]
      exact fun h => hbs ((inversion_eq_center (by simp)).1 h)
    have h (i : Fin 3) : |spaceCoord v i| < R := by
      by_contra! hi
      exact hb.2 (hvb ▸ hfar (hi.trans (hAn _ i)))
    have h0 : v.2.2 ≤ 0 := by
      rw [← hAs, ← norm_inversion_sqrt_two_le hs hvs, hvb]
      exact mem_closedBall_zero_iff.1 hb.1
    have h2 : |v.2.2| < R := h 2
    obtain ⟨z, hz, hzv⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hu.continuous.continuousOn (show v.2.2 ∈ Icc (u 0) (u (1 / 2)) by
        rw [hu0, huh]
        exact ⟨by linarith [neg_abs_le v.2.2], h0⟩)
    have hz0 : 0 < z := by
      refine hz.1.lt_of_ne fun h => ?_
      rw [← h, hu0] at hzv
      rw [← hzv, abs_neg, abs_of_pos hL0] at h2
      linarith
    have hL2 : 0 < 2 * L := by positivity
    have hmem {a : ℝ} (ha : |a| < R) : (a + L) / (2 * L) ∈ Ioo (0 : ℝ) 1 := by
      rw [abs_lt] at ha
      exact ⟨div_pos (by linarith) hL2, (div_lt_one hL2).2 (by linarith)⟩
    refine ⟨((v.1 + L) / (2 * L), (v.2.1 + L) / (2 * L), z),
      ⟨⟨hmem (h 0), hmem (h 1)⟩, hz0, by linarith [hz.2]⟩, ?_⟩
    refine Eq.trans (congrArg _ (congrArg A ?_)) hvb
    refine Prod.ext ?_ (Prod.ext ?_ hzv)
    · show 2 * L * ((v.1 + L) / (2 * L)) - L = v.1
      rw [mul_div_cancel₀ _ hL2.ne', add_sub_cancel_right]
    · show 2 * L * ((v.2.1 + L) / (2 * L)) - L = v.2.1
      rw [mul_div_cancel₀ _ hL2.ne', add_sub_cancel_right]

/-! ### The cube in a manifold -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A local diffeomorphism of space which is injective is an oriented cube, or becomes one after
the reflection of the cube in its first coordinate. -/
theorem isOrientedCube_or_comp_reflection {f : ℝ × ℝ × ℝ → M}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f) (hinj : Function.Injective f) :
    IsOrientedCube o f ∨ IsOrientedCube o (f ∘ fun x => (1 - x.1, x.2)) := by
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) o
    (f := f) (n := ∞) (by simp) isPreconnected_univ (fun p _ => hf p) with h | h
  · exact Or.inl ⟨hf.contMDiff, fun p => h p trivial, hinj.injOn⟩
  · have hρ : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => (1 - x.1, x.2)) := by fun_prop
    have hρi : Function.Involutive (fun x : ℝ × ℝ × ℝ => (1 - x.1, x.2)) := fun x => by simp
    refine Or.inr ⟨hf.contMDiff.comp hρ.contMDiff, fun p => ?_, (hinj.comp hρi.injective).injOn⟩
    refine (h _ trivial).of_neg_right.comp ?_ ((hf _).mdifferentiableAt (by simp))
      (hρ.differentiable (by simp) p).mdifferentiableAt
    have hd : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (1 - x.1, x.2)) spaceReflection p :=
      (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd
    refine (Manifold.Orientation.preservesAt_or_neg _ _ ?_).resolve_left
      (not_preservesAt_space_of_det3_neg ?_)
    · rw [mfderiv_eq_fderiv, hd.fderiv]
      exact Function.Involutive.bijective fun x => Prod.ext (neg_neg x.1) rfl
    · rw [hd.fderiv]
      simp [spaceReflection, det3]

/-- **An oriented cube around a ball.**  Let `ψ` be a local diffeomorphism from Euclidean space which
is injective on the closed unit ball, and let the closed set `K` miss the image of a point of the
unit sphere.  There is an oriented cube whose lower half is its part in the image of the open ball,
which contains the part of `K` in the image of the closed ball in its interior, and which meets `K`
only close to its axis and above its bottom. -/
theorem exists_orientedCube_of_ball [T2Space M] {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hinj : InjOn ψ (closedBall 0 1)) {K : Set M} (hK : IsClosed K)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) (hsK : ψ s ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ × ℝ × ℝ → M, IsOrientedCube o β ∧
      (∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β x ∈ ψ '' ball 0 1 ↔ x.2.2 < 1 / 2) ∧
      (∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β x ∈ K →
        |x.1 - 1 / 2| < ε ∧ |x.2.1 - 1 / 2| < ε ∧ 0 < x.2.2) ∧
      K ∩ ψ '' closedBall 0 1 ⊆ β '' openCube := by
  have hc : Continuous ψ := hψ.contMDiff.continuous
  -- `ψ` is injective on a larger ball
  obtain ⟨t, ht, hbt, hti⟩ := hinj.exists_isOpen_superset (isCompact_closedBall 0 1)
    (fun x _ => hc.continuousAt) fun x _ => by
      obtain ⟨Φ, hx, hΦ⟩ := hψ x
      exact ⟨Φ.source, Φ.open_source.mem_nhds hx, Φ.injOn.congr hΦ.symm⟩
  obtain ⟨δ, hδ, hδt⟩ := (isCompact_closedBall 0 1).exists_thickening_subset_open ht hbt
  rw [thickening_closedBall hδ zero_le_one, add_comm] at hδt
  -- near `s` there is no point of `K`
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1
    (hc.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hsK))
  obtain ⟨g, hg, hgi, hgδ, hg1, hgK, hgc⟩ := exists_openedBall hs hδ hr hε
  have hgt (x : ℝ × ℝ × ℝ) : g x ∈ t := hδt (mem_ball_zero_iff.2 (hgδ x))
  have hb (x : ℝ × ℝ × ℝ) : ψ (g x) ∈ ψ '' ball 0 1 ↔ x.2.2 < 1 / 2 := by
    rw [hti.mem_image_iff (ball_subset_closedBall.trans hbt) (hgt x), mem_ball_zero_iff, hg1]
  have hbK (x : ℝ × ℝ × ℝ) (hx : ψ (g x) ∈ K) :
      |x.1 - 1 / 2| < ε ∧ |x.2.1 - 1 / 2| < ε ∧ 0 < x.2.2 := hgK x fun h => hrK h hx
  have hcK : K ∩ ψ '' closedBall 0 1 ⊆ (ψ ∘ g) '' openCube := by
    rintro _ ⟨hxK, b, hb1, rfl⟩
    rw [image_comp]
    exact mem_image_of_mem ψ (hgc ⟨hb1, fun h => hrK h hxK⟩)
  rcases isOrientedCube_or_comp_reflection (o := o) (f := ψ ∘ g)
    (fun x => (hg x).comp _ _ (hψ _)) fun x y h => hgi (hti (hgt x) (hgt y) h) with h | h
  · exact ⟨ψ ∘ g, h, fun x _ => hb x, fun x _ => hbK x, hcK⟩
  · refine ⟨_, h, fun x _ => hb _, fun x _ hx => ?_, fun x hx => ?_⟩
    · obtain ⟨h1, h2⟩ := hbK _ hx
      refine ⟨?_, h2⟩
      rwa [← abs_neg, show -(1 - x.1 - 1 / 2) = x.1 - 1 / 2 by ring] at h1
    · obtain ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, rfl⟩ := hcK hx
      exact ⟨(1 - y.1, y.2), ⟨⟨⟨by linarith [hy1.2], by linarith [hy1.1]⟩, hy2⟩, hy3⟩, by simp⟩

end RibbonGraphB

end
