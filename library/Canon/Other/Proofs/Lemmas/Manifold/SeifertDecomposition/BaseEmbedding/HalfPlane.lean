import Canon.Other.Proofs.Lemmas.Manifold.RiemannSphereOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Adapted.DiscFamilySqueeze
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Adapted.DiscTheorem
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.EulerChar

/-!
# The standard surface as a double of the upper half plane less small discs

The closed upper half of the sphere less small round discs on the vertical lines over `0`, `1`, …
is carried onto the planar region under the standard surface by a Möbius map and a homeomorphism of
the sphere from the disc theorem. Lifted to the two sheets it gives two maps that double it along
its rim.

## Main definitions

* `Canon.BaseEmbedding.holedHalf`, `Canon.BaseEmbedding.holedRim`: the half and its rim.
* `Canon.BaseEmbedding.IsHalfDouble`: two maps that double the half along its rim onto a space.

## Main results

* `Canon.BaseEmbedding.exists_isHalfDouble`: the standard surface is such a double.
-/

noncomputable section

open Set Metric Filter Topology Complex OnePoint Function
open scoped ComplexConjugate

namespace Canon.BaseEmbedding

open RiemannSphere (inversion inversionHomeomorph)

variable {g : ℕ}

/-- The centre of a small disc in the upper half plane. -/
def holeCentre (k : Fin g) : ℂ := ⟨(k : ℕ), 3 / 10⟩

/-- The closed upper half of the sphere. -/
def halfSphere : Set (OnePoint ℂ) := insert ∞ ((↑) '' {z : ℂ | 0 ≤ z.im})

/-- The real circle of the sphere. -/
def halfEdge : Set (OnePoint ℂ) := insert ∞ ((↑) '' {z : ℂ | z.im = 0})

/-- The upper half of the sphere less the small open discs. -/
def holedHalf (g : ℕ) : Set (OnePoint ℂ) :=
  halfSphere \ ⋃ k : Fin g, (↑) '' ball (holeCentre k) (1 / 20)

/-- The rim of the upper half less the small discs. -/
def holedRim (g : ℕ) : Set (OnePoint ℂ) :=
  halfEdge ∪ ⋃ k : Fin g, (↑) '' sphere (holeCentre k) (1 / 20)

/-- Two maps of the upper half less the small discs which make a space its double along the rim. -/
structure IsHalfDouble {S : Type*} [TopologicalSpace S] (g : ℕ) (Φ : Bool → OnePoint ℂ → S) :
    Prop where
  /-- Both maps are continuous. -/
  continuousOn : ∀ b, ContinuousOn (Φ b) (holedHalf g)
  /-- Points are identified only along the rim. -/
  eq_imp : ∀ b b', ∀ p ∈ holedHalf g, ∀ q ∈ holedHalf g,
    Φ b p = Φ b' q → p = q ∧ (b = b' ∨ p ∈ holedRim g)
  /-- The two maps agree on the rim. -/
  eq_of_mem_rim : ∀ b b', ∀ p ∈ holedRim g, Φ b p = Φ b' p
  /-- They cover the space. -/
  exists_eq : ∀ x, ∃ b, ∃ p ∈ holedHalf g, Φ b p = x

/-- The centres of the small discs are at least one apart. -/
theorem one_le_norm_holeCentre_sub {k l : Fin g} (h : k ≠ l) :
    1 ≤ ‖holeCentre k - holeCentre l‖ := by
  refine le_trans ?_ (abs_re_le_norm _)
  have : ((k : ℕ) : ℤ) - (l : ℕ) ≠ 0 := by
    simpa [sub_eq_zero] using Fin.val_ne_of_ne h
  simp only [holeCentre, Complex.sub_re]
  exact_mod_cast Int.one_le_abs this

/-- Points of the small discs are above the axis. -/
theorem im_pos_of_mem_hole {k : Fin g} {z : ℂ} (h : z ∈ closedBall (holeCentre k) (1 / 20)) :
    0 < z.im := by
  have := (abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 h)
  simp only [holeCentre, Complex.sub_im] at this
  linarith [abs_le.1 this]

/-- The rim lies in the half. -/
theorem holedRim_subset : holedRim g ⊆ holedHalf g := by
  rintro p (hp | hp)
  · refine ⟨?_, fun h => ?_⟩
    · rcases hp with rfl | ⟨z, hz, rfl⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_image_of_mem _ (le_of_eq (hz : z.im = 0).symm))
    · obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.1 h
      rcases hp with h0 | ⟨z, hz, hzw⟩
      · exact coe_ne_infty w h0
      · rw [coe_eq_coe] at hzw
        exact (im_pos_of_mem_hole (ball_subset_closedBall hw)).ne' (hzw ▸ hz)
  · obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hp
    refine ⟨mem_insert_of_mem _ (mem_image_of_mem _
      (im_pos_of_mem_hole (sphere_subset_closedBall hz)).le), fun h => ?_⟩
    obtain ⟨l, w, hw, hwz⟩ := mem_iUnion.1 h
    rw [coe_eq_coe] at hwz
    subst hwz
    have hz' := mem_sphere_iff_norm.1 hz
    have hw' := mem_ball_iff_norm.1 hw
    rcases eq_or_ne k l with rfl | hkl
    · linarith
    · have := norm_sub_le_norm_sub_add_norm_sub (holeCentre k) w (holeCentre l)
      rw [norm_sub_rev (holeCentre k) w] at this
      linarith [one_le_norm_holeCentre_sub hkl]

/-- The Möbius map `z ↦ R (z - i) / (z + i)` of the sphere. -/
private def cayley (R : ℝ) (hR : R ≠ 0) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (Homeomorph.addRight I).onePointCongr.trans (inversionHomeomorph.trans
    ((Homeomorph.mulLeft₀ (-2 * I * (R : ℂ)) (by simp [hR, I_ne_zero])).trans
      (Homeomorph.addRight (R : ℂ))).onePointCongr)

private theorem cayley_infty {R : ℝ} (hR : R ≠ 0) : cayley R hR ∞ = ((R : ℂ) : OnePoint ℂ) := by
  simp [cayley, inversionHomeomorph, inversion]

private theorem cayley_coe {R : ℝ} (hR : R ≠ 0) {z : ℂ} (hz : z + I ≠ 0) :
    cayley R hR z = ((-2 * I * R * (z + I)⁻¹ + R : ℂ) : OnePoint ℂ) := by
  simp [cayley, inversionHomeomorph, inversion, hz]

private theorem cayley_neg_I {R : ℝ} (hR : R ≠ 0) : cayley R hR ((-I : ℂ) : OnePoint ℂ) = ∞ := by
  simp [cayley, inversionHomeomorph, inversion]

private theorem sq_norm_cayley {R : ℝ} {z : ℂ} (hz : z + I ≠ 0) :
    ‖-2 * I * R * (z + I)⁻¹ + R‖ ^ 2 = R ^ 2 - 4 * R ^ 2 * z.im / normSq (z + I) := by
  have hn : normSq (z + I) ≠ 0 := (normSq_pos.2 hz).ne'
  have e : -2 * I * R * (z + I)⁻¹ + R = R * (z - I) / (z + I) := by field_simp; ring
  rw [e, Complex.sq_norm, normSq_div, normSq_mul, normSq_ofReal]
  field_simp
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
  ring

/-- The Möbius map carries the upper half to the disc and the real circle to its boundary. -/
private theorem cayley_mem_iff {R : ℝ} (hR : 0 < R) (p : OnePoint ℂ) :
    (cayley R hR.ne' p ∈ (↑) '' closedBall (0 : ℂ) R ↔ p ∈ halfSphere) ∧
      (cayley R hR.ne' p ∈ (↑) '' sphere (0 : ℂ) R ↔ p ∈ halfEdge) := by
  induction p using OnePoint.rec with
  | infty =>
    simp [cayley_infty, halfSphere, halfEdge, abs_of_pos hR]
  | coe z =>
    by_cases hz : z + I = 0
    · obtain rfl := eq_neg_of_add_eq_zero_left hz
      simp [cayley_neg_I, halfSphere, halfEdge]
    · have hn := normSq_pos.2 hz
      simp only [cayley_coe hR.ne' hz, coe_injective.mem_set_image, mem_closedBall_zero_iff,
        mem_sphere_zero_iff_norm, halfSphere, halfEdge, mem_insert_iff, coe_ne_infty, false_or,
        mem_ofPred_eq]
      rw [← sq_le_sq₀ (norm_nonneg _) hR.le, ← sq_eq_sq₀ (norm_nonneg _) hR.le, sq_norm_cayley hz,
        sub_le_self_iff, sub_eq_self]
      refine ⟨⟨fun h => ?_, fun h => by positivity⟩, ?_⟩
      · rw [le_div_iff₀ hn, zero_mul] at h
        exact nonneg_of_mul_nonneg_right h (by positivity)
      · simp [hn.ne', hR.ne']

/-- A homeomorphism of the sphere carries the half less the small discs onto the planar region and
the rim onto its boundary. -/
private theorem exists_homeomorph_holedHalf (g : ℕ) :
    ∃ ξ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      ξ '' holedHalf g = (↑) '' {z : ℂ | ∀ k, 0 ≤ StandardSurface.planeFactor g k z} ∧
      ξ '' holedRim g = (↑) '' {z : ℂ | (∀ k, 0 ≤ StandardSurface.planeFactor g k z) ∧
        ∃ k, StandardSurface.planeFactor g k z = 0} := by
  set R : ℝ := 3 * g + 2 with hRdef
  have hR : 0 < R := by positivity
  set G := cayley R hR.ne' with hG
  set C : Fin g → ℂ := fun k => ((3 * ((k : ℕ) + 1) : ℝ) : ℂ) with hC
  -- the outer disc
  set out : ℂ → OnePoint ℂ := fun w => inversion ((R⁻¹ : ℝ) * w : ℂ) with hout
  have hout_mem : ∀ w : ℂ, ‖w‖ ≤ 1 → out w ∉ (↑) '' ball (0 : ℂ) R := by
    rintro w hw ⟨u, hu, e⟩
    rw [mem_ball_zero_iff] at hu
    rcases eq_or_ne w 0 with rfl | h
    · simp [out, inversion] at e
    · simp only [out, inversion, elim_some, mul_eq_zero, h, ofReal_eq_zero, inv_eq_zero, hR.ne',
        or_self, if_false, coe_eq_coe] at e
      rw [e, norm_inv, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
        inv_lt_iff_one_lt_mul₀ (mul_pos (by positivity) (norm_pos_iff.2 h)), ← mul_assoc,
        mul_inv_cancel₀ hR.ne', one_mul] at hu
      linarith
  have hout_surj : ∀ q ∉ (↑) '' ball (0 : ℂ) R, ∃ w ∈ closedBall (0 : ℂ) 1, out w = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact ⟨0, by simp, by simp [out, inversion]⟩
    | coe u =>
      have hu : R ≤ ‖u‖ := not_lt.1 fun h => hq ⟨u, mem_ball_zero_iff.2 h, rfl⟩
      have hu0 : u ≠ 0 := norm_pos_iff.1 (hR.trans_le hu)
      refine ⟨R * u⁻¹, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, norm_real, norm_inv, Real.norm_of_nonneg hR.le,
          ← div_eq_mul_inv]
        exact div_le_one_of_le₀ hu (norm_nonneg _)
      · simp [out, inversion, hu0, hR.ne']
  have hout_inj : Injective out := fun a b e => by
    have := congrArg inversion e
    simp only [out, RiemannSphere.inversion_inversion, coe_eq_coe] at this
    exact mul_left_cancel₀ (by simp [hR.ne']) this
  have hoc : Continuous out :=
    inversionHomeomorph.continuous.comp (continuous_coe.comp (continuous_const_mul _))
  have haff : ∀ (a b p : ℂ), a ≠ 0 → IsPlaneOrientationPreservingAt (fun w => b + a * w) p :=
    fun a b p ha => (isPlaneOrientationPreservingAt_affine ha b p).congr
      (Eventually.of_forall fun w => by ring)
  have hop : ∀ w, RiemannSphere.orientation.IsPositiveAt out w := fun w =>
    (RiemannSphere.isPositiveAt_inversion _).comp (f := fun w : ℂ => ((R⁻¹ : ℝ) : ℂ) * w)
      ((haff ((R⁻¹ : ℝ) : ℂ) 0 w (by simp [hR.ne'])).congr (Eventually.of_forall fun z => by simp))
      (by fun_prop) univ_mem (inversionHomeomorph.continuous.comp continuous_coe).continuousOn
      (inversionHomeomorph.injective.comp coe_injective).injOn
  -- the small discs
  set small : Fin g → ℂ → OnePoint ℂ := fun k w => G ((holeCentre k + (1 / 20 : ℝ) * w : ℂ))
  set big : Fin g → ℂ → OnePoint ℂ := fun k w => ((C k + w : ℂ) : OnePoint ℂ)
  have hball : ∀ (k : Fin g) (w : ℂ), ‖w‖ ≤ 1 →
      holeCentre k + (1 / 20 : ℝ) * w ∈ closedBall (holeCentre k) (1 / 20) := fun k w hw => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_real]
    norm_num
    linarith
  have hsp : ∀ k, RiemannSphere.orientation.IsPositiveAt (small k) 0 := fun k => by
    set c := holeCentre k
    have hc : c + I ≠ 0 := fun h => by
      have h2 : (3 / 10 : ℝ) + 1 = 0 := by simpa [c, holeCentre] using congrArg Complex.im h
      norm_num at h2
    set F : ℂ → ℂ := fun w => -2 * I * R * (c + (1 / 20 : ℝ) * w + I)⁻¹ + R
    have hd : HasDerivAt F (-2 * I * R * (-((1 / 20 : ℝ) : ℂ) / (c + I) ^ 2)) 0 := by
      have h1 : HasDerivAt (fun w : ℂ => c + (1 / 20 : ℝ) * w + I) ((1 / 20 : ℝ) : ℂ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℂ)).const_mul ((1 / 20 : ℝ) : ℂ)).const_add c).add_const I
      have h2 := h1.inv (by simpa using hc)
      rw [mul_zero, add_zero] at h2
      exact (h2.const_mul _).add_const _
    have hne : ∀ᶠ w in 𝓝 (0 : ℂ), c + (1 / 20 : ℝ) * w + I ≠ 0 :=
      ((by fun_prop : Continuous fun w : ℂ => c + (1 / 20 : ℝ) * w + I).continuousAt).eventually_ne
        (by simpa using hc)
    have hpres : IsPlaneOrientationPreservingAt F 0 := by
      refine isPlaneOrientationPreservingAt_of_hasDerivAt hd ?_ (hne.mono fun w hw => ?_)
      · simp [hR.ne', I_ne_zero, hc]
      · exact ((continuousAt_const.mul ((by fun_prop : Continuous fun w : ℂ =>
          c + (1 / 20 : ℝ) * w + I).continuousAt.inv₀ hw)).add continuousAt_const)
    refine ((RiemannSphere.isPositiveAt_coe (F 0)).comp (f := F) hpres hd.continuousAt univ_mem
      continuous_coe.continuousOn coe_injective.injOn).congr (hne.mono fun w hw => ?_)
    exact (cayley_coe hR.ne' hw).symm
  have hbp : ∀ k, RiemannSphere.orientation.IsPositiveAt (big k) 0 := fun k =>
    (RiemannSphere.isPositiveAt_coe (C k + 0)).comp (f := fun w => C k + w)
      ((haff 1 (C k) 0 one_ne_zero).congr (Eventually.of_forall fun z => by simp)) (by fun_prop)
      univ_mem continuous_coe.continuousOn coe_injective.injOn
  let di : Option (Fin g) → ℂ → OnePoint ℂ := fun a => a.elim out small
  let dj : Option (Fin g) → ℂ → OnePoint ℂ := fun a => a.elim out big
  have hsmall_in : ∀ k w, ‖w‖ ≤ 1 → small k w ∈ (↑) '' ball (0 : ℂ) R := fun k w hw => by
    have him := im_pos_of_mem_hole (hball k w hw)
    have h1 : small k w ∈ (↑) '' closedBall (0 : ℂ) R :=
      (cayley_mem_iff hR _).1.2 (mem_insert_of_mem _ (mem_image_of_mem _ him.le))
    have h2 : small k w ∉ (↑) '' sphere (0 : ℂ) R := fun h => by
      rcases (cayley_mem_iff hR _).2.1 h with h' | ⟨z, hz, hzw⟩
      · exact coe_ne_infty _ h'
      · rw [coe_eq_coe] at hzw
        exact him.ne' (hzw ▸ hz)
    rw [← ball_union_sphere, image_union] at h1
    exact h1.resolve_right h2
  have hbig_in : ∀ k w, ‖w‖ ≤ 1 → big k w ∈ (↑) '' ball (0 : ℂ) R := fun k w hw => by
    refine mem_image_of_mem _ (mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_))
    have : ((k : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast k.2
    rw [hC, norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have sphereT := RiemannSphere.isClosedTopologicalManifold_onePoint
  obtain ⟨Di, hDi⟩ := StringNet.DiscFamily.exists_eqOn_of_disjoint (o := RiemannSphere.orientation)
    sphereT.interior_eq_univ (d := di) (by
      rintro (_ | k)
      exacts [hoc.continuousOn,
        (G.continuous.comp (continuous_coe.comp (by fun_prop))).continuousOn])
    (by
      rintro (_ | k)
      exacts [hout_inj.injOn, (G.injective.comp (coe_injective.comp
        fun a b e => mul_left_cancel₀ (by norm_num) (add_left_cancel e))).injOn])
    (by rintro (_ | k); exacts [hop 0, hsp k]) (by
      rintro (_ | k) (_ | l) hkl <;>
        refine disjoint_left.2 (forall_mem_image.2 fun u hu ⟨w, hw, e⟩ => ?_) <;>
        rw [mem_closedBall_zero_iff] at hu hw
      · exact hkl rfl
      · exact hout_mem u hu ((show small l w = out u from e) ▸ hsmall_in l w hw)
      · exact hout_mem w hw ((show out w = small k u from e) ▸ hsmall_in k u hu)
      · have h1 : (_ : ℂ) = _ := coe_injective (G.injective (show small l w = small k u from e))
        have h2 := hball l w hw
        have h3 := hball k u hu
        rw [mem_closedBall_iff_norm] at h2 h3
        rw [h1] at h2
        have := norm_sub_le_norm_sub_add_norm_sub (holeCentre k)
          (holeCentre k + (1 / 20 : ℝ) * u) (holeCentre l)
        rw [norm_sub_rev (holeCentre k) (_ + _)] at this
        linarith [one_le_norm_holeCentre_sub
          (show k ≠ l from fun h => hkl (congrArg Option.some h))])
  obtain ⟨Dj, hDj⟩ := StringNet.DiscFamily.exists_eqOn_of_disjoint (o := RiemannSphere.orientation)
    sphereT.interior_eq_univ (d := dj) (by
      rintro (_ | k)
      exacts [hoc.continuousOn, (continuous_coe.comp (by fun_prop)).continuousOn])
    (by
      rintro (_ | k)
      exacts [hout_inj.injOn, (coe_injective.comp (add_right_injective (C k))).injOn])
    (by rintro (_ | k); exacts [hop 0, hbp k]) (by
      rintro (_ | k) (_ | l) hkl <;>
        refine disjoint_left.2 (forall_mem_image.2 fun u hu ⟨w, hw, e⟩ => ?_) <;>
        rw [mem_closedBall_zero_iff] at hu hw
      · exact hkl rfl
      · exact hout_mem u hu ((show big l w = out u from e) ▸ hbig_in l w hw)
      · exact hout_mem w hw ((show out w = big k u from e) ▸ hbig_in k u hu)
      · have h1 : C l + w = C k + u := coe_injective e
        have hkl' : ((k : ℕ) : ℤ) - (l : ℕ) ≠ 0 := by
          simpa [sub_eq_zero] using
            Fin.val_ne_of_ne (show k ≠ l from fun h => hkl (congrArg Option.some h))
        have h3 : (3 : ℝ) ≤ ‖C k - C l‖ := by
          rw [hC, ← Complex.ofReal_sub, norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
            abs_of_pos (three_pos : (0 : ℝ) < 3), add_sub_add_right_eq_sub]
          have : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (l : ℕ)| := by exact_mod_cast Int.one_le_abs hkl'
          linarith
        rw [show C k - C l = w - u by linear_combination -h1] at h3
        linarith [norm_sub_le w u])
  obtain ⟨M, -, hM⟩ := StringNet.DiscFamily.exists_isPush_eqOn sphereT Di Dj fun a => by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  have hMd : ∀ a, ∀ w ∈ closedBall (0 : ℂ) 1, M (di a w) = dj a w := fun a w hw => by
    rw [← hDi a hw, ← hDj a hw]
    exact hM a hw
  have hfix : ∀ q ∉ (↑) '' ball (0 : ℂ) R, M q = q := fun q hq => by
    obtain ⟨w, hw, rfl⟩ := hout_surj q hq
    exact hMd none w hw
  have hkeep : ∀ A : Set (OnePoint ℂ), Disjoint A ((↑) '' ball (0 : ℂ) R) → M '' A = A :=
    fun A hA => (image_congr fun q hq => hfix q (disjoint_left.1 hA hq)).trans (image_id' A)
  have hsph : Disjoint (((↑) : ℂ → OnePoint ℂ) '' sphere 0 R)
      ((↑) '' ball (0 : ℂ) R) :=
    disjoint_image_of_injective coe_injective sphere_disjoint_ball
  refine ⟨G.trans M, ?_, ?_⟩
  all_goals rw [show ⇑(G.trans M) = M ∘ G from rfl, image_comp]
  all_goals
    have hGs : G '' halfSphere = (↑) '' closedBall (0 : ℂ) R := by
      ext q
      obtain ⟨p, rfl⟩ := G.surjective q
      rw [G.injective.mem_set_image, (cayley_mem_iff hR p).1]
    have hGe : G '' halfEdge = (↑) '' sphere (0 : ℂ) R := by
      ext q
      obtain ⟨p, rfl⟩ := G.surjective q
      rw [G.injective.mem_set_image, (cayley_mem_iff hR p).2]
    have hMs : M '' (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 R) =
        (↑) '' closedBall (0 : ℂ) R := by
      refine compl_injective ?_
      rw [← image_compl_eq M.bijective]
      exact hkeep _ (disjoint_compl_left.mono_right (image_mono ball_subset_closedBall))
    have hholes : ∀ (k : Fin g) (A : Set ℂ), A ⊆ closedBall 0 1 →
        M '' (G '' ((↑) '' ((fun w => holeCentre k + (1 / 20 : ℝ) * w) '' A))) =
          (↑) '' ((fun w => C k + w) '' A) := fun k A hA => by
      rw [image_image, image_image, image_image, image_image]
      exact image_congr fun w hw => hMd (Option.some k) w (hA hw)
    have hscale : ∀ (k : Fin g),
        (fun w : ℂ => holeCentre k + (1 / 20 : ℝ) * w) '' ball 0 1 =
          ball (holeCentre k) (1 / 20) ∧
        (fun w : ℂ => holeCentre k + (1 / 20 : ℝ) * w) '' sphere 0 1 =
          sphere (holeCentre k) (1 / 20) := fun k => by
      constructor <;> ext u <;>
        simp only [mem_image, mem_ball_iff_norm, mem_sphere_iff_norm, sub_zero] <;>
        refine ⟨?_, fun h => ⟨20 * (u - holeCentre k), ?_, by push_cast; ring⟩⟩ <;>
        first
          | (rintro ⟨w, hw, rfl⟩; rw [add_sub_cancel_left, norm_mul, norm_real]; norm_num; linarith)
          | (rw [norm_mul]; norm_num; linarith)
    have hpf : ∀ (z : ℂ), ((∀ k, 0 ≤ StandardSurface.planeFactor g k z) ↔
        ‖z‖ ≤ R ∧ ∀ k, 1 ≤ ‖z - C k‖) ∧
        ((∃ k, StandardSurface.planeFactor g k z = 0) ↔ ‖z‖ = R ∨ ∃ k, ‖z - C k‖ = 1) := fun z => by
      simp only [Option.forall, Option.exists, StandardSurface.planeFactor_eq,
        StandardSurface.centreDist, StandardSurface.radius, StandardSurface.centre,
        if_true, reduceCtorEq, if_false, one_mul, neg_one_mul, neg_nonneg, sub_nonpos,
        sub_nonneg, neg_eq_zero, sub_eq_zero, ← hRdef, one_pow, Complex.ofReal_zero, sub_zero,
        sq_le_sq₀ (norm_nonneg _) hR.le, sq_eq_sq₀ (norm_nonneg _) hR.le,
        one_le_sq_iff₀ (norm_nonneg _), sq_eq_one_iff, hC]
      refine ⟨trivial, or_congr_right (exists_congr fun k => or_iff_left ?_)⟩
      linarith [norm_nonneg (z - ((3 * (((k : ℕ) : ℝ) + 1) : ℝ) : ℂ))]
  · rw [holedHalf, image_sdiff G.injective, image_sdiff M.injective, hGs, hMs]
    simp only [image_iUnion]
    rw [iUnion_congr fun k => by rw [← (hscale k).1, hholes k _ ball_subset_closedBall]]
    ext q
    induction q using OnePoint.rec with
    | infty => simp
    | coe z =>
      simp [coe_injective.mem_set_image, (hpf z).1, neg_add_eq_sub]
  · rw [holedRim, image_union, image_union, hGe, hkeep _ hsph]
    simp only [image_iUnion]
    rw [iUnion_congr fun k => by rw [← (hscale k).2, hholes k _ sphere_subset_closedBall]]
    ext q
    induction q using OnePoint.rec with
    | infty => simp
    | coe z =>
      simp only [mem_union, mem_iUnion, coe_injective.mem_set_image, mem_ofPred_eq, (hpf z).1,
        (hpf z).2]
      simp only [mem_sphere_zero_iff_norm, image_add_left, mem_preimage, neg_add_eq_sub]
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      rcases h with h | ⟨k, hk⟩
      · refine ⟨h.le, fun k => not_lt.1 fun hk => ?_⟩
        have h1 := hbig_in k (z - C k) hk.le
        simp only [big, add_sub_cancel, coe_injective.mem_set_image, mem_ball_zero_iff] at h1
        linarith
      · have h1 := hbig_in k (z - C k) hk.le
        simp only [big, add_sub_cancel, coe_injective.mem_set_image, mem_ball_zero_iff] at h1
        refine ⟨h1.le, fun l => ?_⟩
        rcases eq_or_ne l k with rfl | hlk
        · exact hk.ge
        · have h3 : (3 : ℝ) ≤ ‖C k - C l‖ := by
            have hne : ((k : ℕ) : ℤ) - (l : ℕ) ≠ 0 := by
              simpa [sub_eq_zero] using Fin.val_ne_of_ne hlk.symm
            rw [hC, ← Complex.ofReal_sub, norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
              abs_of_pos (three_pos : (0 : ℝ) < 3), add_sub_add_right_eq_sub]
            have : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (l : ℕ)| := by exact_mod_cast Int.one_le_abs hne
            linarith
          have := norm_sub_le_norm_sub_add_norm_sub (C k) z (C l)
          rw [norm_sub_rev (C k) z] at this
          linarith

/-- The standard surface is the double of the upper half less the small discs along its rim. -/
theorem exists_isHalfDouble (g : ℕ) :
    ∃ Φ : Bool → OnePoint ℂ → HandlebodyProfile.Surface g, IsHalfDouble g Φ := by
  obtain ⟨ξ, hH, hE⟩ := exists_homeomorph_holedHalf g
  let χ : OnePoint ℂ → ℂ := fun p => (ξ p).elim 0 id
  have hχ : ∀ p ∈ holedHalf g, ξ p = (χ p : OnePoint ℂ) ∧
      ∀ k, 0 ≤ StandardSurface.planeFactor g k (χ p) := fun p hp => by
    obtain ⟨z, hz, e⟩ := hH.subset (mem_image_of_mem ξ hp)
    have : χ p = z := by simp [χ, ← e]
    exact ⟨this ▸ e.symm, this ▸ hz⟩
  have hrim : ∀ p ∈ holedHalf g, p ∈ holedRim g ↔
      ∃ k, StandardSurface.planeFactor g k (χ p) = 0 := fun p hp => by
    rw [← ξ.injective.mem_set_image, hE, (hχ p hp).1, coe_injective.mem_set_image]
    exact and_iff_right (hχ p hp).2
  have hheight : ∀ b, ∀ p ∈ holedHalf g,
      RegularFunction.incl (StandardSurface.liftC g b (χ p)) 2 =
        StandardSurface.sign b * √(HandlebodyProfile.profile g !₂[(χ p).re, (χ p).im, 0]) :=
    fun b p hp => by
      rw [StandardSurface.liftC, StandardSurface.incl_lift b
        (StandardSurface.inRegion_iff.2 (hχ p hp).2)]
      simp
  refine ⟨fun b p => StandardSurface.liftC g b (χ p), fun b => ?_, ?_, fun b b' p hp => ?_,
    fun x => ?_⟩
  · have hc : ContinuousOn χ (holedHalf g) :=
      isOpenEmbedding_coe.isInducing.continuousOn_iff.2
        (ξ.continuous.continuousOn.congr fun p hp => (hχ p hp).1.symm)
    rw [continuousOn_iff_continuous_domRestrict]
    exact StandardSurface.continuous_liftC b hc.domRestrict fun p k => (hχ p.1 p.2).2 k
  · intro b b' p hp q hq e
    have he : χ p = χ q := by
      rw [← StandardSurface.planeC_liftC b (hχ p hp).2, e,
        StandardSurface.planeC_liftC b' (hχ q hq).2]
    have hpq : p = q := ξ.injective (by rw [(hχ p hp).1, (hχ q hq).1, he])
    refine ⟨hpq, or_iff_not_imp_left.2 fun hbb => (hrim p hp).2 ?_⟩
    subst hpq
    have h2 := congrArg (fun s => RegularFunction.incl s 2) e
    simp only [hheight b p hp, hheight b' p hp] at h2
    by_contra hne
    push Not at hne
    have hpos := Real.sqrt_pos.2 (HandlebodyProfile.profile_pos_iff.2 fun k =>
      lt_of_le_of_ne ((hχ p hp).2 k) (hne k).symm)
    cases b <;> cases b' <;> simp [StandardSurface.sign] at hbb h2 <;> linarith
  · obtain ⟨k, hk⟩ := (hrim p (holedRim_subset hp)).1 hp
    have h0 := StandardSurface.profile_eq_zero hk
    refine RegularFunction.isEmbedding_incl.injective ?_
    simp only [StandardSurface.liftC,
      StandardSurface.incl_lift _ (StandardSurface.inRegion_iff.2 (hχ p (holedRim_subset hp)).2),
      h0, Real.sqrt_zero, mul_zero]
  · set b : Bool := decide (0 ≤ RegularFunction.incl x 2)
    have hreg : ∀ k, 0 ≤ StandardSurface.planeFactor g k (StandardSurface.planeC x) :=
      fun k => StandardSurface.factor_incl_eq x k ▸ StandardSurface.factor_incl_nonneg x k
    obtain ⟨p, hp, e⟩ := hH.superset
      (mem_image_of_mem ((↑) : ℂ → OnePoint ℂ)
        (show StandardSurface.planeC x ∈
          {z | ∀ k, 0 ≤ StandardSurface.planeFactor g k z} from hreg))
    refine ⟨b, p, hp, ?_⟩
    have hz : χ p = StandardSurface.planeC x := by simp [χ, e]
    show StandardSurface.liftC g b (χ p) = x
    rw [hz]
    refine StandardSurface.lift_plane (b := b) (p := x) ?_
    by_cases h : 0 ≤ RegularFunction.incl x 2
    · simp [b, h, StandardSurface.sign]
    · simpa [b, h, StandardSurface.sign] using (not_le.1 h).le

end Canon.BaseEmbedding
