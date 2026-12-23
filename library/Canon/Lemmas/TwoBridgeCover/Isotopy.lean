/-
Maps of the four-punctured sphere up to isotopy, and the maps induced by maps of the torus.
-/
import Canon.Lemmas.TwoBridgeCover.PillowBall
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Maps of the four-punctured sphere up to isotopy

The four corners of the pillowcase are the images of the four fixed points of the torus under
`(a, b) ↦ (a⁻¹, b⁻¹)`.  Two maps of the sphere are end isotopic when a path of bijective maps
joins them without moving the images of the corners.  A map of the sphere is a torus map when it
is induced, through the pillowcase map, by an affine map of the torus, up to a translation by
points of order two.

## Main definitions and results

* `Knot.TwoBridgeCover.IsEndIsotopic`, with `refl`, `trans` and `comp`.
* `Knot.TwoBridgeCover.exists_isTorusMap`: every unimodular matrix gives a torus map.
* `Knot.TwoBridgeCover.IsTorusMap.comp`: torus maps compose by the product of the matrices.
* `Knot.TwoBridgeCover.quarterMap`: the quarter turn of the pillow, a torus map.
-/

open Metric Set Function

noncomputable section

namespace Knot.TwoBridgeCover

/-- The four corners of the pillowcase. -/
def corners : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {p | p.1 2 = 0 ∧ p.1 0 ^ 2 = 1 / 2 ∧ p.1 1 ^ 2 = 1 / 2}

/-- Two maps of the sphere are end isotopic when they are the ends of a continuous path of
bijective maps which all agree on the four corners. -/
def IsEndIsotopic
    (f g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Prop :=
  ∃ H : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    Continuous (uncurry H) ∧ (∀ t, Bijective (H t)) ∧ H 0 = f ∧ H 1 = g ∧
      ∀ t, ∀ e ∈ corners, H t e = f e

section Relation

variable {f g k f' g' :
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

theorem IsEndIsotopic.refl (hf : Continuous f) (hb : Bijective f) : IsEndIsotopic f f :=
  ⟨fun _ => f, hf.comp continuous_snd, fun _ => hb, rfl, rfl, fun _ _ _ => rfl⟩

theorem IsEndIsotopic.continuous_left (h : IsEndIsotopic f g) : Continuous f := by
  obtain ⟨H, hH, -, h0, -, -⟩ := h
  rw [← h0]
  exact hH.comp (Continuous.prodMk_right 0)

theorem IsEndIsotopic.bijective_left (h : IsEndIsotopic f g) : Bijective f := by
  obtain ⟨H, -, hb, h0, -, -⟩ := h
  exact h0 ▸ hb 0

theorem IsEndIsotopic.symm (h : IsEndIsotopic f g) : IsEndIsotopic g f := by
  obtain ⟨H, hH, hb, h0, h1, he⟩ := h
  refine ⟨fun t => H (1 - t), ?_, fun t => hb _, by simp [h1], by simp [h0], fun t e h' => ?_⟩
  · exact hH.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  · change H (1 - t) e = g e
    rw [he _ e h', ← h1, he 1 e h']

theorem IsEndIsotopic.trans (h : IsEndIsotopic f g) (h' : IsEndIsotopic g k) :
    IsEndIsotopic f k := by
  obtain ⟨H, hH, hb, h0, h1, he⟩ := h
  obtain ⟨K, hK, kb, k0, k1, ke⟩ := h'
  let G : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun t p => if t ≤ 1 / 2 then H (2 * t) p else K (2 * t - 1) p
  refine ⟨G, ?_, fun t => ?_, ?_, ?_, fun t e h'' => ?_⟩
  · refine Continuous.if_le (hH.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
      (hK.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
        continuous_snd)) continuous_fst continuous_const fun x hx => ?_
    simp [hx, h1, k0]
  · by_cases ht : t ≤ 1 / 2
    · rw [show G t = H (2 * t) from funext fun p => if_pos ht]
      exact hb _
    · rw [show G t = K (2 * t - 1) from funext fun p => if_neg ht]
      exact kb _
  · funext p
    simp [G, h0]
  · funext p
    change (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, k1]
  · change (if t ≤ 1 / 2 then _ else _) = _
    by_cases ht : t ≤ 1 / 2
    · rw [if_pos ht, he _ e h'']
    · rw [if_neg ht, ke _ e h'', ← h1, he 1 e h'']

/-- End isotopies compose, if the inner map keeps the corners. -/
theorem IsEndIsotopic.comp (h : IsEndIsotopic f g) (h' : IsEndIsotopic f' g')
    (hc : MapsTo f' corners corners) : IsEndIsotopic (f ∘ f') (g ∘ g') := by
  obtain ⟨H, hH, hb, h0, h1, he⟩ := h
  obtain ⟨K, hK, kb, k0, k1, ke⟩ := h'
  refine ⟨fun t => H t ∘ K t, hH.comp (continuous_fst.prodMk hK), fun t => (hb t).comp (kb t),
    by simp [h0, k0], by simp [h1, k1], fun t e h'' => ?_⟩
  simp only [comp_apply]
  rw [ke t e h'', he t _ (hc h'')]

end Relation

/-! ### Torus maps -/

/-- The affine map of the torus with the matrix `(a, b; c, d)` and the translation `(s, s')`. -/
def torusFun (a b c d : ℤ) (s s' : Circle) (x : Circle × Circle) : Circle × Circle :=
  (s * (x.1 ^ a * x.2 ^ b), s' * (x.1 ^ c * x.2 ^ d))

/-- The map `f` of the sphere is induced by the affine map of the torus with the matrix
`(a, b; c, d)` and a translation by a point of order two. -/
def IsTorusMap
    (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (a b c d : ℤ) : Prop :=
  a * d - b * c = 1 ∧ ∃ s s' : Circle, s ^ 2 = 1 ∧ s' ^ 2 = 1 ∧
    ∀ x, f (pillow x) = pillow (torusFun a b c d s s' x)

theorem isProperMap_pillow : IsProperMap pillow :=
  continuous_pillow.isProperMap

theorem isQuotientMap_prod_pillow :
    Topology.IsQuotientMap (Prod.map (id : ℝ → ℝ) pillow) :=
  (isProperMap_id.prodMap isProperMap_pillow).isClosedMap.isQuotientMap
    (continuous_id.prodMap continuous_pillow) (surjective_id.prodMap pillow_surjective)

/-- A continuous family of bijections of the torus that commute with the inversion induces one of
the sphere. -/
theorem exists_family_pillow (T : ℝ → Circle × Circle → Circle × Circle)
    (hT : Continuous (uncurry T)) (hb : ∀ t, Bijective (T t))
    (hinv : ∀ t x, T t (x.1⁻¹, x.2⁻¹) = ((T t x).1⁻¹, (T t x).2⁻¹)) :
    ∃ H : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Continuous (uncurry H) ∧ (∀ t, Bijective (H t)) ∧
        ∀ t x, H t (pillow x) = pillow (T t x) := by
  choose sec hsec using pillow_surjective
  have key : ∀ t x, pillow (T t (sec (pillow x))) = pillow (T t x) := fun t x => by
    rcases (pillow_eq_iff _ _).1 (hsec (pillow x)).symm with h | h
    · rw [h]
    · rw [h, hinv]
      exact ((pillow_eq_iff _ _).2 (Or.inr rfl)).symm
  refine ⟨fun t p => pillow (T t (sec p)), ?_, fun t => ⟨fun p q hpq => ?_, fun p => ?_⟩, key⟩
  · refine isQuotientMap_prod_pillow.continuous_iff.2 ?_
    refine (continuous_pillow.comp hT).congr fun x => ?_
    exact (key x.1 x.2).symm
  · rcases (pillow_eq_iff _ _).1 hpq with h | h
    · rw [← hsec p, ← hsec q, (hb t).1 h]
    · rw [← hinv] at h
      rw [← hsec p, ← hsec q, (hb t).1 h]
      exact (pillow_eq_iff _ _).2 (Or.inr rfl)
  · obtain ⟨x, rfl⟩ := pillow_surjective p
    obtain ⟨y, rfl⟩ := (hb t).2 x
    exact ⟨pillow y, key t y⟩

theorem inv_eq_self_of_sq {s : Circle} (hs : s ^ 2 = 1) : s⁻¹ = s :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hs)

theorem torusFun_inv {a b c d : ℤ} {s s' : Circle} (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1)
    (x : Circle × Circle) : torusFun a b c d s s' (x.1⁻¹, x.2⁻¹) =
      ((torusFun a b c d s s' x).1⁻¹, (torusFun a b c d s s' x).2⁻¹) := by
  simp only [torusFun, inv_zpow, mul_inv, inv_eq_self_of_sq hs, inv_eq_self_of_sq hs']

theorem torusFun_leftInverse {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    LeftInverse (torusFun d (-b) (-c) a 1 1) (torusFun a b c d 1 1) := by
  intro x
  have e1 : a * d + c * -b = 1 := by linarith
  have e2 : b * d + d * -b = 0 := by ring
  have e3 : a * -c + c * a = 0 := by ring
  have e4 : b * -c + d * a = 1 := by linarith
  simp only [torusFun, one_mul, mul_zpow, ← zpow_mul]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, e1, e2, zpow_one, zpow_zero, mul_one]
  · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, e3, e4, zpow_one, zpow_zero, one_mul]

theorem bijective_torusFun {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    Bijective (torusFun a b c d 1 1) := by
  refine ⟨(torusFun_leftInverse hdet).injective, fun y => ⟨torusFun d (-b) (-c) a 1 1 y, ?_⟩⟩
  have h := torusFun_leftInverse (a := d) (b := -b) (c := -c) (d := a) (by linarith) y
  simpa only [neg_neg] using h

/-- Every unimodular matrix gives a torus map that is a continuous bijection of the sphere. -/
theorem exists_isTorusMap {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    ∃ f, IsTorusMap f a b c d ∧ Continuous f ∧ Bijective f := by
  obtain ⟨H, hH, hb, hp⟩ := exists_family_pillow (fun _ => torusFun a b c d 1 1)
    ((Continuous.prodMk (by fun_prop) (by fun_prop) : Continuous (torusFun a b c d 1 1)).comp
      continuous_snd)
    (fun _ => bijective_torusFun hdet) (fun _ => torusFun_inv (one_pow 2) (one_pow 2))
  exact ⟨H 0, ⟨hdet, 1, 1, one_pow 2, one_pow 2, hp 0⟩, hH.comp (Continuous.prodMk_right 0),
    hb 0⟩

/-- Torus maps compose by the product of their matrices. -/
theorem IsTorusMap.comp
    {f g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {a b c d a' b' c' d' : ℤ} (hf : IsTorusMap f a b c d) (hg : IsTorusMap g a' b' c' d') :
    IsTorusMap (f ∘ g) (a * a' + b * c') (a * b' + b * d') (c * a' + d * c')
      (c * b' + d * d') := by
  obtain ⟨hdet, s, s', hs, hs', hf⟩ := hf
  obtain ⟨hdet', r, r', hr, hr', hg⟩ := hg
  refine ⟨by linear_combination (a' * d' - b' * c') * hdet + hdet', s * (r ^ a * r' ^ b),
    s' * (r ^ c * r' ^ d), ?_, ?_, fun x => ?_⟩
  · rw [mul_pow, hs, mul_pow, ← zpow_natCast (r ^ a), ← zpow_natCast (r' ^ b), ← zpow_mul,
      ← zpow_mul, mul_comm a, mul_comm b, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hr, hr',
      one_zpow, one_zpow, mul_one, mul_one]
  · rw [mul_pow, hs', mul_pow, ← zpow_natCast (r ^ c), ← zpow_natCast (r' ^ d), ← zpow_mul,
      ← zpow_mul, mul_comm c, mul_comm d, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hr, hr',
      one_zpow, one_zpow, mul_one, mul_one]
  · simp only [comp_apply, hg, hf]
    congr 1
    simp only [torusFun, mul_zpow, ← zpow_mul, zpow_add, mul_comm a, mul_comm b, mul_comm c,
      mul_comm d]
    refine Prod.ext ?_ ?_ <;> · dsimp only; ac_rfl

/-- The identity is a torus map. -/
theorem isTorusMap_id : IsTorusMap id 1 0 0 1 :=
  ⟨by ring, 1, 1, one_pow 2, one_pow 2, fun x => by simp [torusFun]⟩

/-- A torus map is also given by the opposite matrix. -/
theorem IsTorusMap.neg
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {a b c d : ℤ} (hf : IsTorusMap f a b c d) : IsTorusMap f (-a) (-b) (-c) (-d) := by
  obtain ⟨hdet, s, s', hs, hs', hf⟩ := hf
  refine ⟨by linarith, s, s', hs, hs', fun x => (hf x).trans ?_⟩
  refine (pillow_eq_iff _ _).2 (Or.inr ?_)
  simp [torusFun, inv_eq_self_of_sq hs, inv_eq_self_of_sq hs', mul_comm]

/-- The quarter turn of the pillow about its vertical axis. -/
def quarterMap (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨vec (-p.1 1) (p.1 0) (p.1 2), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_eq]
    have h := norm_sq_eq p.1
    rw [mem_sphere_zero_iff_norm.1 p.2, one_pow] at h
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two, neg_sq]
    linarith⟩

theorem continuous_quarterMap : Continuous quarterMap :=
  Continuous.subtype_mk (by
    have h : ∀ i : Fin 3, Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => p.1 i :=
      fun i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val
    exact continuous_vec (h 1).neg (h 0) (h 2)) _

theorem quarterMap_iterate (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    quarterMap (quarterMap (quarterMap (quarterMap p))) = p := by
  refine Subtype.ext ?_
  rw [eq_vec p.1]
  exact vec_eq_iff.2 ⟨neg_neg _, neg_neg _, rfl⟩

theorem bijective_quarterMap : Bijective quarterMap :=
  ⟨LeftInverse.injective (g := fun p => quarterMap (quarterMap (quarterMap p)))
      quarterMap_iterate,
    fun p => ⟨_, quarterMap_iterate p⟩⟩

theorem mapsTo_quarterMap : MapsTo quarterMap corners corners := fun p hp => by
  obtain ⟨h2, h0, h1⟩ := hp
  exact ⟨h2, by simpa [quarterMap] using h1, h0⟩

/-- The quarter turn is the torus map with the matrix `(0, -1; 1, 0)`. -/
theorem isTorusMap_quarterMap : IsTorusMap quarterMap 0 (-1) 1 0 := by
  refine ⟨by ring, Circle.exp Real.pi, 1, ?_, one_pow 2, fun x => Subtype.ext ?_⟩
  · rw [sq, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  · have hv : pillowVec (torusFun 0 (-1) 1 0 (Circle.exp Real.pi) 1 x).1
        (torusFun 0 (-1) 1 0 (Circle.exp Real.pi) 1 x).2 =
        vec (-(x.2 : ℂ).re) (x.1 : ℂ).re ((x.1 : ℂ).im * (x.2 : ℂ).im) := by
      have hneg : ((Circle.exp Real.pi * x.2⁻¹ : Circle) : ℂ) = -(starRingEnd ℂ) (x.2 : ℂ) := by
        rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_inv_eq_conj,
          neg_one_mul]
      simp only [pillowVec, torusFun, zpow_zero, one_mul, zpow_one, mul_one, zpow_neg_one]
      rw [hneg]
      refine vec_eq_iff.2 ⟨by simp, rfl, ?_⟩
      simp [mul_comm]
    have hn : ‖vec (-(x.2 : ℂ).re) (x.1 : ℂ).re ((x.1 : ℂ).im * (x.2 : ℂ).im)‖ =
        ‖pillowVec x.1 x.2‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
      simp [pillowVec]
      ring
    rw [coe_pillow (torusFun _ _ _ _ _ _ x), hv, hn]
    change vec _ _ _ = _
    rw [coe_pillow]
    ext i
    fin_cases i <;> simp [pillowVec]

/-- The corners are the values of the pillowcase map at the points of order two. -/
theorem pillow_mem_corners_iff (x : Circle × Circle) :
    pillow x ∈ corners ↔ x.1 ^ 2 = 1 ∧ x.2 ^ 2 = 1 := by
  have hn : ‖pillowVec x.1 x.2‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.2 (pillowVec_ne_zero _ _))
  have ha := circle_re_sq_add_im_sq x.1
  have hb := circle_re_sq_add_im_sq x.2
  have hsq : ∀ a : Circle, a ^ 2 = 1 ↔ (a : ℂ).im = 0 := by
    intro a
    have hr := circle_re_sq_add_im_sq a
    constructor
    · intro h
      have h' : ((a : ℂ) ^ 2).re = 1 := by rw [← Circle.coe_pow, h]; rfl
      rw [sq, Complex.mul_re] at h'
      nlinarith [sq_nonneg (a : ℂ).im]
    · intro h
      have hinv : a⁻¹ = a := circle_ext (circle_inv_re a) (by rw [circle_inv_im, h, neg_zero])
      rw [sq]
      nth_rewrite 1 [← hinv]
      exact inv_mul_cancel a
  rw [hsq, hsq]
  simp only [corners, Set.mem_ofPred_eq, coe_pillow, PiLp.smul_apply, smul_eq_mul, pillowVec,
    vec_apply_zero, vec_apply_one, vec_apply_two, mul_pow]
  constructor
  · rintro ⟨h2, h0, h1⟩
    have heq : (x.1 : ℂ).re ^ 2 = (x.2 : ℂ).re ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 hn) (h0.trans h1.symm)
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hn
    rcases mul_eq_zero.1 h with h | h
    · refine ⟨h, ?_⟩
      rw [h] at ha
      have : (x.2 : ℂ).im ^ 2 = 0 := by linarith
      simpa using this
    · refine ⟨?_, h⟩
      rw [h] at hb
      have : (x.1 : ℂ).im ^ 2 = 0 := by linarith
      simpa using this
  · rintro ⟨h1, h2⟩
    rw [h1] at ha
    rw [h2] at hb
    have hv : ‖vec (x.1 : ℂ).re (x.2 : ℂ).re ((x.1 : ℂ).im * (x.2 : ℂ).im)‖⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, norm_sq_eq]
      simp only [vec_apply_zero, vec_apply_one, vec_apply_two, h1, h2]
      rw [show (x.1 : ℂ).re ^ 2 = 1 by linarith, show (x.2 : ℂ).re ^ 2 = 1 by linarith]
      norm_num
    rw [hv]
    refine ⟨by rw [h1]; ring, ?_, ?_⟩ <;> nlinarith

/-- A torus map keeps the corners. -/
theorem IsTorusMap.mapsTo_corners
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {a b c d : ℤ} (hf : IsTorusMap f a b c d) : MapsTo f corners corners := by
  obtain ⟨-, s, s', hs, hs', hf⟩ := hf
  intro p hp
  obtain ⟨x, rfl⟩ := pillow_surjective p
  obtain ⟨h1, h2⟩ := (pillow_mem_corners_iff x).1 hp
  rw [hf, pillow_mem_corners_iff]
  have key : ∀ (u v : Circle) (i j : ℤ), u ^ 2 = 1 → v ^ 2 = 1 → (u ^ i * v ^ j) ^ 2 = 1 := by
    intro u v i j hu hv
    rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm i, zpow_mul, zpow_natCast, hu, one_zpow,
      one_mul, ← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast, hv, one_zpow]
  exact ⟨by rw [torusFun, mul_pow, hs, one_mul, key _ _ a b h1 h2],
    by rw [torusFun, mul_pow, hs', one_mul, key _ _ c d h1 h2]⟩

/-- A map end isotopic to a torus map keeps the corners. -/
theorem IsEndIsotopic.mapsTo_corners
    {f g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {a b c d : ℤ} (h : IsEndIsotopic f g) (hg : IsTorusMap g a b c d) :
    MapsTo f corners corners := by
  obtain ⟨H, -, -, -, h1, he⟩ := h
  intro e hmem
  rw [← he 1 e hmem, h1]
  exact hg.mapsTo_corners hmem

/-! ### Shears -/

/-- The family of twists of the torus along the second circle with the angle `F t (re b)`,
negated on the lower half of the circle. -/
def twistFactor (F : ℝ → ℝ → ℝ) (t : ℝ) (b : Circle) : Circle :=
  if 0 ≤ (b : ℂ).im then Circle.exp (F t (b : ℂ).re) else Circle.exp (-F t (b : ℂ).re)

/-- Let `F t u` be continuous with `F t 1 = 0` and `F t (-1) = j π`.  The maps of the sphere
induced by the shears of the torus with these angles form an end isotopy. -/
theorem exists_isEndIsotopic_twistFactor (F : ℝ → ℝ → ℝ) (j : ℤ) (hF : Continuous (uncurry F))
    (h1 : ∀ t, F t 1 = 0) (h2 : ∀ t, F t (-1) = j * Real.pi) :
    ∃ f g, IsEndIsotopic f g ∧
      (∀ x : Circle × Circle, f (pillow x) = pillow (x.1 * twistFactor F 0 x.2, x.2)) ∧
      ∀ x : Circle × Circle, g (pillow x) = pillow (x.1 * twistFactor F 1 x.2, x.2) := by
  have hsq : ∀ t (b : Circle), (b : ℂ).im = 0 →
      Circle.exp (F t (b : ℂ).re) = Circle.exp (-F t (b : ℂ).re) := by
    intro t b hb
    have hr : (b : ℂ).re ^ 2 = 1 := by
      have := circle_re_sq_add_im_sq b
      rw [hb] at this
      linarith
    rw [Circle.exp_eq_exp]
    rcases sq_eq_one_iff.1 hr with h | h
    · exact ⟨0, by rw [h, h1]; simp⟩
    · exact ⟨j, by rw [h, h2]; ring⟩
  have hc : Continuous fun x : ℝ × Circle => twistFactor F x.1 x.2 := by
    have hre : Continuous fun x : ℝ × Circle => F x.1 (x.2 : ℂ).re :=
      hF.comp (continuous_fst.prodMk (by fun_prop))
    exact Continuous.if_le (Circle.exp.continuous.comp hre) (Circle.exp.continuous.comp hre.neg)
      continuous_const (by fun_prop) fun x hx => hsq x.1 x.2 hx.symm
  have hinv : ∀ t (b : Circle), twistFactor F t b⁻¹ = (twistFactor F t b)⁻¹ := by
    intro t b
    simp only [twistFactor, circle_inv_im, circle_inv_re]
    rcases lt_trichotomy 0 (b : ℂ).im with h | h | h
    · rw [if_neg (by linarith), if_pos h.le, Circle.exp_neg]
    · rw [if_pos (by linarith), if_pos h.le, ← Circle.exp_neg]
      exact hsq t b h.symm
    · rw [if_pos (by linarith), if_neg (by linarith), Circle.exp_neg, inv_inv]
  have hbij : ∀ t, Bijective fun x : Circle × Circle => (x.1 * twistFactor F t x.2, x.2) := by
    refine fun t => ⟨fun x y h => ?_, fun y => ⟨(y.1 * (twistFactor F t y.2)⁻¹, y.2), ?_⟩⟩
    · obtain ⟨h', h''⟩ := Prod.mk.inj h
      rw [h''] at h'
      exact Prod.ext (mul_right_cancel h') h''
    · simp [mul_assoc]
  obtain ⟨H, hH, hb, hp⟩ := exists_family_pillow
    (fun t x => (x.1 * twistFactor F t x.2, x.2))
    ((continuous_snd.fst.mul (hc.comp (continuous_fst.prodMk continuous_snd.snd))).prodMk
      continuous_snd.snd)
    hbij (fun t x => by simp [hinv, mul_comm])
  refine ⟨H 0, H 1, ⟨H, hH, hb, rfl, rfl, fun t e he => ?_⟩, hp 0, hp 1⟩
  obtain ⟨x, rfl⟩ := pillow_surjective e
  rw [hp, hp]
  -- over a corner the second coordinate is real
  have hx : (x.2 : ℂ).im = 0 := by
    have h := ((pillow_mem_corners_iff x).1 he).2
    have hr := circle_re_sq_add_im_sq x.2
    have h' : ((x.2 : ℂ) ^ 2).re = 1 := by rw [← Circle.coe_pow, h]; rfl
    rw [sq, Complex.mul_re] at h'
    nlinarith [sq_nonneg (x.2 : ℂ).im]
  have hv : twistFactor F t x.2 = twistFactor F 0 x.2 := by
    have hr : (x.2 : ℂ).re ^ 2 = 1 := by
      have := circle_re_sq_add_im_sq x.2
      rw [hx] at this
      linarith
    simp only [twistFactor, hx, le_refl, if_true]
    rcases sq_eq_one_iff.1 hr with h | h <;> simp [h, h1, h2]
  rw [hv]

/-- The angle `j · arccos` gives the linear shear. -/
theorem twistFactor_arccos (F : ℝ → ℝ → ℝ) (t : ℝ) (j : ℤ)
    (hF : ∀ u, F t u = j * Real.arccos u) (b : Circle) : twistFactor F t b = b ^ j := by
  have hb : (b : ℂ) ≠ 0 := Circle.coe_ne_zero b
  conv_rhs => rw [← Circle.exp_arg b, ← Circle.exp_zsmul, zsmul_eq_mul]
  simp only [twistFactor, hF]
  by_cases h : 0 ≤ (b : ℂ).im
  · rw [if_pos h, Complex.arg_of_im_nonneg_of_ne_zero h hb, Circle.norm_coe, div_one]
  · rw [if_neg h, Complex.arg_of_im_neg (not_le.1 h), Circle.norm_coe, div_one, mul_neg]

end Knot.TwoBridgeCover
