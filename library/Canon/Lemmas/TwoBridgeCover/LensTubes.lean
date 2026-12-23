/-
Tubes around the fixed curves of the conjugation of a lens space of any positive order.
-/
import Canon.Lemmas.TwoBridgeCover.LensTube
import Canon.Lemmas.BranchedCover.Models
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The fixed curves of the conjugation of a lens space

Let `η = exp (π i / n)`, a square root of the `n`-th root of unity that defines `L(n, m)`, with
`m` prime to `n`.  A fixed point of the conjugation of `L(n, m)` is the class of a real point or
of a real point turned by `(η, η ^ m)`.  For odd `n` the two kinds coincide and there is one fixed
circle; for even `n` they are two circles, on each of which a real point and its antipode have
the same class.  In both cases the conjugation is a half turn of a tube `Y × ℂ` around them.

## Main results

* `Knot.TwoBridgeCover.exists_lensTubes`: the tube.
-/

open Metric Set Topology Function
open scoped ComplexConjugate Real
open Manifold3

noncomputable section

namespace Knot.TwoBridgeCover

/-- The rotation by the `i`-th power of the square root of the generator of the cyclic group that
defines `L(n, m)`. -/
def halfRot (n : ℕ) (m i : ℤ) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.rot (Circle.exp (π / n) ^ i) (Circle.exp (π / n) ^ (m * i))

/-- An even power of the square root is a power of the root of unity. -/
theorem exp_pi_div_zpow_two_mul (n : ℕ) (i : ℤ) :
    Circle.exp (π / n) ^ (2 * i) = Circle.exp (2 * π / n) ^ i := by
  rw [zpow_mul, zpow_two, ← Circle.exp_add]
  congr 2
  ring

/-- The square root is a primitive root of unity of order `2 n`. -/
theorem isPrimitiveRoot_exp_pi_div {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (Circle.exp (π / n)) (2 * n) := by
  have h := Circle.isPrimitiveRoot_exp_two_pi_div (2 * n) (by omega)
  rwa [Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h

/-- Conjugation carries a half rotation to the inverse half rotation. -/
theorem conjBoth_halfRot (n : ℕ) (m i : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    conjBoth (halfRot n m i x) = halfRot n m (-i) (conjBoth x) := by
  apply ComplexSphere.ext <;>
    simp only [halfRot, conjBoth_zero, conjBoth_one, ComplexSphere.rot_zero,
      ComplexSphere.rot_one, map_mul, mul_neg, zpow_neg, ← Circle.coe_inv_eq_conj]

/-- Half rotations compose by adding their exponents. -/
theorem halfRot_halfRot (n : ℕ) (m i j : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    halfRot n m i (halfRot n m j x) = halfRot n m (i + j) x := by
  rw [halfRot, halfRot, halfRot, mul_add, zpow_add, zpow_add, ComplexSphere.rot_mul]

/-- The trivial half rotation. -/
theorem halfRot_zero (n : ℕ) (m : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    halfRot n m 0 x = x := by
  rw [halfRot, mul_zero, zpow_zero, ComplexSphere.rot_one_one]

/-- Two points have the same class exactly when an even half rotation carries one to the other. -/
theorem mk_eq_mk_iff_exists_halfRot (n : ℕ) (m : ℤ)
    (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    LensSpace.mk n m x = LensSpace.mk n m y ↔ ∃ k : ℤ, halfRot n m (2 * k) x = y := by
  refine (Quotient.eq (r := lensSetoid n m)).trans (exists_congr fun k => ?_)
  rw [halfRot, ComplexSphere.rot_eq_iff, mul_left_comm m, exp_pi_div_zpow_two_mul,
    exp_pi_div_zpow_two_mul]

/-- A half rotation and its inverse have the same image in the lens space. -/
theorem mk_halfRot_neg (n : ℕ) (m i : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    LensSpace.mk n m (halfRot n m (-i) x) = LensSpace.mk n m (halfRot n m i x) :=
  (mk_eq_mk_iff_exists_halfRot _ _ _ _).2
    ⟨i, by rw [halfRot_halfRot, show 2 * i + -i = i by ring]⟩

/-- A fixed point of the conjugation is the class of a real point, or of a real point turned by
the square root of the generator. -/
theorem exists_halfRot_real_of_lensConj_eq {n : ℕ} {m : ℤ} {e : LensSpace n m}
    (h : lensConj n m e = e) :
    ∃ (i : Fin 2) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      LensSpace.mk n m (halfRot n m (i : ℕ) x) = e ∧ conjBoth x = x := by
  obtain ⟨x, rfl⟩ : ∃ x, LensSpace.mk n m x = e := Quotient.exists_rep e
  obtain ⟨k, hk⟩ := (mk_eq_mk_iff_exists_halfRot _ _ _ _).1 ((lensConj_mk n m x).symm.trans h).symm
  obtain ⟨j, i, hj⟩ : ∃ (j : ℤ) (i : Fin 2), -k = 2 * j + ((i : ℕ) : ℤ) := by
    obtain ⟨j, hj | hj⟩ := Int.even_or_odd' (-k)
    · exact ⟨j, 0, by simpa using hj⟩
    · exact ⟨j, 1, by simpa using hj⟩
  refine ⟨i, halfRot n m k x, (mk_eq_mk_iff_exists_halfRot _ _ _ _).2 ⟨j, ?_⟩, ?_⟩
  · rw [halfRot_halfRot, halfRot_halfRot, show 2 * j + ((i : ℕ) : ℤ) + k = 0 by linarith,
      halfRot_zero]
  · rw [conjBoth_halfRot, ← hk, halfRot_halfRot, show -k + 2 * k = k by ring]

/-- The first coordinate of a real point of the tube. -/
theorem normalTube_zero_zero (c : Circle) :
    ((normalTube (c, 0)).1 : EuclideanSpace ℂ (Fin 2)) 0 = ((c : ℂ).re : ℂ) := by
  apply Complex.ext <;> simp [normalTube]

/-- The second coordinate of a real point of the tube. -/
theorem normalTube_zero_one (c : Circle) :
    ((normalTube (c, 0)).1 : EuclideanSpace ℂ (Fin 2)) 1 = ((c : ℂ).im : ℂ) := by
  apply Complex.ext <;> simp [normalTube]

/-- For even order, two turned real points have the same class only if they are equal up to
sign and are turned alike. -/
theorem eq_and_sq_eq_of_mk_halfRot_eq {n : ℕ} (hn : 0 < n) (heven : Even n) {m : ℤ}
    (hm : IsCoprime (n : ℤ) m) {i i' : Fin 2} {c c' : Circle}
    (h : LensSpace.mk n m (halfRot n m (i : ℕ) (normalTube (c, 0)).1) =
      LensSpace.mk n m (halfRot n m (i' : ℕ) (normalTube (c', 0)).1)) :
    i = i' ∧ c ^ 2 = c' ^ 2 := by
  obtain ⟨k, hk⟩ := (mk_eq_mk_iff_exists_halfRot _ _ _ _).1 h
  set j : ℤ := 2 * k + ((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ) with hj
  have hR : halfRot n m j (normalTube (c, 0)).1 = (normalTube (c', 0)).1 := by
    rw [halfRot_halfRot] at hk
    rw [← (halfRot n m (i' : ℕ)).injective.eq_iff, halfRot_halfRot, ← hk, hj]
    ring_nf
  obtain ⟨e₀, e₁⟩ := ComplexSphere.rot_eq_iff.1 hR
  rw [normalTube_zero_zero, normalTube_zero_zero] at e₀
  rw [normalTube_zero_one, normalTube_zero_one] at e₁
  have hη := isPrimitiveRoot_exp_pi_div hn
  set η : Circle := Circle.exp (π / n)
  -- a power of `η` that keeps a non-zero real number real is a multiple of `n`
  have key : ∀ {a b : ℝ} {l : ℤ}, a ≠ 0 → (b : ℂ) = (η ^ l : Circle) * (a : ℂ) →
      (n : ℤ) ∣ l := by
    intro a b l ha hab
    have h' := congrArg conj hab
    rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, hab] at h'
    have h1 : η ^ l = (η ^ l)⁻¹ :=
      Circle.ext (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 ha) h')
    have h2 : η ^ (2 * l) = 1 := by
      rw [two_mul, zpow_add]
      exact mul_eq_one_iff_eq_inv.2 h1
    have h3 := (hη.zpow_eq_one_iff_dvd _).1 h2
    push_cast at h3
    exact (Int.mul_dvd_mul_iff_left (by norm_num)).1 h3
  have hn2 : (n : ℤ) ∣ j := by
    rcases eq_or_ne (c : ℂ).re 0 with hr | hr
    · refine hm.dvd_of_dvd_mul_left (key ?_ e₁)
      intro hi
      exact Circle.coe_ne_zero c (Complex.ext hr hi)
    · exact key hr e₀
  obtain ⟨l, rfl⟩ := heven
  have hii : i = i' := by
    obtain ⟨q, hq⟩ := hn2
    have hpar : (((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)) = 2 * ((l : ℤ) * q - k) := by
      push_cast at hq
      linarith
    fin_cases i <;> fin_cases i' <;> simp_all <;> omega
  refine ⟨hii, ?_⟩
  have hodd : Odd m := by
    rcases Int.even_or_odd m with ⟨r, hr⟩ | ho
    · exfalso
      obtain ⟨u, v, huv⟩ := hm
      push_cast at huv
      rw [hr] at huv
      have : (2 : ℤ) ∣ 1 := ⟨u * l + v * r, by linarith⟩
      omega
    · exact ho
  have hs : η ^ j = 1 ∨ ((η ^ j : Circle) : ℂ) = -1 := by
    obtain ⟨q, hq⟩ := hn2
    have hn1 : ((η ^ ((l + l : ℕ) : ℤ) : Circle) : ℂ) = -1 := by
      rw [zpow_natCast, show η ^ (l + l) = Circle.exp π by
        rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀]
        exact_mod_cast hn.ne']
      simp
    rcases Int.even_or_odd q with hq' | hq'
    · refine Or.inl (Circle.ext ?_)
      rw [hq, zpow_mul, Circle.coe_zpow, hn1, hq'.neg_one_zpow, Circle.coe_one]
    · refine Or.inr ?_
      rw [hq, zpow_mul, Circle.coe_zpow, hn1, hq'.neg_one_zpow]
  rw [mul_comm m, zpow_mul, Circle.coe_zpow] at e₁
  rcases hs with hs | hs
  · rw [hs, Circle.coe_one, one_mul] at e₀
    rw [hs, Circle.coe_one, one_zpow, one_mul] at e₁
    rw [show c' = c from Circle.ext (Complex.ext (Complex.ofReal_inj.1 e₀)
      (Complex.ofReal_inj.1 e₁))]
  · rw [hs, neg_one_mul, ← Complex.ofReal_neg] at e₀
    rw [hs, hodd.neg_one_zpow, neg_one_mul, ← Complex.ofReal_neg] at e₁
    refine Circle.ext ?_
    rw [Circle.coe_pow, Circle.coe_pow, show (c' : ℂ) = -(c : ℂ) from
      Complex.ext (Complex.ofReal_inj.1 e₀) (Complex.ofReal_inj.1 e₁), neg_sq]

/-- The shear `(c, v) ↦ (c, c v)` of the circle times the plane. -/
def shear : Circle × ℂ ≃ₜ Circle × ℂ where
  toFun q := (q.1, (q.1 : ℂ) * q.2)
  invFun q := (q.1, ((q.1⁻¹ : Circle) : ℂ) * q.2)
  left_inv q := by simp [Circle.coe_ne_zero]
  right_inv q := by simp [Circle.coe_ne_zero]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The class of a turned point of a sheared normal tube. -/
def evenTube (n : ℕ) (m : ℤ) (q : (Fin 2 × Circle) × ℂ) : LensSpace n m :=
  LensSpace.mk n m (halfRot n m (q.1.1 : ℕ) (normalTube (shear (q.1.2, q.2))).1)

/-- For even order the tube map depends on the point of the circle only through its square. -/
theorem evenTube_eq_of_sq_eq {n : ℕ} (hn : 0 < n) (heven : Even n) {m : ℤ}
    (hm : IsCoprime (n : ℤ) m) (i : Fin 2) {c c' : Circle} (h : c ^ 2 = c' ^ 2) (v : ℂ) :
    evenTube n m ((i, c), v) = evenTube n m ((i, c'), v) := by
  have h' : (c : ℂ) ^ 2 = (c' : ℂ) ^ 2 := by rw [← Circle.coe_pow, h, Circle.coe_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h' | h'
  · rw [show c = c' from Circle.ext h']
  obtain ⟨l, rfl⟩ := heven
  have hodd : Odd m := by
    rcases Int.even_or_odd m with ⟨r, hr⟩ | ho
    · exfalso
      obtain ⟨u, w, huw⟩ := hm
      push_cast at huw
      rw [hr] at huw
      have : (2 : ℤ) ∣ 1 := ⟨u * l + w * r, by linarith⟩
      omega
    · exact ho
  have hneg : ((Circle.exp (π / ((l + l : ℕ) : ℝ)) ^ (2 * (l : ℤ)) : Circle) : ℂ) = -1 := by
    rw [show (2 * (l : ℤ)) = ((l + l : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      show Circle.exp (π / ((l + l : ℕ) : ℝ)) ^ (l + l) = Circle.exp π by
        rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀]
        exact_mod_cast hn.ne']
    simp
  refine (mk_eq_mk_iff_exists_halfRot _ _ _ _).2 ⟨l, ?_⟩
  simp only [halfRot_halfRot]
  rw [add_comm (2 * (l : ℤ)) ((i : ℕ) : ℤ), ← halfRot_halfRot]
  refine congrArg _ (ComplexSphere.rot_eq_iff.2 ⟨?_, ?_⟩)
  · rw [hneg]
    apply Complex.ext <;> simp [normalTube, shear, h']
    ring
  · rw [mul_comm m, zpow_mul, Circle.coe_zpow, hneg, hodd.neg_one_zpow]
    apply Complex.ext <;> simp [normalTube, shear, h']
    ring

/-- The conjugation acts on the turned tube as a half turn. -/
theorem lensConj_evenTube (n : ℕ) (m : ℤ) (q : (Fin 2 × Circle) × ℂ) :
    lensConj n m (evenTube n m q) = evenTube n m (q.1, -q.2) := by
  simp only [evenTube, lensConj_mk, conjBoth_halfRot, mk_halfRot_neg, conjBoth_normalTube]
  simp [shear]

/-- For even order the conjugation is a half turn of a tube around two circles. -/
theorem exists_lensTube_even {n : ℕ} (hn : 0 < n) (heven : Even n) {m : ℤ}
    (hm : IsCoprime (n : ℤ) m) :
    ∃ Φ : (Fin 2 × Circle) × ℂ → LensSpace n m, IsOpenEmbedding Φ ∧
      (∀ q, lensConj n m (Φ q) = Φ (q.1, -q.2)) ∧ ∀ e, lensConj n m e = e → e ∈ range Φ := by
  have hfib : ∀ x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, LensSpace.mk n m x = LensSpace.mk n
      m y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * π / n) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * π / n) ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun x y => Quotient.eq (r := lensSetoid n m)
  have hq : IsQuotientMap (LensSpace.mk n m) := isQuotientMap_quotient_mk'
  have : T2Space (LensSpace n m) :=
    ComplexSphere.t2Space_of_cyclic hq (Circle.exp_two_pi_div_pow_self n) hn hfib
  have hloc := (ComplexSphere.isCoveringMap_of_cyclic hq
    (Circle.isPrimitiveRoot_exp_two_pi_div n hn.ne') hn hm hfib).isLocalHomeomorph
  -- the squaring of the circles
  set Q : (Fin 2 × Circle) × ℂ → (Fin 2 × Circle) × ℂ := fun q => ((q.1.1, q.1.2 ^ 2), q.2)
  have hsq := Circle.isQuotientCoveringMap_npow 2
  have hQo : IsOpenMap Q :=
    (IsOpenMap.id.prodMap hsq.isCoveringMap.isLocalHomeomorph.isOpenMap).prodMap IsOpenMap.id
  have hQs : Surjective Q := fun q => by
    obtain ⟨c, hc⟩ := hsq.surjective q.1.2
    exact ⟨((q.1.1, c), q.2), Prod.ext (Prod.ext rfl hc) rfl⟩
  have hQ : IsQuotientMap Q := hQo.isQuotientMap (by fun_prop) hQs
  set T := evenTube n m
  set Φ₀ : (Fin 2 × Circle) × ℂ → LensSpace n m :=
    fun q => T ((q.1.1, surjInv hsq.surjective q.1.2), q.2)
  have hΦQ : ∀ q, Φ₀ (Q q) = T q := fun q =>
    evenTube_eq_of_sq_eq hn heven hm q.1.1 (surjInv_eq hsq.surjective _) q.2
  -- the tube map is continuous, open and locally injective
  set g : (Fin 2 × Circle) × ℂ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun q => halfRot n m (q.1.1 : ℕ) (normalTube (shear (q.1.2, q.2))).1
  have hgs : ∀ i : Fin 2, IsOpenEmbedding fun p : Circle × ℂ => g ((i, p.1), p.2) := fun i =>
    (halfRot n m (i : ℕ)).isOpenEmbedding.comp
      ((isOpen_ne.preimage continuous_reVec).isOpenEmbedding_subtypeVal.comp
        (normalTube.isOpenEmbedding.comp shear.isOpenEmbedding))
  set e := Homeomorph.prodAssoc (Fin 2) Circle ℂ
  have hgc : Continuous g := by
    have h : Continuous fun p : Fin 2 × Circle × ℂ => g (e.symm p) :=
      continuous_prod_of_discrete_left.2 fun i => (hgs i).continuous
    exact (e.symm.isQuotientMap.continuous_iff).2 h
  have hTo : IsOpenMap T := by
    intro U hU
    have h : T '' U = ⋃ i : Fin 2, (LensSpace.mk n m ∘ fun p : Circle × ℂ => g ((i, p.1), p.2)) ''
        {p | ((i, p.1), p.2) ∈ U} := by
      ext y
      simp only [mem_image, mem_iUnion, Set.mem_ofPred_eq, comp_apply]
      constructor
      · rintro ⟨q, hq', rfl⟩
        exact ⟨q.1.1, (q.1.2, q.2), hq', rfl⟩
      · rintro ⟨i, p, hp, rfl⟩
        exact ⟨((i, p.1), p.2), hp, rfl⟩
    rw [h]
    exact isOpen_iUnion fun i => (hloc.isOpenMap.comp (hgs i).isOpenMap) _
      (hU.preimage (by fun_prop))
  have hΦc : Continuous Φ₀ := by
    rw [hQ.continuous_iff, show Φ₀ ∘ Q = T from funext hΦQ]
    exact hq.continuous.comp hgc
  have hΦo : IsOpenMap Φ₀ := by
    intro U hU
    rw [← image_preimage_eq U hQs, ← image_comp, show Φ₀ ∘ Q = T from funext hΦQ]
    exact hTo _ (hU.preimage hQ.continuous)
  -- it is injective near the two circles
  set K : Set ((Fin 2 × Circle) × ℂ) := univ ×ˢ {0}
  obtain ⟨U, hU, hinj⟩ : ∃ U ∈ 𝓝ˢ K, InjOn Φ₀ U := by
    refine InjOn.exists_mem_nhdsSet ?_ (isCompact_univ.prod isCompact_singleton)
      (fun x _ => hΦc.continuousAt) fun x _ => ?_
    · rintro a ha b hb h
      obtain ⟨⟨⟨i, c⟩, v⟩, rfl⟩ := hQs a
      obtain ⟨⟨⟨i', c'⟩, v'⟩, rfl⟩ := hQs b
      obtain rfl : v = 0 := ha.2
      obtain rfl : v' = 0 := hb.2
      rw [hΦQ, hΦQ] at h
      simp only [T, evenTube, shear, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, mul_zero] at h
      obtain ⟨rfl, hc⟩ := eq_and_sq_eq_of_mk_halfRot_eq hn heven hm h
      simp [Q, hc]
    · obtain ⟨a, rfl⟩ := hQs x
      obtain ⟨e', he', heq⟩ := hloc (g a)
      set V : Set ((Fin 2 × Circle) × ℂ) := {q | q.1.1 = a.1.1} ∩ g ⁻¹' e'.source
      have hV : IsOpen V :=
        ((isOpen_discrete {a.1.1}).preimage (continuous_fst.comp continuous_fst)).inter
          (e'.open_source.preimage hgc)
      refine ⟨Q '' V, (hQo V hV).mem_nhds ⟨a, ⟨rfl, he'⟩, rfl⟩, ?_⟩
      rintro _ ⟨q, ⟨hqi, hqs⟩, rfl⟩ _ ⟨q', ⟨hqi', hqs'⟩, rfl⟩ h
      rw [hΦQ, hΦQ] at h
      have hg : g q = g q' := (heq ▸ e'.injOn) hqs hqs' h
      have hii : q.1.1 = q'.1.1 := hqi.trans hqi'.symm
      have hp : (q.1.2, q.2) = (q'.1.2, q'.2) := (hgs q.1.1).injective (by
        show g q = g ((q.1.1, q'.1.2), q'.2)
        rw [hii]
        exact hg)
      obtain ⟨hc, hv⟩ := Prod.mk.inj hp
      rw [show q = q' from Prod.ext (Prod.ext hii hc) hv]
  obtain ⟨V, hVo, hKV, hVU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨W, W', -, hW', hW, h0, hsub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hVo hKV
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW' 0 (h0 rfl)
  set S : ℂ → ℂ := fun z => (δ : ℂ) * (Homeomorph.unitBall z : ℂ) with hS
  have hSo : IsOpenEmbedding S :=
    (Homeomorph.mulLeft₀ (δ : ℂ) (Complex.ofReal_ne_zero.2 hδ.ne')).isOpenEmbedding.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  have hSneg : ∀ z, S (-z) = -S z := fun z => by
    simp only [hS, Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply,
      norm_neg, smul_neg, mul_neg]
  set j : (Fin 2 × Circle) × ℂ → (Fin 2 × Circle) × ℂ := fun q => (q.1, S q.2)
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap hSo
  have hjU : ∀ q, j q ∈ U := fun q => hVU <| hsub ⟨hW (mem_univ _), hδW <| by
    have h1 := mem_ball_zero_iff.1 (Homeomorph.unitBall q.2).2
    rw [mem_ball_zero_iff]
    simp only [j, hS, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    nlinarith⟩
  refine ⟨Φ₀ ∘ j, IsOpenEmbedding.of_continuous_injective_isOpenMap (hΦc.comp hj.continuous)
    (fun q q' h => hj.injective (hinj (hjU q) (hjU q') h)) (hΦo.comp hj.isOpenMap),
    fun q => ?_, fun z hz => ?_⟩
  · simp only [comp_apply, j, hSneg, Φ₀, T, lensConj_evenTube]
  · obtain ⟨i, x, rfl, hx⟩ := exists_halfRot_real_of_lensConj_eq hz
    obtain ⟨c, rfl⟩ := exists_normalTube_eq hx
    refine ⟨((i, c ^ 2), 0), ?_⟩
    have hS0 : S 0 = 0 := by simp [hS, Homeomorph.coe_unitBall_apply_zero]
    show Φ₀ ((i, c ^ 2), S 0) = _
    rw [hS0]
    refine (hΦQ ((i, c), 0)).trans ?_
    simp [T, evenTube, shear]

/-- The conjugation of a lens space is a half turn of a tube around its fixed points, over a
space that is locally a line. -/
theorem exists_lensTubes {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : IsCoprime (n : ℤ) m) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (Φ : Y × ℂ → LensSpace n m),
      (∀ y : Y, ∃ a : OpenPartialHomeomorph Y ℝ, y ∈ a.source) ∧ IsOpenEmbedding Φ ∧
      (∀ q, lensConj n m (Φ q) = Φ (q.1, -q.2)) ∧ ∀ e, lensConj n m e = e → e ∈ range Φ := by
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨Φ, hΦ⟩ := exists_lensTube_even hn heven hm
    refine ⟨Fin 2 × Circle, inferInstance, Φ, fun y => ?_, hΦ⟩
    obtain ⟨a, ha⟩ := BranchedCover.exists_chart_circle y.2
    have hi : IsOpenEmbedding fun c : Circle => (y.1, c) :=
      IsOpenEmbedding.of_continuous_injective_isOpenMap (by fun_prop)
        (fun _ _ h => (Prod.mk.inj h).2) fun U hU => by
          rw [show (fun c : Circle => (y.1, c)) '' U = {y.1} ×ˢ U by
            rw [singleton_prod]]
          exact (isOpen_discrete _).prod hU
    refine ⟨(hi.toOpenPartialHomeomorph _).symm.trans a, ⟨y.2, mem_univ _, rfl⟩, ?_⟩
    have hy2 : (hi.toOpenPartialHomeomorph _).symm y = y.2 := hi.toOpenPartialHomeomorph_left_inv
    simp only [mem_preimage, OpenPartialHomeomorph.symm_symm]
    rw [hy2]
    exact ha
  · obtain ⟨Φ, hΦ⟩ := exists_lensTube hn hodd hm
    exact ⟨Circle, inferInstance, Φ, BranchedCover.exists_chart_circle, hΦ⟩

end Knot.TwoBridgeCover
