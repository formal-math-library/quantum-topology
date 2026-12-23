import Canon.Lemmas.Subfactor.JonesTowerBasis
import Canon.Lemmas.VonNeumann.ActionGNS
import Canon.Lemmas.VonNeumann.RadonNikodym

/-!
# The Jones projections of a tower act on the spaces `L²` of its levels

A tower `T 0 ⊆ T 1 ⊆ T 2 ⊆ ⋯` with the laws of `Subfactor.IsAlgebraicJonesTower` is an iterated
basic construction in the spatial sense: for every `k` the level `T (k + 2)` acts faithfully on
the completion `L²(T (k + 1), tr)`, extending left multiplication by `T (k + 1)`, and `e (k + 1)`
acts as the orthogonal projection onto the closure of `T k`.

## Main results

* `Subfactor.IsAlgebraicJonesTower.actHom`: the action of `T (k + 2)` on `T (k + 1)`, given by
  `z * b * e (k + 1) = (z · b) * e (k + 1)`.
* `Subfactor.IsAlgebraicJonesTower.exists_bound`: left multiplication by an element of a level
  is bounded for `tr (star x * x)`, when `T 1` is a copy of a von Neumann algebra.
* `Subfactor.IsAlgebraicJonesTower.isJonesProjection`: the spatial statement.
* `Subfactor.isJonesTower_of_isAlgebraicJonesTower`: a tower with these properties over a
  finite-index inclusion of factors of type II₁ is a Jones tower.

## See more

* V. F. R. Jones, *Index for subfactors*, Invent. Math. 72 (1983), §3.
* M. Pimsner, S. Popa, *Entropy and index for subfactors*, §1.
-/

open scoped InnerProductSpace

namespace Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

namespace IsAlgebraicJonesTower

/-- On each level the value of the trace at `star x * x` is a real number. -/
theorem exists_tr_star_mul_self (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ T k) : ∃ r : ℝ, 0 ≤ r ∧ tr (star x * x) = r := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact ⟨0, le_rfl, by rw [mul_zero, map_zero, Complex.ofReal_zero]⟩
  · obtain ⟨r, hr, hxr⟩ := h.tr_star_mul_self_pos k x hx h0
    exact ⟨r, hr.le, hxr⟩

/-- On each level the trace of `star x * x` has non-negative real part. -/
theorem re_tr_star_mul_self_nonneg (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ T k) : 0 ≤ (tr (star x * x)).re := by
  obtain ⟨r, hr, hxr⟩ := h.exists_tr_star_mul_self hx
  rw [hxr, Complex.ofReal_re]
  exact hr

/-- On each level the trace of the adjoint is the conjugate of the trace. -/
theorem tr_star (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B} (hx : x ∈ T k) :
    tr (star x) = starRingEnd ℂ (tr x) := by
  obtain ⟨r, -, hr⟩ := h.exists_tr_star_mul_self (add_mem (one_mem (T k)) hx)
  obtain ⟨s, -, hs⟩ := h.exists_tr_star_mul_self
    (add_mem (one_mem (T k)) ((T k).smul_mem hx Complex.I))
  obtain ⟨t, -, ht⟩ := h.exists_tr_star_mul_self hx
  have e1 : star (1 + x) * (1 + x) = 1 + x + star x + star x * x := by
    rw [star_add, star_one]
    noncomm_ring
  have e2 : star (1 + Complex.I • x) * (1 + Complex.I • x)
      = 1 + Complex.I • x - Complex.I • star x + star x * x := by
    rw [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, add_mul, mul_add,
      mul_add, one_mul, one_mul, mul_one, smul_mul_smul_comm, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul, neg_smul]
    abel
  rw [e1, map_add, map_add, map_add, h.tr_one, ht] at hr
  rw [e2, map_add, map_sub, map_add, map_smul, map_smul, h.tr_one, ht, smul_eq_mul,
    smul_eq_mul] at hs
  have hr' := congrArg Complex.im hr
  have hs' := congrArg Complex.im hs
  simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.sub_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, add_zero] at hr' hs'
  refine Complex.ext ?_ ?_
  · rw [Complex.conj_re]; linarith
  · rw [Complex.conj_im]; linarith

/-! ### The action of a level on the level below -/

/-- The level `T (k + 2)` maps `T (k + 1) * e (k + 1)` into itself under left multiplication. -/
theorem exists_mul_mul_e_eq (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {z b : B}
    (hz : z ∈ T (k + 2)) (hb : b ∈ T (k + 1)) :
    ∃ c ∈ T (k + 1), z * b * e (k + 1) = c * e (k + 1) := by
  have key : ∀ z ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y},
      ∃ c ∈ T (k + 1), z * b * e (k + 1) = c * e (k + 1) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      obtain ⟨w, hw, -, hwe⟩ := h.e_mul_mul_e k (y * b) (mul_mem hy hb)
      refine ⟨x * w, mul_mem hx (h.mono k hw), ?_⟩
      calc x * e (k + 1) * y * b * e (k + 1) = x * (e (k + 1) * (y * b) * e (k + 1)) := by
            noncomm_ring
        _ = x * w * e (k + 1) := by rw [hwe, mul_assoc]
    | zero => exact ⟨0, zero_mem _, by rw [zero_mul, zero_mul]⟩
    | add z z' _ _ hz hz' =>
      obtain ⟨c, hc, hzc⟩ := hz
      obtain ⟨c', hc', hzc'⟩ := hz'
      exact ⟨c + c', add_mem hc hc', by rw [add_mul, add_mul, hzc, hzc', add_mul]⟩
    | smul a z _ hz =>
      obtain ⟨c, hc, hzc⟩ := hz
      exact ⟨a • c, (T (k + 1)).smul_mem hc a, by
        rw [smul_mul_assoc, smul_mul_assoc, hzc, smul_mul_assoc]⟩
  refine key z ?_
  rw [h.span_eq k]
  exact hz

/-- The action of `T (k + 2)` on `T (k + 1)`: the element `c` with `z * b * e = c * e`. -/
noncomputable def act (h : IsAlgebraicJonesTower T e tr) (k : ℕ) (z : T (k + 2))
    (b : T (k + 1)) : T (k + 1) :=
  ⟨Classical.choose (h.exists_mul_mul_e_eq k z.2 b.2),
    (Classical.choose_spec (h.exists_mul_mul_e_eq k z.2 b.2)).1⟩

/-- The defining property of the action. -/
theorem act_mul_e (h : IsAlgebraicJonesTower T e tr) (k : ℕ) (z : T (k + 2)) (b : T (k + 1)) :
    (h.act k z b : B) * e (k + 1) = z * b * e (k + 1) :=
  (Classical.choose_spec (h.exists_mul_mul_e_eq k z.2 b.2)).2.symm

/-- The action is characterised by its defining property. -/
theorem act_eq (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {z : T (k + 2)} {b c : T (k + 1)}
    (hc : (z : B) * b * e (k + 1) = c * e (k + 1)) : h.act k z b = c := by
  have h1 : ((h.act k z b : B) - c) * e (k + 1) = 0 := by
    rw [sub_mul, h.act_mul_e, hc, sub_self]
  exact Subtype.ext (sub_eq_zero.1 (h.eq_zero_of_mul_e k (sub_mem (h.act k z b).2 c.2) h1))

/-- The action of an element of `T (k + 2)`, as a linear map of `T (k + 1)`. -/
noncomputable def actLin (h : IsAlgebraicJonesTower T e tr) (k : ℕ) (z : T (k + 2)) :
    T (k + 1) →ₗ[ℂ] T (k + 1) where
  toFun := h.act k z
  map_add' b b' := h.act_eq k (by
    rw [AddMemClass.coe_add, AddMemClass.coe_add, mul_add, add_mul, add_mul, h.act_mul_e,
      h.act_mul_e])
  map_smul' a b := h.act_eq k (by
    rw [RingHom.id_apply, SetLike.val_smul, SetLike.val_smul, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, h.act_mul_e])

/-- The linear map `actLin k z` sends `b` to `act k z b`. -/
theorem actLin_apply (h : IsAlgebraicJonesTower T e tr) (k : ℕ) (z : T (k + 2)) (b : T (k + 1)) :
    h.actLin k z b = h.act k z b := rfl

/-- The action of `T (k + 2)` on `T (k + 1)`, as a homomorphism of algebras. -/
noncomputable def actHom (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    T (k + 2) →ₐ[ℂ] Module.End ℂ (T (k + 1)) where
  toFun := h.actLin k
  map_one' := LinearMap.ext fun b => h.act_eq k (by
    rw [OneMemClass.coe_one, one_mul, Module.End.one_apply])
  map_mul' z z' := LinearMap.ext fun b => h.act_eq k (by
    rw [Module.End.mul_apply, actLin_apply, actLin_apply, h.act_mul_e, MulMemClass.coe_mul,
      mul_assoc (z : B), mul_assoc (z : B), mul_assoc (z : B), h.act_mul_e k z' b])
  map_zero' := LinearMap.ext fun b => h.act_eq k (by
    rw [ZeroMemClass.coe_zero, zero_mul, zero_mul, LinearMap.zero_apply, ZeroMemClass.coe_zero,
      zero_mul])
  map_add' z z' := LinearMap.ext fun b => h.act_eq k (by
    rw [AddMemClass.coe_add, add_mul, add_mul, LinearMap.add_apply, AddMemClass.coe_add, add_mul,
      actLin_apply, actLin_apply, h.act_mul_e, h.act_mul_e])
  commutes' a := LinearMap.ext fun b => h.act_eq k (by
    rw [Module.algebraMap_end_apply, SetLike.val_smul, Algebra.algebraMap_eq_smul_one,
      SetLike.val_smul, OneMemClass.coe_one, smul_mul_assoc, one_mul])

/-- An element of `T (k + 1)` acts by left multiplication. -/
theorem act_of_mem (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {z : T (k + 2)}
    (hz : (z : B) ∈ T (k + 1)) (b : T (k + 1)) : (h.act k z b : B) = z * b :=
  congrArg Subtype.val (h.act_eq k (c := ⟨z * b, mul_mem hz b.2⟩) rfl)

/-- The Jones projection acts by the conditional expectation onto `T k`. -/
theorem act_e (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {p : T (k + 2)} (hp : (p : B) = e (k + 1))
    (b : T (k + 1)) :
    (h.act k p b : B) ∈ T k ∧ ∀ z ∈ T k, tr ((h.act k p b : B) * z) = tr (b * z) := by
  obtain ⟨y, hy, hyz, hye⟩ := h.e_mul_mul_e k b b.2
  have h1 : h.act k p b = ⟨y, h.mono k hy⟩ := h.act_eq k (by rw [hp, hye])
  rw [h1]
  exact ⟨hy, hyz⟩

/-- The Jones projection fixes `T k` under the action. -/
theorem act_e_of_mem (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {p : T (k + 2)}
    (hp : (p : B) = e (k + 1)) {b : T (k + 1)} (hb : (b : B) ∈ T k) : h.act k p b = b :=
  h.act_eq k (by rw [hp, h.e_mul_mul_e_of_mem k hb])

/-- The action is symmetric for the inner product `tr (star x * y)` of `T (k + 1)`. -/
theorem tr_star_act_mul (h : IsAlgebraicJonesTower T e tr) (k : ℕ) (z : T (k + 2))
    (b b' : T (k + 1)) :
    tr (star (h.act k z b : B) * b') = tr (star (b : B) * h.act k (star z) b') := by
  have he := h.e_isStarProjection k
  have hem := h.e_mem k
  have h12 := h.mono (k + 1)
  refine mul_left_cancel₀ h.tau_ne_zero ?_
  rw [← h.markov k _ (mul_mem (star_mem (h.act k z b).2) b'.2),
    ← h.markov k _ (mul_mem (star_mem b.2) (h.act k (star z) b').2)]
  calc tr (star (h.act k z b : B) * b' * e (k + 1))
      = tr (e (k + 1) * (star (h.act k z b : B) * b')) :=
        h.tr_mul_comm (k + 2) _ (mul_mem (star_mem (h12 (h.act k z b).2)) (h12 b'.2)) _ hem
    _ = tr (star ((h.act k z b : B) * e (k + 1)) * b') := by
        rw [star_mul, he.isSelfAdjoint.star_eq, mul_assoc]
    _ = tr (star ((z : B) * b * e (k + 1)) * b') := by rw [h.act_mul_e]
    _ = tr (e (k + 1) * (star (b : B) * star (z : B) * b')) := by
        simp only [star_mul, he.isSelfAdjoint.star_eq, mul_assoc]
    _ = tr (star (b : B) * star (z : B) * b' * e (k + 1)) :=
        (h.tr_mul_comm (k + 2) _
          (mul_mem (mul_mem (star_mem (h12 b.2)) (star_mem z.2)) (h12 b'.2)) _ hem).symm
    _ = tr (star (b : B) * (((star z : T (k + 2)) : B) * b' * e (k + 1))) := by
        simp only [StarMemClass.coe_star, mul_assoc]
    _ = tr (star (b : B) * h.act k (star z) b' * e (k + 1)) := by
        rw [← h.act_mul_e, mul_assoc]

/-- The conditional expectation onto `T k` does not increase `tr (star x * x)`. -/
theorem re_tr_star_mul_self_le (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {b y : B}
    (hb : b ∈ T (k + 1)) (hy : y ∈ T k) (hyz : ∀ z ∈ T k, tr (y * z) = tr (b * z)) :
    (tr (star y * y)).re ≤ (tr (star b * b)).re := by
  have hy1 : y ∈ T (k + 1) := h.mono k hy
  have h1 : tr (star y * b) = tr (star y * y) := by
    rw [h.tr_mul_comm (k + 1) _ (star_mem hy1) _ hb, ← hyz _ (star_mem hy),
      h.tr_mul_comm (k + 1) _ hy1 _ (star_mem hy1)]
  have h2 : tr (star b * y) = starRingEnd ℂ (tr (star y * y)) := by
    rw [← h1, ← h.tr_star (mul_mem (star_mem hy1) hb), star_mul, star_star]
  have h3 := h.re_tr_star_mul_self_nonneg (sub_mem hb hy1)
  have h4 : star (b - y) * (b - y) = star b * b - star b * y - star y * b + star y * y := by
    rw [star_sub]
    noncomm_ring
  rw [h4, map_add, map_sub, map_sub, h1, h2, Complex.add_re, Complex.sub_re, Complex.sub_re,
    Complex.conj_re] at h3
  linarith

/-- The parallelogram inequality for `tr (star x * x)` on a level. -/
theorem re_tr_star_add_mul_self_le (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {c c' : B}
    (hc : c ∈ T k) (hc' : c' ∈ T k) :
    (tr (star (c + c') * (c + c'))).re
      ≤ 2 * (tr (star c * c)).re + 2 * (tr (star c' * c')).re := by
  have h1 := h.re_tr_star_mul_self_nonneg (sub_mem hc hc')
  have h2 : star (c + c') * (c + c') + star (c - c') * (c - c')
      = (2 : ℂ) • (star c * c) + (2 : ℂ) • (star c' * c') := by
    rw [star_add, star_sub, two_smul, two_smul]
    noncomm_ring
  have h3 := congrArg (fun x => (tr x).re) h2
  simp only [map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at h3
  linarith

/-- The action of every element of `T (k + 2)` is bounded for `tr (star x * x)`, if the left
multiplications of `T (k + 1)` are. -/
theorem exists_act_bound (h : IsAlgebraicJonesTower T e tr) (k : ℕ)
    (hbd : ∀ a ∈ T (k + 1), ∃ r : ℝ, 0 ≤ r ∧ ∀ b ∈ T (k + 1),
      (tr (star (a * b) * (a * b))).re ≤ r * (tr (star b * b)).re)
    (z : T (k + 2)) :
    ∃ r : ℝ, ∀ b : T (k + 1),
      (tr (star (h.act k z b : B) * h.act k z b)).re ≤ r * (tr (star (b : B) * b)).re := by
  have key : ∀ z ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y},
      ∀ hz : z ∈ T (k + 2), ∃ r : ℝ, 0 ≤ r ∧ ∀ b : T (k + 1),
        (tr (star (h.act k ⟨z, hz⟩ b : B) * h.act k ⟨z, hz⟩ b)).re
          ≤ r * (tr (star (b : B) * b)).re := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      intro hz
      obtain ⟨rx, hrx, hbx⟩ := hbd x hx
      obtain ⟨ry, hry, hby⟩ := hbd y hy
      refine ⟨rx * ry, mul_nonneg hrx hry, fun b => ?_⟩
      obtain ⟨w, hw, hwz, hwe⟩ := h.e_mul_mul_e k (y * b) (mul_mem hy b.2)
      have h1 : h.act k ⟨x * e (k + 1) * y, hz⟩ b = ⟨x * w, mul_mem hx (h.mono k hw)⟩ :=
        h.act_eq k (by
          show x * e (k + 1) * y * b * e (k + 1) = x * w * e (k + 1)
          calc x * e (k + 1) * y * b * e (k + 1) = x * (e (k + 1) * (y * b) * e (k + 1)) := by
                noncomm_ring
            _ = x * w * e (k + 1) := by rw [hwe, mul_assoc])
      rw [h1]
      calc (tr (star (x * w) * (x * w))).re ≤ rx * (tr (star w * w)).re :=
            hbx w (h.mono k hw)
        _ ≤ rx * (tr (star (y * b) * (y * b))).re :=
            mul_le_mul_of_nonneg_left (h.re_tr_star_mul_self_le (mul_mem hy b.2) hw hwz) hrx
        _ ≤ rx * (ry * (tr (star (b : B) * b)).re) :=
            mul_le_mul_of_nonneg_left (hby b b.2) hrx
        _ = rx * ry * (tr (star (b : B) * b)).re := (mul_assoc _ _ _).symm
    | zero =>
      intro hz
      refine ⟨0, le_rfl, fun b => ?_⟩
      have h1 : h.act k ⟨0, hz⟩ b = 0 := (LinearMap.congr_fun (map_zero (h.actHom k)) b)
      rw [h1, ZeroMemClass.coe_zero, mul_zero, map_zero, zero_mul]
      exact le_of_eq Complex.zero_re
    | add z z' hz1 hz1' hz hz' =>
      intro hzz
      have hz2 : z ∈ T (k + 2) := by rw [h.span_eq k] at hz1; exact hz1
      have hz2' : z' ∈ T (k + 2) := by rw [h.span_eq k] at hz1'; exact hz1'
      obtain ⟨r, hr, hzr⟩ := hz hz2
      obtain ⟨r', hr', hzr'⟩ := hz' hz2'
      refine ⟨2 * r + 2 * r', by positivity, fun b => ?_⟩
      have h1 : h.act k ⟨z + z', hzz⟩ b = h.act k ⟨z, hz2⟩ b + h.act k ⟨z', hz2'⟩ b :=
        LinearMap.congr_fun (map_add (h.actHom k) ⟨z, hz2⟩ ⟨z', hz2'⟩) b
      rw [h1, AddMemClass.coe_add]
      have h2 := h.re_tr_star_add_mul_self_le (h.act k ⟨z, hz2⟩ b).2 (h.act k ⟨z', hz2'⟩ b).2
      have h3 := hzr b
      have h4 := hzr' b
      nlinarith [h.re_tr_star_mul_self_nonneg b.2]
    | smul a z hz1 hz =>
      intro hzz
      have hz2 : z ∈ T (k + 2) := by rw [h.span_eq k] at hz1; exact hz1
      obtain ⟨r, hr, hzr⟩ := hz hz2
      refine ⟨Complex.normSq a * r, mul_nonneg (Complex.normSq_nonneg a) hr, fun b => ?_⟩
      have h1 : h.act k ⟨a • z, hzz⟩ b = a • h.act k ⟨z, hz2⟩ b :=
        LinearMap.congr_fun (map_smul (h.actHom k) a ⟨z, hz2⟩) b
      rw [h1, SetLike.val_smul, star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul,
        Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hzr b) (Complex.normSq_nonneg a)
  obtain ⟨r, -, hr⟩ := key z (by rw [h.span_eq k]; exact z.2) z.2
  exact ⟨r, hr⟩

/-! ### The representation on the space `L²` of a level -/

/-- The inner product `tr (star x * y)` of a level of the tower. -/
noncomputable abbrev core (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    PreInnerProductSpace.Core ℂ (T k) where
  inner x y := tr (star (x : B) * y)
  conj_inner_symm x y := by
    rw [← h.tr_star (mul_mem (star_mem y.2) x.2), star_mul, star_star]
  re_inner_nonneg x := h.re_tr_star_mul_self_nonneg x.2
  add_left x y z := by
    rw [AddMemClass.coe_add, star_add, add_mul, map_add]
  smul_left x y r := by
    rw [SetLike.val_smul, star_smul, smul_mul_assoc, map_smul]
    rfl

/-- The inner product of `core k` is `⟪x, y⟫ = tr (star x * y)`. -/
theorem core_inner (h : IsAlgebraicJonesTower T e tr) (k : ℕ) (x y : T k) :
    (h.core k).inner x y = tr (star (x : B) * y) := rfl

end IsAlgebraicJonesTower

/-- The Jones projection of `A₀ ⊆ A₁` may be exhibited on any algebra `C` that is the star-algebra
generated by `A₁` and `e`. -/
theorem isJonesProjection_of_adjoin_eq {A₀ A₁ C : StarSubalgebra ℂ B} {e : B} {tr : B →ₗ[ℂ] ℂ}
    (hC : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {e}) = C)
    (hex : ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : C →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K),
      Function.Injective π ∧ (∀ x : C, (x : B) ∈ A₁ → ⟪Ω, π x Ω⟫_ℂ = tr x) ∧
      Dense {ξ : K | ∃ x, π x Ω = ξ ∧ (x : B) ∈ A₁} ∧
      ∃ p, IsStarProjection (π p) ∧ (p : B) = e ∧
        Set.range (π p) = closure {ξ : K | ∃ x, π x Ω = ξ ∧ (x : B) ∈ A₀}) :
    IsJonesProjection A₀ A₁ e tr := by
  subst hC
  exact hex

namespace IsAlgebraicJonesTower

/-- **The Jones projections of a tower are Jones projections on `L²`.** If left multiplication
by the elements of `T (k + 1)` is bounded for `tr (star x * x)`, then `T (k + 2)` acts faithfully
on the completion `L²(T (k + 1), tr)`, with `e (k + 1)` the orthogonal projection onto the
closure of `T k`. -/
theorem isJonesProjection (h : IsAlgebraicJonesTower T e tr) (k : ℕ)
    (hbd : ∀ a ∈ T (k + 1), ∃ r : ℝ, 0 ≤ r ∧ ∀ b ∈ T (k + 1),
      (tr (star (a * b) * (a * b))).re ≤ r * (tr (star b * b)).re) :
    IsJonesProjection (T k) (T (k + 1)) (e (k + 1)) tr := by
  obtain ⟨K, _, _, _, π, vec, hdense, hinner, hπ⟩ :=
    exists_starAlgHom_of_action (h.core (k + 1)) (h.actHom k)
      (fun z u v => h.tr_star_act_mul k z u v) (h.exists_act_bound k hbd)
  have h12 := h.mono (k + 1)
  have hπ' : ∀ (z : T (k + 2)) (b : T (k + 1)), π z (vec b) = vec (h.act k z b) := hπ
  -- the vector of an element of `T (k + 1)` is the value of its operator at the vector of `1`
  have hvec : ∀ (x : T (k + 2)) (hx : (x : B) ∈ T (k + 1)), π x (vec 1) = vec ⟨x, hx⟩ := by
    intro x hx
    rw [hπ']
    congr 1
    refine Subtype.ext ?_
    rw [h.act_of_mem k hx, OneMemClass.coe_one, mul_one]
  have hzero : ∀ b : T (k + 1), vec b = 0 → b = 0 := by
    intro b hb
    have h1 : tr (star (b : B) * b) = 0 := by
      rw [← h.core_inner, ← hinner, hb, inner_zero_left]
    exact Subtype.ext (h.eq_zero_of_tr_star_mul_self b.2 h1)
  let p : T (k + 2) := ⟨e (k + 1), h.e_mem k⟩
  have hp : IsStarProjection p :=
    ⟨Subtype.ext (h.e_isStarProjection k).isIdempotentElem,
      Subtype.ext (h.e_isStarProjection k).isSelfAdjoint⟩
  have hπp : IsStarProjection (π p) :=
    ⟨by rw [IsIdempotentElem, ← map_mul, hp.isIdempotentElem.eq],
      by rw [IsSelfAdjoint, ← map_star, hp.isSelfAdjoint.star_eq]⟩
  refine isJonesProjection_of_adjoin_eq (h.adjoin_eq k)
    ⟨K, inferInstance, inferInstance, inferInstance, π, vec 1, ?_, ?_, ?_, p, hπp, rfl, ?_⟩
  · -- faithfulness
    refine (injective_iff_map_eq_zero π).2 fun z hz => ?_
    have h1 : ∀ b : T (k + 1), (z : B) * b * e (k + 1) = 0 := by
      intro b
      have h2 : h.act k z b = 0 := hzero _ (by rw [← hπ', hz, zero_apply])
      rw [← h.act_mul_e, h2, ZeroMemClass.coe_zero, zero_mul]
    have h3 : ∀ w ∈ Submodule.span ℂ
        {w : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), w = x * e (k + 1) * y}, (z : B) * w = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hw
        rw [← mul_assoc, ← mul_assoc, h1 ⟨x, hx⟩, zero_mul]
      | zero => exact mul_zero _
      | add w w' _ _ hw hw' => rw [mul_add, hw, hw', add_zero]
      | smul a w _ hw => rw [mul_smul_comm, hw, smul_zero]
    refine Subtype.ext ?_
    have h4 := h3 1 (by rw [h.span_eq k]; exact one_mem (T (k + 2)))
    rwa [mul_one] at h4
  · -- the vector state is the trace
    intro x hx
    rw [hvec x hx, hinner, h.core_inner, OneMemClass.coe_one, star_one, one_mul]
  · -- the vector is cyclic
    refine hdense.mono ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨⟨b, h12 b.2⟩, hvec _ b.2, b.2⟩
  · -- the range of the projection
    have hclosed : IsClosed (Set.range (π p)) := by
      have h1 : Set.range (π p) = {ξ | π p ξ = ξ} := by
        ext ξ
        constructor
        · rintro ⟨η, rfl⟩
          show π p (π p η) = π p η
          rw [← mul_apply_eq_comp, hπp.isIdempotentElem.eq]
        · intro hξ
          exact ⟨ξ, hξ⟩
      rw [h1]
      exact isClosed_eq (π p).continuous continuous_id
    refine Set.Subset.antisymm ?_ (closure_minimal ?_ hclosed)
    · rintro _ ⟨η, rfl⟩
      have h1 : π p η ∈ closure (π p '' Set.range vec) :=
        image_closure_subset_closure_image (π p).continuous ⟨η, hdense η, rfl⟩
      refine closure_mono ?_ h1
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      obtain ⟨hb, -⟩ := h.act_e k (p := p) rfl b
      refine ⟨⟨h.act k p b, h12 (h.act k p b).2⟩, ?_, hb⟩
      rw [hvec _ (h.act k p b).2, hπ']
    · rintro _ ⟨x, rfl, hx⟩
      have hx1 : (x : B) ∈ T (k + 1) := h.mono k hx
      refine ⟨vec ⟨x, hx1⟩, ?_⟩
      rw [hπ', h.act_e_of_mem k (p := p) rfl (b := ⟨x, hx1⟩) hx, hvec x hx1]

/-! ### Left multiplication is bounded -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- Left multiplication by an element of the level `T 1`, the copy of a von Neumann algebra, is
bounded for `tr (star x * x)` on every level. -/
theorem exists_bound_of_mem_one (h : IsAlgebraicJonesTower T e tr)
    (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1) (m : ℕ) {a : B} (ha : a ∈ T 1) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ b ∈ T m,
      (tr (star (a * b) * (a * b))).re ≤ r * (tr (star b * b)).re := by
  obtain ⟨x, rfl⟩ : ∃ x : M.toStarSubalgebra, (ι x : B) = a :=
    ⟨ι.symm ⟨a, ha⟩, by rw [ι.apply_symm_apply]⟩
  set c : ℝ := ‖(x : H →L[ℂ] H)‖ ^ 2 with hc
  have hy0 : 0 ≤ algebraMap ℝ (H →L[ℂ] H) c - star (x : H →L[ℂ] H) * x :=
    sub_nonneg.2 CStarAlgebra.star_mul_le_algebraMap_norm_sq
  have hyM : algebraMap ℝ (H →L[ℂ] H) c - star (x : H →L[ℂ] H) * x ∈ M := by
    refine sub_mem ?_ (mul_mem (star_mem x.2) x.2)
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H)]
    exact M.toStarSubalgebra.algebraMap_mem _
  set w : H →L[ℂ] H := CFC.sqrt (algebraMap ℝ (H →L[ℂ] H) c - star (x : H →L[ℂ] H) * x) with hw
  have hwM : w ∈ M := M.sqrt_mem hyM
  have hww : star w * w = algebraMap ℝ (H →L[ℂ] H) c - star (x : H →L[ℂ] H) * x := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq]
    exact CFC.sqrt_mul_sqrt_self _ hy0
  have hv : star (ι ⟨w, hwM⟩ : B) * (ι ⟨w, hwM⟩ : B)
      = (c : ℂ) • (1 : B) - star (ι x : B) * (ι x : B) := by
    have h1 : star (⟨w, hwM⟩ : M.toStarSubalgebra) * ⟨w, hwM⟩
        = (c : ℂ) • (1 : M.toStarSubalgebra) - star x * x := by
      refine Subtype.ext ?_
      show star w * w = _
      rw [hww, IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H), Algebra.algebraMap_eq_smul_one]
      rfl
    have h2 := congrArg (fun z => ((ι z : T 1) : B)) h1
    simpa only [map_mul, map_star, map_sub, map_smul, map_one, MulMemClass.coe_mul,
      StarMemClass.coe_star, AddSubgroupClass.coe_sub, SetLike.val_smul, OneMemClass.coe_one]
      using h2
  refine ⟨c, by positivity, fun b hb => ?_⟩
  have hmem : (ι ⟨w, hwM⟩ : B) * b ∈ T (max m 1) :=
    mul_mem (h.mono_le (le_max_right m 1) (ι ⟨w, hwM⟩).2) (h.mono_le (le_max_left m 1) hb)
  have h3 := h.re_tr_star_mul_self_nonneg hmem
  have h4 : star ((ι ⟨w, hwM⟩ : B) * b) * ((ι ⟨w, hwM⟩ : B) * b)
      = (c : ℂ) • (star b * b) - star ((ι x : B) * b) * ((ι x : B) * b) := by
    calc star ((ι ⟨w, hwM⟩ : B) * b) * ((ι ⟨w, hwM⟩ : B) * b)
        = star b * (star (ι ⟨w, hwM⟩ : B) * (ι ⟨w, hwM⟩ : B)) * b := by
          rw [star_mul]; noncomm_ring
      _ = (c : ℂ) • (star b * b) - star ((ι x : B) * b) * ((ι x : B) * b) := by
          rw [hv, star_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
          noncomm_ring
  rw [h4, map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h3
  linarith

/-- Left multiplication by a Jones projection is bounded for `tr (star x * x)`. -/
theorem exists_bound_e (h : IsAlgebraicJonesTower T e tr) {j m : ℕ} (hjm : j + 2 ≤ m) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ b ∈ T m,
      (tr (star (e (j + 1) * b) * (e (j + 1) * b))).re ≤ r * (tr (star b * b)).re := by
  have he := h.e_isStarProjection j
  have hem : e (j + 1) ∈ T m := h.e_mem_of_le hjm
  refine ⟨1, zero_le_one, fun b hb => ?_⟩
  have h1 := h.re_tr_star_mul_self_nonneg (mul_mem (sub_mem (one_mem (T m)) hem) hb)
  have h2 : star ((1 - e (j + 1)) * b) * ((1 - e (j + 1)) * b)
      = star b * b - star (e (j + 1) * b) * (e (j + 1) * b) := by
    have h3 : star (e (j + 1)) = e (j + 1) := he.isSelfAdjoint.star_eq
    have h4 : e (j + 1) * e (j + 1) = e (j + 1) := he.isIdempotentElem.eq
    calc star ((1 - e (j + 1)) * b) * ((1 - e (j + 1)) * b)
        = star b * b - star b * e (j + 1) * b - star b * e (j + 1) * b
            + star b * (e (j + 1) * e (j + 1)) * b := by
          rw [star_mul, star_sub, star_one, h3]; noncomm_ring
      _ = star b * b - star (e (j + 1) * b) * (e (j + 1) * b) := by
          rw [h4, star_mul, h3]
          have h5 : star b * e (j + 1) * (e (j + 1) * b) = star b * e (j + 1) * b := by
            rw [mul_assoc, ← mul_assoc (e (j + 1)), h4, mul_assoc]
          rw [h5]; noncomm_ring
  rw [h2, map_sub, Complex.sub_re] at h1
  linarith

/-- Left multiplication by every element of a level is bounded for `tr (star x * x)` on every
higher level, when the level `T 1` is a copy of a von Neumann algebra. -/
theorem exists_bound (h : IsAlgebraicJonesTower T e tr) (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1)
    {j m : ℕ} (hjm : j ≤ m) {a : B} (ha : a ∈ T j) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ b ∈ T m,
      (tr (star (a * b) * (a * b))).re ≤ r * (tr (star b * b)).re := by
  have key : ∀ j, (∀ m, j ≤ m → ∀ a ∈ T j, ∃ r : ℝ, 0 ≤ r ∧ ∀ b ∈ T m,
      (tr (star (a * b) * (a * b))).re ≤ r * (tr (star b * b)).re) ∧
      ∀ m, j + 1 ≤ m → ∀ a ∈ T (j + 1), ∃ r : ℝ, 0 ≤ r ∧ ∀ b ∈ T m,
        (tr (star (a * b) * (a * b))).re ≤ r * (tr (star b * b)).re := by
    intro j
    induction j with
    | zero =>
      exact ⟨fun m _ a ha => h.exists_bound_of_mem_one ι m (h.mono 0 ha),
        fun m _ a ha => h.exists_bound_of_mem_one ι m ha⟩
    | succ j ih =>
      refine ⟨ih.2, fun m hm a ha => ?_⟩
      have hspan : a ∈ Submodule.span ℂ
          {z : B | ∃ x ∈ T (j + 1), ∃ y ∈ T (j + 1), z = x * e (j + 1) * y} := by
        rw [h.span_eq j]
        exact ha
      have hle : T (j + 1) ≤ T m := h.mono_le (by omega)
      have hle2 : T (j + 2) ≤ T m := h.mono_le hm
      clear ha
      induction hspan using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨x, hx, y, hy, rfl⟩ := ha
        obtain ⟨rx, hrx, hbx⟩ := ih.2 m (by omega) x hx
        obtain ⟨ry, hry, hby⟩ := ih.2 m (by omega) y hy
        obtain ⟨re, hre, hbe⟩ := h.exists_bound_e (j := j) (m := m) (by omega)
        refine ⟨rx * (re * ry), by positivity, fun b hb => ?_⟩
        have hyb : y * b ∈ T m := mul_mem (hle hy) hb
        have heyb : e (j + 1) * (y * b) ∈ T m := mul_mem (h.e_mem_of_le (by omega)) hyb
        have e1 : x * e (j + 1) * y * b = x * (e (j + 1) * (y * b)) := by noncomm_ring
        rw [e1]
        calc (tr (star (x * (e (j + 1) * (y * b))) * (x * (e (j + 1) * (y * b))))).re
            ≤ rx * (tr (star (e (j + 1) * (y * b)) * (e (j + 1) * (y * b)))).re := hbx _ heyb
          _ ≤ rx * (re * (tr (star (y * b) * (y * b))).re) :=
              mul_le_mul_of_nonneg_left (hbe _ hyb) hrx
          _ ≤ rx * (re * (ry * (tr (star b * b)).re)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hby b hb) hre) hrx
          _ = rx * (re * ry) * (tr (star b * b)).re := by ring
      | zero =>
        refine ⟨0, le_rfl, fun b _ => ?_⟩
        rw [zero_mul, mul_zero, map_zero, zero_mul]
        exact le_of_eq Complex.zero_re
      | add a a' ha1 ha1' ha ha' =>
        obtain ⟨r, hr, hbr⟩ := ha
        obtain ⟨r', hr', hbr'⟩ := ha'
        have haT : a ∈ T m := hle2 (by rw [h.span_eq j] at ha1; exact ha1)
        have haT' : a' ∈ T m := hle2 (by rw [h.span_eq j] at ha1'; exact ha1')
        refine ⟨2 * r + 2 * r', by positivity, fun b hb => ?_⟩
        have h1 := h.re_tr_star_mul_self_nonneg (sub_mem (mul_mem haT hb) (mul_mem haT' hb))
        have h2 : star ((a + a') * b) * ((a + a') * b) + star (a * b - a' * b) * (a * b - a' * b)
            = (2 : ℂ) • (star (a * b) * (a * b)) + (2 : ℂ) • (star (a' * b) * (a' * b)) := by
          rw [add_mul, star_add, star_sub, two_smul, two_smul]
          noncomm_ring
        have h3 := congrArg (fun x => (tr x).re) h2
        simp only [map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.mul_re,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h3
        have h4 := hbr b hb
        have h5 := hbr' b hb
        nlinarith [h.re_tr_star_mul_self_nonneg hb]
      | smul c a ha1 ha =>
        obtain ⟨r, hr, hbr⟩ := ha
        refine ⟨Complex.normSq c * r, mul_nonneg (Complex.normSq_nonneg c) hr, fun b hb => ?_⟩
        rw [smul_mul_assoc, star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul,
          Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hbr b hb) (Complex.normSq_nonneg c)
  exact (key j).1 m hjm a ha

end IsAlgebraicJonesTower

/-! ### The Jones tower from its algebraic properties -/

open VonNeumannAlgebra in
/-- **The Jones tower from its algebraic properties.** A tower over a finite-index inclusion
`N ≤ M` of `II₁` factors that has the properties of `IsAlgebraicJonesTower`, and whose level
`T 1` is a trace-preserving copy of `M` carrying `N` onto `T 0`, is a Jones tower: each
`e (k + 1)` is the Jones projection of `T k ⊆ T (k + 1)` on `L²(T (k + 1), tr)`, and `T (k + 2)`
is generated by `T (k + 1)` and `e (k + 1)`. -/
theorem isJonesTower_of_isAlgebraicJonesTower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hidx : jonesIndex N M ≠ ⊤) (ha : IsAlgebraicJonesTower T e tr)
    (hι : ∃ ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1,
      (∀ x : M.toStarSubalgebra, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N) ∧
        ∀ τ : (H →L[ℂ] H) → ℂ, M.IsTrace τ → ∀ x : M.toStarSubalgebra, tr (ι x) = τ x) :
    IsJonesTower N M T e tr := by
  obtain ⟨ι, hι0, hιtr⟩ := hι
  exact ⟨hN, hM, hNM, hidx, ha.mono, ha.tr_mul_comm, ha.e_zero,
    fun k => ha.isJonesProjection k fun _ haT => ha.exists_bound ι le_rfl haT,
    fun k => ha.adjoin_eq k, ι, hι0, hιtr⟩

end Subfactor
