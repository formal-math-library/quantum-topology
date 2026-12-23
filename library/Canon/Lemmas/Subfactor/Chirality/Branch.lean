import Canon.Lemmas.Subfactor.Chirality.CupGram
import Canon.Lemmas.Subfactor.Chirality.JonesDimension
import Canon.Lemmas.Subfactor.Gap.ChainBound

/-!
# A branch of one new element

Let the λ-lattice be Temperley-Lieb below the depth `n`, with one new element `x` in `A 0 n`. The
part `u` of the Jones-Wenzl projection of depth `n` outside the ideal of `A 0 (n + 1)` generated
by `e n` spans what is left of that algebra when the cup insertions fill it. So the third moment
of `x` is fixed, up to its sign, by the second one and the traces of two Jones-Wenzl projections,
and at the two values of the modulus of a fork and of a fork with one leaf the unit lies in the
ideal of `A 0 (n + 2)`.

## Main results

* `LambdaLattice.exists_isCapless`: the new element.
* `LambdaLattice.IsBranch.moment_eq`: the third moment.
* `LambdaLattice.IsBranch.one_mem_basicIdeal`: the depth is at most `n + 1`.
-/

open Module Polynomial

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- `S j / d ^ j`, the trace of the Jones-Wenzl projection of depth `j`. -/
noncomputable def wenzlTrace (j : ℕ) : ℝ :=
  (Chebyshev.S ℝ (j : ℤ)).eval L.modulus / L.modulus ^ j

/-- One new element `x` at the depth `n`, whose cup insertions fill the next level. -/
structure IsBranch (n : ℕ) (x : 𝔄) : Prop where
  /-- The depth is at least one. -/
  one_le : 1 ≤ n
  /-- The element is killed by all caps. -/
  capless : L.IsCapless n x
  /-- The element is not zero. -/
  ne_zero : x ≠ 0
  /-- The Chebyshev values do not vanish up to the depth. -/
  eval_ne_zero : ∀ j ≤ n, (Chebyshev.S ℝ (j : ℤ)).eval L.modulus ≠ 0
  /-- At the depth there is one more dimension. -/
  alg_self : ∀ y ∈ L.alg 0 n, ∃ g ∈ L.jonesAlg 0 n, ∃ c : ℂ, y = g + c • x
  /-- The next level is filled by the cup insertions. -/
  alg_succ : (L.alg 0 (n + 1)).toSubalgebra.toSubmodule ≤
    (L.jonesAlg 0 (n + 1)).toSubalgebra.toSubmodule ⊔
      Submodule.span ℂ (Set.range fun k : Fin (2 * n + 1) => L.cupAt n x (k + 1))

/-- **The new element.** One dimension beside the Temperley-Lieb part at the first depth where
there is one is spanned by a self-adjoint element killed by all caps. -/
theorem exists_isCapless {n : ℕ} (hn : 1 ≤ n)
    (h0 : L.alg 0 (n - 1) ≤ L.jonesAlg 0 (n - 1)) (h1 : L.alg 1 n ≤ L.jonesAlg 1 n)
    (hdim : finrank ℂ (L.alg 0 n) = finrank ℂ (L.jonesAlg 0 n) + 1) :
    ∃ x, L.IsCapless n x ∧ x ≠ 0 ∧
      ∀ y ∈ L.alg 0 n, ∃ g ∈ L.jonesAlg 0 n, ∃ c : ℂ, y = g + c • x := by
  set G := L.jonesAlg 0 n with hG
  have hfinA : FiniteDimensional ℂ (L.alg 0 n).toSubalgebra.toSubmodule := L.alg_finite 0 n
  have hfinG : FiniteDimensional ℂ G.toSubalgebra.toSubmodule :=
    Submodule.finiteDimensional_of_le (S₂ := (L.alg 0 n).toSubalgebra.toSubmodule)
      fun z hz => L.jonesAlg_le_alg _ _ hz
  have : FiniteDimensional ℂ G := hfinG
  obtain ⟨y, hy, hyG⟩ : ∃ y ∈ L.alg 0 n, y ∉ G := by
    by_contra hcon
    push Not at hcon
    rw [← le_antisymm (L.jonesAlg_le_alg 0 n) hcon, ← hG] at hdim
    omega
  obtain ⟨a, ha, hay⟩ := L.exists_forall_tr_mul_eq G
    ((L.tr.comp (LinearMap.mulLeft ℂ y)).comp G.toSubalgebra.toSubmodule.subtype)
  have hperp : ∀ z ∈ G, L.tr ((y - a) * z) = 0 := fun z hz => by
    rw [sub_mul, map_sub, sub_eq_zero]
    exact hay ⟨z, hz⟩
  have hperp' : ∀ z ∈ G, L.tr (star (y - a) * z) = 0 := fun z hz => by
    rw [L.tr_mul_comm, ← star_star z, ← star_mul, L.tr_star, hperp _ (star_mem hz), map_zero]
  have h0' : y - a ≠ 0 := fun h => hyG (sub_eq_zero.1 h ▸ ha)
  have hmem : y - a ∈ L.alg 0 n := sub_mem hy (L.jonesAlg_le_alg _ _ ha)
  obtain ⟨x, hxm, hxs, hx0, hxG⟩ : ∃ x, x ∈ L.alg 0 n ∧ star x = x ∧ x ≠ 0 ∧
      ∀ z ∈ G, L.tr (x * z) = 0 := by
    by_cases hc : (y - a) + star (y - a) = 0
    · refine ⟨Complex.I • (y - a), StarSubalgebra.smul_mem _ hmem _, ?_,
        smul_ne_zero Complex.I_ne_zero h0', fun z hz => by
          rw [smul_mul_assoc, map_smul, hperp z hz, smul_zero]⟩
      rw [star_smul, Complex.star_def, Complex.conj_I, eq_neg_of_add_eq_zero_right hc, neg_smul,
        smul_neg, neg_neg]
    · refine ⟨(y - a) + star (y - a), add_mem hmem (star_mem hmem), ?_, hc, fun z hz => by
        rw [add_mul, map_add, hperp z hz, hperp' z hz, add_zero]⟩
      rw [star_add, star_star, add_comm]
  have hzero : ∀ z ∈ G, (∀ w ∈ G, L.tr (z * w) = 0) → z = 0 := fun z hz h => by
    refine star_eq_zero.1 (L.eq_zero_of_tr_star_mul_self (x := star z) ?_)
    rw [star_star]; exact h _ (star_mem hz)
  have hle : ∀ j, j ≤ n → L.jonesAlg 0 j ≤ G := fun j hj => L.jonesAlg_mono le_rfl hj
  have hmulG : ∀ j, 1 ≤ j → j + 1 ≤ n → ∀ z ∈ L.alg 0 n, z * L.e j ∈ G := by
    have key : ∀ t j, 1 ≤ j → j + 1 + t = n → ∀ z ∈ L.alg 0 n, z * L.e j ∈ G := by
      intro t
      induction t with
      | zero =>
        intro j hj hjn z hz
        obtain ⟨b, hb, hbz⟩ := L.exists_mem_mul_e_eq (i := 0) (j := j) (by omega)
          (show z ∈ L.alg 0 (j + 1) by rwa [show j + 1 = n by omega])
        rw [← hbz]
        rw [show n - 1 = j by omega] at h0
        exact mul_mem (hle j (by omega) (h0 hb)) (L.e_mem_jonesAlg (by omega) (by omega))
      | succ t ih =>
        intro j hj hjn z hz
        have hjm : L.e j ∈ G := L.e_mem_jonesAlg (by omega) (by omega)
        have h2 : L.e j = ((L.modulus : ℂ)⁻¹ ^ 2)⁻¹ • (L.e j * L.e (j + 1) * L.e j) := by
          rw [L.e_mul_e_succ_mul_e j hj, smul_smul, inv_mul_cancel₀ L.inv_modulus_sq_ne_zero,
            one_smul]
        rw [h2, mul_smul_comm, show z * (L.e j * L.e (j + 1) * L.e j) =
          z * L.e j * L.e (j + 1) * L.e j by simp only [mul_assoc]]
        exact StarSubalgebra.smul_mem _ (mul_mem (ih (j + 1) (by omega) (by omega) _
          (mul_mem hz (L.jonesAlg_le_alg _ _ hjm))) hjm) _
    exact fun j hj hjn z hz => key (n - (j + 1)) j hj (by omega) z hz
  refine ⟨x, ⟨hxm, hxs, fun j hj hjn => ?_, ?_, ?_⟩, hx0, fun z hz => ?_⟩
  · refine hzero _ (hmulG j hj hjn x hxm) fun w hw => ?_
    rw [mul_assoc]
    exact hxG _ (mul_mem (L.e_mem_jonesAlg (by omega) (by omega)) hw)
  · have hc := hle (n - 1) (by omega) (h0 (L.cond_mem 0 (n - 1) x))
    refine L.eq_zero_of_tr_star_mul_self ?_
    rw [L.tr_mul_comm, L.tr_cond_mul 0 (n - 1) x _ (star_mem (L.cond_mem _ _ _)),
      hxG _ (star_mem hc)]
  · have hc : L.cond 1 n x ∈ G :=
      L.jonesAlg_mono (Nat.zero_le 1) le_rfl (h1 (L.cond_mem 1 n x))
    refine L.eq_zero_of_tr_star_mul_self ?_
    rw [L.tr_mul_comm, L.tr_cond_mul 1 n x _ (star_mem (L.cond_mem _ _ _)),
      hxG _ (star_mem hc)]
  · set Gs := G.toSubalgebra.toSubmodule with hGs
    set A := (L.alg 0 n).toSubalgebra.toSubmodule with hA
    have hinf : Gs ⊓ ℂ ∙ x = ⊥ := by
      rw [eq_bot_iff]
      rintro w ⟨hw, hw'⟩
      refine (Submodule.mem_bot ℂ).2 (hzero _ hw fun v hv => ?_)
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw'
      rw [smul_mul_assoc, map_smul, hxG v hv, smul_zero]
    have hrank := Submodule.finrank_sup_add_finrank_inf_eq Gs (ℂ ∙ x)
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at hrank
    have heq : Gs ⊔ ℂ ∙ x = A := Submodule.eq_of_le_of_finrank_le
      (sup_le (fun w hw => L.jonesAlg_le_alg _ _ hw)
        ((Submodule.span_singleton_le_iff_mem _ _).2 hxm))
      (by rw [hrank]; exact hdim.le)
    obtain ⟨g, hg, w, hw, rfl⟩ := Submodule.mem_sup.1 (heq.ge (show z ∈ A from hz))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨g, hg, r, rfl⟩

namespace IsBranch

variable {L} {n : ℕ} {x : 𝔄} (h : L.IsBranch n x)
include h

/-- The traces of a product with `e n` in the middle, for factors in `A 0 n`. -/
theorem tr_mul_e_mul {a b : 𝔄} (ha : a ∈ L.alg 0 n) (hb : b ∈ L.alg 0 n) :
    L.tr (a * L.e n * b) = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr (b * a) := by
  rw [L.tr_mul_comm, ← mul_assoc, L.tr_mul_e h.one_le (mul_mem hb ha)]

/-- The part `u` of the Jones-Wenzl projection of depth `n` outside the ideal of the next level,
with its traces against the powers of `x` and its expectation. -/
theorem exists_top :
    ∃ u : 𝔄, ∃ k : ℂ, u ∈ L.alg 0 (n + 1) ∧ star u = u ∧ u * u = u ∧ u * x = k • u ∧
      (∀ z ∈ L.alg 0 (n + 1), ∃ a : ℂ, z - a • u ∈ L.basicIdeal (n + 1)) ∧
      L.tr u = L.wenzlTrace n - 2 * (L.modulus : ℂ)⁻¹ ^ 2 * L.wenzlTrace (n - 1) ∧
      L.tr (u * x) = -((L.modulus : ℂ)⁻¹ ^ 2 * L.wenzlTrace (n - 1) * L.tr (x * x * x) /
        L.tr (x * x)) ∧
      L.tr (u * x * x) = L.tr (x * x) -
        2 * (L.modulus : ℂ)⁻¹ ^ 2 * L.wenzlTrace (n - 1) * L.tr (x * x) / L.wenzlTrace n -
        (L.modulus : ℂ)⁻¹ ^ 2 * L.wenzlTrace (n - 1) * L.tr (x * x * x) ^ 2 /
          L.tr (x * x) ^ 2 ∧
      u * L.cond 0 n u =
        (L.tr u / L.wenzlTrace n + k * L.tr (u * x) / L.tr (x * x)) • u := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.one_le; omega⟩
  subst hm
  rw [Nat.add_sub_cancel]
  obtain ⟨f, g, hfG, hfp, hf0, hfe, hcf, hfg, htg⟩ :=
    L.exists_jonesWenzl_of_eval_ne_zero h.eval_ne_zero m le_rfl
  set c : ℂ := (((Chebyshev.S ℝ ((m + 1 : ℕ) : ℤ)).eval L.modulus /
    (L.modulus * (Chebyshev.S ℝ (m : ℤ)).eval L.modulus) : ℝ) : ℂ) with hc
  set τ : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hτ
  set T := L.tr (x * x) with hT
  set X := L.tr (x * x * x) with hX
  set e := L.e (m + 1) with he
  have hT0 : T ≠ 0 := h.capless.tr_sq_ne_zero h.ne_zero
  have hfs : star f = f := hfp.isSelfAdjoint.star_eq
  have hff : f * f = f := hfp.isIdempotentElem.eq
  have hfA : f ∈ L.alg 0 (m + 1) := L.jonesAlg_le_alg _ _ hfG
  have hes : star e = e := (L.e_isStarProjection (m + 1) (by omega)).isSelfAdjoint.star_eq
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (div_ne_zero (h.eval_ne_zero (m + 1) le_rfl)
    (mul_ne_zero L.modulus_pos.ne' (h.eval_ne_zero m (Nat.le_succ m))))
  have hG0 : L.tr g = (L.wenzlTrace m : ℂ) := htg
  have hF : L.tr f = c * L.tr g := by rw [← L.tr_cond 0 m f, hcf, map_smul, smul_eq_mul]
  have hFw : L.tr f = (L.wenzlTrace (m + 1) : ℂ) := by
    rw [hF, hG0, hc, ← Complex.ofReal_mul, Complex.ofReal_inj, wenzlTrace, wenzlTrace, pow_succ]
    have := h.eval_ne_zero m (Nat.le_succ m)
    field_simp
  have hF0 : L.tr f ≠ 0 := by
    rw [hFw, Complex.ofReal_ne_zero]
    exact div_ne_zero (h.eval_ne_zero (m + 1) le_rfl) (pow_ne_zero _ L.modulus_pos.ne')
  have hG00 : L.tr g ≠ 0 := fun h0 => hF0 (by rw [hF, h0, mul_zero])
  -- the scalars by which the Jones projections act on `x` and `f`
  have hchar : ∀ z ∈ L.jonesAlg 0 (m + 1),
      ∃ a : ℂ, (x * z = a • x ∧ z * x = a • x) ∧ f * z = a • f ∧ z * f = a • f := by
    intro z hz
    induction hz using StarAlgebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨j, h₁, h₂, rfl⟩ := ha
      have h1 := hfe j h₁ h₂
      have h2 := congrArg star h1
      rw [star_mul, hfs, (L.e_isStarProjection j h₁).isSelfAdjoint.star_eq, star_zero] at h2
      exact ⟨0, ⟨by rw [h.capless.mul_e j h₁ h₂, zero_smul],
        by rw [h.capless.e_mul h₁ h₂, zero_smul]⟩, by rw [h1, zero_smul], by rw [h2, zero_smul]⟩
    | algebraMap r => exact ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add u v _ _ hu hv =>
      obtain ⟨a, ⟨a₁, a₂⟩, a₃, a₄⟩ := hu
      obtain ⟨b, ⟨b₁, b₂⟩, b₃, b₄⟩ := hv
      exact ⟨a + b, by simp [mul_add, add_mul, add_smul, a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄]⟩
    | mul u v _ _ hu hv =>
      obtain ⟨a, ⟨a₁, a₂⟩, a₃, a₄⟩ := hu
      obtain ⟨b, ⟨b₁, b₂⟩, b₃, b₄⟩ := hv
      refine ⟨a * b, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [← mul_assoc, a₁, smul_mul_assoc, b₁, smul_smul]
      · rw [mul_assoc, b₂, mul_smul_comm, a₂, smul_smul, mul_comm b a]
      · rw [← mul_assoc, a₃, smul_mul_assoc, b₃, smul_smul]
      · rw [mul_assoc, b₄, mul_smul_comm, a₄, smul_smul, mul_comm b a]
    | star u _ hu =>
      obtain ⟨a, ⟨a₁, a₂⟩, a₃, a₄⟩ := hu
      refine ⟨star a, ⟨?_, ?_⟩, ?_, ?_⟩
      · simpa [h.capless.star_eq] using congrArg star a₂
      · simpa [h.capless.star_eq] using congrArg star a₁
      · simpa [hfs] using congrArg star a₄
      · simpa [hfs] using congrArg star a₃
  obtain ⟨af, ⟨hxf, hfx⟩, haf, -⟩ := hchar f hfG
  have haf1 : af = 1 := by
    rw [hff] at haf
    exact (smul_left_injective ℂ hf0 (haf.symm.trans (one_smul ℂ f).symm))
  rw [haf1, one_smul] at hxf hfx
  have hcorner : ∀ z ∈ L.alg 0 (m + 1),
      ∃ α β : ℂ, f * z = α • f + β • x ∧ z * f = α • f + β • x := by
    intro z hz
    obtain ⟨z₀, hz₀, r, rfl⟩ := h.alg_self z hz
    obtain ⟨a, -, a₃, a₄⟩ := hchar z₀ hz₀
    exact ⟨a, r, by rw [mul_add, a₃, mul_smul_comm, hfx], by
      rw [add_mul, a₄, smul_mul_assoc, hxf]⟩
  have hxg : x * g = x := by rw [← hxf, mul_assoc, hfg]
  -- the compressions by `e`
  have hefe : e * f * e = c • (g * e) := by
    rw [he, L.e_mul_mul_e 0 (m + 1) (by omega) f hfA, Nat.add_sub_cancel, hcf, smul_mul_assoc]
  have hexe : e * x * e = 0 := h.capless.e_mul_mul_e (by omega)
  obtain ⟨α, β, hxx, -⟩ := hcorner (x * x) (mul_mem h.capless.mem h.capless.mem)
  rw [← mul_assoc, hfx] at hxx
  have hα : T = α * L.tr f := by
    rw [hT, hxx, map_add, map_smul, map_smul, h.capless.tr_eq_zero, smul_zero, add_zero,
      smul_eq_mul]
  have hβ : X = β * T := by
    rw [hX, hT]
    calc L.tr (x * x * x) = L.tr ((α • f + β • x) * x) := by rw [← hxx]
      _ = _ := by
        rw [add_mul, smul_mul_assoc, hfx, smul_mul_assoc, map_add, map_smul, map_smul,
          h.capless.tr_eq_zero, smul_zero, zero_add, smul_eq_mul]
  have hexxe : e * (x * x) * e = (T / L.tr g) • (g * e) := by
    have h1 : L.cond 0 m x = 0 := by simpa using h.capless.cond_right
    rw [he, L.e_mul_mul_e 0 (m + 1) (by omega) _ (mul_mem h.capless.mem h.capless.mem),
      Nat.add_sub_cancel, hxx, map_add, map_smul, map_smul, hcf, h1, smul_zero, add_zero,
      smul_smul, smul_mul_assoc, hα, hF, ← mul_assoc, mul_div_assoc, div_self hG00, mul_one]
  -- the element `u`
  set κ : ℂ := L.tr g / T with hκ
  obtain ⟨u, hu⟩ : ∃ u, u = f - c⁻¹ • (f * e * f) - κ • (x * e * x) := ⟨_, rfl⟩
  have huA : u ∈ L.alg 0 (m + 1 + 1) := by
    have h₁ := L.alg_mono 0 (m + 1) 0 (m + 1 + 1) le_rfl (Nat.le_succ _) hfA
    have h₂ := L.alg_mono 0 (m + 1) 0 (m + 1 + 1) le_rfl (Nat.le_succ _) h.capless.mem
    have h₃ : e ∈ L.alg 0 (m + 1 + 1) := L.e_mem_alg_zero (by omega) le_rfl
    rw [hu]
    exact sub_mem (sub_mem h₁ (StarSubalgebra.smul_mem _ (mul_mem (mul_mem h₁ h₃) h₁) _))
      (StarSubalgebra.smul_mem _ (mul_mem (mul_mem h₂ h₃) h₂) _)
  have huf : u * f = u := by
    simp only [hu, sub_mul, smul_mul_assoc, mul_assoc, hff, hxf]
  have hus : star u = u := by
    have hTs : (starRingEnd ℂ) T = T := h.capless.conj_tr_sq
    simp only [hu, star_sub, star_smul, star_mul, hfs, hes, h.capless.star_eq, hκ, hG0,
      Complex.star_def, map_div₀, map_inv₀, Complex.conj_ofReal, hTs, hc, mul_assoc]
  have hue : u * e = 0 := by
    rw [hu, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc,
      show f * e * f * e = f * (e * f * e) by simp only [mul_assoc],
      show x * e * x * e = x * (e * x * e) by simp only [mul_assoc], hefe, hexe, mul_zero,
      smul_zero, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc0, one_smul, ← mul_assoc, hfg,
      sub_self, sub_zero]
  have huxe : u * x * e = 0 := by
    rw [hu, sub_mul, sub_mul, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, hfx,
      show f * e * f * x * e = f * (e * (f * x) * e) by simp only [mul_assoc],
      show x * e * x * x * e = x * (e * (x * x) * e) by simp only [mul_assoc], hfx, hexe, hexxe,
      mul_zero, smul_zero, sub_zero, mul_smul_comm, smul_smul, ← mul_assoc, hxg, hκ,
      div_mul_div_comm, mul_comm (L.tr g) T, div_self (mul_ne_zero hT0 hG00), one_smul, sub_self]
  have huI : ∀ i ∈ L.basicIdeal (m + 1 + 1), u * i = 0 := by
    intro i hi
    have hi' := L.basicIdeal_succ_le_span (m + 1) hi
    clear hi
    induction hi' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, b, -, rfl⟩ := hy
      obtain ⟨α', β', hfa, -⟩ := hcorner a ha
      rw [show u * (a * L.e (m + 1) * b) = u * a * e * b by simp only [he, mul_assoc], ← huf,
        mul_assoc u f a, hfa, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, huf, hue, huxe, smul_zero, smul_zero, add_zero, zero_mul]
    | zero => rw [mul_zero]
    | add v w _ _ hv hw => rw [mul_add, hv, hw, add_zero]
    | smul r v _ hv => rw [mul_smul_comm, hv, smul_zero]
  have hefs : star (L.e (m + 1 + 1 - 1)) = L.e (m + 1 + 1 - 1) := hes
  have hIu : ∀ i ∈ L.basicIdeal (m + 1 + 1), i * u = 0 := fun i hi => by
    have := congrArg star (huI _ (star_mem_span_mul_mul rfl hefs hi))
    rwa [star_mul, star_star, hus, star_zero] at this
  have hefI : ∀ a ∈ L.alg 0 (m + 1), ∀ b ∈ L.alg 0 (m + 1),
      a * e * b ∈ L.basicIdeal (m + 1 + 1) := fun a ha b hb =>
    Submodule.subset_span ⟨a, L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) ha, b,
      L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) hb, rfl⟩
  have huu : u * u = u := by
    calc u * u = u * f - c⁻¹ • (u * (f * e * f)) - κ • (u * (x * e * x)) := by
          conv_lhs => arg 2; rw [hu]
          simp only [mul_sub, mul_smul_comm]
      _ = u := by
          rw [huf, huI _ (hefI f hfA f hfA), huI _ (hefI x h.capless.mem x h.capless.mem),
            smul_zero, smul_zero, sub_zero, sub_zero]
  -- the level `n + 1` is the ideal and the multiples of `x`
  obtain ⟨p, hp⟩ : ∃ p, p = f - c⁻¹ • (f * e * f) := ⟨_, rfl⟩
  have hpG : p ∈ L.jonesAlg 0 (m + 1 + 1) := by
    have h₁ := L.jonesAlg_mono le_rfl (Nat.le_succ (m + 1)) hfG
    rw [hp]
    exact sub_mem h₁ (StarSubalgebra.smul_mem _
      (mul_mem (mul_mem h₁ (L.e_mem_jonesAlg (m := m + 1) (by omega) (by omega))) h₁) _)
  have hps : star p = p := by
    simp only [hp, star_sub, star_smul, star_mul, hfs, hes, hc, Complex.star_def, map_inv₀,
      Complex.conj_ofReal, mul_assoc]
  have hpe : ∀ j, 1 ≤ j → j + 1 ≤ m + 1 + 1 → p * L.e j = 0 := by
    intro j h₁ h₂
    rcases Nat.lt_or_ge j (m + 1) with hj | hj
    · rw [hp, sub_mul, smul_mul_assoc, mul_assoc, hfe j h₁ hj, mul_zero, smul_zero, sub_zero]
    · rw [show j = m + 1 by omega, ← he, hp, sub_mul, smul_mul_assoc,
        show f * e * f * e = f * (e * f * e) by simp only [mul_assoc], hefe, mul_smul_comm,
        smul_smul, inv_mul_cancel₀ hc0, one_smul, ← mul_assoc, hfg, sub_self]
  have hpchar : ∀ z ∈ L.jonesAlg 0 (m + 1 + 1),
      ∃ a : ℂ, p * z = a • p ∧ z * p = a • p ∧ z - a • 1 ∈ L.basicIdeal (m + 1 + 1) := by
    intro z hz
    induction hz using StarAlgebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨j, h₁, h₂, rfl⟩ := ha
      have h3 := congrArg star (hpe j h₁ h₂)
      rw [star_mul, hps, (L.e_isStarProjection j h₁).isSelfAdjoint.star_eq, star_zero] at h3
      exact ⟨0, by rw [hpe j h₁ h₂, zero_smul], by rw [h3, zero_smul], by
        rw [zero_smul, sub_zero]; exact L.e_mem_span_mul_mul rfl h₁ h₂⟩
    | algebraMap r => exact ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add v w _ _ hv hw =>
      obtain ⟨a, a₁, a₂, a₃⟩ := hv
      obtain ⟨b, b₁, b₂, b₃⟩ := hw
      refine ⟨a + b, by rw [mul_add, a₁, b₁, add_smul], by rw [add_mul, a₂, b₂, add_smul], ?_⟩
      rw [add_smul, add_sub_add_comm]
      exact add_mem a₃ b₃
    | mul v w hv' hw' hv hw =>
      obtain ⟨a, a₁, a₂, a₃⟩ := hv
      obtain ⟨b, b₁, b₂, b₃⟩ := hw
      refine ⟨a * b, by rw [← mul_assoc, a₁, smul_mul_assoc, b₁, smul_smul],
        by rw [mul_assoc, b₂, mul_smul_comm, a₂, smul_smul, mul_comm b a], ?_⟩
      rw [show v * w - (a * b) • (1 : 𝔄) = (v - a • 1) * w + a • (w - b • 1) by
        rw [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul]; abel]
      exact add_mem (L.mul_mem_basicIdeal' (L.jonesAlg_le_alg _ _ hw') a₃)
        (Submodule.smul_mem _ _ b₃)
    | star v _ hv =>
      obtain ⟨a, a₁, a₂, a₃⟩ := hv
      refine ⟨star a, ?_, ?_, ?_⟩
      · simpa [hps] using congrArg star a₂
      · simpa [hps] using congrArg star a₁
      · rw [show star v - star a • (1 : 𝔄) = star (v - a • 1) by
          rw [star_sub, star_smul, star_one]]
        exact star_mem_span_mul_mul rfl hefs a₃
  have hcups : ∀ i : Fin (2 * (m + 1) + 1),
      ∃ a : ℂ, L.cupAt (m + 1) x (i + 1) - a • x ∈ L.basicIdeal (m + 1 + 1) := by
    intro i
    have htop : ∀ j, 1 ≤ j → j ≤ m + 1 →
        L.cupTop (m + 1) x j ∈ L.basicIdeal (m + 1 + 1) := by
      intro j hj hj'
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [cupTop]
      refine Submodule.smul_mem _ _ ?_
      have hsplit : star (L.asc (m + 1 - (j + 1)) (j + 1)) =
          e * star (L.asc (m + 1 - (j + 1)) j) := by
        rw [L.asc_succ, show m + 1 - (j + 1) + j + 1 = m + 1 by omega, star_mul, ← he, hes]
      rw [hsplit, ← mul_assoc]
      exact Submodule.subset_span ⟨x, L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) h.capless.mem, _,
        star_mem (L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega)
          (L.asc_mem (m + 1 - (j + 1)) j)), rfl⟩
    unfold cupAt
    split_ifs with h1 h2
    · exact ⟨0, by rw [zero_smul, sub_zero]
                   exact star_mem_span_mul_mul rfl hefs (htop _ (by omega) (by omega))⟩
    · rcases Nat.eq_zero_or_pos ((i : ℕ) + 1 - (m + 1 + 1)) with h0 | h0
      · exact ⟨1, by rw [h0, cupTop_zero, one_smul, sub_self]; exact zero_mem _⟩
      · exact ⟨0, by rw [zero_smul, sub_zero]; exact htop _ h0 (by omega)⟩
    · omega
  have hpcup : ∀ w ∈ Submodule.span ℂ
      (Set.range fun i : Fin (2 * (m + 1) + 1) => L.cupAt (m + 1) x (i + 1)),
      L.tr (p * w) = 0 ∧ ∃ a : ℂ, w - a • x ∈ L.basicIdeal (m + 1 + 1) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact ⟨h.capless.tr_mul_cupAt (by omega) hpG, hcups i⟩
    | zero => exact ⟨by rw [mul_zero, map_zero], 0, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨a₁, a, a₂⟩ := hv
      obtain ⟨b₁, b, b₂⟩ := hw
      refine ⟨by rw [mul_add, map_add, a₁, b₁, add_zero], a + b, ?_⟩
      rw [add_smul, add_sub_add_comm]
      exact add_mem a₂ b₂
    | smul r v _ hv =>
      obtain ⟨a₁, a, a₂⟩ := hv
      refine ⟨by rw [mul_smul_comm, map_smul, a₁, smul_zero], r * a, ?_⟩
      rw [mul_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ a₂
  have htp : L.tr (p * (x * e * x)) = τ * T := by
    have h1 : e * f * (x * e * x) = 0 := by
      rw [show e * f * (x * e * x) = e * (f * x) * e * x by simp only [mul_assoc], hfx, hexe,
        zero_mul]
    rw [hp, sub_mul, smul_mul_assoc,
      show f * e * f * (x * e * x) = f * (e * f * (x * e * x)) by simp only [mul_assoc], h1,
      mul_zero, smul_zero, sub_zero, ← mul_assoc, ← mul_assoc, hfx,
      h.tr_mul_e_mul h.capless.mem h.capless.mem]
  have hone : ∃ a : ℂ, 1 - a • x ∈ L.basicIdeal (m + 1 + 1) := by
    have hxexA : x * e * x ∈ L.alg 0 (m + 1 + 1) := by
      have h₂ := L.alg_mono 0 (m + 1) 0 (m + 1 + 1) le_rfl (Nat.le_succ _) h.capless.mem
      exact mul_mem (mul_mem h₂ (L.e_mem_alg_zero (by omega) le_rfl)) h₂
    obtain ⟨z₀, hz₀, w, hw, hzw⟩ :=
      Submodule.mem_sup.1 (h.alg_succ (show x * e * x ∈ _ from hxexA))
    obtain ⟨a, a₁, -, a₃⟩ := hpchar z₀ hz₀
    obtain ⟨b₁, b, b₂⟩ := hpcup w hw
    have ha : a ≠ 0 := by
      intro ha
      rw [← hzw, mul_add, map_add, a₁, b₁, ha, zero_smul, map_zero, add_zero] at htp
      exact mul_ne_zero L.inv_modulus_sq_ne_zero hT0 htp.symm
    refine ⟨-(b / a), ?_⟩
    have h5 : a • (1 : 𝔄) + b • x ∈ L.basicIdeal (m + 1 + 1) := by
      have := sub_mem (hefI x h.capless.mem x h.capless.mem) (add_mem a₃ b₂)
      rw [← hzw] at this
      convert this using 1
      abel
    have h6 := Submodule.smul_mem _ a⁻¹ h5
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, inv_mul_eq_div] at h6
    rwa [neg_smul, sub_neg_eq_add]
  have hall : ∀ z ∈ L.alg 0 (m + 1 + 1), ∃ a : ℂ, z - a • x ∈ L.basicIdeal (m + 1 + 1) := by
    intro z hz
    obtain ⟨z₀, hz₀, w, hw, rfl⟩ := Submodule.mem_sup.1 (h.alg_succ (show z ∈ _ from hz))
    obtain ⟨a, -, -, a₃⟩ := hpchar z₀ hz₀
    obtain ⟨-, b, b₂⟩ := hpcup w hw
    obtain ⟨a', ha'⟩ := hone
    refine ⟨a * a' + b, ?_⟩
    convert add_mem (add_mem a₃ (Submodule.smul_mem _ a ha')) b₂ using 1
    rw [smul_sub, smul_smul, add_smul]
    abel
  -- `x` is a multiple of `u` modulo the ideal
  obtain ⟨δ, hδ⟩ := hall u huA
  have hux : ∃ k : ℂ, u * x = k • u ∧ x * u = k • u := by
    have h1 := huI _ hδ
    have h2 := hIu _ hδ
    rw [mul_sub, huu, mul_smul_comm, sub_eq_zero] at h1
    rw [sub_mul, huu, smul_mul_assoc, sub_eq_zero] at h2
    by_cases hδ0 : δ = 0
    · rw [hδ0, zero_smul] at h1
      exact ⟨0, by rw [h1, zero_mul, zero_smul], by rw [h1, mul_zero, smul_zero]⟩
    · exact ⟨δ⁻¹, ((inv_smul_eq_iff₀ hδ0).2 h1).symm, ((inv_smul_eq_iff₀ hδ0).2 h2).symm⟩
  obtain ⟨k, hux, hxu⟩ := hux
  have hxI : x - k • u ∈ L.basicIdeal (m + 1 + 1) := by
    rw [← hxu, show x - x * u = x * (1 - u) by rw [mul_sub x 1 u, mul_one],
      show (1 : 𝔄) - u = (1 - f) + (f - u) by abel, mul_add,
      mul_sub, mul_one, hxf, sub_self, zero_add, hu,
      show f - (f - c⁻¹ • (f * e * f) - κ • (x * e * x)) =
        c⁻¹ • (f * e * f) + κ • (x * e * x) by abel]
    exact L.mul_mem_basicIdeal (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) h.capless.mem)
      (add_mem (Submodule.smul_mem _ _ (hefI f hfA f hfA))
        (Submodule.smul_mem _ _ (hefI x h.capless.mem x h.capless.mem)))
  -- the traces
  have htu : L.tr u = L.tr f - 2 * τ * L.tr g := by
    rw [hu, map_sub, map_sub, map_smul, map_smul, h.tr_mul_e_mul hfA hfA, hff,
      h.tr_mul_e_mul h.capless.mem h.capless.mem, ← hT, smul_eq_mul, smul_eq_mul, hF, hκ, ← hτ]
    field_simp
    ring
  have htux : L.tr (u * x) = -(τ * L.tr g * X / T) := by
    rw [hu, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, hfx,
      show f * e * f * x = f * e * (f * x) by simp only [mul_assoc], hfx,
      show x * e * x * x = x * e * (x * x) by simp only [mul_assoc], map_sub, map_sub, map_smul,
      map_smul, h.tr_mul_e_mul hfA h.capless.mem, hxf,
      h.tr_mul_e_mul h.capless.mem (mul_mem h.capless.mem h.capless.mem), ← hX,
      h.capless.tr_eq_zero, mul_zero, smul_zero, sub_zero, zero_sub, smul_eq_mul, hκ, ← hτ]
    ring
  have hquad : L.tr (x * x * x * x) = α * T + β * X := by
    calc L.tr (x * x * x * x) = L.tr ((α • f + β • x) * (x * x)) := by
          rw [← hxx]; simp only [mul_assoc]
      _ = _ := by
        rw [add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul, ← mul_assoc f,
          hfx, ← mul_assoc, smul_eq_mul, smul_eq_mul]
  have htuxx : L.tr (u * x * x) =
      T - 2 * τ * L.tr g * T / L.tr f - τ * L.tr g * X ^ 2 / T ^ 2 := by
    rw [hu, sub_mul, sub_mul, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, hfx,
      show f * e * f * x * x = f * e * (f * x * x) by simp only [mul_assoc], hfx,
      show x * e * x * x * x = x * e * (x * x * x) by simp only [mul_assoc], map_sub, map_sub,
      map_smul, map_smul,
      h.tr_mul_e_mul hfA (mul_mem h.capless.mem h.capless.mem), mul_assoc x x f, hxf,
      h.tr_mul_e_mul h.capless.mem (mul_mem (mul_mem h.capless.mem h.capless.mem) h.capless.mem),
      hquad, ← hT, smul_eq_mul, smul_eq_mul, hκ, ← hτ, hF]
    have hα' : α = T / (c * L.tr g) := by
      rw [eq_div_iff (mul_ne_zero hc0 hG00), ← hF]; exact hα.symm
    have hβ' : β = X / T := by rw [eq_div_iff hT0]; exact hβ.symm
    rw [hα', hβ']
    field_simp
    ring
  -- the expectation of `u`
  obtain ⟨y, hy⟩ : ∃ y, y = L.cond 0 (m + 1) u := ⟨_, rfl⟩
  have hfu : f * u = u := by
    have := congrArg star huf
    rwa [star_mul, hfs, hus] at this
  have hfy : f * y = y := by rw [hy, ← L.cond_mul_of_mem_left hfA, hfu]
  obtain ⟨α', β', hfy', -⟩ := hcorner y (hy ▸ L.cond_mem _ _ _)
  rw [hfy] at hfy'
  have h1 : L.tr (y * f) = L.tr u := by rw [hy, L.tr_cond_mul _ _ _ _ hfA, huf]
  have h2 : L.tr (y * x) = L.tr (u * x) := by
    rw [hy, L.tr_cond_mul _ _ _ _ h.capless.mem]
  rw [hfy', add_mul, smul_mul_assoc, smul_mul_assoc, hff, hxf, map_add, map_smul, map_smul,
    h.capless.tr_eq_zero, smul_zero, add_zero, smul_eq_mul] at h1
  rw [hfy', add_mul, smul_mul_assoc, smul_mul_assoc, hfx, map_add, map_smul, map_smul,
    h.capless.tr_eq_zero, smul_zero, zero_add, smul_eq_mul, ← hT] at h2
  refine ⟨u, k, huA, hus, huu, hux, fun z hz => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hall z hz
    refine ⟨a * k, ?_⟩
    convert add_mem ha (Submodule.smul_mem _ a hxI) using 1
    rw [smul_sub, mul_smul]
    abel
  · rw [htu, hFw, hG0]
  · rw [htux, hG0]
  · rw [htuxx, hG0, hFw]
  · rw [← hy, ← hFw, ← h1, ← h2, hfy', mul_add, mul_smul_comm, mul_smul_comm, huf, hux, smul_smul,
      ← add_smul]
    congr 1
    field_simp

/-- **The third moment.** It is fixed up to its sign by the second one. -/
theorem moment_eq :
    L.tr (x * x * x) ^ 2 * ((L.wenzlTrace n : ℂ) * (L.modulus : ℂ)⁻¹ ^ 2 *
        L.wenzlTrace (n - 1) *
        ((L.wenzlTrace n : ℂ) - (L.modulus : ℂ)⁻¹ ^ 2 * L.wenzlTrace (n - 1))) =
      L.tr (x * x) ^ 3 *
        ((L.wenzlTrace n : ℂ) - 2 * (L.modulus : ℂ)⁻¹ ^ 2 * L.wenzlTrace (n - 1)) ^ 2 := by
  obtain ⟨u, k, -, -, -, hux, -, hA, hs, hQ, -⟩ := h.exists_top
  have e₁ : L.tr (u * x) = k * L.tr u := by rw [hux, map_smul, smul_eq_mul]
  have e₂ : L.tr (u * x * x) = k * L.tr (u * x) := by
    rw [hux, smul_mul_assoc, map_smul, smul_eq_mul, hux]
  have key : L.tr (u * x) ^ 2 = L.tr (u * x * x) * L.tr u := by rw [e₂, e₁]; ring
  rw [hs, hQ, hA] at key
  have hT0 := h.capless.tr_sq_ne_zero h.ne_zero
  have hF0 : (L.wenzlTrace n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (div_ne_zero (h.eval_ne_zero n le_rfl) (pow_ne_zero _ L.modulus_pos.ne'))
  field_simp at key
  linear_combination key

/-- **The depth is at most `n + 1`** for the modulus of a fork or of a fork with one leaf. -/
theorem one_mem_basicIdeal
    (hleaf : (L.wenzlTrace n : ℂ) = 2 * (L.modulus : ℂ)⁻¹ ^ 2 * L.wenzlTrace (n - 1) ∨
      (L.wenzlTrace n : ℂ) - 2 * (L.modulus : ℂ)⁻¹ ^ 2 * L.wenzlTrace (n - 1) =
        (L.modulus : ℂ)⁻¹ ^ 2 *
          ((L.wenzlTrace n : ℂ) - (L.modulus : ℂ)⁻¹ ^ 2 * L.wenzlTrace (n - 1))) :
    (1 : 𝔄) ∈ L.basicIdeal (n + 2) := by
  obtain ⟨u, k, huA, hus, huu, hux, hall, hA, hs, -, hy⟩ := h.exists_top
  obtain ⟨a, ha⟩ := hall 1 (one_mem _)
  suffices hu : u ∈ L.basicIdeal (n + 2) by
    have := add_mem (L.basicIdeal_le_succ (n + 1) ha) (Submodule.smul_mem _ a hu)
    rwa [sub_add_cancel] at this
  by_cases hA0 : L.tr u = 0
  · have : u = 0 := L.eq_zero_of_tr_star_mul_self (by rw [hus, huu, hA0])
    rw [this]; exact zero_mem _
  set τ : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hτ
  set F : ℂ := (L.wenzlTrace n : ℂ) with hFd
  set G₀ : ℂ := (L.wenzlTrace (n - 1) : ℂ) with hGd
  have hF0 : F ≠ 0 := Complex.ofReal_ne_zero.2
    (div_ne_zero (h.eval_ne_zero n le_rfl) (pow_ne_zero _ L.modulus_pos.ne'))
  have hG0 : G₀ ≠ 0 := Complex.ofReal_ne_zero.2 (div_ne_zero (h.eval_ne_zero (n - 1) (by omega))
    (pow_ne_zero _ L.modulus_pos.ne'))
  have hτ0 : τ ≠ 0 := L.inv_modulus_sq_ne_zero
  have hT0 := h.capless.tr_sq_ne_zero h.ne_zero
  have hA' : F - 2 * τ * G₀ = τ * (F - τ * G₀) := by
    rcases hleaf with h1 | h1
    · exact absurd (by rw [hA, h1, sub_self]) hA0
    · exact h1
  have e₁ : L.tr (u * x) = k * L.tr u := by rw [hux, map_smul, smul_eq_mul]
  have hκ : L.tr u / F + k * L.tr (u * x) / L.tr (x * x) = τ := by
    have hM : F - τ * G₀ ≠ 0 := fun h0 => hA0 (by rw [hA, hA', h0, mul_zero])
    have key : L.tr (u * x) ^ 2 * (F * (F - τ * G₀)) =
        τ * G₀ * L.tr u ^ 2 * L.tr (x * x) := by
      have hm := h.moment_eq
      rw [← hτ, ← hFd, ← hGd] at hm
      rw [hs, hA]
      field_simp
      linear_combination hm
    have hk : k * L.tr (u * x) / L.tr (x * x) = τ * G₀ * L.tr u / (F * (F - τ * G₀)) := by
      rw [div_eq_div_iff hT0 (mul_ne_zero hF0 hM)]
      refine mul_left_cancel₀ hA0 ?_
      rw [e₁] at key ⊢
      linear_combination key
    rw [hk, hA, hA']
    field_simp
    ring
  rw [hκ] at hy
  set e := L.e (n + 1) with he
  have hes : star e = e := (L.e_isStarProjection (n + 1) (by omega)).isSelfAdjoint.star_eq
  have heue : e * u * e = L.cond 0 n u * e := by
    rw [he, L.e_mul_mul_e 0 (n + 1) (by omega) u huA, Nat.add_sub_cancel]
  have hsq : u * e * u * (u * e * u) = τ • (u * e * u) := by
    calc u * e * u * (u * e * u) = u * (e * (u * u) * e) * u := by simp only [mul_assoc]
      _ = u * L.cond 0 n u * e * u := by rw [huu, heue]; simp only [mul_assoc]
      _ = τ • (u * e * u) := by rw [hy, smul_mul_assoc, smul_mul_assoc]
  have hd : u - τ⁻¹ • (u * e * u) = 0 := by
    refine L.eq_zero_of_tr_star_mul_self ?_
    have hτs : star τ = τ := by
      rw [hτ, star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [star_sub, star_smul, star_inv₀, hτs, star_mul, star_mul, hus, hes, ← mul_assoc, mul_sub,
      sub_mul, sub_mul, huu, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm,
      show u * e * u * u = u * e * (u * u) by simp only [mul_assoc],
      show u * (u * e * u) = u * u * e * u by simp only [mul_assoc], huu, hsq, smul_smul,
      show τ⁻¹ * τ⁻¹ * τ = τ⁻¹ by field_simp, sub_self, sub_zero, map_sub, map_smul,
      L.tr_mul_comm, ← mul_assoc, huu, L.tr_mul_e (by omega) huA, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hτ0, one_mul, sub_self]
  rw [sub_eq_zero.1 hd]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨u, L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) huA, u,
      L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) huA, rfl⟩)

end IsBranch

end LambdaLattice
