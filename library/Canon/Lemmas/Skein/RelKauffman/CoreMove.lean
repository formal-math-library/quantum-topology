/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.GatedGerm
import Canon.Lemmas.Skein.RelKauffman.PlateauCutoff

/-!
# Moving the cores of a gated family

The cores of a gated family of bands can be moved along any smooth family of embedded cores,
without changing the isotopy class of the cut, as soon as some field of vectors along the cores
is nowhere orthogonal to their velocities.

The bands follow the cores by the germs `Skein.RelKauffmanCylinder.moveGerm`: the core of the
germ is replaced by the new core, and the field of the germ by its image under the linear map
which is the identity on the kernel of the chosen field of vectors and carries the velocity of
the core to the new velocity.  Such a germ is immersed at its core.

## Main definitions

* `Skein.RelKauffmanCylinder.moveGerm`: a germ of band with its core moved to another curve.

## Main results

* `Skein.RelKauffmanCylinder.injective_fderiv_moveGerm`: the moved germ is immersed at its core.
* `Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_cores`: the cores of a gated family
  can be moved along a family of embedded cores.
-/

open scoped Manifold ContDiff Topology

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-! ### The germ of a band along a moved core -/

/-- The coefficient of the field of a germ of band along the velocity of its core, measured by
the field of vectors `N`. -/
def fieldCoeff (F : ℝ × ℝ → E3) (N : ℝ → E3) (s : ℝ) : ℝ :=
  inner ℝ (N s) (coreField F s) / inner ℝ (N s) (coreVel F s)

/-- The germ of band `F` with its core moved to the curve `c`: the point of the core goes to
the point of `c`, and the field of the germ changes by the multiple of the change of the
velocity which the field of vectors `N` dictates. -/
def moveGerm (F : ℝ × ℝ → E3) (N c : ℝ → E3) (p : ℝ × ℝ) : E3 :=
  F p + (c p.1 - F (p.1, 0)) + (p.2 * fieldCoeff F N p.1) • (deriv c p.1 - coreVel F p.1)

/-- The field along the core of a smooth germ is smooth. -/
theorem contDiff_coreField {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (coreField F) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  exact (h1.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

/-- The velocity of the core of a smooth germ is smooth. -/
theorem contDiff_coreVel {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (coreVel F) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  exact (h1.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

/-- The coefficient of the field along the velocity is smooth when the field of vectors is
nowhere orthogonal to the velocity of the core. -/
theorem contDiff_fieldCoeff {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F) {N : ℝ → E3}
    (hN : ContDiff ℝ ∞ N) (h0 : ∀ s, inner ℝ (N s) (coreVel F s) ≠ 0) :
    ContDiff ℝ ∞ (fieldCoeff F N) :=
  (hN.inner ℝ (contDiff_coreField hF)).div (hN.inner ℝ (contDiff_coreVel hF)) h0

/-- The velocity of a curve of a smooth family of curves, as a partial derivative. -/
theorem deriv_eq_fderiv_family {c : ℝ → ℝ → E3}
    (hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 q.2) (u s : ℝ) :
    deriv (c u) s = fderiv ℝ (fun q : ℝ × ℝ => c q.1 q.2) (u, s) (0, 1) := by
  have h1 : HasDerivAt (fun σ : ℝ => (u, σ)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
  have h2 := ((hc.differentiable (by simp)) (u, s)).hasFDerivAt.comp_hasDerivAt s h1
  exact h2.deriv

/-- The velocities of a smooth family of curves are smooth, jointly in the time and the
parameter. -/
theorem contDiff_deriv_family {c : ℝ → ℝ → E3}
    (hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (c q.1) q.2 := by
  have e : (fun q : ℝ × ℝ => deriv (c q.1) q.2) =
      fun q : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => c q.1 q.2) q (0, 1) :=
    funext fun q => deriv_eq_fderiv_family hc q.1 q.2
  rw [e]
  have h1 : ContDiff ℝ ∞ (fderiv ℝ fun q : ℝ × ℝ => c q.1 q.2) := hc.fderiv_right (by simp)
  exact h1.clm_apply contDiff_const

/-- The moved germs along a smooth family of curves are smooth, jointly in the time and the
point. -/
theorem contDiff_moveGerm {F : ℝ × ℝ → E3} (hF : ContDiff ℝ ∞ F) {N : ℝ → E3}
    (hN : ContDiff ℝ ∞ N) (h0 : ∀ s, inner ℝ (N s) (coreVel F s) ≠ 0) {c : ℝ → ℝ → E3}
    (hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => moveGerm F N (c q.1) q.2 := by
  have ha := contDiff_fieldCoeff hF hN h0
  have hv := contDiff_coreVel hF
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) := contDiff_fst.prodMk h1
  have h4 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => c q.1 q.2.1 := hc.comp h3
  have h5 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => deriv (c q.1) q.2.1 :=
    (contDiff_deriv_family hc).comp h3
  have h6 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => F (q.2.1, 0) :=
    hF.comp (h1.prodMk contDiff_const)
  exact ((hF.comp contDiff_snd).add (h4.sub h6)).add
    ((h2.mul (ha.comp h1)).smul (h5.sub (hv.comp h1)))

/-- The core of the moved germ is the new core. -/
theorem moveGerm_core (F : ℝ × ℝ → E3) (N c : ℝ → E3) (s : ℝ) :
    moveGerm F N c (s, 0) = c s := by
  simp [moveGerm]

/-- Where the new core and its velocity are those of the germ, the germ is not moved. -/
theorem moveGerm_of_eq (F : ℝ × ℝ → E3) (N : ℝ → E3) {c : ℝ → E3} {s : ℝ}
    (h : c s = F (s, 0)) (h' : deriv c s = coreVel F s) (τ : ℝ) :
    moveGerm F N c (s, τ) = F (s, τ) := by
  simp [moveGerm, h, h']

/-- The moved germ of a periodic germ, along a periodic curve, is periodic. -/
theorem moveGerm_add_one {F : ℝ × ℝ → E3} (hper : ∀ s τ, F (s + 1, τ) = F (s, τ))
    {N : ℝ → E3} (hN : ∀ s, N (s + 1) = N s) {c : ℝ → E3} (hc : ∀ s, c (s + 1) = c s)
    (s τ : ℝ) : moveGerm F N c (s + 1, τ) = moveGerm F N c (s, τ) := by
  have e1 := coreField_add_intCast hper s 1
  have e2 := (coreVel_add_intCast hper s 1).symm
  rw [Int.cast_one] at e1 e2
  have h1 : fieldCoeff F N (s + 1) = fieldCoeff F N s := by
    simp only [fieldCoeff, e1, e2, hN]
  have h2 : deriv c (s + 1) = deriv c s := by
    have e : (fun x => c (x + 1)) = c := funext hc
    rw [← deriv_comp_add_const, e]
  simp only [moveGerm, hper, hc, h1, h2, e2]

/-- The derivative of the moved germ across the band, at the core. -/
theorem hasDerivAt_moveGerm_snd {F : ℝ × ℝ → E3} (hF : Differentiable ℝ F) (N c : ℝ → E3)
    (s : ℝ) :
    HasDerivAt (fun τ => moveGerm F N c (s, τ))
      (coreField F s + fieldCoeff F N s • (deriv c s - coreVel F s)) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => τ * fieldCoeff F N s) (fieldCoeff F N s) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (fieldCoeff F N s)
  have h2 := ((hasDerivAt_coreField hF s).add_const (c s - F (s, 0))).add
    (h1.smul_const (deriv c s - coreVel F s))
  exact h2

/-- **Transversality along a moved core.**  Let `T` and `V` be linearly independent, let `T'`
be a vector not orthogonal to `N`, and let `a` be the coefficient of `V` along `T` measured by
`N`.  Then `T'` and `V + a (T' - T)` are linearly independent. -/
theorem eq_zero_of_smul_add_smul_move {T V T' N : E3} {a x y : ℝ} (hN : inner ℝ N T' ≠ 0)
    (ha : a * inner ℝ N T = inner ℝ N V)
    (hind : ∀ x y : ℝ, x • T + y • V = 0 → x = 0 ∧ y = 0)
    (h : x • T' + y • (V + a • (T' - T)) = 0) : x = 0 ∧ y = 0 := by
  have e : (x + y * a) • T' + y • (V - a • T) = 0 := by
    rw [← h]
    module
  have h1 : (x + y * a) * inner ℝ N T' = 0 := by
    have h2 := congrArg (fun v : E3 => inner ℝ N v) e
    simp only [inner_add_right, inner_smul_right, inner_sub_right, inner_zero_right] at h2
    linear_combination h2 + y * ha
  have h2 : x + y * a = 0 := (mul_eq_zero.1 h1).resolve_right hN
  have h3 : (-(y * a)) • T + y • V = 0 := by
    rw [h2, zero_smul, zero_add] at e
    rw [← e]
    module
  obtain ⟨-, h5⟩ := hind _ _ h3
  rw [h5, zero_mul, add_zero] at h2
  exact ⟨h2, h5⟩

/-- **The moved germ is immersed at its core**, when the germ is immersed at its core and the
field of vectors is orthogonal neither to the velocity of the core nor to the new velocity. -/
theorem injective_fderiv_moveGerm {F : ℝ × ℝ → E3} (hF : Differentiable ℝ F) {N c : ℝ → E3}
    {s : ℝ} (hc : DifferentiableAt ℝ c s) (hP : DifferentiableAt ℝ (moveGerm F N c) (s, 0))
    (h0 : inner ℝ (N s) (coreVel F s) ≠ 0) (h1 : inner ℝ (N s) (deriv c s) ≠ 0)
    (himm : Function.Injective (fderiv ℝ F (s, 0))) :
    Function.Injective (fderiv ℝ (moveGerm F N c) (s, 0)) := by
  have hX : HasDerivAt (fun σ => moveGerm F N c (σ, 0)) (deriv c s) s := by
    have e : (fun σ => moveGerm F N c (σ, 0)) = c := funext fun σ => moveGerm_core F N c σ
    rw [e]
    exact hc.hasDerivAt
  have hV := hasDerivAt_moveGerm_snd hF N c s
  refine injective_fderiv_of_partials_indep hP hX hV ?_
  intro x y hxy
  have hind : ∀ x y : ℝ, x • coreVel F s + y • coreField F s = 0 → x = 0 ∧ y = 0 := by
    intro x y h0
    have e : fderiv ℝ F (s, 0) (x, y) = 0 := by
      have e1 : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [e1, map_add, map_smul, map_smul]
      exact h0
    have e2 := himm (e.trans (map_zero _).symm)
    exact ⟨congrArg Prod.fst e2, congrArg Prod.snd e2⟩
  refine eq_zero_of_smul_add_smul_move (N := N s) (a := fieldCoeff F N s) h1 ?_ hind hxy
  rw [fieldCoeff, div_mul_cancel₀ _ h0]

/-- A differentiable curve which is constant on the image of a nondegenerate interval under a
nonconstant affine map has vanishing velocity on that image, the end points included. -/
theorem deriv_eq_zero_of_eq_zero_on_affine_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Differentiable ℝ f) {t c a b : ℝ} (hc : c ≠ 0)
    (hab : a < b) (h : ∀ x, a ≤ x → x ≤ b → f (t + c * x) = 0) {x : ℝ} (hx : a ≤ x)
    (hx' : x ≤ b) : deriv f (t + c * x) = 0 := by
  have h1 : HasDerivAt (fun y => f (t + c * y)) (c • deriv f (t + c * x)) x := by
    have h2 : HasDerivAt (fun y : ℝ => t + c * y) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).const_add t
    exact (hf (t + c * x)).hasDerivAt.scomp x h2
  have h2 : HasDerivWithinAt (fun y => f (t + c * y)) 0 (Icc a b) x :=
    (hasDerivWithinAt_const x (Icc a b) (0 : E)).congr (fun y hy => h y hy.1 hy.2) (h x hx hx')
  have h3 := (uniqueDiffOn_Icc hab x ⟨hx, hx'⟩).eq_deriv _ h1.hasDerivWithinAt h2
  exact (smul_eq_zero.1 h3).resolve_left hc

/-! ### Moving the cores of a gated family -/

/-- **The cores of a gated family can be moved along a family of embedded cores.**  Let
`Ψ` be a gated family and let `c u i` be curves of period `1`, smooth jointly in the time `u`
and the parameter, beginning at the cores of `Ψ`, such that for every time in `[0, 1]`:

* over the windows and the collar pieces the curves are the cores of `Ψ`;
* the curves are embedded and pairwise disjoint;
* the curves have the transit pieces of a gated family, lie in the arena outside the windows
  and over the disc of radius `5/8` outside the extended windows;
* a smooth periodic field of vectors `N i` along the curves is nowhere orthogonal to their
  velocities.

Then there is a gated family with the same window data and the same isotopy class of the cut
whose cores are the curves `c 1 i`, and whose bands lie within any given distance `ε` of their
cores outside the windows and the collar pieces.

The bands follow the cores by the germs `Skein.RelKauffmanCylinder.moveGerm`, immersed at
their cores by `Skein.RelKauffmanCylinder.injective_fderiv_moveGerm`; the thin bands along the
last germs are given by `Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_germ_family`. -/
theorem IsGated.exists_cutClass_eq_of_cores (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {c : ℝ → Fin k → ℝ → E3}
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hcper : ∀ u i s, c u i (s + 1) = c u i s) (hc0 : ∀ i s, c 0 i s = Ψ i (s, 0))
    (hcwin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x, -(1 / 16) ≤ x → x ≤ 17 / 16 →
      c u (iW l) (tW l + cW l * x) = Ψ (iW l) (tW l + cW l * x, 0))
    (hcinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', c u i s = c u j s' →
      i = j ∧ ∃ m : ℤ, s' = s + m)
    (hctr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x,
      (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) →
      vertProj (c u (iW l) (tW l + cW l * x)) = vertProj (σ l (x, 0)))
    (hcarena : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW 0 1 i s → c u i s ∈ arena)
    (hcdisc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
      c u i s 0 ^ 2 + c u i s 1 ^ 2 < (5 / 8) ^ 2)
    {N : Fin k → ℝ → E3} (hN : ∀ i, ContDiff ℝ ∞ (N i)) (hNper : ∀ i s, N i (s + 1) = N i s)
    (hNc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, Inner.inner ℝ (N i s) (deriv (c u i) s) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ψ₁ : Fin k → ℝ × ℝ → E3) (hg₁ : IsGated σ Ψ₁ iW tW cW eW),
      hg.cutClass hσ = hg₁.cutClass hσ ∧ (∀ i s, Ψ₁ i (s, 0) = c 1 i s) ∧
      ∀ i s t, ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s → |t| ≤ 1 →
        ‖Ψ₁ i (s, t) - Ψ₁ i (s, 0)‖ ≤ ε := by
  have hband := hg.band
  have hΨsm : ∀ i, ContDiff ℝ ∞ (Ψ i) := fun i => contMDiff_iff_contDiff.1 (hband.1 i)
  have hΨd : ∀ i, Differentiable ℝ (Ψ i) := fun i => (hΨsm i).differentiable (by simp)
  have hΨper : ∀ i s τ, Ψ i (s + 1, τ) = Ψ i (s, τ) := hband.2.1
  have hΨimm : ∀ i s, Function.Injective (fderiv ℝ (Ψ i) (s, 0)) := by
    intro i s
    have h1 := hband.2.2.1 i s 0 (by simp)
    rwa [mfderiv_eq_fderiv] at h1
  -- the curves at a fixed time
  have hcu : ∀ u i, ContDiff ℝ ∞ (c u i) := by
    intro u i
    have h1 : ContDiff ℝ ∞ fun s : ℝ => (u, s) := contDiff_const.prodMk contDiff_id
    exact (hc i).comp h1
  have hcud : ∀ u i, Differentiable ℝ (c u i) := fun u i => (hcu u i).differentiable (by simp)
  -- the velocity of the cores of `Ψ`
  have hvel0 : ∀ i s, deriv (c 0 i) s = coreVel (Ψ i) s := by
    intro i s
    have e : c 0 i = fun σ => Ψ i (σ, 0) := funext (hc0 i)
    rw [e]
    exact (hasDerivAt_coreVel (hΨd i) s).deriv
  have hN0 : ∀ i s, Inner.inner ℝ (N i s) (coreVel (Ψ i) s) ≠ 0 := by
    intro i s
    rw [← hvel0]
    exact hNc 0 ⟨le_rfl, zero_le_one⟩ i s
  have hcW : ∀ l, cW l ≠ 0 := fun l h => by
    have := (hg.sign l).1
    rw [h, zero_mul] at this
    exact lt_irrefl _ this
  -- over the windows the velocity does not change either
  have hvelwin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x, -(1 / 16) ≤ x → x ≤ 17 / 16 →
      deriv (c u (iW l)) (tW l + cW l * x) = coreVel (Ψ (iW l)) (tW l + cW l * x) := by
    intro u hu l x hx hx'
    have hd : Differentiable ℝ fun s => c u (iW l) s - c 0 (iW l) s :=
      (hcud u (iW l)).sub (hcud 0 (iW l))
    have h1 := deriv_eq_zero_of_eq_zero_on_affine_Icc hd (hcW l)
      (by norm_num : (-(1 / 16) : ℝ) < 17 / 16)
      (fun y hy hy' => by rw [hcwin u hu l y hy hy', hc0, sub_self]) hx hx'
    rw [deriv_fun_sub (hcud u (iW l) _) (hcud 0 (iW l) _), hvel0, sub_eq_zero] at h1
    exact h1
  -- the family of germs
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → Fin k → ℝ × ℝ → E3,
      ∀ u i p, Φ u i p = moveGerm (Ψ i) (N i) (c u i) p :=
    ⟨fun u i p => moveGerm (Ψ i) (N i) (c u i) p, fun _ _ _ => rfl⟩
  have hΦfun : ∀ u i, Φ u i = moveGerm (Ψ i) (N i) (c u i) := fun u i => funext (hΦdef u i)
  have hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2 := by
    intro i
    have e : (fun q : ℝ × ℝ × ℝ => Φ q.1 i q.2) =
        fun q : ℝ × ℝ × ℝ => moveGerm (Ψ i) (N i) (c q.1 i) q.2 := funext fun q => hΦdef _ _ _
    rw [e]
    exact contDiff_moveGerm (hΨsm i) (hN i) (hN0 i) (c := fun u s => c u i s) (hc i)
  have hΦd : ∀ u i, Differentiable ℝ (Φ u i) := by
    intro u i
    have h2 : Differentiable ℝ fun p : ℝ × ℝ => (u, p) :=
      (differentiable_const u).prodMk differentiable_id
    exact ((hΦ i).differentiable (by simp)).comp h2
  have hperΦ : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a) := fun u i s a => by
    rw [hΦdef, hΦdef, moveGerm_add_one (hΨper i) (hNper i) (hcper u i)]
  have hcoreΦ : ∀ u i s, Φ u i (s, 0) = c u i s := fun u i s => by
    rw [hΦdef, moveGerm_core]
  have hwinΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x a, -(1 / 16) ≤ x → x ≤ 17 / 16 → |a| ≤ 1 →
      Φ u (iW l) (tW l + cW l * x, a) = Ψ (iW l) (tW l + cW l * x, a) := by
    intro u hu l x a hx hx' _
    rw [hΦdef, moveGerm_of_eq _ _ (hcwin u hu l x hx hx') (hvelwin u hu l x hx hx')]
  have himmΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, Function.Injective (fderiv ℝ (Φ u i) (s, 0)) := by
    intro u hu i s
    have hP := hΦd u i (s, 0)
    rw [hΦfun] at hP ⊢
    exact injective_fderiv_moveGerm (hΨd i) (hcud u i s) hP (hN0 i s) (hNc u hu i s)
      (hΨimm i s)
  have hinjΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', Φ u i (s, 0) = Φ u j (s', 0) →
      i = j ∧ ∃ m : ℤ, s' = s + m := by
    intro u hu i j s s' heq
    rw [hcoreΦ, hcoreΦ] at heq
    exact hcinj u hu i j s s' heq
  have htrΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x,
      (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) →
      vertProj (Φ u (iW l) (tW l + cW l * x, 0)) = vertProj (σ l (x, 0)) := by
    intro u hu l x hx
    rw [hcoreΦ]
    exact hctr u hu l x hx
  have harenaΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW 0 1 i s →
      Φ u i (s, 0) ∈ arena := by
    intro u hu i s hw
    rw [hcoreΦ]
    exact hcarena u hu i s hw
  have hdiskΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
      Φ u i (s, 0) 0 ^ 2 + Φ u i (s, 0) 1 ^ 2 < (5 / 8) ^ 2 := by
    intro u hu i s hw
    rw [hcoreΦ]
    exact hcdisc u hu i s hw
  have h0Φ : ∀ i s a, |a| ≤ 1 → Φ 0 i (s, a) = Ψ i (s, a) := by
    intro i s a _
    rw [hΦdef, moveGerm_of_eq _ _ (hc0 i s) (hvel0 i s)]
  obtain ⟨w₀, hw₀, hmaster⟩ := hg.exists_cutClass_eq_of_germ_family hθ hσ hΦ hperΦ hwinΦ
    himmΦ hinjΦ htrΦ harenaΦ hdiskΦ h0Φ
  -- the last germs are uniformly continuous across their cores
  have hΦ1 : ∀ i, Continuous (Φ 1 i) := fun i => (hΦd 1 i).continuous
  obtain ⟨w₁, hw₁, hthin⟩ := exists_forall_norm_sub_core_le
    (P := fun (p : ℝ × ℝ) (i : Fin k) => Φ 1 i p) (continuous_pi hΦ1)
    (fun s τ => funext fun i => hperΦ 1 i s τ) hε
  obtain ⟨π, -, -, hπb, -, hπ0, hg₁, hclass⟩ := hmaster (min w₀ w₁) (lt_min hw₀ hw₁)
    (min_le_left _ _)
  refine ⟨fun i p => Φ 1 i (p.1, π i p.1 * p.2), hg₁, hclass, fun i s => ?_,
    fun i s t hW ht => ?_⟩
  · show Φ 1 i (s, π i s * 0) = _
    rw [mul_zero, hcoreΦ]
  · show ‖Φ 1 i (s, π i s * t) - Φ 1 i (s, π i s * 0)‖ ≤ ε
    rw [mul_zero, hπ0 i s hW]
    have ha : |min w₀ w₁ * t| ≤ w₁ := by
      rw [abs_mul, abs_of_pos (lt_min hw₀ hw₁)]
      exact (mul_le_of_le_one_right (lt_min hw₀ hw₁).le ht).trans (min_le_right _ _)
    exact (norm_le_pi_norm _ i).trans (hthin s _ ha)

end RelKauffmanCylinder

end Skein
