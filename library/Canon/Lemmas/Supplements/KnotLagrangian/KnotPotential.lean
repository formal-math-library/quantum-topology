/-
A potential for the shifted conormal of a knot.
-/
import Canon.Lemmas.Supplements.KnotLagrangian.ConormalFamily
import Canon.Lemmas.Supplements.KnotLagrangian.ExtendedJet
import Canon.Lemmas.Supplements.KnotLagrangian.SpherePair
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ScaledPotential

/-!
# The potential of a knot

The area form of the projective line does not vanish on the shifted conormal of a knot in the
resolved conifold.  It does after adding the form `d(-dg ∘ i)` of a suitable function `g` of the
matrix.

## Main result

* `Supplements.exists_knotPotential`
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Filter Matrix Real Set
open FurtherProofs.OoguriVafa
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace Supplements

/-- The unit vectors of the tangent direction of the knot and of the covectors of the family. -/
def familyPair (γ T N N' : ℝ → EuclideanSpace ℝ (Fin 4)) (s : ℝ) (x : (ℝ × ℂ) × ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  ((conormalFamily γ T N N' s ((x.1.1, 0), 1)).1, (conormalFamily γ T N N' s x).1)

variable {γ T N N' : ℝ → EuclideanSpace ℝ (Fin 4)} (hF : IsKnotFrame γ T N N') {s : ℝ}
  {x : (ℝ × ℂ) × ℝ}
include hF

omit hF in
/-- The core of the torus with `ν = 1`. -/
theorem core_mem (t : ℝ) : (((t, 0), 1) : (ℝ × ℂ) × ℝ) ∈ familyDomain := .inr one_ne_zero

/-- The pairs depend smoothly on the parameters. -/
theorem contDiffOn_familyPair (hs : 0 < s) :
    ContDiffOn ℝ ∞ (familyPair γ T N N' s) familyDomain := by
  have h : ContDiff ℝ ∞ fun x : (ℝ × ℂ) × ℝ => (((x.1.1, 0), 1) : (ℝ × ℂ) × ℝ) := by fun_prop
  exact (((contDiffOn_conormalFamily hF hs).comp h.contDiffOn fun x _ => core_mem x.1.1).fst).prodMk
    (contDiffOn_conormalFamily hF hs).fst

/-- The two vectors of a pair are unit vectors at an angle of at most ninety degrees. -/
theorem familyPair_facts (hs : 0 < s) (hx : x ∈ familyDomain) :
    (familyPair γ T N N' s x).1 ⬝ᵥ (familyPair γ T N N' s x).1 = 1 ∧
      (familyPair γ T N N' s x).2 ⬝ᵥ (familyPair γ T N N' s x).2 = 1 ∧
        0 ≤ (familyPair γ T N N' s x).1 ⬝ᵥ (familyPair γ T N N' s x).2 := by
  refine ⟨(conormalFamily_mem hF hs (core_mem x.1.1)).1.1, (conormalFamily_mem hF hs hx).1.1, ?_⟩
  obtain ⟨h1, h2⟩ := displacedTorus_mem hF hs (core_mem x.1.1)
  obtain ⟨h3, h4⟩ := displacedTorus_mem hF hs hx
  refine (mul_nonneg (by positivity) ?_).trans_eq (fst_conifoldMap_dotProduct h1 h3 h2 h4).symm
  have h5 := (hF.inner_combination x.1.1 (x.2 ^ 2 * s) x.1.2.re x.1.2.im).2.1
  simp only [Complex.zero_re, Complex.zero_im, zero_smul, add_zero,
    real_inner_smul_left, h5]
  positivity

omit hF in
/-- The derivative of a periodic map is periodic. -/
theorem fderiv_eq_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℂ) × ℝ → E} {k : ℤ} (h : ∀ x, f ((x.1.1 + k * (2 * π), x.1.2), x.2) = f x)
    (x : (ℝ × ℂ) × ℝ) : fderiv ℝ f ((x.1.1 + k * (2 * π), x.1.2), x.2) = fderiv ℝ f x := by
  have h1 (x : (ℝ × ℂ) × ℝ) : (((x.1.1 + k * (2 * π), x.1.2), x.2) : (ℝ × ℂ) × ℝ) =
      x + ((k * (2 * π), 0), 0) := Prod.ext (Prod.ext rfl (add_zero _).symm) (add_zero _).symm
  simp only [h1] at h ⊢
  rw [← fderiv_comp_add_right]
  simp only [h]

/-- A function that vanishes on the family, with a prescribed derivative in the directions that are
`i` times tangent vectors, at the points of a sphere. -/
theorem exists_familyFunction (hs : 0 < s) : ∃ f : ℝ × (Fin 2 → Fin 2 → ℂ) → ℝ, ContDiff ℝ ∞ f ∧
    (∀ x ∈ familyDomain, f (x.2, (conormalFamily γ T N N' s x).2) = 0) ∧
      ∀ x ∈ familyDomain, x.2 ^ 2 + ∑ i, ∑ j,
          Complex.normSq ((conormalFamily γ T N N' s x).2 i j) = 1 → ∀ a : ℝ × ℂ,
        fderiv ℝ f (x.2, (conormalFamily γ T N N' s x).2)
            (0, Complex.I • (fderiv ℝ (conormalFamily γ T N N' s) x (a, 0)).2) =
          pairCovector (familyPair γ T N N' s x) (fderiv ℝ (familyPair γ T N N' s) x (a, 0)) := by
  let F := ℝ × (Fin 2 → Fin 2 → ℂ)
  let fam := conormalFamily γ T N N' s
  let pr := familyPair γ T N N' s
  let Θ : (ℝ × ℂ) × ℝ → F := fun x => (x.2, (fam x).2)
  let A : (ℝ × ℂ) × ℝ → ℝ × ℂ →L[ℝ] F := fun x => (ContinuousLinearMap.inr ℝ ℝ _).comp
    (turnedMatrix.comp ((fderiv ℝ fam x).comp (ContinuousLinearMap.inl ℝ (ℝ × ℂ) ℝ)))
  let α : (ℝ × ℂ) × ℝ → ℝ × ℂ →L[ℝ] ℝ := fun x =>
    (pairCovector (pr x)).comp ((fderiv ℝ pr x).comp (ContinuousLinearMap.inl ℝ (ℝ × ℂ) ℝ))
  have hO := isOpen_familyDomain
  have hfam : ContDiffOn ℝ ∞ fam familyDomain := contDiffOn_conormalFamily hF hs
  have hpr : ContDiffOn ℝ ∞ pr familyDomain := contDiffOn_familyPair hF hs
  have hΘ : ContDiffOn ℝ ∞ Θ familyDomain := contDiff_snd.contDiffOn.prodMk hfam.snd
  have hA : ContDiffOn ℝ ∞ A familyDomain := contDiffOn_const.clm_comp (contDiffOn_const.clm_comp
    ((hfam.fderiv_of_isOpen hO (by simp)).clm_comp contDiffOn_const))
  have hα : ContDiffOn ℝ ∞ α familyDomain := by
    refine ContDiffOn.clm_comp (fun x hx => ?_)
      ((hpr.fderiv_of_isOpen hO (by simp)).clm_comp contDiffOn_const)
    have h1 : 1 + (pr x).1 ⬝ᵥ (pr x).2 ≠ 0 := by linarith [(familyPair_facts hF hs hx).2.2]
    exact (contDiffAt_pairCovector h1).comp_contDiffWithinAt x (hpr x hx)
  have hper : ∀ x (k : ℤ), fam ((x.1.1 + k * (2 * π), x.1.2), x.2) = fam x :=
    conormalFamily_periodic hF
  have hper' : ∀ x (k : ℤ), pr ((x.1.1 + k * (2 * π), x.1.2), x.2) = pr x := fun x k => by
    have h1 := congrArg Prod.fst (hper ((x.1.1, 0), 1) k)
    have h2 := congrArg Prod.fst (hper x k)
    exact Prod.ext h1 h2
  let S : Set F := {z | z.1 ^ 2 + ∑ i, ∑ j, Complex.normSq (z.2 i j) = 1}
  have hS : IsCompact S := by
    have hc : Continuous fun W : Fin 2 → Fin 2 → ℂ => ∑ i, ∑ j, Complex.normSq (W i j) := by
      have := Complex.continuous_normSq
      fun_prop
    refine (isCompact_closedBall (0 : F) 1).of_isClosed_subset
      (isClosed_eq ((continuous_fst.pow 2).add (hc.comp continuous_snd)) continuous_const)
      fun z hz => mem_closedBall_zero_iff.2 ?_
    have h1 := norm_sq_le_sum_normSq z.2
    have h2 : z.1 ^ 2 + ∑ i, ∑ j, Complex.normSq (z.2 i j) = 1 := hz
    refine max_le ?_ ?_ <;> refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    · rw [norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ‖z.2‖]
    · nlinarith [sq_nonneg z.1]
  obtain ⟨f, hf, hf0, hf1⟩ := exists_global_jet (X := familyDomain) (E := ℝ × ℂ)
    (Θ := fun x => Θ x) (A := fun x a => A x a) (α := fun x a => α x a) hS fun z hz => by
      obtain ⟨U, V, h, hU, hzU, hV, hxV, hh, hVU⟩ : ∃ (U : Set F) (V : Set ((ℝ × ℂ) × ℝ))
          (h : F → ℝ), IsOpen U ∧ z ∈ U ∧ IsOpen V ∧ (∀ x ∈ familyDomain, Θ x = z →
            ∃ k : ℤ, ((x.1.1 + k * (2 * π), x.1.2), x.2) ∈ V) ∧ ContDiffOn ℝ ∞ h U ∧
              ∀ x ∈ V, Θ x ∈ U → h (Θ x) = 0 ∧ ∀ a, fderiv ℝ h (Θ x) (A x a) = α x a := by
        by_cases hx : ∃ x ∈ familyDomain, Θ x = z
        · obtain ⟨x, hx, rfl⟩ := hx
          obtain ⟨U, V, h, h1, h2, h3, h4, h5⟩ := exists_local_jet hO hx hΘ hA hα fun b a h => by
            have h1 : HasFDerivAt Θ _ x := hasFDerivAt_snd.prodMk (hasFDerivAt_snd.comp x
              ((hfam.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
            rw [h1.fderiv] at h
            have h2 : b.2 = 0 := (add_zero _).symm.trans (congrArg Prod.fst h)
            obtain ⟨b, c⟩ := b
            obtain rfl : c = 0 := h2
            have h3 := congrArg Prod.snd h
            obtain ⟨h4, h5⟩ := conormalFamily_totallyReal hF hs hx h3
            exact ⟨Prod.ext h5 rfl, h4⟩
          refine ⟨U, V, h, h1, h2, h3, fun y hy hyx => ?_, h5⟩
          have h7 := congrArg Prod.snd hyx
          obtain ⟨k, hk⟩ := exists_eq_of_conormalFamily_eq hF hs hy hx h7 (congrArg Prod.fst hyx)
          exact ⟨k, hk ▸ h4⟩
        · exact ⟨univ, ∅, 0, isOpen_univ, mem_univ _, isOpen_empty,
            fun x hx' h => (hx ⟨x, hx', h⟩).elim, contDiffOn_const, fun _ h => h.elim⟩
      have hz0 : z ≠ 0 := fun h => by simp [S, h] at hz
      have hev := eventually_conormalFamily hF hs hz0
        (P := fun x => ∃ k : ℤ, ((x.1.1 + k * (2 * π), x.1.2), x.2) ∈ V) fun x hx hxz => by
          obtain ⟨k, hk⟩ := hxV x hx hxz
          have hc : Continuous fun x : (ℝ × ℂ) × ℝ =>
              (((x.1.1 + k * (2 * π), x.1.2), x.2) : (ℝ × ℂ) × ℝ) := by fun_prop
          filter_upwards [hc.continuousAt (hV.mem_nhds hk)] with y hy using ⟨k, hy⟩
      obtain ⟨U', hU', hU'o, hzU'⟩ := mem_nhds_iff.1 (inter_mem (hU.mem_nhds hzU) hev)
      refine ⟨U', h, hU'o, hzU', hh.mono fun y hy => (hU' hy).1, fun x hx => ?_⟩
      obtain ⟨k, hk⟩ : ∃ k : ℤ, ((x.1.1.1 + k * (2 * π), x.1.1.2), x.1.2) ∈ V := by
        obtain ⟨k, k', hk⟩ := (hU' hx).2 x x.2 rfl
        refine ⟨k + k', ?_⟩
        convert hk using 3
        push_cast
        ring
      have h1 := hVU _ hk
      have h2 : Θ ((x.1.1.1 + k * (2 * π), x.1.1.2), x.1.2) = Θ x := by simp only [Θ, hper]
      have h3 : A ((x.1.1.1 + k * (2 * π), x.1.1.2), x.1.2) = A x := by
        simp only [A, fderiv_eq_of_periodic (hper · k)]
      have h4 : α ((x.1.1.1 + k * (2 * π), x.1.1.2), x.1.2) = α x := by
        simp only [α, fderiv_eq_of_periodic (hper' · k), hper']
      rw [h2, h3, h4] at h1
      exact h1 (hU' hx).1
  exact ⟨f, hf, fun x hx => hf0 ⟨x, hx⟩, fun x hx hxS a => hf1 ⟨x, hx⟩ hxS a⟩

/-- **The potential of a knot**: a function of the matrix, homogeneous of degree zero at infinity,
whose derivative in the directions that are `i` times tangent vectors of the shifted conormal is the
covector of the pairs of unit vectors. -/
theorem exists_knotPotential (hs : 0 < s) :
    ∃ (g : (Fin 2 → Fin 2 → ℂ) → ℝ) (Γ : ℝ × (Fin 2 → Fin 2 → ℂ) → ℝ), ContDiff ℝ ∞ g ∧
      ContDiffOn ℝ ∞ Γ {p | p.2 ≠ 0} ∧ (∀ ν ∈ Ioc (0 : ℝ) 1, ∀ W, g (ν⁻¹ • W) = Γ (ν, W)) ∧
        ∀ y a : ℝ × ℂ, fderiv ℝ g (conormalFamily γ T N N' s (y, 1)).2
            (Complex.I • (fderiv ℝ (conormalFamily γ T N N' s) (y, 1) (a, 0)).2) =
          pairCovector (familyPair γ T N N' s (y, 1))
            (fderiv ℝ (familyPair γ T N N' s) (y, 1) (a, 0)) := by
  obtain ⟨f, hf, hf0, hf1⟩ := exists_familyFunction hF hs
  let ρ : ℝ × (Fin 2 → Fin 2 → ℂ) → ℝ := fun z =>
    √(z.1 ^ 2 + ∑ i, ∑ j, Complex.normSq (z.2 i j))
  have hρ0 : ∀ z : ℝ × (Fin 2 → Fin 2 → ℂ), z ≠ 0 →
      0 < z.1 ^ 2 + ∑ i, ∑ j, Complex.normSq (z.2 i j) := fun z hz => by
    have h1 := norm_sq_le_sum_normSq z.2
    by_cases h2 : z.1 = 0
    · have h3 : z.2 ≠ 0 := fun h => hz (Prod.ext h2 h)
      have h4 : 0 < ‖z.2‖ ^ 2 := by positivity
      nlinarith [sq_nonneg z.1]
    · have h4 : 0 < z.1 ^ 2 := by positivity
      nlinarith [sq_nonneg ‖z.2‖]
  have hρ : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ ρ z := fun z hz => by
    have h : ContDiff ℝ ∞ fun z : ℝ × (Fin 2 → Fin 2 → ℂ) =>
        z.1 ^ 2 + ∑ i, ∑ j, Complex.normSq (z.2 i j) := by
      simp only [Complex.normSq_eq_norm_sq]
      exact (contDiff_fst.pow 2).add (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
        ContDiff.norm_sq ℝ (by fun_prop))
    exact h.contDiffAt.sqrt (hρ0 z hz).ne'
  have hρr : ∀ r : ℝ, 0 < r → ∀ z, ρ (r • z) = r * ρ z := fun r hr z => by
    have h : (r • z).1 ^ 2 + ∑ i, ∑ j, Complex.normSq ((r • z).2 i j) =
        r ^ 2 * (z.1 ^ 2 + ∑ i, ∑ j, Complex.normSq (z.2 i j)) := by
      simp [Fin.sum_univ_two]
      ring
    simp only [ρ]
    rw [h, sqrt_mul (sq_nonneg r), sqrt_sq hr.le]
  let Γ : ℝ × (Fin 2 → Fin 2 → ℂ) → ℝ := fun z => f ((ρ z)⁻¹ • z)
  have hΓ : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ Γ z := fun z hz => hf.contDiffAt.comp z
    (((hρ z hz).inv (sqrt_pos.2 (hρ0 z hz)).ne').smul contDiffAt_id)
  have h1 : ∀ W : Fin 2 → Fin 2 → ℂ, ((1 : ℝ), W) ≠ 0 := fun W h =>
    one_ne_zero (congrArg Prod.fst h)
  refine ⟨fun W => Γ (1, W), Γ, contDiff_iff_contDiffAt.2 fun W => (hΓ _ (h1 W)).comp W
    (contDiff_const.prodMk contDiff_id).contDiffAt,
    fun z hz => (hΓ z fun h => hz (congrArg Prod.snd h)).contDiffWithinAt, fun ν hν W => ?_,
    fun y a => ?_⟩
  · have h2 : ((1 : ℝ), ν⁻¹ • W) = ν⁻¹ • (ν, W) := Prod.ext (inv_mul_cancel₀ hν.1.ne').symm rfl
    simp only [Γ]
    rw [h2, hρr _ (inv_pos.2 hν.1), smul_smul, _root_.mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel₀ hν.1.ne', mul_one]
  · let fam := conormalFamily γ T N N' s
    let pr := familyPair γ T N N' s
    let x : (ℝ × ℂ) × ℝ := (y, 1)
    let z : ℝ × (Fin 2 → Fin 2 → ℂ) := (1, (fam x).2)
    have hx : x ∈ familyDomain := .inr one_ne_zero
    have hz : z ≠ 0 := h1 _
    have hr : 0 < (ρ z)⁻¹ := inv_pos.2 (sqrt_pos.2 (hρ0 z hz))
    generalize hrz : (ρ z)⁻¹ = r at hr
    -- the point of the family on the sphere
    let sc : (ℝ × ℂ) × ℝ →L[ℝ] (ℝ × ℂ) × ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (r ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℂ)).prodMap (r • ContinuousLinearMap.id ℝ ℝ)
    have hsc : ∀ x, fam (sc x) = ((fam x).1, r • (fam x).2) := conormalFamily_scale hr
    have hsx : sc x ∈ familyDomain := .inr (mul_ne_zero hr.ne' one_ne_zero)
    have hΘ : ((sc x).2, (fam (sc x)).2) = r • z := by rw [hsc]; rfl
    -- the function does not change along the ray
    have h2 : fderiv ℝ f (r • z) z = 0 := by
      have h3 := (hf.differentiable (by simp) (r • z)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).smul_const z)
      rw [one_smul] at h3
      refine h3.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [lt_mem_nhds hr] with u hu
      have h4 := hf0 ((y.1, (u ^ 2 : ℝ) • y.2), u * 1) (.inr (mul_ne_zero hu.ne' one_ne_zero))
      rwa [conormalFamily_scale hu x] at h4
    -- the derivative of the potential
    have h3 : ∀ V, fderiv ℝ (fun W => Γ (1, W)) (fam x).2 V = r * fderiv ℝ f (r • z) (0, V) :=
      fun V => by
        have h3 := ((((hρ z hz).inv (sqrt_pos.2 (hρ0 z hz)).ne').differentiableAt
          (by simp)).hasFDerivAt).smul (hasFDerivAt_id z)
        have h4 := ((hf.differentiable (by simp) _).hasFDerivAt.comp z h3).comp (fam x).2
          (hasFDerivAt_prodMk_right (1 : ℝ) (fam x).2)
        refine (DFunLike.congr_fun h4.fderiv V).trans ?_
        simp [hrz, h2]
    -- the derivatives at the point on the sphere
    have hd : ∀ x ∈ familyDomain, DifferentiableAt ℝ fam x ∧ DifferentiableAt ℝ pr x := fun x hx =>
      ⟨((contDiffOn_conormalFamily hF hs).contDiffAt
        (isOpen_familyDomain.mem_nhds hx)).differentiableAt (by simp),
        ((contDiffOn_familyPair hF hs).contDiffAt
          (isOpen_familyDomain.mem_nhds hx)).differentiableAt (by simp)⟩
    have h4 : (fderiv ℝ fam (sc x) (sc (a, 0))).2 = r • (fderiv ℝ fam x (a, 0)).2 := by
      have h5 := (hd _ hsx).1.hasFDerivAt.comp x sc.hasFDerivAt
      have h6 := (hd _ hx).1.hasFDerivAt.fst.prodMk ((hd _ hx).1.hasFDerivAt.snd.const_smul r)
      exact congrArg Prod.snd (DFunLike.congr_fun
        (h5.unique (h6.congr_of_eventuallyEq (.of_forall hsc))) (a, 0))
    have h6 : ∀ x, pr (sc x) = pr x := fun x => by
      have h := congrArg Prod.fst (hsc x)
      exact Prod.ext rfl h
    have h5 : fderiv ℝ pr (sc x) (sc (a, 0)) = fderiv ℝ pr x (a, 0) :=
      DFunLike.congr_fun (((hd _ hsx).2.hasFDerivAt.comp x sc.hasFDerivAt).unique
        ((hd _ hx).2.hasFDerivAt.congr_of_eventuallyEq (.of_forall h6))) (a, 0)
    have h7 : ρ ((sc x).2, (fam (sc x)).2) = 1 := by
      rw [hΘ, hρr r hr, ← hrz, inv_mul_cancel₀ (sqrt_pos.2 (hρ0 z hz)).ne']
    have h8 := hf1 (sc x) hsx (sqrt_eq_one.1 h7) (a.1, r ^ 2 • a.2)
    have h9 : (((a.1, r ^ 2 • a.2), 0) : (ℝ × ℂ) × ℝ) = sc (a, 0) :=
      Prod.ext rfl (mul_zero r).symm
    rw [h9] at h8
    change fderiv ℝ f ((sc x).2, (fam (sc x)).2) (0, Complex.I • (fderiv ℝ fam (sc x)
      (sc (a, 0))).2) = pairCovector (pr (sc x)) (fderiv ℝ pr (sc x) (sc (a, 0))) at h8
    rw [hΘ, h4, h5, h6, smul_comm] at h8
    refine ((h3 _).trans ?_).trans h8
    rw [← smul_eq_mul, ← map_smul]
    exact congrArg (fderiv ℝ f (r • z)) (Prod.ext (smul_zero r) rfl)

end Supplements
