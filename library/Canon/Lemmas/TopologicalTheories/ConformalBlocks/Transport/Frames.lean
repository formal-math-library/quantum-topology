/-
Local frames of stable families of vectors in a finite-dimensional space.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Families
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.ODE
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stable families of vectors

A space `K` of families of vectors in `ℂ ^ ι`, closed under multiples by functions, is stable for
a connection `G` when with `a` it contains a family with the value `a' + G a`.  The dimension of
its values is then locally constant along a line when all the coefficients are real-analytic, and
where it is constant a form which is parallel and kills the values at one time kills them at all.

## Main definitions

* `FarTopology.ConformalBlocks.valueSpace`: the values at a point.
* `FarTopology.ConformalBlocks.IsStableSpace`: stability for a connection along a direction.

## Main results

* `FarTopology.ConformalBlocks.finrank_valueSpace_eq`: constant dimension, analytic case.
* `FarTopology.ConformalBlocks.apply_eq_zero_of_parallel`: parallel forms keep killing.
-/

noncomputable section

open Set Filter Submodule
open scoped Topology ContDiff

namespace FarTopology.ConformalBlocks

variable {ι : Type*} [Fintype ι] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n : WithTop ℕ∞} {J : Set P}

/-- The values at a point of a space of families. -/
def valueSpace (𝒦 : Submodule ℂ (P → ι → ℂ)) (t : P) : Submodule ℂ (ι → ℂ) :=
  𝒦.map (LinearMap.proj t)

/-- A space of families of class `C^n` on `J`, closed under multiples by such functions, is
stable for the connection `G` along `e`: with `a` it has a family `b` with `a' = b - G a`. -/
structure IsStableSpace (n : WithTop ℕ∞) (J : Set P) (e : P) (G : P → (ι → ℂ) →ₗ[ℂ] ι → ℂ)
    (𝒦 : Submodule ℂ (P → ι → ℂ)) : Prop where
  contDiffOn : ∀ a ∈ 𝒦, ContDiffOn ℝ n a J
  funSmul : ∀ g : P → ℂ, ContDiffOn ℝ n g J → ∀ a ∈ 𝒦, (fun t => g t • a t) ∈ 𝒦
  connection : ∀ v, ContDiffOn ℝ n (fun t => G t v) J
  stable : ∀ a ∈ 𝒦, ∃ b ∈ 𝒦, ∀ t ∈ J, HasLineDerivAt ℝ a (b t - G t (a t)) t e

/-- **Frames**: near a point, families with values a basis there stay independent, and one has
coefficients of class `C^n` which read them off. -/
theorem exists_frame (hJ : IsOpen J) {𝒦 : Submodule ℂ (P → ι → ℂ)}
    (h : ∀ a ∈ 𝒦, ContDiffOn ℝ n a J) {t₀ : P} (ht₀ : t₀ ∈ J) :
    ∃ (Ω : Set P) (a : Fin (Module.finrank ℂ (valueSpace 𝒦 t₀)) → P → ι → ℂ)
      (c : P → (ι → ℂ) →ₗ[ℂ] Fin (Module.finrank ℂ (valueSpace 𝒦 t₀)) → ℂ),
      IsOpen Ω ∧ t₀ ∈ Ω ∧ Ω ⊆ J ∧ (∀ l, a l ∈ 𝒦) ∧
      (∀ v, ContDiffOn ℝ n (fun t => c t v) Ω) ∧
      (∀ t ∈ Ω, ∀ l, c t (a l t) = Pi.single l 1) ∧
      ∀ v ∈ valueSpace 𝒦 t₀, ∑ l, c t₀ v l • a l t₀ = v := by
  set r := Module.finrank ℂ (valueSpace 𝒦 t₀)
  let B := Module.finBasis ℂ (valueSpace 𝒦 t₀)
  have hB : ∀ l, ∃ a ∈ 𝒦, a t₀ = (B l : ι → ℂ) := fun l => Submodule.mem_map.1 (B l).2
  choose a ha ha0 using hB
  obtain ⟨L, hL⟩ : ∃ L : (ι → ℂ) →ₗ[ℂ] Fin r → ℂ,
      ∀ v : valueSpace 𝒦 t₀, L v = B.equivFun v := by
    obtain ⟨g, hg⟩ := (B.equivFun.toLinearMap).exists_extend
    exact ⟨g, fun v => LinearMap.congr_fun hg v⟩
  let Gm : P → Matrix (Fin r) (Fin r) ℂ := fun t => Matrix.of fun i l => L (a l t) i
  have hL' : ContDiff ℝ n L := (L.restrictScalars ℝ).toContinuousLinearMap.contDiff
  have hentry : ∀ i l, ContDiffOn ℝ n (fun t => Gm t i l) J := fun i l =>
    contDiffOn_pi.1 (hL'.comp_contDiffOn (h _ (ha l))) i
  have hG1 : Gm t₀ = 1 := by
    ext i l
    simp [Gm, ha0, hL, Matrix.one_apply, eq_comm, B.equivFun_self]
  have hdet : ContDiffOn ℝ n (fun t => (Gm t).det) J := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (contDiffOn_prod fun i _ => hentry (σ i) i)
  set Ω := J ∩ (fun t => (Gm t).det) ⁻¹' {0}ᶜ
  have hΩ : IsOpen Ω := hdet.continuousOn.isOpen_inter_preimage hJ isOpen_compl_singleton
  have hadj : ∀ i l, ContDiffOn ℝ n (fun t => (Gm t).adjugate i l) J := fun i l => by
    simp only [Matrix.adjugate_apply, Matrix.det_apply']
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun x _ => ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [contDiffOn_const, hentry _ _]
  refine ⟨Ω, a, fun t => (Matrix.toLin' (Gm t)⁻¹).comp L, hΩ, ⟨ht₀, by simp [hG1]⟩,
    inter_subset_left, ha, fun v => ?_, fun t ht l => ?_, fun v hv => ?_⟩
  · refine contDiffOn_pi.2 fun i => ?_
    simp only [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    exact ContDiffOn.sum fun j _ => (((hdet.mono inter_subset_left).inv fun t ht => ht.2).mul
      ((hadj i j).mono inter_subset_left)).mul contDiffOn_const
  · have hu : IsUnit (Gm t).det := isUnit_iff_ne_zero.2 ht.2
    have hcol : L (a l t) = (Gm t).mulVec (Pi.single l 1) := by
      rw [Matrix.mulVec_single_one]; rfl
    rw [LinearMap.comp_apply, Matrix.toLin'_apply, hcol, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  · simp only [LinearMap.comp_apply, hG1, inv_one, Matrix.toLin'_one, LinearMap.id_apply,
      hL ⟨v, hv⟩, ha0]
    have h' := congrArg Subtype.val (B.sum_equivFun ⟨v, hv⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h'
    exact h'

/-- The functions whose derivatives at `t₀` all vanish and which are analytic vanish nearby. -/
theorem eventually_eq_zero_of_iteratedDeriv {f : ℝ → ℂ} {t₀ : ℝ} (hf : AnalyticAt ℝ f t₀)
    (h : ∀ k, iteratedDeriv k f t₀ = 0) : f =ᶠ[𝓝 t₀] 0 := by
  obtain ⟨p, r, hp⟩ := hf
  have hzero : ∀ k y, p k (fun _ => y) = 0 := fun k y => by
    have h' := hp.factorial_smul y k
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, h k, smul_zero] at h'
    exact (smul_eq_zero.1 h').resolve_left k.factorial_ne_zero
  filter_upwards [Metric.eball_mem_nhds t₀ hp.r_pos] with t ht
  have hmem : t - t₀ ∈ Metric.eball (0 : ℝ) r := by
    simpa [Metric.mem_eball, edist_eq_enorm_sub] using ht
  have hs := hp.hasSum hmem
  simp only [hzero, add_sub_cancel] at hs
  exact hs.unique hasSum_zero

omit [Fintype ι] in
/-- Vectors which a linear map sends to the standard vectors are independent. -/
theorem linearIndependent_of_apply_eq_single {r : ℕ} {a : Fin r → ι → ℂ}
    {c : (ι → ℂ) →ₗ[ℂ] Fin r → ℂ} (h : ∀ l, c (a l) = Pi.single l 1) :
    LinearIndependent ℂ a := by
  refine LinearIndependent.of_comp c ?_
  rw [show c ∘ a = fun l => Pi.single l 1 from funext h]
  exact Pi.linearIndependent_single_one _ ℂ

/-- A family in `ℂ ^ ι` of class `C^n` is a family of finite type. -/
theorem pi_mem_finiteFamilies {a : P → ι → ℂ} (ha : ContDiffOn ℝ n a J) :
    a ∈ finiteFamilies (ι → ℂ) n J := by
  classical
  have h : a = ∑ i, fun t => a t i • (Pi.single i 1 : ι → ℂ) := funext fun t => by
    simp only [Finset.sum_apply]; exact pi_eq_sum_univ' (a t)
  rw [h]
  exact sum_mem fun i _ => smul_mem_finiteFamilies (contDiffOn_pi.1 ha i) _

/-- In `ℂ ^ ι` a derivative along a line is one through the linear forms. -/
theorem hasWeakLineDerivAt_of_hasLineDerivAt {w : P → ι → ℂ} {w' : ι → ℂ} {t e : P}
    (h : HasLineDerivAt ℝ w w' t e) : HasWeakLineDerivAt w w' t e := fun φ => by
  have h2 := (φ.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h : HasDerivAt (fun s : ℝ => w (t + s • e)) w' 0)
  exact h2

variable {𝒦 : Submodule ℂ (ℝ → ι → ℂ)} {G : ℝ → (ι → ℂ) →ₗ[ℂ] ι → ℂ} {J : Set ℝ}

/-- **The derivative of the part outside a frame** of a family of a stable space is made of such
parts: `q` kills the frame `a`, `c` reads the coefficients off. -/
theorem hasDerivAt_residual (hn : n ≠ 0) {Ω : Set ℝ} (hΩ : IsOpen Ω)
    {κ : Type*} [Fintype κ] {q : ℝ → (ι → ℂ) →ₗ[ℂ] ι → ℂ}
    (hq : ∀ v, ContDiffOn ℝ n (fun t => q t v) Ω) {a Da : κ → ℝ → ι → ℂ}
    (ha : ∀ l, ContDiffOn ℝ n (a l) Ω) (hqa : ∀ t ∈ Ω, ∀ l, q t (a l t) = 0)
    {b : ℝ → ι → ℂ} (hb : ContDiffOn ℝ n b Ω) {t : ℝ} (ht : t ∈ Ω) {d : ι → ℂ} {x : κ → ℂ}
    (hbx : q t (b t) = b t - ∑ l, x l • a l t)
    (hbd : HasLineDerivAt ℝ b (d - G t (b t)) t 1)
    (had : ∀ l, HasLineDerivAt ℝ (a l) (Da l t - G t (a l t)) t 1) [DecidableEq ι] :
    HasDerivAt (fun s => q s (b s)) (q t d + ∑ i, q t (b t) i •
      (deriv (fun s => q s (Pi.single i 1)) t - q t (G t (Pi.single i 1))) -
      ∑ l, x l • q t (Da l t)) t := by
  have hdq : ∀ v, HasDerivAt (fun s => q s v) (deriv (fun s => q s v) t) t := fun v =>
    (((hq v).differentiableOn hn).differentiableAt (hΩ.mem_nhds ht)).hasDerivAt
  let Q : (ι → ℂ) →ₗ[ℂ] ι → ℂ :=
    { toFun := fun v => deriv (fun s => q s v) t - q t (G t v)
      map_add' := fun u v => by
        have h : deriv (fun s => q s (u + v)) t =
            deriv (fun s => q s u) t + deriv (fun s => q s v) t := by
          refine HasDerivAt.deriv ?_
          simpa only [map_add] using! (hdq u).add (hdq v)
        rw [h, map_add, map_add]; abel
      map_smul' := fun r u => by
        have h : deriv (fun s => q s (r • u)) t = r • deriv (fun s => q s u) t := by
          refine HasDerivAt.deriv ?_
          simpa only [map_smul] using! (hdq u).const_smul r
        rw [h, map_smul, map_smul, RingHom.id_apply, smul_sub] }
  have hQa : ∀ l, Q (a l t) = -q t (Da l t) := fun l => by
    have h1 := hasLineDerivAt_apply_family (φ := q) hΩ hn ht
      (fun v => hasLineDerivAt_one_iff.2 (hdq v)) (pi_mem_finiteFamilies (ha l))
      (hasWeakLineDerivAt_of_hasLineDerivAt (had l))
    have h2 : HasLineDerivAt ℝ (fun s => q s (a l s)) 0 t 1 := hasLineDerivAt_one_iff.2
      ((hasDerivAt_const t (0 : ι → ℂ)).congr_of_eventuallyEq
        (eventually_of_mem (hΩ.mem_nhds ht) fun s hs => hqa s hs l))
    have h3 := h1.unique h2
    rw [map_sub] at h3
    show deriv (fun s => q s (a l t)) t - q t (G t (a l t)) = _
    exact eq_neg_of_add_eq_zero_left (by rw [← h3]; abel)
  refine (hasLineDerivAt_one_iff.1 (hasLineDerivAt_apply_family (φ := q) hΩ hn ht
    (fun v => hasLineDerivAt_one_iff.2 (hdq v)) (pi_mem_finiteFamilies hb)
    (hasWeakLineDerivAt_of_hasLineDerivAt hbd))).congr_deriv ?_
  have hb0 : b t = q t (b t) + ∑ l, x l • a l t := by rw [hbx, sub_add_cancel]
  have e : Q (b t) = ∑ i, q t (b t) i • Q (Pi.single i 1) - ∑ l, x l • q t (Da l t) := by
    conv_lhs => rw [hb0, pi_eq_sum_univ' (q t (b t))]
    simp only [map_add, map_sum, map_smul, hQa, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  change deriv (fun s => q s (b t)) t + _ = q t d + ∑ i, q t (b t) i • Q (Pi.single i 1) - _
  rw [map_sub, add_sub_assoc, ← e]
  show _ = q t d + (deriv (fun s => q s (b t)) t - q t (G t (b t)))
  abel

/-- **The dimension of the values is locally constant** for analytic coefficients. -/
theorem eventually_finrank_valueSpace_eq (hJ : IsOpen J)
    (h : IsStableSpace ω J 1 G 𝒦) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ᶠ t in 𝓝 t₀, Module.finrank ℂ (valueSpace 𝒦 t) = Module.finrank ℂ (valueSpace 𝒦 t₀) := by
  classical
  obtain ⟨Ω, a, c, hΩ, ht₀Ω, hΩJ, ha, hc, hca, hbasis⟩ := exists_frame hJ h.contDiffOn ht₀
  choose Da hDa hDad using fun l => h.stable (a l) (ha l)
  have hK : ∀ b ∈ 𝒦, ContDiffOn ℝ ω b Ω := fun b hb => (h.contDiffOn b hb).mono hΩJ
  -- the part outside the frame
  let q : ℝ → (ι → ℂ) →ₗ[ℂ] ι → ℂ := fun t =>
    LinearMap.id - ∑ l, (LinearMap.toSpanSingleton ℂ _ (a l t)).comp ((LinearMap.proj l).comp (c t))
  have hq_apply : ∀ t v, q t v = v - ∑ l, c t v l • a l t := fun t v => by simp [q]
  have hq : ∀ v, ContDiffOn ℝ ω (fun t => q t v) Ω := fun v => by
    simp only [hq_apply]
    exact contDiffOn_const.sub (ContDiffOn.sum fun l _ =>
      (contDiffOn_pi.1 (hc v) l).smul (hK _ (ha l)))
  have hqa : ∀ t ∈ Ω, ∀ l, q t (a l t) = 0 := fun t ht l => by
    simp [hq_apply, hca t ht, Pi.single_apply]
  let I : Submodule ℂ (ℝ → ℂ) := span ℂ {f | ∃ (g : ℝ → ℂ) (b : ℝ → ι → ℂ) (j : ι),
    ContDiffOn ℝ ω g Ω ∧ b ∈ 𝒦 ∧ f = fun t => g t * q t (b t) j}
  have hI : ∀ f ∈ I, ContDiffOn ℝ ω f Ω := fun f hf => by
    induction hf using span_induction with
    | mem f hf =>
      obtain ⟨g, b, j, hg, hb, rfl⟩ := hf
      exact hg.mul (contDiffOn_pi.1 (contDiffOn_apply_family hq
        (pi_mem_finiteFamilies (hK b hb))) j)
    | zero => exact contDiffOn_const
    | add x y _ _ hx hy => exact hx.add hy
    | smul r x _ hx => exact hx.const_smul r
  have hval : ∀ f ∈ I, f t₀ = 0 := fun f hf => by
    induction hf using span_induction with
    | mem f hf =>
      obtain ⟨g, b, j, -, hb, rfl⟩ := hf
      simp [hq_apply, hbasis (b t₀) ⟨b, hb, rfl⟩]
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul r x _ hx => simp [hx]
  have hI' : ∀ {g : ℝ → ℂ}, ContDiffOn ℝ ω g Ω → ∀ {b}, b ∈ 𝒦 → ∀ j,
      (fun t => g t * q t (b t) j) ∈ I := fun hg b hb j => subset_span ⟨_, b, j, hg, hb, rfl⟩
  have hderiv : ∀ f ∈ I, ∃ f' ∈ I, ∀ t ∈ Ω, HasDerivAt f (f' t) t := fun f hf => by
    induction hf using span_induction with
    | zero => exact ⟨0, zero_mem _, fun t _ => hasDerivAt_const t 0⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', hxd⟩ := hx
      obtain ⟨y', hy', hyd⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', fun t ht => (hxd t ht).add (hyd t ht)⟩
    | smul r x _ hx =>
      obtain ⟨x', hx', hxd⟩ := hx
      exact ⟨r • x', smul_mem _ r hx', fun t ht => (hxd t ht).const_smul r⟩
    | mem f hf =>
      obtain ⟨g, b, j, hg, hb, rfl⟩ := hf
      obtain ⟨Db, hDb, hDbd⟩ := h.stable b hb
      let θ : ι → ℝ → ι → ℂ := fun i t =>
        deriv (fun s => q s (Pi.single i 1)) t - q t (G t (Pi.single i 1))
      have hθ : ∀ i, ContDiffOn ℝ ω (θ i) Ω := fun i =>
        ((hq _).deriv_of_isOpen hΩ (by simp)).sub (contDiffOn_apply_family hq
          (pi_mem_finiteFamilies ((h.connection _).mono hΩJ)))
      refine ⟨(fun t => deriv g t * q t (b t) j) + ((fun t => g t * q t (Db t) j) +
        ∑ i, (fun t => (g t * θ i t j) * q t (b t) i) -
        ∑ l, fun t => (g t * c t (b t) l) * q t (Da l t) j),
        add_mem (hI' (hg.deriv_of_isOpen hΩ (by simp)) hb j) (sub_mem (add_mem
        (hI' hg hDb j) (sum_mem fun i _ => hI' (hg.mul (contDiffOn_pi.1 (hθ i) j)) hb i))
        (sum_mem fun l _ => hI' (hg.mul (contDiffOn_pi.1
          (contDiffOn_apply_family hc (pi_mem_finiteFamilies (hK b hb))) l)) (hDa l) j)),
        fun t ht => ?_⟩
      have hd := hasDerivAt_residual (G := G) (n := ω) (by simp) hΩ hq (fun l => hK _ (ha l)) hqa
        (hK b hb) ht (hq_apply t (b t)) (hDbd t (hΩJ ht)) fun l => hDad l t (hΩJ ht)
      have hgd := ((hg.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds ht)).hasDerivAt
      refine (hgd.mul (hasDerivAt_pi.1 hd j)).congr_deriv ?_
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, θ, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_add]
      simp only [mul_comm, mul_left_comm]
      ring_nf
  have hjet : ∀ k, ∀ f ∈ I, iteratedDeriv k f t₀ = 0 := fun k => by
    induction k with
    | zero => intro f hf; simpa using hval f hf
    | succ k ih =>
      intro f hf
      obtain ⟨f', hf', hd⟩ := hderiv f hf
      rw [iteratedDeriv_succ', (show deriv f =ᶠ[𝓝 t₀] f' from eventually_of_mem
        (hΩ.mem_nhds ht₀Ω) fun t ht => (hd t ht).deriv).iteratedDeriv_eq k]
      exact ih f' hf'
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ t₀ ht₀Ω
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  have hle : valueSpace 𝒦 t ≤ span ℂ (Set.range fun l => a l t) := by
    rintro _ ⟨b, hb, rfl⟩
    have hzero : q t (b t) = 0 := funext fun j => by
      have hf : (fun s => 1 * q s (b s) j) ∈ I := hI' contDiffOn_const hb j
      have han : AnalyticOnNhd ℝ (fun s => 1 * q s (b s) j) (Metric.ball t₀ ε) :=
        fun s hs => ((hI _ hf).contDiffAt (hΩ.mem_nhds (hball hs))).analyticAt
      simpa using han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball t₀ ε).isPreconnected (Metric.mem_ball_self hε)
        (eventually_eq_zero_of_iteratedDeriv (han t₀ (Metric.mem_ball_self hε)) fun k => hjet k _ hf)
        ht
    rw [hq_apply, sub_eq_zero] at hzero
    show b t ∈ _
    rw [hzero]
    exact sum_mem fun l _ => smul_mem _ _ (subset_span ⟨l, rfl⟩)
  have hge : span ℂ (Set.range fun l => a l t) ≤ valueSpace 𝒦 t :=
    span_le.2 (range_subset_iff.2 fun l => ⟨a l, ha l, rfl⟩)
  rw [le_antisymm hle hge, finrank_span_eq_card, Fintype.card_fin]
  exact linearIndependent_of_apply_eq_single (hca t (hball ht))

/-- **The dimension of the values is constant** on an interval, for analytic coefficients. -/
theorem finrank_valueSpace_eq (hJ : IsOpen J) (hJc : IsPreconnected J)
    (h : IsStableSpace ω J 1 G 𝒦) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    Module.finrank ℂ (valueSpace 𝒦 s) = Module.finrank ℂ (valueSpace 𝒦 t) :=
  hJc.constant (f := fun x => Module.finrank ℂ (valueSpace 𝒦 x))
    (fun _ hx => (continuousAt_const.congr_of_eventuallyEq
      (eventually_finrank_valueSpace_eq hJ h hx)).continuousWithinAt) hs ht

/-- **A parallel form keeps killing the values** where their dimension is constant. -/
theorem apply_eq_zero_of_parallel (hJ : IsOpen J) (hJc : IsPreconnected J) (hn : n ≠ 0)
    (h : IsStableSpace n J 1 G 𝒦)
    (hdim : ∀ s ∈ J, ∀ t ∈ J,
      Module.finrank ℂ (valueSpace 𝒦 s) = Module.finrank ℂ (valueSpace 𝒦 t))
    {F : ℝ → (ι → ℂ) →ₗ[ℂ] ℂ}
    (hF : ∀ v, ∀ t ∈ J, HasDerivAt (fun s => F s v) (F t (G t v)) t) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (h₀ : ∀ v ∈ valueSpace 𝒦 t₀, F t₀ v = 0) :
    ∀ t ∈ J, ∀ v ∈ valueSpace 𝒦 t, F t v = 0 := by
  classical
  have hd : ∀ a ∈ 𝒦, ∃ b ∈ 𝒦, ∀ t ∈ J, HasDerivAt (fun s => F s (a s)) (F t (b t)) t :=
    fun a ha => by
    obtain ⟨b, hb, hbd⟩ := h.stable a ha
    refine ⟨b, hb, fun t ht => ?_⟩
    have hfam := pi_mem_finiteFamilies (h.contDiffOn a ha)
    have hw := hasWeakLineDerivAt_of_hasLineDerivAt (hbd t ht)
    refine (hasLineDerivAt_one_iff.1 (hasLineDerivAt_apply_family (φ := F)
      (φ' := fun v => F t (G t v)) hJ hn ht (fun v => hasLineDerivAt_one_iff.2 (hF v t ht))
      hfam hw)).congr_deriv ?_
    rw [map_sub, add_sub_cancel]
  have hcont : ∀ a ∈ 𝒦, ContinuousOn (fun s => F s (a s)) J := fun a ha t ht => by
    obtain ⟨b, -, hb⟩ := hd a ha
    exact (hb t ht).continuousAt.continuousWithinAt
  set Z : Set ℝ := {t | ∀ v ∈ valueSpace 𝒦 t, F t v = 0}
  have hopen : ∀ t ∈ J, t ∈ Z → Z ∈ 𝓝 t := fun t₁ ht₁ hz => by
    obtain ⟨Ω, a, c, hΩ, ht₁Ω, hΩJ, ha, hc, hca, -⟩ := exists_frame hJ h.contDiffOn ht₁
    choose Da hDa hDad using fun l => hd (a l) (ha l)
    have hspan : ∀ t ∈ Ω, valueSpace 𝒦 t = span ℂ (Set.range fun l => a l t) := fun t ht => by
      refine (Submodule.eq_of_le_of_finrank_le (span_le.2 (range_subset_iff.2 fun l =>
        show a l t ∈ valueSpace 𝒦 t from mem_map_of_mem (ha l))) ?_).symm
      rw [finrank_span_eq_card (linearIndependent_of_apply_eq_single (hca t ht)),
        Fintype.card_fin, hdim t (hΩJ ht) t₁ ht₁]
    have hdec : ∀ t ∈ Ω, ∀ v ∈ valueSpace 𝒦 t, ∑ l, c t v l • a l t = v := fun t ht v hv => by
      rw [hspan t ht] at hv
      obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
      simp [map_sum, hca t ht, Pi.single_apply, Finset.sum_apply]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ t₁ ht₁Ω
    let M : ℝ → (Fin _ → ℂ) →L[ℝ] Fin _ → ℂ := fun t => ((Matrix.toLin' (Matrix.of fun l k =>
      c t (Da l t) k)).restrictScalars ℝ).toContinuousLinearMap
    have hM : ContinuousOn M (Metric.ball t₁ ε) := by
      refine continuousOn_clm_apply.2 fun x => continuousOn_pi.2 fun l => ?_
      simp only [M, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul ?_ continuousOn_const
      have hfam := pi_mem_finiteFamilies ((h.contDiffOn _ (hDa l)).mono hΩJ)
      exact (continuousOn_pi.1 (contDiffOn_apply_family hc hfam).continuousOn k).mono hball
    have hzero := eqOn_linearODE (f := 0) Metric.isOpen_ball
      (by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo) hM (G := 0)
      (F := fun t l => F t (a l t)) (fun t ht => hasDerivAt_pi.2 fun l =>
        (hDad l t (hΩJ (hball ht))).congr_deriv (by
          have hv := hdec t (hball ht) (Da l t) ⟨Da l, hDa l, rfl⟩
          conv_lhs => rw [← hv]
          simp [M, Matrix.mulVec, dotProduct, map_sum]))
      (fun t _ => by simp) (Metric.mem_ball_self hε)
      (funext fun l => hz _ ⟨a l, ha l, rfl⟩)
    filter_upwards [Metric.ball_mem_nhds t₁ hε] with t ht v hv
    rw [← hdec t (hball ht) v hv, map_sum]
    exact Finset.sum_eq_zero fun l _ => by
      rw [map_smul]
      exact smul_eq_zero_of_right _ (congrFun (hzero ht) l)
  refine fun t ht => interior_subset <| hJc.subset_of_closure_inter_subset (u := interior Z)
    isOpen_interior ⟨t₀, ht₀, mem_interior_iff_mem_nhds.2 (hopen t₀ ht₀ h₀)⟩
    (fun s hs => mem_interior_iff_mem_nhds.2 (hopen s hs.2 fun v hv => ?_)) ht
  obtain ⟨a, ha, rfl⟩ := hv
  by_contra hne
  obtain ⟨x, ⟨hxne, hxJ⟩, hxZ⟩ := mem_closure_iff_nhds.1 hs.1 _
    ((((hcont a ha).continuousAt (hJ.mem_nhds hs.2)).eventually_ne hne).and (hJ.mem_nhds hs.2))
  exact hxne (interior_subset hxZ _ ⟨a, ha, rfl⟩)

end FarTopology.ConformalBlocks

end
