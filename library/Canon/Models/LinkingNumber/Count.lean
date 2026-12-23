import Canon.Models.LinkingNumber.Header
import Mathlib.Topology.UniformSpace.Uniformizable

noncomputable section
open Set Topology
open scoped unitInterval
namespace Linking

namespace Ray
open Complex ComplexConjugate

/-- The Euclidean norm. -/
def nr (p : E) : ℝ := √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)
/-- The `x`-coordinate of `p / ‖p‖` (`0` at `p = 0`). -/
def ua (p : E) : ℝ := p.1 / nr p
/-- The `y`-coordinate of `p / ‖p‖` (`0` at `p = 0`). -/
def ub (p : E) : ℝ := p.2.1 / nr p
/-- The `z`-coordinate of `p / ‖p‖` (`0` at `p = 0`). -/
def uc (p : E) : ℝ := p.2.2 / nr p

/-- Spinors, `ℂ²`. -/
abbrev V := ℂ × ℂ
/-- Complex-linear operators on spinors. -/
abbrev Op := V →L[ℂ] V
/-- The operator `(v₁, v₂) ↦ (v₂, v₁)`. -/
def sa : Op := (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)
/-- The operator `(v₁, v₂) ↦ (-v₁, v₂)`. -/
def sb : Op := (-ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
/-- The operator `(v₁, v₂) ↦ (-i v₂, i v₁)`. -/
def sc : Op :=
  ((-Complex.I) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod (Complex.I • ContinuousLinearMap.fst ℂ ℂ ℂ)

/-- The rank-one projector `½(1 + u·σ)`. -/
def Pm (p : E) : Op := (1 / 2 : ℂ) • (1 + (ua p : ℂ) • sa + (ub p : ℂ) • sb + (uc p : ℂ) • sc)

lemma Pm_apply (p : E) (v : V) : Pm p v =
    ((1 / 2) * (v.1 + ua p * v.2 - ub p * v.1 - Complex.I * uc p * v.2),
     (1 / 2) * (v.2 + ua p * v.1 + ub p * v.2 + Complex.I * uc p * v.1)) := by
  ext <;> simp [Pm, sa, sb, sc] <;> ring

lemma sq_pos' {p : E} (hp : p ≠ 0) : 0 < p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
  by_contra h
  push Not at h
  apply hp
  have h1 : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  have h2 : p.2.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  have h3 : p.2.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1)
    (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h2) (pow_eq_zero_iff two_ne_zero |>.1 h3))

lemma nr_pos {p : E} (hp : p ≠ 0) : 0 < nr p := Real.sqrt_pos.2 (sq_pos' hp)

lemma nr_sq (p : E) : nr p ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma unit {p : E} (hp : p ≠ 0) : (ua p : ℂ) ^ 2 + (ub p : ℂ) ^ 2 + (uc p : ℂ) ^ 2 = 1 := by
  have h := nr_pos hp
  have h2 := nr_sq p
  have : ua p ^ 2 + ub p ^ 2 + uc p ^ 2 = 1 := by
    simp only [ua, ub, uc, div_pow]
    field_simp
    linarith
  exact_mod_cast this

lemma Pm_idem {p : E} (hp : p ≠ 0) (v : V) : Pm p (Pm p v) = Pm p v := by
  have hu := unit hp
  simp only [Pm_apply]
  ext
  · linear_combination (1 / 4 * v.1) * hu - (1 / 4 * v.1 * (uc p : ℂ) ^ 2) * I_sq
  · linear_combination (1 / 4 * v.2) * hu - (1 / 4 * v.2 * (uc p : ℂ) ^ 2) * I_sq

lemma Pm_det {p : E} {v v' : V} (h : Pm p v = v) (h' : Pm p v' = v') :
    v.1 * v'.2 = v.2 * v'.1 := by
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  have e1' := congrArg Prod.fst h'
  have e2' := congrArg Prod.snd h'
  simp only [Pm_apply] at e1 e2 e1' e2'
  linear_combination (-v'.2) * e1 + v.2 * e1' - v.1 * e2' + v'.1 * e2

/-- The hermitian pairing. -/
def ip (v w : V) : ℂ := v.1 * conj w.1 + v.2 * conj w.2

lemma ip_self (v : V) : ip v v = ((‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 : ℝ) : ℂ) := by
  simp only [ip, mul_conj, normSq_eq_norm_sq]
  push_cast; ring

lemma ip_self_ne {v : V} (hv : v ≠ 0) : ip v v ≠ 0 := by
  rw [ip_self]
  have : 0 < ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
    by_contra h
    push Not at h
    apply hv
    have h1 : ‖v.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖]
    have h2 : ‖v.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖]
    simp at h1 h2
    exact Prod.ext h1 h2
  exact_mod_cast this.ne'

lemma ip_ne {v w : V} (hw : w ≠ 0) (hv : v ≠ 0) (hD : v.1 * w.2 = v.2 * w.1) :
    ip v w ≠ 0 := by
  intro h
  have hw' := ip_self_ne hw
  apply hv
  unfold ip at h hw'
  have a1 : v.1 * (w.1 * conj w.1 + w.2 * conj w.2) = 0 := by
    linear_combination w.1 * h + conj w.2 * hD
  have a2 : v.2 * (w.1 * conj w.1 + w.2 * conj w.2) = 0 := by
    linear_combination w.2 * h - conj w.1 * hD
  exact Prod.ext (by simpa [hw'] using a1) (by simpa [hw'] using a2)

lemma same_line {v w : V} (hw : w ≠ 0) (hD : v.1 * w.2 = v.2 * w.1) :
    v = (ip v w / ip w w) • w := by
  have hw' := ip_self_ne hw
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    field_simp
    unfold ip
    linear_combination (conj w.2) * hD
  · simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    unfold ip
    linear_combination (-conj w.1) * hD

lemma ip_smul (a : ℂ) (v w : V) : ip (a • v) w = a * ip v w := by
  simp only [ip, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma continuous_ip {X : Type*} [TopologicalSpace X] {f g : X → V} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => ip (f x) (g x) := by
  unfold ip
  have := Complex.continuous_conj
  fun_prop

/-- A contraction of `K` onto the point `x0` fixing `x0`. -/
structure Contr (K : Type) [TopologicalSpace K] where
  x0 : K
  h : C(I × K, K)
  h0 : ∀ x, h (0, x) = x0
  h1 : ∀ x, h (1, x) = x
  hx : ∀ t, h (t, x0) = x0

/-- The contraction of the interval onto `0`. -/
def cI : Contr I where
  x0 := 0
  h := ⟨fun p => p.1 * p.2, by fun_prop⟩
  h0 x := zero_mul x
  h1 x := one_mul x
  hx t := mul_zero t

/-- The product of two contractions. -/
def cP {K L : Type} [TopologicalSpace K] [TopologicalSpace L] (a : Contr K) (b : Contr L) :
    Contr (K × L) where
  x0 := (a.x0, b.x0)
  h := ⟨fun p => (a.h (p.1, p.2.1), b.h (p.1, p.2.2)), by fun_prop⟩
  h0 x := by simp [a.h0, b.h0]
  h1 x := by simp [a.h1, b.h1]
  hx t := by simp [a.hx, b.hx]

/-- The subdivision points `k / N`. -/
def tk (N k : ℕ) : I := Set.projIcc 0 1 zero_le_one (k / N)

lemma tk_zero (N : ℕ) : tk N 0 = 0 := Subtype.ext (by simp [tk, Set.projIcc])

lemma tk_N {N : ℕ} (hN : 0 < N) : tk N N = 1 := by
  have : (N : ℝ) / N = 1 := div_self (by exact_mod_cast hN.ne')
  exact Subtype.ext (by simp [tk, Set.projIcc, this])

lemma steps {K M : Type} [PseudoMetricSpace K] [CompactSpace K] [PseudoMetricSpace M]
    (f : C(I × K, M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ x (k : ℕ), dist (f (tk N k, x)) (f (tk N (k + 1), x)) < ε := by
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  refine ⟨N, by exact_mod_cast hN0, fun x k => H ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
  have e : ((k + 1 : ℕ) : ℝ) / N - k / N = 1 / N := by push_cast; field_simp; ring
  show |(tk N k : ℝ) - tk N (k + 1)| < δ
  calc _ ≤ |(k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N| := Set.abs_projIcc_sub_projIcc zero_le_one
    _ = 1 / N := by rw [abs_sub_comm, e, abs_of_pos (by positivity)]
    _ < δ := by
      rw [div_lt_iff₀ hN0]
      have := (div_lt_iff₀ hδ).1 hN
      linarith

/-- Successive projections. -/
def wseq {K : Type} [TopologicalSpace K] (f : C(I × K, Op)) (N : ℕ) (v0 : V) : ℕ → C(K, V)
  | 0 => ContinuousMap.const K v0
  | k + 1 => ⟨fun x => f (tk N (k + 1), x) (wseq f N v0 k x),
      (f.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
        (wseq f N v0 k).continuous⟩

/-- A continuous family of idempotents over a compact contractible space has a
nowhere-zero invariant section with a given value at the base point. -/
theorem lift {K : Type} [MetricSpace K] [CompactSpace K] (C : Contr K) (Q : C(K, Op))
    (hQ : ∀ x v, Q x (Q x v) = Q x v) (v0 : V) (hv0 : Q C.x0 v0 = v0) (hv : v0 ≠ 0) :
    ∃ w : C(K, V), (∀ x, Q x (w x) = w x ∧ w x ≠ 0) ∧ w C.x0 = v0 := by
  let f : C(I × K, Op) := Q.comp C.h
  have hf : ∀ t x, f (t, x) = Q (C.h (t, x)) := fun _ _ => rfl
  obtain ⟨N, hN, H⟩ := steps f one_pos
  have inv : ∀ k x, f (tk N k, x) (wseq f N v0 k x) = wseq f N v0 k x ∧
      wseq f N v0 k x ≠ 0 := by
    intro k
    induction k with
    | zero => intro x; simp [wseq, tk_zero, hf, C.h0, hv0, hv]
    | succ k ih =>
      intro x
      obtain ⟨h1, h2⟩ := ih x
      refine ⟨by simp only [wseq, ContinuousMap.coe_mk, hf, hQ], ?_⟩
      simp only [wseq, ContinuousMap.coe_mk]
      intro h0
      set v := wseq f N v0 k x
      set A := f (tk N k, x)
      set B := f (tk N (k + 1), x)
      have hd : ‖B - A‖ < 1 := by rw [← dist_eq_norm, dist_comm]; exact H x k
      have : ‖(B - A) v‖ < ‖v‖ := by
        calc ‖(B - A) v‖ ≤ ‖B - A‖ * ‖v‖ := (B - A).le_opNorm v
          _ < 1 * ‖v‖ := mul_lt_mul_of_pos_right hd (norm_pos_iff.2 h2)
          _ = ‖v‖ := one_mul _
      rw [sub_apply, h0, h1, zero_sub, norm_neg] at this
      exact lt_irrefl _ this
  have base : ∀ k, wseq f N v0 k C.x0 = v0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [wseq, ContinuousMap.coe_mk, ih, hf, C.hx, hv0]
  refine ⟨wseq f N v0 N, fun x => ?_, base N⟩
  have := inv N x
  rwa [tk_N hN, hf, C.h1] at this

/-- Successive logarithms. -/
def Lseq {K : Type} [TopologicalSpace K] (f : C(I × K, ℂ)) (N : ℕ) (z0 : ℂ)
    (hs : ∀ k x, f (tk N (k + 1), x) / f (tk N k, x) ∈ slitPlane)
    (hf : ∀ p, f p ≠ 0) : ℕ → C(K, ℂ)
  | 0 => ContinuousMap.const K z0
  | k + 1 => ⟨fun x => Lseq f N z0 hs hf k x + log (f (tk N (k + 1), x) / f (tk N k, x)),
      (Lseq f N z0 hs hf k).continuous.add <| Continuous.clog
        ((f.continuous.comp (continuous_const.prodMk continuous_id)).div
          (f.continuous.comp (continuous_const.prodMk continuous_id)) (fun _ => hf _))
        (hs k)⟩

/-- A nowhere-zero function on a compact contractible space has a continuous logarithm. -/
theorem logEx {K : Type} [MetricSpace K] [CompactSpace K] (C : Contr K) (g : C(K, ℂ))
    (hg : ∀ x, g x ≠ 0) : ∃ L : C(K, ℂ), ∀ x, exp (L x) = g x := by
  let f : C(I × K, ℂ) := g.comp C.h
  have hf : ∀ p, f p ≠ 0 := fun p => hg _
  have : Nonempty (I × K) := ⟨(0, C.x0)⟩
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_norm.comp f.continuous).continuousOn
  have hm : 0 < ‖f p‖ := norm_pos_iff.2 (hf p)
  obtain ⟨N, hN, H⟩ := steps f hm
  have hs : ∀ k x, f (tk N (k + 1), x) / f (tk N k, x) ∈ slitPlane := by
    intro k x
    have hA := hf (tk N k, x)
    have e : f (tk N (k + 1), x) / f (tk N k, x) =
        1 + (f (tk N (k + 1), x) - f (tk N k, x)) / f (tk N k, x) := by
      rw [one_add_div hA, add_sub_cancel]
    rw [e]
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_one (norm_pos_iff.2 hA), ← dist_eq_norm, dist_comm]
    exact lt_of_lt_of_le (H x k) (hp (mem_univ _))
  have inv : ∀ k x, exp (Lseq f N (log (g C.x0)) hs hf k x) = f (tk N k, x) := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [Lseq, ContinuousMap.const_apply, tk_zero]
      rw [exp_log (hg _)]
      simp [f, C.h0]
    | succ k ih =>
      intro x
      simp only [Lseq, ContinuousMap.coe_mk]
      rw [exp_add, ih, exp_log (div_ne_zero (hf _) (hf _))]
      field_simp [hf (tk N k, x)]
  refine ⟨Lseq f N (log (g C.x0)) hs hf N, fun x => ?_⟩
  rw [inv, tk_N hN]
  simp [f, C.h1]

lemma Pm_cont {K : Type} [TopologicalSpace K] (F : C(K, E)) (hF : ∀ x, F x ≠ 0) :
    Continuous fun x => Pm (F x) := by
  have hn : Continuous fun x => nr (F x) := by unfold nr; fun_prop
  have hn0 : ∀ x, nr (F x) ≠ 0 := fun x => (nr_pos (hF x)).ne'
  have h1 : Continuous fun x => ua (F x) := (continuous_fst.comp F.continuous).div hn hn0
  have h2 : Continuous fun x => ub (F x) :=
    (continuous_fst.comp (continuous_snd.comp F.continuous)).div hn hn0
  have h3 : Continuous fun x => uc (F x) :=
    (continuous_snd.comp (continuous_snd.comp F.continuous)).div hn hn0
  unfold Pm
  fun_prop

/-- The projectors `x ↦ Pm (F x)` as a continuous map. -/
def PmC {K : Type} [TopologicalSpace K] (F : C(K, E)) (hF : ∀ x, F x ≠ 0) : C(K, Op) :=
  ⟨fun x => Pm (F x), Pm_cont F hF⟩

/-- The canonical section, non-zero off the ray. -/
def sec (p : E) : V := Pm p (1, 0)

open Classical in
/-- A non-zero vector of the line over `p`. -/
def vv (p : E) : V := if p ∈ ray then (0, 1) else sec p

/-- `v` is a non-zero vector of the line over `p`. -/
def Ln (p : E) (v : V) : Prop := Pm p v = v ∧ v ≠ 0

lemma ne_of_nray {p : E} (hp : p ∉ ray) : p ≠ 0 := by
  rintro rfl; exact hp ⟨rfl, le_rfl, rfl⟩

lemma sec_ne {p : E} (hp : p ∉ ray) : sec p ≠ 0 := by
  have hn := nr_pos (ne_of_nray hp)
  intro h
  have e1 := congrArg (fun v : V => v.1.re) h
  have e2 := congrArg (fun v : V => v.2.re) h
  have e3 := congrArg (fun v : V => v.2.im) h
  simp [sec, Pm_apply] at e1 e2 e3
  apply hp
  have a1 : p.1 = 0 := by
    have : p.1 = ua p * nr p := by unfold ua; field_simp
    rw [this, e2, zero_mul]
  have a3 : p.2.2 = 0 := by
    have : p.2.2 = uc p * nr p := by unfold uc; field_simp
    rw [this, e3, zero_mul]
  have a2 : p.2.1 = nr p := by
    have : p.2.1 = ub p * nr p := by unfold ub; field_simp
    rw [this]
    have : ub p = 1 := by linarith
    rw [this, one_mul]
  exact ⟨a1, by rw [a2]; exact hn.le, a3⟩

lemma sec_ln {p : E} (hp : p ∉ ray) : Ln p (sec p) := ⟨Pm_idem (ne_of_nray hp) _, sec_ne hp⟩

lemma vv_ln {p : E} (h0 : p ≠ 0) : Ln p (vv p) := by
  by_cases hp : p ∈ ray
  · simp only [vv, hp, if_true]
    obtain ⟨a1, a2, a3⟩ := hp
    have hn : nr p = p.2.1 := by
      unfold nr; rw [a1, a3]; simp [Real.sqrt_sq a2]
    have hpos : 0 < p.2.1 := by
      have := nr_pos h0; linarith
    refine ⟨?_, by simp⟩
    have hb : ub p = 1 := by unfold ub; rw [hn]; exact div_self hpos.ne'
    have ha : ua p = 0 := by unfold ua; rw [a1, zero_div]
    have hc : uc p = 0 := by unfold uc; rw [a3, zero_div]
    rw [Pm_apply, ha, hb, hc]
    ext <;> simp <;> norm_num
  · simp only [vv, hp, if_false]
    exact sec_ln hp

/-- Admissible lifts of a path with prescribed ends. -/
def Spec (γ : C(I, E)) (l : C(I, V)) : Prop :=
  (∀ t, Ln (γ t) (l t)) ∧ l 0 = vv (γ 0) ∧ l 1 = vv (γ 1) ∧
    ((∀ t, γ t ∉ ray) → ∀ t, l t = sec (γ t)) ∧ ((∀ t, γ t = γ 0) → ∀ t, l t = vv (γ 0))

open Classical in
/-- The chosen lift of a path. -/
def ell (γ : C(I, E)) : C(I, V) := if h : ∃ l, Spec γ l then h.choose else 0

lemma exists_spec (γ : C(I, E)) (hγ : ∀ t, γ t ≠ 0) : ∃ l, Spec γ l := by
  by_cases hA : ∀ t, γ t ∉ ray
  · refine ⟨⟨fun t => sec (γ t), (Pm_cont γ hγ).clm_apply continuous_const⟩,
      fun t => sec_ln (hA t), ?_, ?_, fun _ t => rfl, fun h t => ?_⟩
    · simp [vv, hA 0]; rfl
    · simp [vv, hA 1]; rfl
    · simp [vv, hA 0]; show sec (γ t) = sec (γ 0); rw [h t]
  by_cases hB : ∀ t, γ t = γ 0
  · refine ⟨ContinuousMap.const I (vv (γ 0)), fun t => ?_, rfl, ?_, fun h => absurd h hA,
      fun _ _ => rfl⟩
    · rw [hB t]; exact vv_ln (hγ 0)
    · simp [← hB 1]
  obtain ⟨w, hw, hw0⟩ := lift cI (PmC γ hγ) (fun x v => Pm_idem (hγ x) v) (vv (γ 0))
    (vv_ln (hγ 0)).1 (vv_ln (hγ 0)).2
  have h1 := vv_ln (hγ 1)
  set μ := ip (w 1) (vv (γ 1)) / ip (vv (γ 1)) (vv (γ 1))
  have hw1 : w 1 = μ • vv (γ 1) := same_line h1.2 (Pm_det (hw 1).1 h1.1)
  have hμ : μ ≠ 0 := by
    intro h; rw [h, zero_smul] at hw1; exact (hw 1).2 hw1
  refine ⟨⟨fun t => exp (-((t : ℝ) : ℂ) * log μ) • w t, by fun_prop⟩, fun t => ⟨?_, ?_⟩,
    ?_, ?_, fun h => absurd h hA, fun h => absurd h hB⟩
  · simp only [ContinuousMap.coe_mk, map_smul]
    rw [show Pm (γ t) (w t) = w t from (hw t).1]
  · exact smul_ne_zero (exp_ne_zero _) (hw t).2
  · simp only [ContinuousMap.coe_mk]
    rw [show w 0 = vv (γ 0) from hw0]; simp
  · simp only [ContinuousMap.coe_mk, hw1, smul_smul]
    simp [exp_neg, exp_log hμ, hμ]

lemma ell_spec (γ : C(I, E)) (hγ : ∀ t, γ t ≠ 0) : Spec γ (ell γ) := by
  have h := exists_spec γ hγ
  simp only [ell, h, dif_pos]
  exact h.choose_spec

lemma log_diff (f : C(I, ℂ)) (hf : ∀ t, exp (f t) = 1) : f 1 = f 0 := by
  have hint : ∀ t, ∃ n : ℤ, f t - f 0 = n * (2 * Real.pi * Complex.I) := fun t =>
    exp_eq_one_iff.1 (by rw [exp_sub, hf, hf, div_one])
  let g : I → ℝ := fun t => (f t - f 0).im / (2 * Real.pi)
  have hg : Continuous g := by fun_prop
  have hgi : ∀ t, ∃ n : ℤ, g t = n := by
    intro t
    obtain ⟨n, hn⟩ := hint t
    refine ⟨n, ?_⟩
    simp only [g, hn]
    simp
  have half : ∀ n : ℤ, (n : ℝ) ≠ 1 / 2 ∧ (n : ℝ) ≠ -1 / 2 := by
    intro n
    constructor
    · intro h
      have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
      omega
    · intro h
      have : (2 * n : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = -1)
      omega
  have g0 : g 0 = 0 := by simp [g]
  obtain ⟨m, hm⟩ := hgi 1
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hg
        (show (-1 / 2 : ℝ) ∈ Icc (g 1) (g 0) from ⟨by rw [hm]; linarith, by rw [g0]; norm_num⟩)
      obtain ⟨n, hn⟩ := hgi t
      exact (half n).2 (hn ▸ ht)
    · have hle : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hg
        (show (1 / 2 : ℝ) ∈ Icc (g 0) (g 1) from ⟨by rw [g0]; norm_num, by rw [hm]; linarith⟩)
      obtain ⟨n, hn⟩ := hgi t
      exact (half n).1 (hn ▸ ht)
  obtain ⟨n, hn⟩ := hint 1
  have : n = 0 := by
    have h2 : g 1 = n := by simp only [g, hn]; simp
    rw [hm, hm0] at h2
    exact_mod_cast h2.symm
  rw [this] at hn
  simpa [sub_eq_zero] using hn

open Classical in
/-- The increment of a continuous logarithm. -/
def inc (r : C(I, ℂ)) : ℂ :=
  if h : ∃ L : C(I, ℂ), ∀ t, exp (L t) = r t then h.choose 1 - h.choose 0 else 0

lemma inc_eq (r L : C(I, ℂ)) (hL : ∀ t, exp (L t) = r t) : inc r = L 1 - L 0 := by
  have h : ∃ L : C(I, ℂ), ∀ t, exp (L t) = r t := ⟨L, hL⟩
  simp only [inc, h, dif_pos]
  have := log_diff (h.choose - L) (fun t => by
    simp only [ContinuousMap.sub_apply, exp_sub, h.choose_spec, hL]
    exact div_self (by rw [← hL]; exact exp_ne_zero _))
  simp only [ContinuousMap.sub_apply] at this
  linear_combination this

lemma inc_exp (r : C(I, ℂ)) (hr : ∀ t, r t ≠ 0) : exp (inc r) = r 1 / r 0 := by
  obtain ⟨L, hL⟩ := logEx cI r hr
  rw [inc_eq r L hL, exp_sub, hL, hL]

lemma inc_const (r : C(I, ℂ)) (hr : ∀ t, r t = r 0) (h0 : r 0 ≠ 0) : inc r = 0 := by
  rw [inc_eq r (ContinuousMap.const I (log (r 0))) (fun t => by simp [exp_log h0, hr t])]
  simp

lemma inc_real (r : C(I, ℂ)) (f : I → ℝ) (hf : Continuous f) (hpos : ∀ t, 0 < f t)
    (hr : ∀ t, r t = f t) : (inc r).im = 0 := by
  rw [inc_eq r ⟨fun t => (Real.log (f t) : ℂ), by fun_prop (disch := exact fun t => (hpos t).ne')⟩
    (fun t => by simp [← ofReal_exp, Real.exp_log (hpos t), hr t])]
  simp

lemma inc_mul (r g : C(I, ℂ)) (hr : ∀ t, r t ≠ 0) (r' : C(I, ℂ))
    (h : ∀ t, r' t = exp (g t) * r t) : inc r' = g 1 - g 0 + inc r := by
  obtain ⟨L, hL⟩ := logEx cI r hr
  rw [inc_eq r L hL, inc_eq r' (g + L) (fun t => by simp [exp_add, hL, h])]
  simp; ring

/-- The ratio of a lift along a path to the chosen lift. -/
def rat (γ : C(I, E)) (w : C(I, V)) : C(I, ℂ) :=
  ⟨fun t => ip (w t) (ell γ t), continuous_ip w.continuous (ell γ).continuous⟩

lemma rat_ne (γ : C(I, E)) (hγ : ∀ t, γ t ≠ 0) (w : C(I, V)) (hw : ∀ t, Ln (γ t) (w t))
    (t : I) : rat γ w t ≠ 0 :=
  ip_ne ((ell_spec γ hγ).1 t).2 (hw t).2 (Pm_det (hw t).1 ((ell_spec γ hγ).1 t).1)

attribute [local irreducible] Pm ell inc vv ip

/-- The bottom side `s ↦ (s, 0)` of the square. -/
def jb : C(I, I × I) := ⟨fun s => (s, 0), by fun_prop⟩
/-- The right side `t ↦ (1, t)` of the square. -/
def jr : C(I, I × I) := ⟨fun t => (1, t), by fun_prop⟩
/-- The top side `s ↦ (s, 1)` of the square. -/
def jt : C(I, I × I) := ⟨fun s => (s, 1), by fun_prop⟩
/-- The left side `t ↦ (0, t)` of the square. -/
def jl : C(I, I × I) := ⟨fun t => (0, t), by fun_prop⟩

/-- The side term of a square. -/
def R {K : Type} [TopologicalSpace K] (F : C(K, E)) (W : C(K, V)) (j : C(I, K)) : ℂ :=
  inc (rat (F.comp j) (W.comp j))

/-- `2πi` times the count, computed from a lift `W`. -/
def Ds (F : C(I × I, E)) (W : C(I × I, V)) : ℂ := R F W jl + R F W jt - R F W jb - R F W jr

/-- `W` is a lift of `F`: each `W x` is a non-zero vector of the line over `F x`. -/
def Lift {K : Type} [TopologicalSpace K] (F : C(K, E)) (W : C(K, V)) : Prop :=
  ∀ x, Ln (F x) (W x)

open Classical in
/-- The count of a square. -/
def cnt (F : C(I × I, E)) : ℤ :=
  if h : ∃ W, Lift F W then round ((Ds F h.choose / (2 * Real.pi * Complex.I)).re) else 0

lemma lift_ex {K : Type} [MetricSpace K] [CompactSpace K] (C : Contr K) (F : C(K, E))
    (hF : ∀ x, F x ≠ 0) : ∃ W, Lift F W := by
  obtain ⟨w, hw, -⟩ := lift C (PmC F hF) (fun x v => Pm_idem (hF x) v) (vv (F C.x0))
    (vv_ln (hF _)).1 (vv_ln (hF _)).2
  exact ⟨w, fun x => hw x⟩

lemma rat_ends (γ : C(I, E)) (hγ : ∀ t, γ t ≠ 0) (w : C(I, V)) :
    rat γ w 0 = ip (w 0) (vv (γ 0)) ∧ rat γ w 1 = ip (w 1) (vv (γ 1)) := by
  have h := ell_spec γ hγ
  exact ⟨by simp only [rat, ContinuousMap.coe_mk, h.2.1], by
    simp only [rat, ContinuousMap.coe_mk, h.2.2.1]⟩

lemma R_exp {K : Type} [TopologicalSpace K] (F : C(K, E)) (hF : ∀ x, F x ≠ 0) (W : C(K, V))
    (hW : Lift F W) (j : C(I, K)) :
    exp (R F W j) = ip (W (j 1)) (vv (F (j 1))) / ip (W (j 0)) (vv (F (j 0))) := by
  have hγ : ∀ t, (F.comp j) t ≠ 0 := fun t => hF (j t)
  rw [R, inc_exp _ (rat_ne _ hγ (W.comp j) (fun t => hW (j t))),
    (rat_ends _ hγ _).1, (rat_ends _ hγ _).2]
  rfl

lemma corner_ne {K : Type} [TopologicalSpace K] (F : C(K, E)) (hF : ∀ x, F x ≠ 0) (W : C(K, V))
    (hW : Lift F W) (x : K) : ip (W x) (vv (F x)) ≠ 0 :=
  ip_ne (vv_ln (hF x)).2 (hW x).2 (Pm_det (hW x).1 (vv_ln (hF x)).1)

lemma Ds_int (F : C(I × I, E)) (hF : ∀ x, F x ≠ 0) (W : C(I × I, V)) (hW : Lift F W) :
    ∃ n : ℤ, Ds F W = n * (2 * Real.pi * Complex.I) := by
  apply exp_eq_one_iff.1
  simp only [Ds, exp_sub, exp_add, R_exp F hF W hW]
  have h00 := corner_ne F hF W hW (0, 0)
  have h01 := corner_ne F hF W hW (0, 1)
  have h10 := corner_ne F hF W hW (1, 0)
  have h11 := corner_ne F hF W hW (1, 1)
  simp only [jl, jt, jb, jr, ContinuousMap.coe_mk]
  field_simp

lemma Ds_indep (F : C(I × I, E)) (W W' : C(I × I, V)) (hF : ∀ x, F x ≠ 0) (hW : Lift F W)
    (hW' : Lift F W') : Ds F W' = Ds F W := by
  let lam : C(I × I, ℂ) := ⟨fun x => ip (W' x) (W x) / ip (W x) (W x),
    (continuous_ip W'.continuous W.continuous).div (continuous_ip W.continuous W.continuous)
      (fun x => ip_self_ne (hW x).2)⟩
  have hlam : ∀ x, lam x ≠ 0 := fun x =>
    div_ne_zero (ip_ne (hW x).2 (hW' x).2 (Pm_det (hW' x).1 (hW x).1)) (ip_self_ne (hW x).2)
  have hW'W : ∀ x, W' x = lam x • W x := fun x => same_line (hW x).2 (Pm_det (hW' x).1 (hW x).1)
  obtain ⟨L, hL⟩ := logEx (cP cI cI) lam hlam
  have side : ∀ j : C(I, I × I), R F W' j = L (j 1) - L (j 0) + R F W j := by
    intro j
    refine inc_mul _ (L.comp j) (rat_ne _ (fun t => hF (j t)) (W.comp j) (fun t => hW (j t)))
      _ (fun t => by
        simp only [rat, ContinuousMap.coe_mk, ContinuousMap.comp_apply, hW'W, ip_smul, hL])
  simp only [Ds, side]
  simp only [jl, jt, jb, jr, ContinuousMap.coe_mk]
  ring

lemma cnt_spec (F : C(I × I, E)) (hF : ∀ x, F x ≠ 0) (W : C(I × I, V)) (hW : Lift F W) :
    (cnt F : ℂ) * (2 * Real.pi * Complex.I) = Ds F W := by
  have h : ∃ W, Lift F W := ⟨W, hW⟩
  obtain ⟨n, hn⟩ := Ds_int F hF W hW
  have hpi : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have : cnt F = n := by
    simp only [cnt, h, dif_pos]
    rw [Ds_indep F W h.choose hF hW h.choose_spec, hn, mul_div_cancel_right₀ _ hpi]
    simp
  rw [this, hn]

lemma cnt_eq (F : C(I × I, E)) (hF : ∀ x, F x ≠ 0) (W : C(I × I, V)) (hW : Lift F W) (n : ℤ)
    (h : Ds F W = n * (2 * Real.pi * Complex.I)) : cnt F = n := by
  have hpi : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have := cnt_spec F hF W hW
  rw [h] at this
  exact_mod_cast mul_right_cancel₀ hpi this

lemma nsq_pos {v : V} (hv : v ≠ 0) : 0 < ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
  by_contra h
  push Not at h
  apply hv
  have h1 : ‖v.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖]
  have h2 : ‖v.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖]
  simp at h1 h2
  exact Prod.ext h1 h2

lemma R_sec {K : Type} [TopologicalSpace K] (F : C(K, E)) (hF : ∀ x, F x ∉ ray) (W : C(K, V))
    (hW : ∀ x, W x = sec (F x)) (j : C(I, K)) : (R F W j).im = 0 := by
  have hγ : ∀ t, (F.comp j) t ≠ 0 := fun t => ne_of_nray (hF (j t))
  have hs : Continuous fun t => sec ((F.comp j) t) := (Pm_cont _ hγ).clm_apply continuous_const
  apply inc_real _ (fun t => ‖(sec ((F.comp j) t)).1‖ ^ 2 + ‖(sec ((F.comp j) t)).2‖ ^ 2)
    (((continuous_norm.comp (continuous_fst.comp hs)).pow 2).add
      ((continuous_norm.comp (continuous_snd.comp hs)).pow 2)) (fun t => nsq_pos (sec_ne (hF _)))
  intro t
  have := (ell_spec _ hγ).2.2.2.1 (fun t => hF (j t)) t
  simp only [rat, ContinuousMap.coe_mk, this, ContinuousMap.comp_apply, hW, ip_self]

lemma R_const {K : Type} [TopologicalSpace K] (F : C(K, E)) (hF : ∀ x, F x ≠ 0) (W : C(K, V))
    (hW : Lift F W) (j : C(I, K)) (hc : ∀ t, F (j t) = F (j 0)) (hw : ∀ t, W (j t) = W (j 0)) :
    R F W j = 0 := by
  have hγ : ∀ t, (F.comp j) t ≠ 0 := fun t => hF (j t)
  apply inc_const _ (fun t => ?_) (rat_ne _ hγ (W.comp j) (fun t => hW (j t)) 0)
  have h := (ell_spec _ hγ).2.2.2.2 hc
  simp only [rat, ContinuousMap.coe_mk, ContinuousMap.comp_apply, h, hw t]

lemma van (F : C(I × I, E)) (hF : ∀ p, F p ∉ ray) : cnt F = 0 := by
  have hF0 : ∀ x, F x ≠ 0 := fun x => ne_of_nray (hF x)
  let W : C(I × I, V) := ⟨fun x => sec (F x), (Pm_cont F hF0).clm_apply continuous_const⟩
  have hW : Lift F W := fun x => sec_ln (hF x)
  obtain ⟨n, hn⟩ := Ds_int F hF0 W hW
  have him : (Ds F W).im = 0 := by
    simp only [Ds, sub_im, add_im, R_sec F hF W (fun _ => rfl)]; ring
  rw [hn] at him
  simp [Real.pi_ne_zero] at him
  rw [cnt_eq F hF0 W hW n hn]
  exact_mod_cast him

lemma deg1 (γ : C(I, E)) (hγ : ∀ t, γ t ≠ 0) : cnt (γ.comp ContinuousMap.fst) = 0 := by
  have hF : ∀ x : I × I, (γ.comp ContinuousMap.fst) x ≠ 0 := fun x => hγ x.1
  have hW : Lift (γ.comp ContinuousMap.fst)
      ((ell γ).comp (ContinuousMap.fst : C(I × I, I))) := fun x => (ell_spec γ hγ).1 x.1
  refine cnt_eq _ hF _ hW 0 ?_
  have hbt : R (γ.comp ContinuousMap.fst) ((ell γ).comp ContinuousMap.fst) jt =
      R (γ.comp ContinuousMap.fst) ((ell γ).comp ContinuousMap.fst) jb := rfl
  simp only [Ds, hbt,
    R_const _ hF _ hW jl (fun _ => rfl) (fun _ => rfl),
    R_const _ hF _ hW jr (fun _ => rfl) (fun _ => rfl)]
  simp

lemma deg2 (γ : C(I, E)) (hγ : ∀ t, γ t ≠ 0) : cnt (γ.comp ContinuousMap.snd) = 0 := by
  have hF : ∀ x : I × I, (γ.comp ContinuousMap.snd) x ≠ 0 := fun x => hγ x.2
  have hW : Lift (γ.comp ContinuousMap.snd)
      ((ell γ).comp (ContinuousMap.snd : C(I × I, I))) := fun x => (ell_spec γ hγ).1 x.2
  refine cnt_eq _ hF _ hW 0 ?_
  have hlr : R (γ.comp ContinuousMap.snd) ((ell γ).comp ContinuousMap.snd) jr =
      R (γ.comp ContinuousMap.snd) ((ell γ).comp ContinuousMap.snd) jl := rfl
  simp only [Ds, hlr,
    R_const _ hF _ hW jt (fun _ => rfl) (fun _ => rfl),
    R_const _ hF _ hW jb (fun _ => rfl) (fun _ => rfl)]
  simp

lemma swap (F : C(I × I, E)) (hF : ∀ p, F p ≠ 0) :
    cnt (F.comp ContinuousMap.prodSwap) = -cnt F := by
  obtain ⟨W, hW⟩ := lift_ex (cP cI cI) F hF
  have hF' : ∀ x, (F.comp ContinuousMap.prodSwap) x ≠ 0 := fun x => hF x.swap
  have hW' : Lift (F.comp ContinuousMap.prodSwap) (W.comp ContinuousMap.prodSwap) :=
    fun x => hW x.swap
  refine cnt_eq _ hF' _ hW' (-cnt F) ?_
  have e : Ds (F.comp ContinuousMap.prodSwap) (W.comp ContinuousMap.prodSwap) = -Ds F W := by
    show R F W jb + R F W jr - R F W jl - R F W jt = _
    simp only [Ds]; ring
  rw [e, ← cnt_spec F hF W hW]
  push_cast; ring

/-- The edge `t ↦ (t, b, c)` of the cube. -/
def ex (b c : I) : C(I, I × I × I) := ⟨fun t => (t, b, c), by fun_prop⟩
/-- The edge `t ↦ (a, t, c)` of the cube. -/
def ey (a c : I) : C(I, I × I × I) := ⟨fun t => (a, t, c), by fun_prop⟩
/-- The edge `t ↦ (a, b, t)` of the cube. -/
def ez (a b : I) : C(I, I × I × I) := ⟨fun t => (a, b, t), by fun_prop⟩
/-- The inclusion `p ↦ (e, p.1, p.2)` of a face of the cube. -/
def fm0 (e : I) : C(I × I, I × I × I) := ⟨fun p => (e, p.1, p.2), by fun_prop⟩
/-- The inclusion `p ↦ (p.1, e, p.2)` of a face of the cube. -/
def fm1 (e : I) : C(I × I, I × I × I) := ⟨fun p => (p.1, e, p.2), by fun_prop⟩
/-- The inclusion `p ↦ (p.1, p.2, e)` of a face of the cube. -/
def fm2 (e : I) : C(I × I, I × I × I) := ⟨fun p => (p.1, p.2, e), by fun_prop⟩

lemma cube (H : C(I × I × I, E)) (hH : ∀ p, H p ≠ 0) :
    cnt (face H 0 1) - cnt (face H 0 0) - (cnt (face H 1 1) - cnt (face H 1 0)) +
      (cnt (face H 2 1) - cnt (face H 2 0)) = 0 := by
  obtain ⟨W, hW⟩ := lift_ex (cP cI (cP cI cI)) H hH
  have s0 : ∀ e, (cnt (face H 0 e) : ℂ) * (2 * Real.pi * Complex.I) =
      R H W (ez e 0) + R H W (ey e 1) - R H W (ey e 0) - R H W (ez e 1) := fun e =>
    cnt_spec (H.comp (fm0 e)) (fun x => hH (fm0 e x)) (W.comp (fm0 e))
      (fun x => hW (fm0 e x))
  have s1 : ∀ e, (cnt (face H 1 e) : ℂ) * (2 * Real.pi * Complex.I) =
      R H W (ez 0 e) + R H W (ex e 1) - R H W (ex e 0) - R H W (ez 1 e) := fun e =>
    cnt_spec (H.comp (fm1 e)) (fun x => hH (fm1 e x)) (W.comp (fm1 e))
      (fun x => hW (fm1 e x))
  have s2 : ∀ e, (cnt (face H 2 e) : ℂ) * (2 * Real.pi * Complex.I) =
      R H W (ey 0 e) + R H W (ex 1 e) - R H W (ex 0 e) - R H W (ey 1 e) := fun e =>
    cnt_spec (H.comp (fm2 e)) (fun x => hH (fm2 e x)) (W.comp (fm2 e))
      (fun x => hW (fm2 e x))
  have hpi : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have : ((cnt (face H 0 1) - cnt (face H 0 0) - (cnt (face H 1 1) - cnt (face H 1 0)) +
      (cnt (face H 2 1) - cnt (face H 2 0)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    push_cast
    linear_combination s0 1 - s0 0 - s1 1 + s1 0 + s2 1 - s2 0
  exact_mod_cast (mul_eq_zero.1 this).resolve_right hpi

/-- The standard square. -/
def F0 : C(I × I, E) := ⟨fun p => ((p.1 : ℝ) - 1 / 2, 1, (p.2 : ℝ) - 1 / 2), by fun_prop⟩

lemma F0_ne (x : I × I) : F0 x ≠ 0 := fun h => by
  have := congrArg (fun p : E => p.2.1) h
  simp [F0] at this

/-- An explicit lift over the standard square. -/
def W0 : C(I × I, V) := ⟨fun x => Pm (F0 x) (0, 1), (Pm_cont F0 F0_ne).clm_apply continuous_const⟩

lemma W0_lift : Lift F0 W0 := by
  intro x
  refine ⟨Pm_idem (F0_ne x) _, fun h => ?_⟩
  have e := congrArg (fun v : V => v.2.re) h
  have hub : 0 < ub (F0 x) := by
    unfold ub; exact div_pos (by simp [F0]) (nr_pos (F0_ne x))
  simp [W0, Pm_apply] at e
  linarith

/-- The complex coordinate `x - i z` of `p` across the viewing ray. -/
def zc (p : E) : ℂ := (p.1 : ℂ) - p.2.2 * Complex.I

lemma ip_std {p : E} (hp : p ≠ 0) :
    ip (Pm p (0, 1)) (sec p) = ((1 / (2 * nr p) : ℝ) : ℂ) * zc p := by
  have hn := (nr_pos hp).ne'
  simp only [sec, ip, Pm_apply, zc, ua, ub, uc]
  simp only [map_mul, map_add, map_sub, map_one, map_zero, Complex.conj_ofReal, Complex.conj_I,
    map_div₀, map_ofNat]
  push_cast
  field_simp
  ring

lemma std_side (j : C(I, I × I)) (κ : ℂ) (hκ : κ ≠ 0) (hmiss : ∀ t, F0 (j t) ∉ ray)
    (hs : ∀ t, κ⁻¹ * zc (F0 (j t)) ∈ slitPlane) :
    (R F0 W0 j).im = arg (κ⁻¹ * zc (F0 (j 1))) - arg (κ⁻¹ * zc (F0 (j 0))) := by
  have hγ : ∀ t, (F0.comp j) t ≠ 0 := fun t => F0_ne (j t)
  have hn : Continuous fun t => nr (F0 (j t)) := by unfold nr; fun_prop
  have hpos : ∀ t, 0 < 1 / (2 * nr (F0 (j t))) := fun t => by
    have := nr_pos (F0_ne (j t)); positivity
  have hρ : Continuous fun t => 1 / (2 * nr (F0 (j t))) :=
    continuous_const.div (continuous_const.mul hn) (fun t => by
      have := nr_pos (F0_ne (j t)); positivity)
  have hz : Continuous fun t => κ⁻¹ * zc (F0 (j t)) := by unfold zc; fun_prop
  let L : C(I, ℂ) := ⟨fun t => (Real.log (1 / (2 * nr (F0 (j t)))) : ℂ) + log κ +
      log (κ⁻¹ * zc (F0 (j t))),
    ((continuous_ofReal.comp (hρ.log (fun t => (hpos t).ne'))).add continuous_const).add
      (hz.clog hs)⟩
  have hL : ∀ t, exp (L t) = rat (F0.comp j) (W0.comp j) t := by
    intro t
    have h := (ell_spec _ hγ).2.2.2.1 (fun t => hmiss t) t
    simp only [rat, ContinuousMap.coe_mk, ContinuousMap.comp_apply, h, L, W0]
    rw [ip_std (F0_ne (j t)), exp_add, exp_add, ← ofReal_exp, Real.exp_log (hpos t),
      exp_log hκ, exp_log (slitPlane_ne_zero (hs t))]
    field_simp
  rw [R, inc_eq _ L hL]
  simp [L, log_im]

lemma std : cnt F0 = 1 := by
  obtain ⟨n, hn⟩ := Ds_int F0 F0_ne W0 W0_lift
  rw [cnt_eq F0 F0_ne W0 W0_lift n hn]
  set A : ℂ := 1 / 2 + 1 / 2 * Complex.I
  set B : ℂ := 1 / 2 - 1 / 2 * Complex.I
  have hl := std_side jl (-1) (by norm_num) (fun t h => by
      have := h.1; simp [F0, jl] at this) (fun t => by
      rw [mem_slitPlane_iff]; left; simp [zc, F0, jl])
  have ht := std_side jt 1 one_ne_zero (fun t h => by
      have := h.2.2; simp [F0, jt] at this; norm_num at this) (fun t => by
      rw [mem_slitPlane_iff]; right; simp [zc, F0, jt]; norm_num)
  have hb := std_side jb 1 one_ne_zero (fun t h => by
      have := h.2.2; simp [F0, jb] at this) (fun t => by
      rw [mem_slitPlane_iff]; right; simp [zc, F0, jb])
  have hr := std_side jr 1 one_ne_zero (fun t h => by
      have := h.1; simp [F0, jr] at this; norm_num at this) (fun t => by
      rw [mem_slitPlane_iff]; left; simp [zc, F0, jr]; norm_num)
  have c1 : (-1 : ℂ)⁻¹ * zc (F0 (jl 1)) = A := by
    apply Complex.ext <;> simp [zc, F0, jl, A] <;> norm_num
  have c2 : (-1 : ℂ)⁻¹ * zc (F0 (jl 0)) = B := by
    apply Complex.ext <;> simp [zc, F0, jl, B] <;> norm_num
  have c3 : (1 : ℂ)⁻¹ * zc (F0 (jt 1)) = B := by
    apply Complex.ext <;> simp [zc, F0, jt, B] <;> norm_num
  have c4 : (1 : ℂ)⁻¹ * zc (F0 (jt 0)) = -A := by
    apply Complex.ext <;> simp [zc, F0, jt, A] <;> norm_num
  have c5 : (1 : ℂ)⁻¹ * zc (F0 (jb 1)) = A := by
    apply Complex.ext <;> simp [zc, F0, jb, A] <;> norm_num
  have c6 : (1 : ℂ)⁻¹ * zc (F0 (jb 0)) = -B := by
    apply Complex.ext <;> simp [zc, F0, jb, B] <;> norm_num
  have c7 : (1 : ℂ)⁻¹ * zc (F0 (jr 1)) = B := by
    apply Complex.ext <;> simp [zc, F0, jr, B] <;> norm_num
  have c8 : (1 : ℂ)⁻¹ * zc (F0 (jr 0)) = A := by
    apply Complex.ext <;> simp [zc, F0, jr, A] <;> norm_num
  have nA : arg (-A) = arg A - Real.pi := arg_neg_eq_arg_sub_pi_of_im_pos (by simp [A])
  have nB : arg (-B) = arg B + Real.pi := arg_neg_eq_arg_add_pi_of_im_neg (by simp [B])
  have him : (Ds F0 W0).im = 2 * Real.pi := by
    simp only [Ds, sub_im, add_im]
    rw [hl, ht, hb, hr, c1, c2, c3, c4, c5, c6, c7, c8, nA, nB]
    ring
  rw [hn] at him
  simp [Real.pi_ne_zero] at him
  exact_mod_cast him

end Ray

/-- `Ray.cnt` satisfies the laws `van`, `cube`, `deg`, `swap` and `std` of a count. The mirror law
is `MirrorLaw.cnt_mirror`. -/
theorem cnt_laws : (∀ F, (∀ p, F p ∉ ray) → Ray.cnt F = 0) ∧
    (∀ H : C(I × I × I, E), (∀ p, H p ≠ 0) →
      Ray.cnt (face H 0 1) - Ray.cnt (face H 0 0) - (Ray.cnt (face H 1 1) - Ray.cnt (face H 1 0)) +
        (Ray.cnt (face H 2 1) - Ray.cnt (face H 2 0)) = 0) ∧
    (∀ γ : C(I, E), (∀ t, γ t ≠ 0) →
      Ray.cnt (γ.comp ContinuousMap.fst) = 0 ∧ Ray.cnt (γ.comp ContinuousMap.snd) = 0) ∧
    (∀ F : C(I × I, E), (∀ p, F p ≠ 0) → Ray.cnt (F.comp ContinuousMap.prodSwap) = -Ray.cnt F) ∧
    Ray.cnt ⟨fun p => ((p.1 : ℝ) - 1 / 2, 1, (p.2 : ℝ) - 1 / 2), by fun_prop⟩ = 1 :=
  ⟨Ray.van, Ray.cube, fun γ hγ => ⟨Ray.deg1 γ hγ, Ray.deg2 γ hγ⟩, Ray.swap, Ray.std⟩

end Linking
