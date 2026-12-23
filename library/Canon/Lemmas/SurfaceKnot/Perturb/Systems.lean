/-
The degeneracies of a perturbed family of projections, each a system of equations on jets.
-/
import Canon.Lemmas.SurfaceKnot.Perturb.Jets
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Degeneracies of perturbed projections

For almost every perturbation: no singular point of rank zero or with second derivative along the
kernel in the image; no singular point over two further points, or over a further singular point;
no tangency of two sheets on a third; no singular turn of the curve of triple points; no
quadruple point with three dependent sheets or passed at speed zero; no five sheets through one
point.  The degeneracies that a one-parameter family cannot avoid happen at countably many times.

The points of a degeneracy, its auxiliary vectors and the time are the unknowns; each statement is
a count of them against the equations.
-/

noncomputable section

open Set Filter Topology Module MeasureTheory
open scoped ContDiff InnerProductSpace

-- the space of jets is a product of spaces of iterated linear maps
set_option maxSynthPendingDepth 3

namespace SurfaceKnot

/-! ### Normalised vectors -/

/-- A vector of the plane with coordinate `k` equal to one. -/
def dirVec (k : Fin 2) (s : ℝ) : E2 :=
  EuclideanSpace.single k 1 + s • EuclideanSpace.single k.rev 1

theorem dirVec_ne_zero (k : Fin 2) (s : ℝ) : dirVec k s ≠ 0 := fun h => by
  have := congrArg (fun v : E2 => v k) h
  fin_cases k <;> simp [dirVec] at this

/-- Every non-zero vector of the plane is a multiple of a normalised one. -/
theorem exists_dirVec {v : E2} (hv : v ≠ 0) :
    ∃ k s, ∃ r : ℝ, r ≠ 0 ∧ v = r • dirVec k s := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (WithLp.ofLp_injective 2 (funext h))
  refine ⟨k, v k.rev / v k, v k, hk, ?_⟩
  ext i
  fin_cases k <;> fin_cases i <;> simp at hk <;> simp [dirVec] <;> field_simp

/-- A vector of the plane minus a multiple of a normalised one is on the other axis. -/
theorem sub_smul_dirVec (k : Fin 2) (s : ℝ) (z : E2) :
    z - z k • dirVec k s = (z k.rev - z k * s) • EuclideanSpace.single k.rev 1 := by
  ext i
  fin_cases k <;> fin_cases i <;> simp [dirVec]

/-- A vector of three-space with coordinate `j` equal to one. -/
def covec (j : Fin 3) (η : Fin 2 → ℝ) : E3 := toE3 (j.insertNth 1 η)

theorem covec_ne_zero (j : Fin 3) (η : Fin 2 → ℝ) : covec j η ≠ 0 := fun h => by
  have := congrArg (fun v : E3 => v j) h
  simp [covec, toE3] at this

/-- Every non-zero vector of three-space is a multiple of a normalised one. -/
theorem exists_covec {a : E3} (ha : a ≠ 0) :
    ∃ j η, ∃ r : ℝ, r ≠ 0 ∧ a = r • covec j η := by
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (WithLp.ofLp_injective 2 (funext h))
  refine ⟨j, fun l => a (j.succAbove l) / a j, a j, hj, ?_⟩
  ext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨l, rfl⟩ <;>
    simp [covec, toE3, mul_div_cancel₀ _ hj]

@[fun_prop]
theorem contDiff_covec (j : Fin 3) {n : ℕ∞} : ContDiff ℝ n (covec j) := by
  refine toE3.contDiff.comp (contDiff_pi.2 fun i => ?_)
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨l, rfl⟩
  · simpa using contDiff_const (c := (1 : ℝ))
  · simpa using contDiff_apply ℝ ℝ l

/-- Three vectors of the plane, of which the one at `i` is normalised. -/
def tripleVec (i : Fin 3) (k : Fin 2) (v : ℝ × (Fin 2 → E2)) : Fin 3 → E2 :=
  i.insertNth (dirVec k v.1) v.2

/-- Three vectors of the plane, of which the one at `i` is on the axis other than `k`. -/
def tripleAux (i : Fin 3) (k : Fin 2) (v : ℝ × (Fin 2 → E2)) : Fin 3 → E2 :=
  i.insertNth (v.1 • (EuclideanSpace.single k.rev 1 : E2)) v.2

@[fun_prop]
theorem contDiff_tripleVec (i : Fin 3) (k : Fin 2) {n : ℕ∞} : ContDiff ℝ n (tripleVec i k) := by
  refine contDiff_pi.2 fun l => ?_
  rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨m, rfl⟩
  · simp only [tripleVec, Fin.insertNth_apply_same, dirVec]
    fun_prop
  · simp only [tripleVec, Fin.insertNth_apply_succAbove]
    fun_prop

@[fun_prop]
theorem contDiff_tripleAux (i : Fin 3) (k : Fin 2) {n : ℕ∞} : ContDiff ℝ n (tripleAux i k) := by
  refine contDiff_pi.2 fun l => ?_
  rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨m, rfl⟩
  · simp only [tripleAux, Fin.insertNth_apply_same]
    fun_prop
  · simp only [tripleAux, Fin.insertNth_apply_succAbove]
    fun_prop

/-- Three vectors of the plane, two of them non-zero, are a multiple of normalised ones. -/
theorem exists_tripleVec {w : Fin 3 → E2} (hw : ∃ i j, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0) :
    ∃ i k v, ∃ r : ℝ, r ≠ 0 ∧ v.2 ≠ 0 ∧ w = r • tripleVec i k v := by
  obtain ⟨i, j, hij, hi, hj⟩ := hw
  obtain ⟨k, s, r, hr, hv⟩ := exists_dirVec hi
  refine ⟨i, k, (s, fun m => r⁻¹ • w (i.succAbove m)), r, hr, fun h => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    exact (smul_ne_zero (inv_ne_zero hr) hj) (congrFun h m)
  · funext l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨m, rfl⟩
    · simp [tripleVec, hv]
    · simp [tripleVec, smul_smul, mul_inv_cancel₀ hr]

/-- Among the normalised three vectors all but one are non-zero. -/
theorem exists_forall_tripleVec_ne_zero (i : Fin 3) (k : Fin 2) {v : ℝ × (Fin 2 → E2)}
    (hv : v.2 ≠ 0) : ∃ l₀, ∀ l, l ≠ l₀ → tripleVec i k v l ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, v.2 m ≠ 0 := Function.ne_iff.1 hv
  refine ⟨i.succAbove m.rev, fun l hl => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨q, rfl⟩
  · simpa [tripleVec] using dirVec_ne_zero k v.1
  · have hq : q = m := by
      have : q ≠ m.rev := fun h => hl (by rw [h])
      revert this
      fin_cases q <;> fin_cases m <;> simp
    simp [tripleVec, hq, hm]

/-! ### Differences -/

/-- The differences of a list of vectors from its first. -/
def diffs (n : ℕ) : (Fin (n + 1) → E3) →L[ℝ] Fin n → E3 :=
  ContinuousLinearMap.pi fun l =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => E3) l.succ -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => E3) 0

@[simp] theorem diffs_apply {n : ℕ} (a : Fin (n + 1) → E3) (l : Fin n) :
    diffs n a l = a l.succ - a 0 := rfl

theorem diffs_eq_zero {n : ℕ} {a : Fin (n + 1) → E3} (h : ∀ i j, a i = a j) : diffs n a = 0 :=
  funext fun l => by simp [h l.succ 0]

/-- The differences can be prescribed with one of the vectors zero. -/
theorem exists_diffs_eq {n : ℕ} (y : Fin n → E3) (l₀ : Fin (n + 1)) :
    ∃ a : Fin (n + 1) → E3, a l₀ = 0 ∧ diffs n a = y := by
  let b : Fin (n + 1) → E3 := Fin.cons 0 y
  exact ⟨fun l => b l - b l₀, sub_self _, funext fun l => by simp [b]⟩

/-- The values of several jets. -/
def vals (n : ℕ) : (Fin n → Jet2) →L[ℝ] Fin n → E3 :=
  ContinuousLinearMap.pi fun l => jetVal.comp (ContinuousLinearMap.proj l)

@[simp] theorem vals_apply {n : ℕ} (J : Fin n → Jet2) (l : Fin n) : vals n J l = (J l).1 := rfl

/-- A linear form equal to one at a vector of the plane and zero on the time axis. -/
def dualTo (w : E2) : ℝ × E2 →L[ℝ] ℝ :=
  (‖w‖ ^ 2)⁻¹ • (innerSL ℝ w).comp (ContinuousLinearMap.snd ℝ ℝ E2)

theorem dualTo_self {w : E2} (hw : w ≠ 0) : dualTo w (0, w) = 1 := by
  simp [dualTo, hw]

theorem dualTo_time (w : E2) : dualTo w (1, 0) = 0 := by simp [dualTo]

/-- The first derivative with given values at a vector of the plane and at the time. -/
def linJet (w : E2) (a V : E3) : ℝ × E2 →L[ℝ] E3 :=
  (dualTo w).smulRight a + (ContinuousLinearMap.fst ℝ ℝ E2).smulRight V

theorem linJet_self {w : E2} (hw : w ≠ 0) (a V : E3) : linJet w a V (0, w) = a := by
  simp [linJet, dualTo_self hw]

theorem linJet_time (w : E2) (a V : E3) : linJet w a V (1, 0) = V := by
  simp [linJet, dualTo_time]

theorem linJet_plane (w : E2) (a V : E3) (z : E2) :
    linJet w a V (0, z) = dualTo w (0, z) • a := by
  simp [linJet]

/-- The symmetric second derivative with a given value at a vector of the plane. -/
def quadJet (w : E2) (Q : E3) : ℝ × E2 →L[ℝ] ℝ × E2 →L[ℝ] E3 :=
  (dualTo w).smulRight ((dualTo w).smulRight Q)

theorem quadJet_symm (w : E2) (Q : E3) (u v : ℝ × E2) : quadJet w Q u v = quadJet w Q v u := by
  simp [quadJet, smul_smul, mul_comm]

theorem quadJet_self {w : E2} (hw : w ≠ 0) (Q : E3) : quadJet w Q (0, w) (0, w) = Q := by
  simp [quadJet, dualTo_self hw]

/-- The derivative of a jet along a multiple of a vector of the plane. -/
theorem linear_plane_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × E2 →L[ℝ] F) (r : ℝ) (v : E2) : L (0, r • v) = r • L (0, v) := by
  rw [← map_smul, Prod.smul_mk, smul_zero]

namespace ChartData

variable {ι : Type*} [Countable ι] (C : ChartData ι)

/-- The points of a configuration project to one point. -/
def Meets {n : ℕ} (c : Coeff) (k : Fin n → ι) (x : ℝ × (Fin n → E2)) : Prop :=
  ∀ i j, (C.jets c k x i).1 = (C.jets c k x j).1

omit [Countable ι] in
theorem Meets.diffs_eq {n : ℕ} {c : Coeff} {k : Fin (n + 1) → ι}
    {x : ℝ × (Fin (n + 1) → E2)} (h : C.Meets c k x) :
    diffs n (vals (n + 1) (C.jets c k x)) = 0 :=
  diffs_eq_zero h

/-- No point is singular of rank zero. -/
theorem ae_rank_ne_zero :
    ∀ᵐ c : Coeff, ∀ (k : Fin 1 → ι), ∀ x ∈ C.good k, ¬ ∀ v, jetDir v (C.jets c k x 0) = 0 := by
  refine ae_all_iff.2 fun k => ?_
  let Φ : (ℝ × (Fin 1 → E2)) × (Fin 0 → ℝ) → (Fin 1 → Jet2) →L[ℝ] E3 × E3 := fun _ =>
    ((jetDir (EuclideanSpace.single 0 1)).prod (jetDir (EuclideanSpace.single 1 1))).comp
      (ContinuousLinearMap.proj 0)
  have hsys : C.IsSystem k (C.good k ×ˢ univ) Φ := by
    refine ⟨(C.isOpen_good k).prod isOpen_univ, fun x hx => hx.1, fun J => contDiffOn_const, ?_⟩
    intro x _ y
    refine ⟨fun _ => (0, linJet (EuclideanSpace.single 0 1) y.1 0 +
      linJet (EuclideanSpace.single 1 1) y.2 0, 0), fun _ _ _ => rfl, ?_⟩
    have h01 : dualTo (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (0, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
      simp [dualTo, EuclideanSpace.inner_single_left]
    have h10 : dualTo (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
      simp [dualTo, EuclideanSpace.inner_single_left]
    simp [Φ, linJet_plane, h01, h10, dualTo_self]
  filter_upwards [C.ae_system_ne_zero hsys (by norm_num) (by simp)] with c hc x hx h
  exact hc (x, 0) ⟨hx, trivial⟩ (by simpa [Φ] using ⟨h _, h _⟩)

/-- The second derivative along the kernel of a singular point leaves the image. -/
theorem ae_branch_nondegenerate :
    ∀ᵐ c : Coeff, ∀ (k : Fin 1 → ι), ∀ x ∈ C.good k, ∀ v : E2, v ≠ 0 →
      jetDir v (C.jets c k x 0) = 0 → ∀ z,
        jetDir z (C.jets c k x 0) ≠ jetSec v (C.jets c k x 0) := by
  refine ae_all_iff.2 fun k => ?_
  let Φ : Fin 2 → (ℝ × (Fin 1 → E2)) × (ℝ × ℝ) → (Fin 1 → Jet2) →L[ℝ] E3 × E3 := fun l x =>
    ((jetDir (dirVec l x.2.1)).prod (jetDir (x.2.2 • (EuclideanSpace.single l.rev 1 : E2)) -
      jetSec (dirVec l x.2.1))).comp (ContinuousLinearMap.proj 0)
  have hsys : ∀ l, C.IsSystem k (C.good k ×ˢ univ) (Φ l) := by
    intro l
    refine ⟨(C.isOpen_good k).prod isOpen_univ, fun x hx => hx.1, fun J => ?_, ?_⟩
    · simp only [Φ, dirVec, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        _root_.sub_apply, jetDir_apply, jetSec_apply, ContinuousLinearMap.proj_apply]
      fun_prop
    · intro x _ y
      have hd := dirVec_ne_zero l x.2.1
      refine ⟨fun _ => (0, linJet (dirVec l x.2.1) y.1 0, quadJet (dirVec l x.2.1)
        (linJet (dirVec l x.2.1) y.1 0 (0, x.2.2 • (EuclideanSpace.single l.rev 1 : E2)) - y.2)),
        fun _ => quadJet_symm _ _, ?_⟩
      simp [Φ, linJet_self hd, quadJet_self hd]
  filter_upwards [eventually_all.2 fun l => C.ae_system_ne_zero (hsys l) (by norm_num) (by simp)]
    with c hc x hx v hv h0 z hz
  obtain ⟨l, s, r, hr, rfl⟩ := exists_dirVec hv
  set J := C.jets c k x 0 with hJ
  have h0' : J.2.1 (0, dirVec l s) = 0 := by
    simpa [linear_plane_smul, hr] using h0
  let z' : E2 := (r ^ 2)⁻¹ • z
  refine hc l (x, (s, z' l.rev - z' l * s)) ⟨hx, trivial⟩ ?_
  have hz' : J.2.1 (0, z') = J.2.2 (0, dirVec l s) (0, dirVec l s) := by
    have h1 : J.2.1 (0, z) = r ^ 2 • J.2.2 (0, dirVec l s) (0, dirVec l s) := by
      simp only [jetDir_apply, jetSec_apply, linear_plane_smul, _root_.smul_apply, smul_smul] at hz
      rw [hz, sq]
    rw [show z' = (r ^ 2)⁻¹ • z from rfl, linear_plane_smul, h1, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hr), one_smul]
  have h3 : J.2.1 (0, (z' l.rev - z' l * s) • (EuclideanSpace.single l.rev 1 : E2)) =
      J.2.1 (0, z') := by
    rw [← sub_smul_dirVec,
      show ((0 : ℝ), z' - z' l • dirVec l s) = (0, z') - (0, z' l • dirVec l s) by simp,
      map_sub, linear_plane_smul J.2.1 (z' l) (dirVec l s), h0', smul_zero, sub_zero]
  simp [Φ, ← hJ, h0', h3, hz']

omit [Countable ι] in
/-- The system of a singular point over `m` further points. -/
theorem branch_system {m : ℕ} (k : Fin (m + 1) → ι) (l : Fin 2) :
    C.IsSystem k (C.good k ×ˢ univ) fun x : (ℝ × (Fin (m + 1) → E2)) × ℝ =>
      ((diffs m).comp (vals (m + 1))).prod
        ((jetDir (dirVec l x.2)).comp (ContinuousLinearMap.proj 0)) := by
  refine ⟨(C.isOpen_good k).prod isOpen_univ, fun x hx => hx.1, fun J => ?_, ?_⟩
  · simp only [dirVec, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      jetDir_apply, ContinuousLinearMap.proj_apply]
    fun_prop
  · intro x _ y
    obtain ⟨a, -, ha⟩ := exists_diffs_eq y.1 0
    refine ⟨fun i => (a i, linJet (dirVec l x.2) y.2 0, 0), fun _ _ _ => rfl, ?_⟩
    refine Prod.ext (Eq.trans ?_ ha) ?_
    · rfl
    · simp [linJet_self (dirVec_ne_zero l x.2)]

omit [Countable ι] in
/-- A singular point over further points gives a solution of its system. -/
theorem exists_branch_solution {m : ℕ} {c : Coeff} {k : Fin (m + 1) → ι}
    {x : ℝ × (Fin (m + 1) → E2)} (hx : x ∈ C.good k) (hm : C.Meets c k x) {v : E2} (hv : v ≠ 0)
    (h0 : jetDir v (C.jets c k x 0) = 0) :
    ∃ l, ∃ y ∈ C.good k ×ˢ (univ : Set ℝ), y.1 = x ∧ ((diffs m).comp (vals (m + 1))).prod
      ((jetDir (dirVec l y.2)).comp (ContinuousLinearMap.proj 0)) (C.jets c k y.1) = 0 := by
  obtain ⟨l, s, r, hr, rfl⟩ := exists_dirVec hv
  refine ⟨l, (x, s), ⟨hx, trivial⟩, rfl, Prod.ext hm.diffs_eq ?_⟩
  simpa [linear_plane_smul, hr] using h0

/-- A singular point is not over two further points. -/
theorem ae_branch_two :
    ∀ᵐ c : Coeff, ∀ (k : Fin 3 → ι), ∀ x ∈ C.good k, C.Meets c k x → ∀ v : E2, v ≠ 0 →
      jetDir v (C.jets c k x 0) ≠ 0 := by
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [eventually_all.2 fun l =>
    C.ae_system_ne_zero (C.branch_system k l) (by norm_num) (by simp [Module.finrank_pi_fintype])]
    with c hc x hx hm v hv h0
  obtain ⟨l, y, hy, -, h⟩ := C.exists_branch_solution hx hm hv h0
  exact hc l y hy h

/-- Singular points over a further point occur at countably many times. -/
theorem ae_branch_alone :
    ∀ᵐ c : Coeff, ∀ (k : Fin 2 → ι), {t | ∃ x ∈ C.good k, x.1 = t ∧ C.Meets c k x ∧
      ∃ v : E2, v ≠ 0 ∧ jetDir v (C.jets c k x 0) = 0}.Countable := by
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [eventually_all.2 fun l =>
    C.ae_system_countable (C.branch_system k l)
      (by norm_num) (by simp [Module.finrank_pi_fintype])] with c hc
  refine (countable_iUnion hc).mono ?_
  rintro t ⟨x, hx, rfl, hm, v, hv, h0⟩
  obtain ⟨l, y, hy, rfl, h⟩ := C.exists_branch_solution hx hm hv h0
  exact mem_iUnion.2 ⟨l, y, hy, rfl, h⟩

/-- A point over a singular point is not singular. -/
theorem ae_branch_immersed :
    ∀ᵐ c : Coeff, ∀ (k : Fin 2 → ι), ∀ x ∈ C.good k, C.Meets c k x → ∀ v : Fin 2 → E2,
      (∀ i, v i ≠ 0) → ¬ ∀ i, jetDir (v i) (C.jets c k x i) = 0 := by
  refine ae_all_iff.2 fun k => ?_
  let Φ : (Fin 2 → Fin 2) → (ℝ × (Fin 2 → E2)) × (Fin 2 → ℝ) →
      (Fin 2 → Jet2) →L[ℝ] (Fin 1 → E3) × (Fin 2 → E3) := fun l x =>
    ((diffs 1).comp (vals 2)).prod
      (ContinuousLinearMap.pi fun i => (jetDir (dirVec (l i) (x.2 i))).comp
        (ContinuousLinearMap.proj i))
  have hsys : ∀ l, C.IsSystem k (C.good k ×ˢ univ) (Φ l) := by
    intro l
    refine ⟨(C.isOpen_good k).prod isOpen_univ, fun x hx => hx.1, fun J => ?_, ?_⟩
    · simp only [Φ, dirVec, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
      refine contDiffOn_const.prodMk (contDiffOn_pi.2 fun i => ?_)
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, jetDir_apply]
      fun_prop
    · intro x _ y
      obtain ⟨a, -, ha⟩ := exists_diffs_eq y.1 0
      refine ⟨fun i => (a i, linJet (dirVec (l i) (x.2 i)) (y.2 i) 0, 0), fun _ _ _ => rfl,
        Prod.ext (Eq.trans rfl ha) (funext fun i => ?_)⟩
      simp [Φ, linJet_self (dirVec_ne_zero (l i) (x.2 i))]
  filter_upwards [eventually_all.2 fun l => C.ae_system_ne_zero (hsys l)
    (by norm_num) (by simp [Module.finrank_pi_fintype])]
    with c hc x hx hm v hv h0
  choose l s r hr hvr using fun i => exists_dirVec (hv i)
  refine hc l (x, s) ⟨hx, trivial⟩ (Prod.ext hm.diffs_eq (funext fun i => ?_))
  have h1 := h0 i
  rw [hvr i] at h1
  simpa [Φ, linear_plane_smul, hr i] using h1

omit [Countable ι] in
/-- The system of a tangency of the sheets at two of the points. -/
theorem tangency_system {m : ℕ} (k : Fin (m + 1) → ι) (e : Fin 2 → Fin (m + 1))
    (he : Function.Injective e) (j : Fin 3) :
    C.IsSystem k (C.good k ×ˢ univ) fun x : (ℝ × (Fin (m + 1) → E2)) × (Fin 2 → ℝ) =>
      ((diffs m).comp (vals (m + 1))).prod (ContinuousLinearMap.pi fun p : Fin 2 × Fin 2 =>
        (innerSL ℝ (covec j x.2)).comp ((jetDir (EuclideanSpace.single p.2 1)).comp
          (ContinuousLinearMap.proj (e p.1)))) := by
  refine ⟨(C.isOpen_good k).prod isOpen_univ, fun x hx => hx.1, fun J => ?_, ?_⟩
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
    refine contDiffOn_const.prodMk (contDiffOn_pi.2 fun p => ?_)
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact (ContDiff.inner ℝ ((contDiff_covec j).comp contDiff_snd) contDiff_const).contDiffOn
  · intro x _ y
    obtain ⟨a, -, ha⟩ := exists_diffs_eq y.1 0
    set b := covec j x.2 with hb
    have hb0 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (covec_ne_zero _ _))
    let A : Fin 2 → ℝ × E2 →L[ℝ] E3 := fun q =>
      ∑ i : Fin 2, linJet (EuclideanSpace.single i 1) ((y.2 (q, i) / ‖b‖ ^ 2) • b) 0
    refine ⟨fun i => (a i, Function.extend e A 0 i, 0), fun _ _ _ => rfl,
      Prod.ext (Eq.trans rfl ha) (funext fun p => ?_)⟩
    obtain ⟨q, i⟩ := p
    have hA : A q (0, EuclideanSpace.single i 1) = (y.2 (q, i) / ‖b‖ ^ 2) • b := by
      fin_cases i <;> simp [A, Fin.sum_univ_two, linJet_plane, dualTo,
        EuclideanSpace.inner_single_left]
    simp [he.extend_apply, hA, real_inner_smul_right, div_mul_cancel₀ _ hb0]

omit [Countable ι] in
/-- A tangency gives a solution of its system. -/
theorem exists_tangency_solution {m : ℕ} {c : Coeff} {k : Fin (m + 1) → ι}
    (e : Fin 2 → Fin (m + 1)) {x : ℝ × (Fin (m + 1) → E2)} (hx : x ∈ C.good k)
    (hm : C.Meets c k x) {a : E3} (ha : a ≠ 0)
    (h0 : ∀ q v, ⟪a, jetDir v (C.jets c k x (e q))⟫_ℝ = 0) :
    ∃ j, ∃ y ∈ C.good k ×ˢ (univ : Set (Fin 2 → ℝ)), y.1 = x ∧
      ((diffs m).comp (vals (m + 1))).prod (ContinuousLinearMap.pi fun p : Fin 2 × Fin 2 =>
        (innerSL ℝ (covec j y.2)).comp ((jetDir (EuclideanSpace.single p.2 1)).comp
          (ContinuousLinearMap.proj (e p.1)))) (C.jets c k y.1) = 0 := by
  obtain ⟨j, η, r, hr, rfl⟩ := exists_covec ha
  refine ⟨j, (x, η), ⟨hx, trivial⟩, rfl, Prod.ext hm.diffs_eq (funext fun p => ?_)⟩
  have h := h0 p.1 (EuclideanSpace.single p.2 1)
  rw [real_inner_smul_left] at h
  simpa using (mul_eq_zero.1 h).resolve_left hr

/-- Two sheets at a triple point are transverse. -/
theorem ae_tangency_triple :
    ∀ᵐ c : Coeff, ∀ (k : Fin 3 → ι), ∀ x ∈ C.good k, C.Meets c k x → ∀ a : E3, a ≠ 0 →
      ¬ ((∀ v, ⟪a, jetDir v (C.jets c k x 0)⟫_ℝ = 0) ∧
        ∀ v, ⟪a, jetDir v (C.jets c k x 1)⟫_ℝ = 0) := by
  refine ae_all_iff.2 fun k => ?_
  have he : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by decide
  filter_upwards [eventually_all.2 fun j =>
    C.ae_system_ne_zero (C.tangency_system k _ he j)
      (by norm_num) (by simp [Module.finrank_pi_fintype])]
    with c hc x hx hm a ha h0
  obtain ⟨j, y, hy, -, h⟩ := C.exists_tangency_solution ![0, 1] hx hm ha
    (Fin.forall_fin_two.2 (by simpa using h0))
  exact hc j y hy h

/-- Tangencies of two sheets occur at countably many times. -/
theorem ae_tangency_double :
    ∀ᵐ c : Coeff, ∀ (k : Fin 2 → ι), {t | ∃ x ∈ C.good k, x.1 = t ∧ C.Meets c k x ∧
      ∃ a : E3, a ≠ 0 ∧ ∀ q v, ⟪a, jetDir v (C.jets c k x q)⟫_ℝ = 0}.Countable := by
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [eventually_all.2 fun j => C.ae_system_countable
    (C.tangency_system k _ Function.injective_id j)
      (by norm_num) (by simp [Module.finrank_pi_fintype])] with c hc
  refine (countable_iUnion hc).mono ?_
  rintro t ⟨x, hx, rfl, hm, a, ha, h0⟩
  obtain ⟨j, y, hy, rfl, h⟩ := C.exists_tangency_solution id hx hm ha h0
  exact mem_iUnion.2 ⟨j, y, hy, rfl, h⟩

omit [Countable ι] in
/-- The system of three dependent sheets among the points. -/
theorem singular_system {m : ℕ} (k : Fin (m + 1) → ι) (e : Fin 3 → Fin (m + 1))
    (he : Function.Injective e) (i : Fin 3) (l : Fin 2) :
    C.IsSystem k (C.good k ×ˢ {v | v.2 ≠ 0})
      fun x : (ℝ × (Fin (m + 1) → E2)) × (ℝ × (Fin 2 → E2)) =>
      ((diffs m).comp (vals (m + 1))).prod ((diffs 2).comp (ContinuousLinearMap.pi fun q =>
        (jetDir (tripleVec i l x.2 q)).comp (ContinuousLinearMap.proj (e q)))) := by
  refine ⟨(C.isOpen_good k).prod (isOpen_ne_fun continuous_snd continuous_const),
    fun x hx => hx.1, fun J => ?_, ?_⟩
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
    refine contDiffOn_const.prodMk ((diffs 2).contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun q => ?_))
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, jetDir_apply]
    fun_prop
  · intro x hx y
    obtain ⟨l₀, hl₀⟩ := exists_forall_tripleVec_ne_zero i l hx.2
    obtain ⟨a, -, ha⟩ := exists_diffs_eq y.1 0
    obtain ⟨b, hb0, hb⟩ := exists_diffs_eq y.2 l₀
    let A : Fin 3 → ℝ × E2 →L[ℝ] E3 := fun q => linJet (tripleVec i l x.2 q) (b q) 0
    refine ⟨fun p => (a p, Function.extend e A 0 p, 0), fun _ _ _ => rfl,
      Prod.ext (Eq.trans rfl ha) ?_⟩
    refine Eq.trans (congrArg (diffs 2) (funext fun q => ?_)) hb
    rcases eq_or_ne q l₀ with rfl | hq
    · simp [he.extend_apply, A, linJet_plane, hb0]
    · simp [he.extend_apply, A, linJet_self (hl₀ q hq)]

omit [Countable ι] in
/-- Three dependent sheets give a solution of their system. -/
theorem exists_singular_solution {m : ℕ} {c : Coeff} {k : Fin (m + 1) → ι}
    (e : Fin 3 → Fin (m + 1)) {x : ℝ × (Fin (m + 1) → E2)} (hx : x ∈ C.good k)
    (hm : C.Meets c k x) {w : Fin 3 → E2} (hw : ∃ i j, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0)
    (h0 : ∀ p q, jetDir (w p) (C.jets c k x (e p)) = jetDir (w q) (C.jets c k x (e q))) :
    ∃ i l, ∃ y ∈ C.good k ×ˢ {v : ℝ × (Fin 2 → E2) | v.2 ≠ 0}, y.1 = x ∧
      ((diffs m).comp (vals (m + 1))).prod ((diffs 2).comp (ContinuousLinearMap.pi fun q =>
        (jetDir (tripleVec i l y.2 q)).comp (ContinuousLinearMap.proj (e q))))
          (C.jets c k y.1) = 0 := by
  obtain ⟨i, l, v, r, hr, hv, rfl⟩ := exists_tripleVec hw
  refine ⟨i, l, (x, v), ⟨hx, hv⟩, rfl, Prod.ext hm.diffs_eq (diffs_eq_zero fun p q => ?_)⟩
  have h : r • (C.jets c k x (e p)).2.1 ((0 : ℝ), tripleVec i l v p) =
      r • (C.jets c k x (e q)).2.1 ((0 : ℝ), tripleVec i l v q) := by
    simpa [linear_plane_smul] using h0 p q
  exact smul_right_injective E3 hr h

/-- Three of the sheets at a quadruple point are transverse. -/
theorem ae_singular_quadruple :
    ∀ᵐ c : Coeff, ∀ (k : Fin 4 → ι), ∀ x ∈ C.good k, C.Meets c k x → ∀ w : Fin 3 → E2,
      (∃ i j, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0) → ¬ ∀ p q : Fin 3,
        jetDir (w p) (C.jets c k x p.castSucc) = jetDir (w q) (C.jets c k x q.castSucc) := by
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun l => C.ae_system_ne_zero
    (C.singular_system k _ (Fin.castSucc_injective 3) i l)
      (by norm_num) (by simp [Module.finrank_pi_fintype])]
    with c hc x hx hm w hw h0
  obtain ⟨i, l, y, hy, -, h⟩ := C.exists_singular_solution Fin.castSucc hx hm hw h0
  exact hc i l y hy h

/-- Triple points with dependent sheets occur at countably many times. -/
theorem ae_singular_triple :
    ∀ᵐ c : Coeff, ∀ (k : Fin 3 → ι), {t | ∃ x ∈ C.good k, x.1 = t ∧ C.Meets c k x ∧
      ∃ w : Fin 3 → E2, (∃ i j, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0) ∧
        ∀ p q, jetDir (w p) (C.jets c k x p) = jetDir (w q) (C.jets c k x q)}.Countable := by
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun l => C.ae_system_countable
    (C.singular_system k _ Function.injective_id i l)
      (by norm_num) (by simp [Module.finrank_pi_fintype])] with c hc
  refine (countable_iUnion fun i => countable_iUnion (hc i)).mono ?_
  rintro t ⟨x, hx, rfl, hm, w, hw, h0⟩
  obtain ⟨i, l, y, hy, rfl, h⟩ := C.exists_singular_solution id hx hm hw h0
  exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨l, y, hy, rfl, h⟩⟩

/-- The equations of a singular turn of the curve of triple points: at speed zero, or
degenerate. -/
def turnEquations (s : Bool) (i : Fin 3) (l : Fin 2)
    (v : (ℝ × (Fin 2 → E2)) × (ℝ × (Fin 2 → E2))) :
    (Fin 3 → Jet2) →L[ℝ] (Fin 2 → E3) × (Fin 2 → E3) × (Fin 2 → E3) :=
  ((diffs 2).comp (vals 3)).prod
    (((diffs 2).comp (ContinuousLinearMap.pi fun q =>
      (jetDir (tripleVec i l v.1 q)).comp (ContinuousLinearMap.proj q))).prod
    ((diffs 2).comp (ContinuousLinearMap.pi fun q =>
      (jetDir (tripleAux i l v.2 q) + bif s then jetSec (tripleVec i l v.1 q) else jetVel).comp
        (ContinuousLinearMap.proj q))))

omit [Countable ι] in
/-- The system of a singular turn of the curve of triple points. -/
theorem turn_system (k : Fin 3 → ι) (s : Bool) (i : Fin 3) (l : Fin 2) :
    C.IsSystem k (C.good k ×ˢ {v : (ℝ × (Fin 2 → E2)) × (ℝ × (Fin 2 → E2)) | v.1.2 ≠ 0})
      fun x => turnEquations s i l x.2 := by
  refine ⟨(C.isOpen_good k).prod (isOpen_ne_fun (by fun_prop) continuous_const),
    fun x hx => hx.1, fun J => ?_, ?_⟩
  · simp only [turnEquations, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
    refine contDiffOn_const.prodMk (ContDiffOn.prodMk ?_ ?_) <;>
      refine (diffs 2).contDiff.comp_contDiffOn (contDiffOn_pi.2 fun q => ?_) <;>
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply]
    · simp only [jetDir_apply]
      fun_prop
    · cases s <;> simp only [cond_true, cond_false, add_apply, jetDir_apply, jetSec_apply,
        jetVel_apply] <;> fun_prop
  · intro x hx y
    obtain ⟨l₀, hl₀⟩ := exists_forall_tripleVec_ne_zero i l hx.2
    obtain ⟨a, -, ha⟩ := exists_diffs_eq y.1 0
    obtain ⟨b, hb0, hb⟩ := exists_diffs_eq y.2.1 l₀
    obtain ⟨d, hd0, hd⟩ := exists_diffs_eq y.2.2 l₀
    set w := tripleVec i l x.2.1
    set z := tripleAux i l x.2.2
    let Q : Fin 3 → E3 := fun q => d q - dualTo (w q) (0, z q) • b q
    refine ⟨fun q => (a q, linJet (w q) (b q) (bif s then 0 else Q q),
      bif s then quadJet (w q) (Q q) else 0), fun q u v => ?_,
      Prod.ext (Eq.trans rfl ha) (Prod.ext ?_ ?_)⟩
    · cases s <;> simp [quadJet_symm]
    · refine Eq.trans (congrArg (diffs 2) (funext fun q => ?_)) hb
      rcases eq_or_ne q l₀ with rfl | hq
      · simp [linJet_plane, hb0, w]
      · simp [linJet_self (hl₀ q hq), w]
    · refine Eq.trans (congrArg (diffs 2) (funext fun q => ?_)) hd
      cases s
      · simp [linJet_plane, linJet_time, Q, w, z]
      · rcases eq_or_ne q l₀ with rfl | hq
        · simp [linJet_plane, quadJet, Q, hb0, hd0, w, z]
        · simp [linJet_plane, quadJet_self (hl₀ q hq), Q, w, z]

/-- A triple point with dependent sheets lies on a smooth curve of triple points, which turns
there non-degenerately. -/
theorem ae_turn :
    ∀ᵐ c : Coeff, ∀ (k : Fin 3 → ι), ∀ x ∈ C.good k, C.Meets c k x → ∀ w : Fin 3 → E2,
      (∃ i j, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0) →
      (∀ p q, jetDir (w p) (C.jets c k x p) = jetDir (w q) (C.jets c k x q)) →
      (∀ z : Fin 3 → E2, ¬ ∀ p q,
        jetDir (z p) (C.jets c k x p) + jetVel (C.jets c k x p) =
          jetDir (z q) (C.jets c k x q) + jetVel (C.jets c k x q)) ∧
      ∀ z : Fin 3 → E2, ¬ ∀ p q,
        jetDir (z p) (C.jets c k x p) + jetSec (w p) (C.jets c k x p) =
          jetDir (z q) (C.jets c k x q) + jetSec (w q) (C.jets c k x q) := by
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [eventually_all.2 fun s => eventually_all.2 fun i => eventually_all.2 fun l =>
    C.ae_system_ne_zero (C.turn_system k s i l)
      (by norm_num) (by simp [Module.finrank_pi_fintype])] with c hc x hx hm w hw h0
  obtain ⟨i, l, v, r, hr, hv, rfl⟩ := exists_tripleVec hw
  set J := C.jets c k x
  set w' := tripleVec i l v with hw'
  have h1 : ∀ p q, (J p).2.1 (0, w' p) = (J q).2.1 (0, w' q) := fun p q => by
    refine smul_right_injective E3 hr ?_
    change r • _ = r • _
    simpa [linear_plane_smul] using h0 p q
  suffices key : ∀ (s : Bool) (z : Fin 3 → E2), ¬ ∀ p q,
      (J p).2.1 (0, z p) + (bif s then jetSec (w' p) (J p) else jetVel (J p)) =
        (J q).2.1 (0, z q) + (bif s then jetSec (w' q) (J q) else jetVel (J q)) by
    refine ⟨fun z hz => key false z (by simpa using hz), fun z hz => key true
      (fun q => (r ^ 2)⁻¹ • z q) fun p q => ?_⟩
    have h2 : ∀ q, (J q).2.1 (0, (r ^ 2)⁻¹ • z q) + jetSec (w' q) (J q) =
        (r ^ 2)⁻¹ • (jetDir (z q) (J q) + jetSec (r • w' q) (J q)) := fun q => by
      simp only [jetSec_apply, linear_plane_smul, _root_.smul_apply, smul_add, smul_smul,
        jetDir_apply]
      rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 hr), one_smul]
    simp only [cond_true, h2]
    exact congrArg ((r ^ 2)⁻¹ • ·) (hz p q)
  intro s z hz
  set μ := z i l
  let u : ℝ × (Fin 2 → E2) :=
    (z i l.rev - μ * v.1, fun m => z (i.succAbove m) - μ • w' (i.succAbove m))
  have hu : ∀ q, (J q).2.1 (0, tripleAux i l u q) =
      (J q).2.1 (0, z q) - μ • (J q).2.1 (0, w' q) := by
    intro q
    rw [← linear_plane_smul, ← map_sub, Prod.mk_sub_mk, sub_zero]
    congr 2
    rcases Fin.eq_self_or_eq_succAbove i q with rfl | ⟨m, rfl⟩
    · simp [tripleAux, u, ← sub_smul_dirVec, w', tripleVec, μ]
    · simp [tripleAux, u]
  refine hc s i l (x, (v, u)) ⟨hx, hv⟩ (Prod.ext hm.diffs_eq (Prod.ext ?_ ?_))
  · exact diffs_eq_zero fun p q => by simpa [J] using h1 p q
  · refine diffs_eq_zero fun p q => ?_
    have := hz p q
    have h2 : ∀ q, (J q).2.1 (0, tripleAux i l u q) +
        (bif s then jetSec (w' q) (J q) else jetVel (J q)) =
          (J q).2.1 (0, z q) + (bif s then jetSec (w' q) (J q) else jetVel (J q)) -
            μ • (J q).2.1 (0, w' q) := fun q => by
      rw [hu]
      abel
    cases s <;>
    · change (J p).2.1 _ + _ = (J q).2.1 _ + _
      exact (h2 p).trans ((congrArg₂ (· - μ • ·) this (h1 p q)).trans (h2 q).symm)

/-- A quadruple point is passed at non-zero speed. -/
theorem ae_quadruple_speed :
    ∀ᵐ c : Coeff, ∀ (k : Fin 4 → ι), ∀ x ∈ C.good k, C.Meets c k x → ∀ z : Fin 4 → E2, ¬ ∀ p q,
      jetDir (z p) (C.jets c k x p) + jetVel (C.jets c k x p) =
        jetDir (z q) (C.jets c k x q) + jetVel (C.jets c k x q) := by
  refine ae_all_iff.2 fun k => ?_
  let Φ : (ℝ × (Fin 4 → E2)) × (Fin 4 → E2) →
      (Fin 4 → Jet2) →L[ℝ] (Fin 3 → E3) × (Fin 3 → E3) := fun x =>
    ((diffs 3).comp (vals 4)).prod ((diffs 3).comp (ContinuousLinearMap.pi fun q =>
      (jetDir (x.2 q) + jetVel).comp (ContinuousLinearMap.proj q)))
  have hsys : C.IsSystem k (C.good k ×ˢ univ) Φ := by
    refine ⟨(C.isOpen_good k).prod isOpen_univ, fun x hx => hx.1, fun J => ?_, ?_⟩
    · simp only [Φ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
      refine contDiffOn_const.prodMk ((diffs 3).contDiff.comp_contDiffOn
        (contDiffOn_pi.2 fun q => ?_))
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, add_apply,
        jetDir_apply, jetVel_apply]
      fun_prop
    · intro x _ y
      obtain ⟨a, -, ha⟩ := exists_diffs_eq y.1 0
      obtain ⟨b, -, hb⟩ := exists_diffs_eq y.2 0
      refine ⟨fun q => (a q, linJet (x.2 q) 0 (b q), 0), fun _ _ _ => rfl,
        Prod.ext (Eq.trans rfl ha) (Eq.trans (congrArg (diffs 3) (funext fun q => ?_)) hb)⟩
      simp [linJet_plane, linJet_time]
  filter_upwards [C.ae_system_ne_zero hsys
    (by norm_num) (by simp [Module.finrank_pi_fintype])] with c hc x hx hm z h0
  exact hc (x, z) ⟨hx, trivial⟩ (Prod.ext hm.diffs_eq (diffs_eq_zero fun p q => by
    simpa [Φ] using h0 p q))

omit [Countable ι] in
/-- The system of several points over one point. -/
theorem meets_system {m : ℕ} (k : Fin (m + 1) → ι) :
    C.IsSystem k (C.good k ×ˢ univ) fun _ : (ℝ × (Fin (m + 1) → E2)) × (Fin 0 → ℝ) =>
      (diffs m).comp (vals (m + 1)) := by
  refine ⟨(C.isOpen_good k).prod isOpen_univ, fun x hx => hx.1, fun J => contDiffOn_const,
    fun x _ y => ?_⟩
  obtain ⟨a, -, ha⟩ := exists_diffs_eq y 0
  exact ⟨fun i => (a i, 0, 0), fun _ _ _ => rfl, Eq.trans rfl ha⟩

/-- No five sheets meet. -/
theorem ae_no_quintuple :
    ∀ᵐ c : Coeff, ∀ (k : Fin 5 → ι), ∀ x ∈ C.good k, ¬ C.Meets c k x := by
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [C.ae_system_ne_zero (C.meets_system k)
    (by norm_num) (by simp [Module.finrank_pi_fintype])]
    with c hc x hx hm
  exact hc (x, 0) ⟨hx, trivial⟩ hm.diffs_eq

/-- Quadruple points occur at countably many times. -/
theorem ae_quadruple_countable :
    ∀ᵐ c : Coeff, ∀ (k : Fin 4 → ι),
      {t | ∃ x ∈ C.good k, x.1 = t ∧ C.Meets c k x}.Countable := by
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [C.ae_system_countable (C.meets_system k)
    (by norm_num) (by simp [Module.finrank_pi_fintype])] with c hc
  refine hc.mono ?_
  rintro t ⟨x, hx, rfl, hm⟩
  exact ⟨(x, 0), ⟨hx, trivial⟩, rfl, hm.diffs_eq⟩

end ChartData

end SurfaceKnot
