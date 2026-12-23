/-
The horocycle vectors of a triangulation as smooth functions of logarithms of lambda lengths.
-/
import Canon.Lemmas.Teichmuller.Penner.Rigidity
import Canon.Lemmas.Teichmuller.Penner.WPFlipForm
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Connected.Clopen

/-!
# Vectors and holonomy in logarithms of lambda lengths

The vectors of the cusps developed from lambda lengths are smooth functions of the logarithms of
the lengths, any two of them are independent, and a deck transformation moves them by a smooth
family of unimodular matrices, with constant signs.

## Main definitions and statements

* `Teichmuller.Penner.logVec`: the vectors.
* `Teichmuller.Penner.exists_holonomy`: the smooth holonomy.
* `Teichmuller.Penner.eq_or_eq_neg_of_mulVec`: a matrix is fixed by three cusps up to sign.
-/

namespace Teichmuller.Penner

open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing
open scoped ContDiff

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} (T : FareySet.IdealTriangulation G p cusp ι)
  (B : BaseFace T)

/-- The vector of the cusp `c` for the lambda lengths `exp (y i)`. -/
noncomputable def logVec (y : ι → ℝ) (c : C) : Fin 2 → ℝ :=
  ![(pennerVec T (fun i => Real.exp (y i)) B c).1, (pennerVec T (fun i => Real.exp (y i)) B c).2]

variable {T B}

/-- Determinants of the vectors in both notations. -/
theorem det_logVec (y : ι → ℝ) (a b : C) : det (of ![logVec T B y a, logVec T B y b]) =
    vecDet (pennerVec T (fun i => Real.exp (y i)) B a)
      (pennerVec T (fun i => Real.exp (y i)) B b) := by
  simp [det_pair, logVec, vecDet]

/-- The vectors of three cusps in cyclic order are in cyclic order. -/
theorem det_logVec_pos (y : ι → ℝ) {a b c : C} (h : sbtw a b c) :
    0 < det (of ![logVec T B y a, logVec T B y b]) * det (of ![logVec T B y b, logVec T B y c]) *
      det (of ![logVec T B y c, logVec T B y a]) := by
  have h' := vecDet3_pos_of_sbtw (T := T) (u := pennerVec T (fun i => Real.exp (y i)) B)
    (fun _ _ _ he hc => vecDet3_pennerVec_pos T (fun i => Real.exp_pos (y i)) B he hc) h
  simp only [det_logVec]
  exact h'

/-- The vectors of two cusps are independent. -/
theorem det_logVec_ne_zero (y : ι → ℝ) {a b : C} (hab : a ≠ b) :
    det (of ![logVec T B y a, logVec T B y b]) ≠ 0 := by
  obtain ⟨x₁, x₂, x₃, h12, h13, h23⟩ : ∃ x₁ x₂ x₃ : C, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
    obtain ⟨hb, e1, e2, e3⟩ := B.2
    replace e1 : T.IsEdge s(B.1.1, B.1.2.1) := e1
    replace e2 : T.IsEdge s(B.1.2.1, B.1.2.2) := e2
    replace e3 : T.IsEdge s(B.1.2.2, B.1.1) := e3
    exact ⟨_, _, _, e1.ne, e3.ne.symm, e2.ne⟩
  obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
    by_contra h
    push Not at h
    rcases eq_or_ne x₁ a with rfl | q1
    · exact h23 ((h x₂ h12.symm).trans (h x₃ h13.symm).symm)
    rcases eq_or_ne x₂ a with rfl | q2
    · exact h13 ((h x₁ q1).trans (h x₃ h23.symm).symm)
    exact h12 ((h x₁ q1).trans (h x₂ q2).symm)
  obtain ⟨O, hbot, hO⟩ := exists_linearOrder_sbtw a
  have h : sbtw a b c ∨ sbtw a c b := by
    have := hbot b; have := hbot c
    simp only [hO] at *
    grind
  intro h0
  rcases h with h | h <;> have h1 := det_logVec_pos (T := T) (B := B) y h
  · rw [h0, zero_mul, zero_mul] at h1
    exact lt_irrefl _ h1
  · have : det (of ![logVec T B y b, logVec T B y a]) = 0 := by
      simp only [det_pair] at h0 ⊢
      linear_combination -h0
    rw [this, mul_zero] at h1
    exact lt_irrefl _ h1

/-- The logarithms of the lambda lengths are the given numbers. -/
theorem log_abs_det_logVec (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) (y : ι → ℝ)
    {a b : C} {i : ι} (h : T.label s(a, b) = some i) :
    Real.log |det (of ![logVec T B y a, logVec T B y b])| = y i := by
  rw [det_logVec, abs_vecDet_pennerVec T (fun i => Real.exp_pos _) B hin h, Real.log_exp]

/-- The developed vectors are polynomials in the shear parameters. -/
theorem contDiff_vec [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V → ι → ℝ} (hx : ∀ i, ContDiff ℝ ∞ fun v => x v i) (c : C) :
    ContDiff ℝ ∞ (fun v => (vec B (x v) c).1) ∧ ContDiff ℝ ∞ fun v => (vec B (x v) c).2 := by
  have key : ∀ v, vec B (x v) c = (MvPolynomial.eval (x v) (vec B MvPolynomial.X c).1,
      MvPolynomial.eval (x v) (vec B MvPolynomial.X c).2) := fun v => by
    have h := map_vec (B := B) (MvPolynomial.eval (x v)) MvPolynomial.X c
    simp only [MvPolynomial.eval_X] at h
    exact h.symm
  have hpoly : ∀ P : MvPolynomial ι ℝ, ContDiff ℝ ∞ fun v => MvPolynomial.eval (x v) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C r => simp only [MvPolynomial.eval_C]; exact contDiff_const
    | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
    | mul_X P n hP => simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (hx n)
  simp only [key]
  exact ⟨hpoly _, hpoly _⟩

variable [Fintype ι]

/-- The number on a pair of cusps is smooth. -/
theorem contDiff_edgeLength (a b : C) :
    ContDiff ℝ ∞ fun y : ι → ℝ => edgeLength T (fun i => Real.exp (y i)) a b := by
  unfold edgeLength
  cases T.label s(a, b) with
  | none => exact contDiff_const
  | some i => exact Real.contDiff_exp.comp (contDiff_apply ℝ ℝ i)

/-- The shear parameters are smooth. -/
theorem contDiff_pennerShear (i : ι) :
    ContDiff ℝ ∞ fun y : ι → ℝ => pennerShear T (fun i => Real.exp (y i)) i := by
  have hpos : ∀ (y : ι → ℝ) a b, 0 < edgeLength T (fun i => Real.exp (y i)) a b := fun y =>
    edgeLength_pos T fun _ => Real.exp_pos _
  unfold pennerShear
  split_ifs with h
  · exact ((contDiff_edgeLength _ _).mul (contDiff_edgeLength _ _)).div
      ((contDiff_edgeLength _ _).mul (contDiff_edgeLength _ _))
      fun y => (mul_pos (hpos y _ _) (hpos y _ _)).ne'
  · exact contDiff_const

/-- **The vectors are smooth.** -/
theorem contDiff_logVec (c : C) (i : Fin 2) : ContDiff ℝ ∞ fun y => logVec T B y c i := by
  set sh : (ι → ℝ) → ι → ℝ := fun y => pennerShear T (fun i => Real.exp (y i))
  have hsh : ∀ i, ContDiff ℝ ∞ fun y => sh y i := contDiff_pennerShear
  have hlam : ∀ y : ι → ℝ, ∀ i, 0 < Real.exp (y i) := fun y i => Real.exp_pos _
  obtain ⟨h1, h2⟩ := contDiff_vec (B := B) hsh c
  obtain ⟨u, v, hc⟩ : ∃ u v : C, ∀ y : ι → ℝ, pennerScale T (fun i => Real.exp (y i)) B c =
      Real.sqrt (cornerScale T (fun i => Real.exp (y i)) B c u v) ∧ IsCorner T.label c u v :=
    ⟨_, _, fun y => ⟨rfl, (exists_isCorner T B c).choose_spec.choose_spec⟩⟩
  obtain ⟨-, e1, e2, e3⟩ := (hc 0).2
  have hne : ∀ {a b : C}, T.IsEdge s(a, b) → ∀ y, hdet (vec B (sh y) a) (vec B (sh y) b) ≠ 0 :=
    fun h y => (isDeveloping_vec (B := B) fun i => (pennerShear_pos T (hlam y) i).ne').1 _ _ h
  have habs : ∀ {a b : C}, T.IsEdge s(a, b) →
      ContDiff ℝ ∞ fun y => |hdet (vec B (sh y) a) (vec B (sh y) b)| := fun {a b} h => by
    obtain ⟨a1, a2⟩ := contDiff_vec (B := B) hsh a
    obtain ⟨b1, b2⟩ := contDiff_vec (B := B) hsh b
    have hf : ContDiff ℝ ∞ fun y => hdet (vec B (sh y) a) (vec B (sh y) b) :=
      (a1.mul b2).sub (a2.mul b1)
    exact contDiff_iff_contDiffAt.2 fun y =>
      hf.contDiffAt.abs (hne h y)
  have hcs : ContDiff ℝ ∞ fun y : ι → ℝ => cornerScale T (fun i => Real.exp (y i)) B c u v := by
    unfold cornerScale
    exact (((contDiff_edgeLength c u).mul (contDiff_edgeLength c v)).div (contDiff_edgeLength u v)
      fun y => (edgeLength_pos T (hlam y) _ _).ne').mul
      ((habs e2).div ((habs e1).mul (habs (T.isEdge_comm.1 e3)))
        fun y => mul_ne_zero (abs_ne_zero.2 (hne e1 y))
          (abs_ne_zero.2 (hne (T.isEdge_comm.1 e3) y)))
  have hs : ContDiff ℝ ∞ fun y : ι → ℝ => pennerScale T (fun i => Real.exp (y i)) B c := by
    simp only [fun y => (hc y).1]
    refine hcs.sqrt fun y h => ?_
    have := pennerScale_pos T (hlam y) B c
    rw [(hc y).1, h, Real.sqrt_zero] at this
    exact lt_irrefl _ this
  fin_cases i
  · exact hs.mul h1
  · exact hs.mul h2

omit [Fintype ι] in
/-- Two values of a continuous function on a connected space that vanishes nowhere have one
sign. -/
theorem mul_pos_of_forall_ne_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x, f x ≠ 0) (x y : X) : 0 < f x * f y := by
  rcases (h x).lt_or_gt with hx | hx <;> rcases (h y).lt_or_gt with hy | hy
  · exact mul_pos_of_neg_of_neg hx hy
  · obtain ⟨z, hz⟩ := intermediate_value_univ x y hf ⟨hx.le, hy.le⟩
    exact absurd hz (h z)
  · obtain ⟨z, hz⟩ := intermediate_value_univ y x hf ⟨hy.le, hx.le⟩
    exact absurd hz (h z)
  · exact mul_pos hx hy

omit [Fintype ι] in
/-- A matrix is fixed by its values on two independent vectors. -/
theorem eq_of_mulVec_pair {K : Type*} [Field K] {M M' : Matrix (Fin 2) (Fin 2) K}
    {a b : Fin 2 → K} (hab : det (of ![a, b]) ≠ 0) (ha : M *ᵥ a = M' *ᵥ a)
    (hb : M *ᵥ b = M' *ᵥ b) : M = M' := by
  ext i j
  have ha' := congrFun ha i
  have hb' := congrFun hb i
  simp only [mulVec_pair] at ha' hb'
  rw [det_pair] at hab
  fin_cases j
  · refine mul_left_cancel₀ hab ?_
    simp only [Fin.isValue, Fin.zero_eta]
    linear_combination (b 1) * ha' - (a 1) * hb'
  · refine mul_left_cancel₀ hab ?_
    simp only [Fin.isValue, Fin.mk_one]
    linear_combination (a 0) * hb' - (b 0) * ha'

omit [Fintype ι] in
/-- Two matrices that move three vectors, pairwise independent, in the same way up to sign are
equal up to sign. -/
theorem eq_or_eq_neg_of_mulVec {K : Type*} [Field K] {M M' : Matrix (Fin 2) (Fin 2) K}
    {u v w : Fin 2 → K}
    (huv : det (of ![u, v]) ≠ 0) (huw : det (of ![u, w]) ≠ 0) (hvw : det (of ![v, w]) ≠ 0)
    (hu : M *ᵥ u = M' *ᵥ u ∨ M *ᵥ u = -(M' *ᵥ u)) (hv : M *ᵥ v = M' *ᵥ v ∨ M *ᵥ v = -(M' *ᵥ v))
    (hw : M *ᵥ w = M' *ᵥ w ∨ M *ᵥ w = -(M' *ᵥ w)) : M = M' ∨ M = -M' := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (eq_of_mulVec_pair huv hu hv)
  · rcases hw with hw | hw
    · exact Or.inl (eq_of_mulVec_pair huw hu hw)
    · exact Or.inr (eq_of_mulVec_pair hvw (by rw [hv, neg_mulVec]) (by rw [hw, neg_mulVec]))
  · rcases hw with hw | hw
    · exact Or.inl (eq_of_mulVec_pair hvw hv hw)
    · exact Or.inr (eq_of_mulVec_pair huw (by rw [hu, neg_mulVec]) (by rw [hw, neg_mulVec]))
  · exact Or.inr (eq_of_mulVec_pair huv (by rw [hu, neg_mulVec]) (by rw [hv, neg_mulVec]))

variable (B) in
/-- **The holonomy.**  Every deck transformation moves the vectors by a smooth family of
unimodular matrices, with signs that do not depend on the point. -/
theorem exists_holonomy (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) :
    ∃ ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ g y, (ρ g y).det = 1) ∧ (∀ g i j, ContDiff ℝ ∞ fun y => ρ g y i j) ∧
      ∀ g c, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ y, logVec T B y (g • c) = s • (ρ g y *ᵥ logVec T B y c) := by
  have := T.isFareyAction
  obtain ⟨-, e1, -, -⟩ := B.2
  set a := B.1.1
  set b := B.1.2.1
  replace e1 : T.IsEdge s(a, b) := e1
  let u : (ι → ℝ) → C → Fin 2 → ℝ := fun y c => logVec T B y c
  have hcont : ∀ c d, ContDiff ℝ ∞ fun y => det (of ![u y c, u y d]) := fun c d => by
    simp only [det_pair]
    exact ((contDiff_logVec c 0).mul (contDiff_logVec d 1)).sub
      ((contDiff_logVec c 1).mul (contDiff_logVec d 0))
  have hgab : ∀ g : G, g • a ≠ g • b := fun g h => e1.ne (smul_left_cancel g h)
  obtain ⟨sg, hsg⟩ : ∃ sg : G → ℝ, ∀ g, sg g =
      if 0 < det (of ![u 0 a, u 0 b]) * det (of ![u 0 (g • a), u 0 (g • b)]) then 1 else -1 :=
    ⟨_, fun g => rfl⟩
  let N : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun g y =>
    (det (of ![u y a, u y b]))⁻¹ •
      !![u y (g • a) 0 * u y b 1 - sg g * u y (g • b) 0 * u y a 1,
          sg g * u y (g • b) 0 * u y a 0 - u y (g • a) 0 * u y b 0;
        u y (g • a) 1 * u y b 1 - sg g * u y (g • b) 1 * u y a 1,
          sg g * u y (g • b) 1 * u y a 0 - u y (g • a) 1 * u y b 0]
  have hequal : ∀ (g : G) (y : ι → ℝ), |det (of ![u y (g • a), u y (g • b)])| = |det (of ![u y a, u y b])| := by
    intro g y
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 e1
    have hi' : T.label s(g • a, g • b) = some i := by
      have h := T.label_smul g s(a, b)
      rwa [Sym2.map_mk, hi] at h
    rw [det_logVec, det_logVec, abs_vecDet_pennerVec T (fun i => Real.exp_pos _) B hin hi',
      abs_vecDet_pennerVec T (fun i => Real.exp_pos _) B hin hi]
  have hε : ∀ g y, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ε * det (of ![u y (g • a), u y (g • b)]) = det (of ![u y a, u y b]) ∧
      N g y *ᵥ u y a = u y (g • a) ∧ N g y *ᵥ u y b = ε • u y (g • b) := by
    intro g y
    have hd := det_logVec_ne_zero (T := T) (B := B) y e1.ne
    refine ⟨sg g, by rw [hsg]; split_ifs <;> simp, ?_, ?_, ?_⟩
    · have hsame := mul_pos_of_forall_ne_zero
        ((hcont a b).mul (hcont (g • a) (g • b))).continuous
        (fun y => mul_ne_zero (det_logVec_ne_zero y e1.ne) (det_logVec_ne_zero y (hgab g))) 0 y
      rw [hsg]
      rcases abs_eq_abs.1 (hequal g y) with h | h
      · rw [if_pos ?_, one_mul, h]
        rw [h] at hsame
        exact (pos_iff_pos_of_mul_pos hsame).2 (mul_self_pos.2 hd)
      · rw [if_neg ?_, h, neg_one_mul, neg_neg]
        rw [h, mul_neg] at hsame
        exact fun hp => absurd ((pos_iff_pos_of_mul_pos hsame).1 hp)
          (not_lt.2 (neg_nonpos.2 (mul_self_nonneg _)))
    all_goals
      rw [det_pair] at hd
      funext i
      fin_cases i <;> simp [N, u, mulVec_pair, det_pair] <;> field_simp <;> ring
  have hN : ∀ g y, (N g y).det = 1 := by
    intro g y
    obtain ⟨ε, -, h, ha, hb⟩ := hε g y
    have hm := det_mulVec_pair (N g y) (u y a) (u y b)
    rw [ha, hb] at hm
    have hsm : det (of ![u y (g • a), ε • u y (g • b)]) =
        ε * det (of ![u y (g • a), u y (g • b)]) := by
      simp only [det_pair, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsm, h] at hm
    exact (mul_eq_right₀ (det_logVec_ne_zero y e1.ne)).1 hm.symm
  refine ⟨N, hN, fun g i j => ?_, fun g c => ?_⟩
  · have hc := fun c i => contDiff_logVec (T := T) (B := B) c i
    have hinv := (hcont a b).inv fun y => det_logVec_ne_zero y e1.ne
    fin_cases i <;> fin_cases j <;>
      simp only [N, Matrix.smul_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
      first
        | exact hinv.mul (((hc _ _).mul (hc _ _)).sub ((contDiff_const.mul (hc _ _)).mul (hc _ _)))
        | exact hinv.mul (((contDiff_const.mul (hc _ _)).mul (hc _ _)).sub ((hc _ _).mul (hc _ _)))
  · have hrig : ∀ y, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ u y (g • c) = s • (N g y *ᵥ u y c) := by
      intro y
      set lam := fun i => Real.exp (y i)
      have hlam : ∀ i, 0 < lam i := fun i => Real.exp_pos _
      have hu := fun a b c => vecDet3_pennerVec_pos T hlam B (a := a) (b := b) (c := c)
      obtain ⟨M, hM⟩ := exists_mobVec_eq_or_neg B (u' := fun c => pennerVec T lam B (g • c)) hu
        (fun a b c he hc => hu _ _ _ ((T.isEdge_smul_iff g).2 he) ((sbtw_smul_iff g).2 hc))
        fun a b he => by
          obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 he
          have hi' : T.label s(g • a, g • b) = some i := by
            have h := T.label_smul g s(a, b)
            rwa [Sym2.map_mk, hi] at h
          rw [abs_vecDet_pennerVec T hlam B hin hi, abs_vecDet_pennerVec T hlam B hin hi']
      have hM' : ∀ d, (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u y d = u y (g • d) ∨
          (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u y d = -u y (g • d) := fun d => by
        refine (hM d).imp (fun h => ?_) fun h => ?_ <;>
        · funext i
          fin_cases i
          · simpa [mulVec_pair, u, logVec, mobVec] using congrArg Prod.fst h
          · simpa [mulVec_pair, u, logVec, mobVec] using congrArg Prod.snd h
      obtain ⟨ε, -, h, ha, hb⟩ := hε g y
      have sgn : ∀ d, ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
          (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u y d = t • u y (g • d) := fun d => (hM' d).elim
        (fun h => ⟨1, Or.inl rfl, by rw [h, one_smul]⟩)
        fun h => ⟨-1, Or.inr rfl, by rw [h]; simp⟩
      obtain ⟨ta, hta, pa⟩ := sgn a
      obtain ⟨tb, htb, pb⟩ := sgn b
      obtain ⟨tc, htc, pc⟩ := sgn c
      have hprod : ta * tb = ε := by
        have hm := det_mulVec_pair (M : Matrix (Fin 2) (Fin 2) ℝ) (u y a) (u y b)
        rw [pa, pb, M.det_coe, one_mul, ← h] at hm
        simp only [det_pair, Pi.smul_apply, smul_eq_mul] at hm
        refine mul_right_cancel₀ (det_logVec_ne_zero (T := T) (B := B) y (hgab g)) ?_
        simp only [u, det_pair] at hm ⊢
        linear_combination hm
      have hta2 : ta * ta = 1 := by rcases hta with rfl | rfl <;> norm_num
      have hMN : (M : Matrix (Fin 2) (Fin 2) ℝ) = ta • N g y := by
        refine eq_of_mulVec_pair (det_logVec_ne_zero (T := T) (B := B) y e1.ne) ?_ ?_
        · rw [smul_mulVec, ha, pa]
        · rw [smul_mulVec, hb, pb, smul_smul]
          congr 1
          rw [← hprod, ← mul_assoc, hta2, one_mul]
      refine ⟨tc * ta, by rcases hta with rfl | rfl <;> rcases htc with rfl | rfl <;> norm_num, ?_⟩
      rw [hMN, smul_mulVec] at pc
      rw [mul_smul, pc, smul_smul]
      rcases htc with rfl | rfl <;> simp
    obtain ⟨d, hd⟩ : ∃ d, d ≠ c := by
      by_cases h : a = c
      · exact ⟨b, fun e => e1.ne (h.trans e.symm)⟩
      · exact ⟨a, h⟩
    choose s hs1 hs2 using hrig
    let φ : (ι → ℝ) → ℝ := fun y =>
      det (of ![u y (g • c), N g y *ᵥ u y d]) / det (of ![u y c, u y d])
    have hφ : ∀ y, φ y = s y := fun y => by
      have hcd : det (of ![u y c, u y d]) ≠ 0 := det_logVec_ne_zero y hd.symm
      have e : det (of ![s y • (N g y *ᵥ u y c), N g y *ᵥ u y d]) =
          s y * det (of ![u y c, u y d]) := by
        rw [← one_mul (det (of ![u y c, u y d])), ← hN g y, ← det_mulVec_pair]
        simp only [det_pair, Pi.smul_apply, smul_eq_mul]
        ring
      simp only [φ]
      rw [hs2 y, e]
      field_simp
    have hNc : ∀ i j, Continuous fun y => N g y i j := fun i j => by
      have hc := fun c i => (contDiff_logVec (T := T) (B := B) c i).continuous
      have hinv := (hcont a b).continuous.inv₀ fun y => det_logVec_ne_zero y e1.ne
      fin_cases i <;> fin_cases j <;>
        simp only [N, Matrix.smul_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero,
          cons_val_one, cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
        fun_prop (disch := exact fun y => det_logVec_ne_zero y e1.ne)
    have hφc : Continuous φ := by
      have hc := fun c i => (contDiff_logVec (T := T) (B := B) c i).continuous
      refine Continuous.div ?_ (hcont c d).continuous fun y => det_logVec_ne_zero y hd.symm
      simp only [det_pair, mulVec_pair]
      fun_prop
    refine ⟨s 0, hs1 0, fun y => ?_⟩
    have hpos := mul_pos_of_forall_ne_zero hφc (fun y => by
      rw [hφ]; rcases hs1 y with h | h <;> rw [h] <;> norm_num) 0 y
    rw [hφ, hφ] at hpos
    have he : s y = s 0 := by
      rcases hs1 y with h | h <;> rcases hs1 0 with h' | h' <;> rw [h, h'] at hpos ⊢ <;>
        norm_num at hpos
    rw [← he]
    exact hs2 y

end Teichmuller.Penner
