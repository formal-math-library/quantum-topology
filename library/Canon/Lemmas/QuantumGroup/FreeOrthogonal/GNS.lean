import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TLWeight
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The GNS representation of the Temperley–Lieb expectation

For a cup datum `D` the conditional expectation onto the Temperley–Lieb operators defines a
positive form on formal symbols `[I, J]`, standing for the words `u I₀ J₀ ⋯ u Iₖ₋₁ Jₖ₋₁` in the
entries of the fundamental corepresentation. On the completion the shifts `[I, J] ↦ [aI, bJ]`
form a unitary matrix `gnsMat D` of operators satisfying the relation of the free orthogonal
quantum group, and the vector `gnsOne D` of the empty word recovers the form:
`⟪u_{IJ} Ω, u_{LM} Ω⟫ = tlExp (single I L) J M`.
-/

noncomputable section

namespace FreeOrth

open Matrix CupData
open scoped ComplexOrder

variable {n : ℕ}

/-- The symbols `[I, J]`: two multi-indices of one length. -/
abbrev GNSIndex (n : ℕ) : Type := Σ k : ℕ, (Fin k → Fin n) × (Fin k → Fin n)

/-- Prepending the pair `(a, b)` to a symbol. -/
def GNSIndex.cons (a b : Fin n) (p : GNSIndex n) : GNSIndex n :=
  ⟨p.1 + 1, Fin.cons a p.2.1, Fin.cons b p.2.2⟩

variable (D : CupData n)

/-- The form on symbols: an entry of the expectation of a matrix unit. -/
def gnsKernel (p r : GNSIndex n) : ℂ :=
  tlExp D r.1 p.1 (single p.2.1 r.2.1 1) p.2.2 r.2.2

/-- The form on symbols is Hermitian. -/
theorem gnsKernel_conj (p r : GNSIndex n) :
    (starRingEnd ℂ) (gnsKernel D r p) = gnsKernel D p r := by
  have h := tlExp_conjTranspose D (single r.2.1 p.2.1 (1 : ℂ))
  rw [conjTranspose_single, star_one] at h
  simp only [gnsKernel, h]
  rfl

/-- The symbols `[aI, bJ]` summed over `a` reproduce the form. -/
theorem sum_gnsKernel_cons (b c : Fin n) (p r : GNSIndex n) :
    ∑ a, gnsKernel D (p.cons a b) (r.cons a c) = if b = c then gnsKernel D p r else 0 := by
  obtain ⟨k, I, J⟩ := p
  obtain ⟨l, L, M⟩ := r
  have h : ∑ a, single (Fin.cons a I : Fin (k + 1) → Fin n) (Fin.cons a L) (1 : ℂ) =
      lft (single I L 1) := by
    ext X Y
    rw [← Fin.cons_self_tail X, ← Fin.cons_self_tail Y, lft_cons, Matrix.sum_apply]
    simp only [single_apply, Fin.cons_inj]
    by_cases hXY : X 0 = Y 0
    · rw [Finset.sum_eq_single (X 0)]
      · simp [hXY]
      · intro a _ ha
        simp [ha]
      · simp
    · rw [if_neg hXY]
      refine Finset.sum_eq_zero fun a _ => if_neg ?_
      rintro ⟨⟨h1, -⟩, h2, -⟩
      exact hXY (h1.symm.trans h2)
  calc ∑ a, gnsKernel D (GNSIndex.cons a b ⟨k, I, J⟩) (GNSIndex.cons a c ⟨l, L, M⟩)
      = tlExp D (l + 1) (k + 1) (lft (single I L 1)) (Fin.cons b J) (Fin.cons c M) := by
        rw [← h, map_sum, Matrix.sum_apply]
        rfl
    _ = _ := by rw [tlExp_lft, lft_cons]; rfl

/-- Moving a letter to the other side of the form, by bending it with the cup. -/
theorem gnsKernel_cons_left (a b : Fin n) (p r : GNSIndex n) :
    gnsKernel D (p.cons a b) r = (D.beta : ℂ)⁻¹ *
      ∑ e, ∑ d, D.mat b e * star (D.mat d a) * gnsKernel D p (r.cons d e) := by
  obtain ⟨k, I, J⟩ := p
  obtain ⟨l, L, M⟩ := r
  let bend : TMat n l (k + 1) → TMat n (l + 1) k :=
    fun Y => (D.cupAt (0 : Fin (k + 1)))ᴴ * lft Y
  have hbend : ∀ Y X d Z, bend Y X (Fin.cons d Z) =
      ∑ c, star (D.mat d c) * Y (Fin.cons c X) Z := by
    intro Y X d Z
    simp only [bend, Matrix.mul_apply, sum_cons (M := ℂ), conjTranspose_apply, cupAt_zero_cons,
      lft_cons, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hX : bend (single (Fin.cons a I) L 1) =
      ∑ d, star (D.mat d a) • single I (Fin.cons d L : Fin (l + 1) → Fin n) 1 := by
    ext X Y
    cases Y using Fin.consCases with | cons d Z =>
    rw [hbend, Matrix.sum_apply]
    simp [single_apply, Fin.cons_inj, ite_and]
  have key : ∀ e, ∑ c, star (D.mat e c) * gnsKernel D (GNSIndex.cons a c ⟨k, I, J⟩) ⟨l, L, M⟩ =
      ∑ d, star (D.mat d a) * gnsKernel D ⟨k, I, J⟩ (GNSIndex.cons d e ⟨l, L, M⟩) := by
    intro e
    have h : tlExp D (l + 1) k (bend (single (Fin.cons a I) L 1)) =
        bend (tlExp D l (k + 1) (single (Fin.cons a I) L 1)) :=
      (tlExp_mul_left D (TLPair.adjoint (cupAt_mem_TL D (0 : Fin (k + 1)))) _).trans
        (congrArg _ (tlExp_lft D _))
    have h' := congrFun (congrFun h J) (Fin.cons e M)
    rw [hbend, hX, map_sum, Matrix.sum_apply] at h'
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul] at h'
    exact h'.symm
  have hmat : ∀ c, ∑ e, D.mat b e * star (D.mat e c) =
      if b = c then (D.beta : ℂ) else 0 := by
    intro c
    have h := congrFun (congrFun D.mul_conj b) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp only [mul_assoc, ← Finset.mul_sum, ← key]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_assoc ((D.beta : ℂ))⁻¹, ← Finset.sum_mul, ← Finset.mul_sum, hmat]
  simp [D.beta_ne]

/-- Two prepended letters contracted with the cup. -/
theorem sum_gnsKernel_cons_cons (a d : Fin n) (p r : GNSIndex n) :
    ∑ b, ∑ e, D.mat b e * gnsKernel D p ((r.cons d e).cons a b) =
      D.mat a d * gnsKernel D p r := by
  obtain ⟨k, I, J⟩ := p
  obtain ⟨l, L, M⟩ := r
  let X : TMat n (l + 2) k := single I (Fin.cons a (Fin.cons d L)) 1
  have hX : X * D.cupAt (0 : Fin (l + 1)) = D.mat a d • single I L 1 := by
    ext Y Z
    simp only [X, Matrix.mul_apply, single_apply, ite_mul, one_mul, zero_mul, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      cupAt_zero_cons, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have h : tlExp D l k (X * D.cupAt (0 : Fin (l + 1))) =
      tlExp D (l + 2) k X * D.cupAt (0 : Fin (l + 1)) :=
    tlExp_mul_right D _ (cupAt_mem_TL D _)
  have h' := congrFun (congrFun h J) M
  rw [hX, map_smul, Matrix.smul_apply, smul_eq_mul] at h'
  refine Eq.trans ?_ h'.symm
  simp only [Matrix.mul_apply, sum_cons (M := ℂ), cupAt_zero_cons, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => mul_comm _ _

/-- The form is positive. -/
theorem gnsKernel_sum_nonneg (x : GNSIndex n →₀ ℂ) :
    0 ≤ x.sum fun p s => x.sum fun r t => star s * t * gnsKernel D p r := by
  classical
  set K := x.support.image Sigma.fst with hK
  let P : Finset (GNSIndex n) := K.sigma fun _ => Finset.univ
  have hP : x.support ⊆ P := fun p hp => by
    simp only [P, Finset.mem_sigma, Finset.mem_univ, and_true, hK]
    exact Finset.mem_image_of_mem _ hp
  have h := ((tlFamily D).comap (Subtype.val : K → ℕ)).expectation_vecMulVec_nonneg
    (p := fun a => (Fin a → Fin n) × (Fin a → Fin n))
    (fun a q => Pi.single q.1 1) (fun a q => Pi.single q.2 (x ⟨a, q⟩))
  rw [Finsupp.sum_of_support_subset x hP _ (by simp)]
  refine h.trans_eq ?_
  simp only [P, Finset.sum_sigma]
  rw [← Finset.sum_attach K, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single q.2 (fun j _ hj => by simp [hj]) (by simp)]
  rw [Finsupp.sum_of_support_subset x hP _ (by simp)]
  simp only [P, Finset.sum_sigma]
  rw [← Finset.sum_attach K]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s.2 (fun j _ hj => by simp [hj]) (by simp)]
  have hs : star (Pi.single s.1 (1 : ℂ) : (Fin b → Fin n) → ℂ) = Pi.single s.1 1 := by
    rw [← Pi.single_star, star_one]
  rw [Pi.single_eq_same, Pi.single_eq_same, WeightedStarFamily.comap_expectation, hs,
    ← single_eq_single_vecMulVec_single]
  rfl

/-- Formal combinations of symbols, to carry the form of `D`. -/
def GNSPre (_ : CupData n) : Type := GNSIndex n →₀ ℂ

instance : AddCommGroup (GNSPre D) := inferInstanceAs (AddCommGroup (GNSIndex n →₀ ℂ))

instance : Module ℂ (GNSPre D) := inferInstanceAs (Module ℂ (GNSIndex n →₀ ℂ))

/-- A symbol as a vector. -/
def gnsSymbol (p : GNSIndex n) : GNSPre D := Finsupp.single p 1

/-- Induction over the combinations of symbols. -/
theorem GNSPre.induction {motive : GNSPre D → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (symbol : ∀ (s : ℂ) p, motive (s • gnsSymbol D p)) (x : GNSPre D) : motive x :=
  Finsupp.induction_linear (motive := fun z => motive z) x zero add fun p s => by
    have h : (Finsupp.single p s : GNSPre D) = s • gnsSymbol D p :=
      (Finsupp.smul_single_one p s).symm
    exact h ▸ symbol s p

/-- The sesquilinear form on combinations of symbols. -/
def gnsForm (x y : GNSIndex n →₀ ℂ) : ℂ :=
  x.sum fun p s => y.sum fun r t => star s * t * gnsKernel D p r

/-- The sesquilinear form is Hermitian. -/
theorem gnsForm_conj (x y : GNSIndex n →₀ ℂ) :
    (starRingEnd ℂ) (gnsForm D y x) = gnsForm D x y := by
  simp only [gnsForm, map_finsuppSum, map_mul, Complex.star_def, Complex.conj_conj,
    gnsKernel_conj]
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun p _ => Finsupp.sum_congr fun r _ => ?_
  ring

/-- The sesquilinear form is additive in the first argument. -/
theorem gnsForm_add (x y z : GNSIndex n →₀ ℂ) :
    gnsForm D (x + y) z = gnsForm D x z + gnsForm D y z := by
  refine Finsupp.sum_add_index' (fun p => by simp) fun p s t => ?_
  simp [add_mul, Finsupp.sum_add]

/-- The sesquilinear form is conjugate homogeneous in the first argument. -/
theorem gnsForm_smul (x y : GNSIndex n →₀ ℂ) (c : ℂ) :
    gnsForm D (c • x) y = (starRingEnd ℂ) c * gnsForm D x y := by
  unfold gnsForm
  rw [Finsupp.sum_smul_index' (fun p => by simp), Finsupp.mul_sum]
  simp only [Finsupp.mul_sum, smul_eq_mul, star_mul', Complex.star_def, mul_assoc]

/-- The inner product given by the form. -/
@[instance_reducible]
def gnsCore : PreInnerProductSpace.Core ℂ (GNSPre D) where
  inner x y := gnsForm D x y
  conj_inner_symm := gnsForm_conj D
  re_inner_nonneg x := (Complex.nonneg_iff.1 (gnsKernel_sum_nonneg D x)).1
  add_left := gnsForm_add D
  smul_left := gnsForm_smul D

instance : SeminormedAddCommGroup (GNSPre D) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := gnsCore D)

instance : InnerProductSpace ℂ (GNSPre D) := InnerProductSpace.ofCore (gnsCore D)

/-- The inner product of two symbols is the form. -/
theorem inner_gnsSymbol (p r : GNSIndex n) :
    inner ℂ (gnsSymbol D p) (gnsSymbol D r) = gnsKernel D p r := by
  show gnsForm D (Finsupp.single p 1) (Finsupp.single r 1) = _
  simp [gnsForm]

/-- Prepending the pair `(a, b)`, on combinations. -/
def gnsShift (a b : Fin n) : GNSPre D →ₗ[ℂ] GNSPre D :=
  Finsupp.lmapDomain ℂ ℂ (GNSIndex.cons a b)

/-- Prepending on a symbol. -/
@[simp]
theorem gnsShift_gnsSymbol (a b : Fin n) (p : GNSIndex n) :
    gnsShift D a b (gnsSymbol D p) = gnsSymbol D (p.cons a b) :=
  Finsupp.mapDomain_single

/-- The shifts in one column form an isometry. -/
theorem sum_inner_gnsShift (b : Fin n) (x y : GNSPre D) :
    ∑ a, inner ℂ (gnsShift D a b x) (gnsShift D a b y) = inner ℂ x y := by
  induction x using GNSPre.induction with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, inner_add_left, Finset.sum_add_distrib, hx, hx']
  | symbol s p =>
    induction y using GNSPre.induction with
    | zero => simp
    | add y y' hy hy' =>
      simp only [map_add, inner_add_right, Finset.sum_add_distrib, hy, hy']
    | symbol t r =>
      simp only [map_smul, inner_smul_left, inner_smul_right, gnsShift_gnsSymbol, inner_gnsSymbol,
        ← Finset.mul_sum, sum_gnsKernel_cons, if_true]

/-- Every shift is a contraction. -/
theorem norm_gnsShift_le (a b : Fin n) (x : GNSPre D) : ‖gnsShift D a b x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  have h := congrArg RCLike.re (sum_inner_gnsShift D b x x)
  simp only [map_sum, ← norm_sq_eq_re_inner] at h
  have := Finset.single_le_sum (f := fun c => ‖gnsShift D c b x‖ ^ 2) (fun c _ => sq_nonneg _)
    (Finset.mem_univ a)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (this.trans_eq h)

/-- The Hilbert space of the form. -/
abbrev GNSHilbert : Type := UniformSpace.Completion (GNSPre D)

/-- The vector of a symbol. -/
def gnsVec (p : GNSIndex n) : GNSHilbert D := (gnsSymbol D p : GNSPre D)

/-- The vector of the empty word. -/
def gnsOne : GNSHilbert D := gnsVec D ⟨0, Fin.elim0, Fin.elim0⟩

/-- The inner product of two vectors of symbols is the form. -/
theorem inner_gnsVec (p r : GNSIndex n) :
    inner ℂ (gnsVec D p) (gnsVec D r) = gnsKernel D p r := by
  rw [gnsVec, gnsVec, UniformSpace.Completion.inner_coe, inner_gnsSymbol]

/-- The vector of the empty word has norm one. -/
theorem inner_gnsOne : inner ℂ (gnsOne D) (gnsOne D) = 1 := by
  have h : (single Fin.elim0 Fin.elim0 1 : TMat n 0 0) = 1 := by
    ext I J
    simp [Matrix.one_apply, Subsingleton.elim _ (Fin.elim0 : Fin 0 → Fin n)]
  rw [gnsOne, inner_gnsVec, gnsKernel, h, tlExp_of_mem D (TLPair.one 0)]
  exact Matrix.one_apply_eq _

/-- The matrix of the prepending operators. -/
def gnsMat : Matrix (Fin n) (Fin n) (GNSHilbert D →L[ℂ] GNSHilbert D) :=
  Matrix.of fun a b => ((gnsShift D a b).mkContinuous 1 (norm_gnsShift_le D a b)).completion

/-- An entry of the matrix on the vector of a symbol. -/
@[simp]
theorem gnsMat_gnsVec (a b : Fin n) (p : GNSIndex n) :
    gnsMat D a b (gnsVec D p) = gnsVec D (p.cons a b) := by
  simp [gnsMat, gnsVec]

/-- A word in the entries applied to the vector of the empty word. -/
theorem prod_gnsMat_gnsOne {k : ℕ} (I J : Fin k → Fin n) :
    (List.ofFn fun i => gnsMat D (I i) (J i)).prod (gnsOne D) = gnsVec D ⟨k, I, J⟩ := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    show gnsOne D = _
    rw [gnsOne, Subsingleton.elim I Fin.elim0, Subsingleton.elim J Fin.elim0]
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    refine (congrArg (gnsMat D (I 0) (J 0)) (ih (fun i => I i.succ) fun i => J i.succ)).trans ?_
    rw [gnsMat_gnsVec]
    show gnsVec D ⟨k + 1, Fin.cons (I 0) (Fin.tail I), Fin.cons (J 0) (Fin.tail J)⟩ = _
    rw [Fin.cons_self_tail, Fin.cons_self_tail]

/-- Operators agree when their matrix coefficients on vectors of symbols agree. -/
theorem gns_ext {A B : GNSHilbert D →L[ℂ] GNSHilbert D}
    (h : ∀ p r, inner ℂ (gnsVec D p) (A (gnsVec D r)) = inner ℂ (gnsVec D p) (B (gnsVec D r))) :
    A = B := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x y =>
    induction x using GNSPre.induction with
    | zero => simp [UniformSpace.Completion.coe_zero]
    | add x x' hx hx' => simp only [UniformSpace.Completion.coe_add, inner_add_left, hx, hx']
    | symbol s p =>
      induction y using GNSPre.induction with
      | zero => simp [UniformSpace.Completion.coe_zero]
      | add y y' hy hy' =>
        simp only [UniformSpace.Completion.coe_add, map_add, inner_add_right, hy, hy']
      | symbol t r =>
        simp only [UniformSpace.Completion.coe_smul, map_smul, inner_smul_left, inner_smul_right]
        exact congrArg _ (congrArg _ (h p r))

/-- The adjoint of an entry of the matrix. -/
theorem star_gnsMat (a b : Fin n) :
    star (gnsMat D a b) =
      (D.beta : ℂ)⁻¹ • ∑ e, ∑ d, (D.mat b e * star (D.mat d a)) • gnsMat D d e := by
  refine gns_ext D fun p r => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp [inner_gnsVec, inner_smul_right, inner_sum, gnsKernel_cons_left]

/-- Two entries contracted with the cup. -/
theorem sum_gnsMat_mul (a d : Fin n) :
    ∑ b, ∑ e, D.mat b e • (gnsMat D a b * gnsMat D d e) = D.mat a d • 1 := by
  refine gns_ext D fun p r => ?_
  simp [inner_gnsVec, inner_smul_right, inner_sum, sum_gnsKernel_cons_cons]

/-- The matrix of prepending operators is an isometry. -/
theorem conjTranspose_gnsMat_mul : (gnsMat D)ᴴ * gnsMat D = 1 := by
  ext1 b c
  refine gns_ext D fun p r => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, FunLike.coe_sum, Finset.sum_apply,
    inner_sum]
  simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, gnsMat_gnsVec, inner_gnsVec, sum_gnsKernel_cons]
  by_cases hbc : b = c <;> simp [hbc, inner_gnsVec, Matrix.one_apply]

/-- The matrix of prepending operators is a coisometry. -/
theorem gnsMat_mul_conjTranspose : gnsMat D * (gnsMat D)ᴴ = 1 := by
  ext1 a c
  have hb : (D.beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D.beta_ne
  have hmat : ∑ d, D.mat a d * star (D.mat d c) = if a = c then (D.beta : ℂ) else 0 := by
    have h := congrFun (congrFun D.mul_conj a) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc (gnsMat D * (gnsMat D)ᴴ) a c
      = (D.beta : ℂ)⁻¹ • ∑ d, star (D.mat d c) •
          ∑ b, ∑ e, D.mat b e • (gnsMat D a b * gnsMat D d e) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, star_gnsMat, Finset.smul_sum,
          Finset.mul_sum, mul_smul_comm, smul_smul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
        congr 1
        ring
    _ = ((D.beta : ℂ)⁻¹ * ∑ d, D.mat a d * star (D.mat d c)) • (1 : GNSHilbert D →L[ℂ] _) := by
        simp only [sum_gnsMat_mul, smul_smul, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum,
          mul_comm]
    _ = (1 : Matrix (Fin n) (Fin n) (GNSHilbert D →L[ℂ] GNSHilbert D)) a c := by
        rw [hmat]
        by_cases hac : a = c <;> simp [hac, hb, Matrix.one_apply]

/-- The defining relation: the entrywise adjoint is conjugate to the matrix. -/
theorem gnsMat_map_star :
    (D.beta : ℂ) • (gnsMat D).map star =
      D.matᴴ.map (algebraMap ℂ (GNSHilbert D →L[ℂ] GNSHilbert D)) * gnsMat D *
        D.matᵀ.map (algebraMap ℂ (GNSHilbert D →L[ℂ] GNSHilbert D)) := by
  have hb : (D.beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D.beta_ne
  ext1 a b
  rw [Matrix.smul_apply, map_apply, star_gnsMat, smul_inv_smul₀ hb]
  simp only [Matrix.mul_apply, map_apply, conjTranspose_apply, transpose_apply,
    ← Algebra.smul_def, ← Algebra.commutes, smul_smul, Finset.smul_sum]

end FreeOrth
