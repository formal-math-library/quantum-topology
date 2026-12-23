/-
The coefficients of the square of a Dirac operator in adapted frames and their symbols.
-/
import Canon.Lemmas.Clifford.DimensionFour.Adapted
import Canon.Lemmas.Analysis.HeatParametrix.FamilyOfSmooth
import Canon.Lemmas.Riemannian.Weitzenbock.FrameFamily
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# The square of a Dirac operator as a family of operators with symbols

For a smooth family of Dirac frames with constant Clifford multiplication in dimension four the
square of the Dirac operator of each member is the operator with the coefficients of
`CliffordFour.firstCoeff` and its companions.  When the members are adapted at their centres the
coefficients form, over every compact set of centres, a family with the symbols made from the
twisting curvature and the curvature at the centres.
-/

open Finset Set CliffordFour HeatParametrix
open scoped Topology ContDiff

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {γ : Fin 4 → W →L[ℝ] W}

/-- Generators with the Clifford relations form a Clifford family. -/
theorem IsClifford.isCliffordFamily (h : IsClifford γ) : IsCliffordFamily γ where
  sq a := by
    have e := h a a
    rw [if_pos rfl] at e
    calc γ a * γ a = (1 / 2 : ℝ) • (γ a * γ a + γ a * γ a) := by module
      _ = -1 := by rw [e]; module
  anticomm {a b} hab := by
    have e := h a b
    rw [if_neg hab, zero_smul] at e
    exact eq_neg_of_add_eq_zero_left e

/-- The potential of the square of the Dirac operator, with constant Clifford multiplication. -/
def potential (γ : Fin 4 → W →L[ℝ] W) (F : DiracFrame (Fin 4) (Fin 4 → ℝ) W) (z : Fin 4 → ℝ) :
    W →L[ℝ] W :=
  (1 / 2 : ℝ) • ∑ a, ∑ b, γ a * γ b * F.spinCurvature a b z

/-- What is left of the curvature on spinors is skew in its two indices. -/
theorem DiracFrame.twist_swap {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : DiracFrame ι E W) (a b : ι) (y : E) :
    F.twist b a y = -F.twist a b y := by
  have h : F.spinCurvature b a y = -F.spinCurvature a b y := by
    simp only [DiracFrame.spinCurvature, DiracFrame.structFun, sub_smul, Finset.sum_sub_distrib]
    abel
  simp only [DiracFrame.twist, h, IsDiracFrame.riemann_swap_left b a, neg_smul,
    Finset.sum_neg_distrib, smul_neg]
  abel

namespace IsDiracFrame

variable {F : DiracFrame (Fin 4) (Fin 4 → ℝ) W} {z : Fin 4 → ℝ} (hF : IsDiracFrame F)
include hF

/-- With constant Clifford multiplication the connection on spinors differs from that of the
frame by endomorphisms commuting with it. -/
theorem conn_sub_mem (hz : z ∈ F.domain) (hγ : ∀ a, ∀ y ∈ F.domain, F.cliff a y = γ a)
    (hcl : IsClifford γ) (a : Fin 4) :
    F.conn a z - (4⁻¹ : ℝ) • ∑ b, ∑ c, F.coeff a b c z • (γ b * γ c) ∈ coefficients γ := by
  refine mem_coefficients.2 fun e => ?_
  have hev : F.cliff e =ᶠ[𝓝 z] fun _ => γ e :=
    Filter.eventually_of_mem (hF.isOpen.mem_nhds hz) fun y hy => hγ e y hy
  have h1 := hF.compatible a e z hz
  simp only [DiracFrame.dv, hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply,
    zero_add, fun b => hγ b z hz] at h1
  have h2 := lie_quadratic hcl (fun c d => F.coeff a c d z)
    (fun c d => hF.coeff_skew a c d z hz) e
  rw [eq_comm, ← sub_eq_zero, sub_mul, mul_sub, sub_sub_sub_comm]
  rw [show (4⁻¹ : ℝ) = 1 / 4 by norm_num, h1, h2, sub_self]

/-- The twisting curvature commutes with the generators. -/
theorem twist_mem (hz : z ∈ F.domain) (hγ : ∀ a, ∀ y ∈ F.domain, F.cliff a y = γ a)
    (a b : Fin 4) : F.twist a b z ∈ coefficients γ :=
  mem_coefficients.2 fun e => by rw [← hγ e z hz]; exact (hF.twist_commute hz a b e).symm.eq

/-- The potential is a quarter of the scalar curvature and the two-form of the twist. -/
theorem potential_eq (hz : z ∈ F.domain) (hγ : ∀ a, ∀ y ∈ F.domain, F.cliff a y = γ a)
    (hcl : IsClifford γ) :
    potential γ F z =
      (F.scalar z / 4) • (1 : W →L[ℝ] W) + twoForm γ fun a b => F.twist a b z := by
  have h := sum_curvature_contraction hcl (fun a b c d => F.riemann a b c d z)
    (fun a b c d => riemann_swap_left a b c d z) (fun a b c d => hF.riemann_swap_right hz a b c d)
    (fun a b c d => hF.bianchi hz a b c d)
  rw [hcl.isCliffordFamily.twoForm_eq_sum fun a b => F.twist_swap a b z]
  simp only [potential, DiracFrame.twist, fun a => hγ a z hz, mul_sub, Finset.sum_sub_distrib,
    mul_smul_comm, Finset.mul_sum, ← Finset.smul_sum, h, DiracFrame.scalar, smul_sub, smul_smul]
  match_scalars <;> simp only [mul_one, neg_mul, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  all_goals ring

/-- **The square of the Dirac operator as an operator with coefficients.** -/
theorem opApply_square (hγ : ∀ a, ∀ y ∈ F.domain, F.cliff a y = γ a) (hz : z ∈ F.domain)
    {u : (Fin 4 → ℝ) → W →L[ℝ] W} (hu : ContDiff ℝ ∞ u) (v : W) :
    opApply (secondCoeff (W →L[ℝ] W) F.vec z) (firstCoeff F.vec F.coeff F.conn z)
        (zerothCoeff F.vec F.coeff F.conn (potential γ F) z) u z v =
      F.dirac (F.dirac fun y => u y v) z := by
  have hv : ∀ a, DifferentiableAt ℝ (F.vec a) z := fun a =>
    hF.differentiableAt two_ne_zero (hF.contDiffOn_vec a) hz
  have hC : ∀ a, DifferentiableAt ℝ (F.conn a) z := fun a =>
    hF.differentiableAt one_ne_zero (hF.contDiffOn_conn a) hz
  rw [opApply_coeff _ hv hC hu,
    hF.dirac_dirac ((hu.clm_apply contDiff_const).contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) hz]
  set L := ContinuousLinearMap.apply ℝ W v
  have hd : ∀ {f : (Fin 4 → ℝ) → W →L[ℝ] W} {y : Fin 4 → ℝ}, DifferentiableAt ℝ f y → ∀ w,
      fderiv ℝ (fun p => f p v) y w = fderiv ℝ f y w v := fun {f y} hf w =>
    congrArg (fun M : (Fin 4 → ℝ) →L[ℝ] W => M w) (L.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
  have hn : ∀ (a : Fin 4) y, F.nabla a (fun p => u p v) y = frameDeriv F.vec F.conn a u y v :=
    fun a y => by
      simp [DiracFrame.nabla, DiracFrame.dv, frameDeriv,
        hd (hu.differentiable (by simp) y) (F.vec a y)]
  have hdf : ∀ a, DifferentiableAt ℝ (frameDeriv F.vec F.conn a u) z := fun a =>
    (((hu.fderiv_right (m := ∞) le_rfl).differentiable (by simp) z).clm_apply (hv a)).add
      ((hC a).mul (hu.differentiable (by simp) z))
  have hn2 : ∀ a, F.nabla a (F.nabla a fun p => u p v) z
      = frameDeriv F.vec F.conn a (frameDeriv F.vec F.conn a u) z v := fun a => by
    rw [show F.nabla a (fun p => u p v) = fun y => frameDeriv F.vec F.conn a u y v from
      funext (hn a)]
    change fderiv ℝ (fun y => frameDeriv F.vec F.conn a u y v) z (F.vec a z)
      + F.conn a z (frameDeriv F.vec F.conn a u z v) = _
    rw [hd (hdf a)]
    rfl
  simp only [DiracFrame.bochner, hn2, hn, potential, add_apply, neg_apply, _root_.sum_apply,
    sub_apply, smul_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    fun a => hγ a z hz]

end IsDiracFrame

/-- A family adapted at its centres: standard frame, vanishing connections, radially parallel. -/
structure IsAdaptedFamily {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (γ : Fin 4 → W →L[ℝ] W) (F : P → DiracFrame (Fin 4) (Fin 4 → ℝ) W)
    (O : Set (P × (Fin 4 → ℝ))) : Prop extends IsFrameFamily γ F O where
  /-- The generators satisfy the Clifford relations. -/
  clifford : IsClifford γ
  /-- The frame is standard at the centres. -/
  vec_zero : ∀ x, (x, (0 : Fin 4 → ℝ)) ∈ O → ∀ a, (F x).vec a 0 = Pi.single a 1
  /-- The coefficients vanish at the centres. -/
  coeff_zero : ∀ x, (x, (0 : Fin 4 → ℝ)) ∈ O → ∀ a b c, (F x).coeff a b c 0 = 0
  /-- The frame is radially parallel to second order at the centres. -/
  radial : ∀ x, (x, (0 : Fin 4 → ℝ)) ∈ O → ∀ k j b c,
    fderiv ℝ ((F x).coeff j b c) 0 (Pi.single k 1) =
      -fderiv ℝ ((F x).coeff k b c) 0 (Pi.single j 1)

namespace IsAdaptedFamily

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F : P → DiracFrame (Fin 4) (Fin 4 → ℝ) W} {O : Set (P × (Fin 4 → ℝ))}
  (h : IsAdaptedFamily γ F O)
include h

/-- The curvature of the frame at a centre is that of the symbols. -/
theorem riemann_centre {x : P} (hx : (x, (0 : Fin 4 → ℝ)) ∈ O) (a b c d : Fin 4) :
    (F x).riemann a b c d 0 = curvatureAt (F x).coeff a b c d := by
  simp [DiracFrame.riemann, DiracFrame.structFun, DiracFrame.dv, curvatureAt, h.coeff_zero x hx,
    h.vec_zero x hx]

/-- The curvature on spinors is smooth in centre and point. -/
theorem contDiffOn_spinCurvature (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun q : P × (Fin 4 → ℝ) => (F q.1).spinCurvature a b q.2) O := by
  have hd : ∀ a b, ContDiffOn ℝ ∞
      (fun q : P × (Fin 4 → ℝ) => (F q.1).dv a ((F q.1).conn b) q.2) O := fun a b =>
    contDiffOn_partial h.isOpen (h.contDiffOn_conn b) (h.contDiffOn_vec a)
  exact ((((hd a b).sub (hd b a)).add ((h.contDiffOn_conn a).mul (h.contDiffOn_conn b))).sub
    ((h.contDiffOn_conn b).mul (h.contDiffOn_conn a))).sub (ContDiffOn.sum fun c _ =>
      ((h.contDiffOn_coeff a b c).sub (h.contDiffOn_coeff b a c)).smul (h.contDiffOn_conn c))

/-- The potential is smooth in centre and point. -/
theorem contDiffOn_potential :
    ContDiffOn ℝ ∞ (fun q : P × (Fin 4 → ℝ) => potential γ (F q.1) q.2) O :=
  (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    contDiffOn_const.mul (h.contDiffOn_spinCurvature a b)).const_smul _

/-- The twisting curvature is smooth in centre and point. -/
theorem contDiffOn_twist (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun q : P × (Fin 4 → ℝ) => (F q.1).twist a b q.2) O := by
  have hd : ∀ a b c d, ContDiffOn ℝ ∞
      (fun q : P × (Fin 4 → ℝ) => (F q.1).dv a ((F q.1).coeff b c d) q.2) O := fun a b c d =>
    contDiffOn_partial h.isOpen (h.contDiffOn_coeff b c d) (h.contDiffOn_vec a)
  have hR : ∀ c d, ContDiffOn ℝ ∞
      (fun q : P × (Fin 4 → ℝ) => (F q.1).riemann a b c d q.2) O := fun c d =>
    ((hd a b c d).sub (hd b a c d)).add (ContDiffOn.sum fun e _ =>
      (((h.contDiffOn_coeff b c e).mul (h.contDiffOn_coeff a e d)).sub
        ((h.contDiffOn_coeff a c e).mul (h.contDiffOn_coeff b e d))).sub
        (((h.contDiffOn_coeff a b e).sub (h.contDiffOn_coeff b a e)).mul
          (h.contDiffOn_coeff e c d)))
  have hS : ContDiffOn ℝ ∞ (fun q : P × (Fin 4 → ℝ) =>
      ∑ c, ∑ d, (F q.1).riemann a b c d q.2 • (γ c * γ d)) O :=
    ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ => (hR c d).smul contDiffOn_const
  refine ((h.contDiffOn_spinCurvature a b).sub (hS.const_smul (1 / 4 : ℝ))).congr fun q hq => ?_
  simp only [DiracFrame.twist, fun c => h.cliff_eq q hq c]

/-- The second order coefficients are smooth in centre and point. -/
theorem contDiffOn_secondCoeff (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun q : P × (Fin 4 → ℝ) => secondCoeff (W →L[ℝ] W) (F q.1).vec q.2 i j) O :=
  (Algebra.linearMap ℝ (W →L[ℝ] W)).toContinuousLinearMap.contDiff.comp_contDiffOn
    (ContDiffOn.sum fun a _ => (contDiffOn_pi.1 (h.contDiffOn_vec a) i).mul
      (contDiffOn_pi.1 (h.contDiffOn_vec a) j))

/-- The first order coefficients are smooth in centre and point. -/
theorem contDiffOn_firstCoeff (j : Fin 4) :
    ContDiffOn ℝ ∞ (fun q : P × (Fin 4 → ℝ) =>
      firstCoeff (F q.1).vec (F q.1).coeff (F q.1).conn q.2 j) O := by
  have hv : ∀ a i, ContDiffOn ℝ ∞ (fun q : P × (Fin 4 → ℝ) => (F q.1).vec a q.2 i) O := fun a i =>
    contDiffOn_pi.1 (h.contDiffOn_vec a) i
  refine (ContDiffOn.sum fun a _ => ?_).neg
  refine ((Algebra.linearMap ℝ (W →L[ℝ] W)).toContinuousLinearMap.contDiff.comp_contDiffOn ?_).add
    ((contDiffOn_const.mul (hv a j)).smul (h.contDiffOn_conn a))
  exact (contDiffOn_partial h.isOpen (hv a j) (h.contDiffOn_vec a)).sub
    (ContDiffOn.sum fun c _ => (h.contDiffOn_coeff a a c).mul (hv c j))

/-- The zeroth order coefficient is smooth in centre and point. -/
theorem contDiffOn_zerothCoeff :
    ContDiffOn ℝ ∞ (fun q : P × (Fin 4 → ℝ) => zerothCoeff (F q.1).vec (F q.1).coeff (F q.1).conn
      (potential γ (F q.1)) q.2) O :=
  h.contDiffOn_potential.sub (ContDiffOn.sum fun a _ =>
    ((contDiffOn_partial h.isOpen (h.contDiffOn_conn a) (h.contDiffOn_vec a)).add
      ((h.contDiffOn_conn a).mul (h.contDiffOn_conn a))).sub
      (ContDiffOn.sum fun c _ => (h.contDiffOn_coeff a a c).smul (h.contDiffOn_conn c)))

/-- A function smooth in centre and point restricts to a smooth function of the point at a
centre. -/
theorem contDiffAt_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : P × (Fin 4 → ℝ) → G} (hf : ContDiffOn ℝ ∞ f O) {x : P}
    (hx : (x, (0 : Fin 4 → ℝ)) ∈ O) : ContDiffAt ℝ ∞ (fun z => f (x, z)) 0 :=
  (hf.contDiffAt (h.isOpen.mem_nhds hx)).comp (0 : Fin 4 → ℝ)
    (contDiffAt_const.prodMk contDiffAt_id)

omit h in
/-- A function smooth in centre and point is continuous along the centres. -/
theorem continuous_centre {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : P × (Fin 4 → ℝ) → G} (hf : ContDiffOn ℝ ∞ f O) {K : Set P}
    (hK : ∀ x : K, ((x : P), (0 : Fin 4 → ℝ)) ∈ O) : Continuous fun x : K => f (x, 0) :=
  hf.continuousOn.comp_continuous (continuous_subtype_val.prodMk continuous_const) hK

/-- A member is adapted at its centre, with the twisting curvature as symbol. -/
theorem isAdapted {x : P} (hx : (x, (0 : Fin 4 → ℝ)) ∈ O) :
    IsAdapted γ (F x).vec (F x).coeff (F x).conn (potential γ (F x))
      fun a b => (F x).twist a b 0 := by
  have hF := h.isDiracFrame x
  have hmem : (0 : Fin 4 → ℝ) ∈ (F x).domain := by rw [h.domain_eq]; exact hx
  have hnhds := hF.isOpen.mem_nhds hmem
  have hγ : ∀ a, ∀ y ∈ (F x).domain, (F x).cliff a y = γ a := fun a y hy => by
    rw [h.domain_eq] at hy
    exact h.cliff_eq (x, y) hy a
  have hE : ∀ y ∈ (F x).domain,
      potential γ (F x) y - twoForm γ (fun a b => (F x).twist a b y) ∈ filtration γ 0 := fun y hy => by
    rw [hF.potential_eq hy hγ h.clifford, add_sub_cancel_right]
    exact Submodule.smul_mem _ _ (one_mem_filtration γ)
  exact
    { contDiffAt_frame := fun a => h.contDiffAt_slice (h.contDiffOn_vec a) hx
      contDiffAt_coeff := fun a b c => h.contDiffAt_slice (h.contDiffOn_coeff a b c) hx
      contDiffAt_conn := fun a => h.contDiffAt_slice (h.contDiffOn_conn a) hx
      contDiffAt_pot := h.contDiffAt_slice h.contDiffOn_potential hx
      coeff_skew := fun a b c => Filter.eventually_of_mem hnhds fun y hy =>
        hF.coeff_skew a c b y hy
      conn_mem := fun a => Filter.eventually_of_mem hnhds fun y hy =>
        mem_filtration_zero (hF.conn_sub_mem hy hγ h.clifford a)
      pot_mem := Filter.eventually_of_mem hnhds fun y hy => by
        simpa using add_mem (filtration_mono γ (Nat.zero_le 2) (hE y hy))
          (twoForm_mem_filtration fun a b => hF.twist_mem hy hγ a b)
      pot_zero := filtration_mono γ zero_le_one (hE 0 hmem)
      twist_mem := fun a b => hF.twist_mem hmem hγ a b
      frame_zero := h.vec_zero x hx
      coeff_zero := h.coeff_zero x hx
      radial := h.radial x hx }

/-- The symbols of the square as continuous functions of the centre. -/
theorem exists_familySymbols [FiniteDimensional ℝ W] {K : Set P}
    (hK : ∀ x : K, ((x : P), (0 : Fin 4 → ℝ)) ∈ O) :
    ∃ (E : C(K, W →L[ℝ] W)) (B Q : Fin 4 → Fin 4 → C(K, W →L[ℝ] W)),
      FamilySymbols (fun (x : K) z i j => secondCoeff (W →L[ℝ] W) (F x).vec z i j)
        (fun (x : K) z i => firstCoeff (F x).vec (F x).coeff (F x).conn z i)
        (fun (x : K) => zerothCoeff (F x).vec (F x).coeff (F x).conn (potential γ (F x)))
        (filtration γ) E B Q ∧
      (∀ x : K, E x = twoForm γ fun a b => (F x).twist a b 0) ∧
      ∀ (x : K) i, Q i i x = quadSymbol (spinCurvature γ (curvatureAt (F x).coeff)) i i := by
  have hν : ∀ i j b c, Continuous fun x : K => curvatureAt (F x).coeff i j b c := fun i j b c =>
    (continuous_centre (contDiffOn_partial h.isOpen (h.contDiffOn_coeff j b c)
      (contDiffOn_const (c := (Pi.single i 1 : Fin 4 → ℝ)))) hK).sub
      (continuous_centre (contDiffOn_partial h.isOpen (h.contDiffOn_coeff i b c)
        (contDiffOn_const (c := (Pi.single j 1 : Fin 4 → ℝ)))) hK)
  have hT : ∀ a b, Continuous fun x : K => (F x).twist a b 0 := fun a b =>
    continuous_centre (h.contDiffOn_twist a b) hK
  have hp : ∀ (G : K → Fin 4 → Fin 4 → W →L[ℝ] W), (∀ a b, Continuous fun x => G x a b) →
      Continuous fun x => twoForm γ (G x) := fun G hG => by
    have h2 : ∀ a b, Continuous fun x => γ a * γ b * G x a b := fun a b =>
      continuous_const.mul (hG a b)
    exact ((((((h2 0 1).add (h2 0 2)).add (h2 0 3)).add (h2 1 2)).add (h2 1 3)).add (h2 2 3))
  have hB : ∀ i j, Continuous fun x : K => spinCurvature γ (curvatureAt (F x).coeff) i j := fun i j =>
    (hp _ fun a b => (continuous_algebraMap ℝ (W →L[ℝ] W)).comp (hν i j a b)).const_smul (2⁻¹ : ℝ)
  have hQ : ∀ i j, Continuous fun x : K =>
      quadSymbol (spinCurvature γ (curvatureAt (F x).coeff)) i j := fun i j =>
    ((continuous_finsetSum _ fun k _ => (hB k i).mul (hB k j)).const_smul (4⁻¹ : ℝ)).neg
  have hγ := h.clifford.isCliffordFamily
  refine ⟨⟨fun x => twoForm γ fun a b => (F x).twist a b 0, hp _ hT⟩,
    fun i j => ⟨fun x => spinCurvature γ (curvatureAt (F x).coeff) i j, hB i j⟩,
    fun i j => ⟨fun x => (2⁻¹ : ℝ) • (quadSymbol (spinCurvature γ (curvatureAt (F x).coeff)) i j
      + quadSymbol (spinCurvature γ (curvatureAt (F x).coeff)) j i),
      ((hQ i j).add (hQ j i)).const_smul (2⁻¹ : ℝ)⟩, ?_, fun x => rfl, fun x i => ?_⟩
  · exact
      { mono := filtration_mono γ
        mul_mem := mul_mem_filtration
        one_mem := one_mem_filtration γ
        closed := isClosed_filtration γ
        a_mem := fun x i j => Filter.Eventually.of_forall fun z => IsAdapted.secondCoeff_mem γ z i j
        b_zero_mem := fun x i => (h.isAdapted (hK x)).firstCoeff_zero_mem i
        b_mem := fun x i => (h.isAdapted (hK x)).firstCoeff_mem i
        c_mem := fun x => (h.isAdapted (hK x)).zerothCoeff_mem
        c_zero_mem := fun x => by
          simpa using add_mem (filtration_mono γ one_le_two
            ((h.isAdapted (hK x)).zerothCoeff_zero_mem hγ))
            (twoForm_mem_filtration (h.isAdapted (hK x)).twist_mem)
        c_one_mem := fun x j => (h.isAdapted (hK x)).fderiv_zerothCoeff_mem _
        E_mem := fun x => twoForm_mem_filtration (F := fun a b => (F x).twist a b 0)
          (h.isAdapted (hK x)).twist_mem
        B_mem := fun i j x => spinCurvature_mem_filtration _ i j
        B_antisymm := fun i j => ContinuousMap.ext fun x =>
          spinCurvature_antisymm (fun i j a b => by simp [curvatureAt]) i j
        c_zero := fun x => (h.isAdapted (hK x)).zerothCoeff_zero_mem hγ
        b_one := fun x i j => (h.isAdapted (hK x)).fderiv_firstCoeff_mem hγ i j
        c_two := fun x i j => (h.isAdapted (hK x)).iteratedFDeriv_zerothCoeff_mem hγ i j }
  · show (2⁻¹ : ℝ) • (quadSymbol (spinCurvature γ (curvatureAt (F x).coeff)) i i
      + quadSymbol (spinCurvature γ (curvatureAt (F x).coeff)) i i) = _
    module

/-- **The jet of the square over a compact set of centres.**  It has uniform remainders, and its
symbols are the twisting curvature and the curvature at the centres. -/
theorem exists_jet [FiniteDimensional ℝ W] {K : Set P} [CompactSpace K] {r : ℝ} (hr : 0 < r)
    (hsub : K ×ˢ Metric.closedBall (0 : Fin 4 → ℝ) r ⊆ O) {N : ℕ} (hN : 4 ≤ N) :
    ∃ (J : Jet C(K, W →L[ℝ] W) 4) (E : C(K, W →L[ℝ] W))
      (B Q : Fin 4 → Fin 4 → C(K, W →L[ℝ] W)),
      HasExpansion J N r
        (fun z i j => familyAt r (fun (x : K) z => secondCoeff (W →L[ℝ] W) (F x).vec z i j) z)
        (fun z i => familyAt r
          (fun (x : K) z => firstCoeff (F x).vec (F x).coeff (F x).conn z i) z)
        (familyAt r fun (x : K) =>
          zerothCoeff (F x).vec (F x).coeff (F x).conn (potential γ (F x))) ∧
      J.HasSymbols (fun k => pointwise (filtration γ k)) E B Q ∧
      (∀ x : K, E x = twoForm γ fun a b => (F x).twist a b 0) ∧
      ∀ (x : K) i, Q i i x = quadSymbol (spinCurvature γ (curvatureAt (F x).coeff)) i i := by
  have hK : ∀ x : K, ((x : P), (0 : Fin 4 → ℝ)) ∈ O := fun x =>
    hsub ⟨x.2, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨E, B, Q, hS, hE, hQ⟩ := h.exists_familySymbols hK
  obtain ⟨J, hJ, hJS⟩ := exists_hasExpansion_hasSymbols hr hN
    (fun i j => isSmoothFamily_of_contDiffOn h.isOpen (h.contDiffOn_secondCoeff i j) hsub)
    (fun i => isSmoothFamily_of_contDiffOn h.isOpen (h.contDiffOn_firstCoeff i) hsub)
    (isSmoothFamily_of_contDiffOn h.isOpen h.contDiffOn_zerothCoeff hsub)
    (fun x i j => by simp [secondCoeff, h.vec_zero x (hK x), Pi.single_apply]) hS
  exact ⟨J, E, B, Q, hJ, hJS, hE, hQ⟩

end IsAdaptedFamily

end Weitzenbock

end Riemannian
