/-
The loop currents of a Drinfeld tensor product.
-/
import Canon.Lemmas.QuantumGroup.GTL.Currents
import Canon.Lemmas.QuantumGroup.GTL.Pairing
import Canon.Lemmas.QuantumGroup.GTL.Tensor.DrinfeldModule
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Intertwine
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RegularShift
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The functor on a tensor product

For two commuting representations with generic shift `s` the series of the tensor product are
`ξ_i(u) = ξ₁_i(u - s) ξ₂_i(u)`, so its regularised products are products of those of the factors and
its loop currents are sums over the poles of the factors of jets times their parts.

## Main results

* `QuantumGroup.GTL.RepPair.tensorIncl`: the Cartan subalgebra of the product lies in that of the
  pair.
* `QuantumGroup.GTL.RepPair.tensorIncl_gCartan`
* `QuantumGroup.GTL.RepPair.loopX_tensorHom_true`, `QuantumGroup.GTL.RepPair.loopX_tensorHom_false`
-/

noncomputable section

open Filter Topology Finset Polynomial

namespace QuantumGroup.GTL

open Yangian

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  [FiniteDimensional ℂ R]

omit [FiniteDimensional ℂ R] in
/-- The Taylor coefficients of `ξ_i(u)`. -/
theorem IsPoleBound.jet_xiVal {ρ : Yangian C ħ →ₐ[ℂ] R} {P : I → Finset ℂ} {K : ℕ}
    (h : IsPoleBound ρ P K) (i : I) (s : ℂ) {q : ℂ} (hq : q - s ∉ P i) (l : ℕ) :
    jet (fun z => xiVal ρ P K i (z - s)) q l = xiJet ħ (xiSeq ρ i) (P i) K (q - s) l := by
  have han : AnalyticAt ℂ (fun z => evalSeq (xiSeq ρ i) (resolvent (P i) K (z - s))) q := by
    simp only [evalSeq_resolvent]
    exact Finset.analyticAt_fun_sum _ fun p hp => Finset.analyticAt_fun_sum _ fun n _ =>
      ((((analyticAt_id.sub analyticAt_const).sub analyticAt_const).pow _).inv
        (pow_ne_zero _ (sub_ne_zero.2 fun (e : q - s = p) => hq (e ▸ hp)))).smul analyticAt_const
  have hval : (fun z => xiVal ρ P K i (z - s)) =
      fun z => 1 + ħ • evalSeq (xiSeq ρ i) (resolvent (P i) K (z - s)) := by
    funext z
    rw [evalSeq_resolvent]
    rfl
  have key : jet (fun z => evalSeq (xiSeq ρ i) (resolvent (P i) K (z - s))) q l =
      evalSeq (xiSeq ρ i) (dPoly (P i) K (q - s) l) := by
    refine SeparatingDual.eq_iff_forall_dual_eq (R := ℂ).2 fun L => ?_
    have hL : ∀ f : ℂ[X], L (evalSeq (xiSeq ρ i) f) = evalSeq (fun r => L (xiSeq ρ i r)) f :=
      fun f => map_evalSeq L.toLinearMap _ f
    have hj := ((h.xiSeq_adapted i).map L.toLinearMap).jet_evalSeq_resolvent s hq l 1
    simp only [one_mul, ContinuousLinearMap.coe_coe] at hj
    rw [← jet_clm L han, hL, ← hj]
    simp only [hL]
  rw [hval, jet_add analyticAt_const han.fun_const_smul, jet_smul han, key, jet_const, xiJet]

omit [NormedAlgebra ℂ R] [FiniteDimensional ℂ R] in
/-- A sum of jets times shifted coefficients is a convolution. -/
theorem sum_mul_sum_mul_shift {x : ℕ → R} {K : ℕ} (hx : ∀ l, K ≤ l → x l = 0) (a b : ℕ → R) :
    ∑ l ∈ range K, a l * ∑ n ∈ range K, b n * x (n + l) =
      ∑ N ∈ range K, (∑ m ∈ range (N + 1), a m * b (N - m)) * x N := by
  calc ∑ l ∈ range K, a l * ∑ n ∈ range K, b n * x (n + l)
      = ∑ l ∈ range K, ∑ n ∈ range (K - l), a l * (b n * x (n + l)) := by
        refine sum_congr rfl fun l _ => ?_
        rw [mul_sum]
        exact (sum_subset (range_mono (Nat.sub_le K l)) fun n _ hn => by
          rw [hx _ (by simp only [mem_range, not_lt] at hn; omega), mul_zero, mul_zero]).symm
    _ = _ := by
        rw [← sum_range_diag_flip K fun l n => a l * (b n * x (n + l))]
        refine sum_congr rfl fun N _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun m hm => by
          rw [mul_assoc, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.1 hm))]

variable (π : RepPair C ħ R) {P : Bool → I → Finset ℂ} {K : ℕ}

/-- The coercion of the Cartan subalgebra of a pair. -/
def RepPair.coeCLM : π.cartan →L[ℂ] R :=
  LinearMap.toContinuousLinearMap π.cartan.val.toLinearMap

/-- The coercion. -/
@[simp]
theorem RepPair.coeCLM_apply (a : π.cartan) : π.coeCLM a = (a : R) :=
  rfl

/-- The series of one of the representations is regular. -/
theorem RepPair.isRegular_xiPair {b : Bool} (h : IsPoleBound (π.rep b) (P b) K) (i : I) :
    IsRegular (π.xiPair P K b i) (π.log b i 0) (P b i) := by
  rw [← π.incl_xiResidue]
  exact (h.isRegular_xiCartan i).map (π.incl b) Subset.rfl

/-- The regularised product of one of the representations is analytic at regular points. -/
theorem RepPair.analyticAt_incl_gCartan {b : Bool} (h : IsPoleBound (π.rep b) (P b) K) {η : ℂ}
    (hη : η = 1 ∨ η = -1) (i : I) {u : ℂ} (hu : u ∈ regSet η (P b i)) :
    AnalyticAt ℂ (fun z => π.incl b (gCartan (π.rep b) (P b) K η i z)) u :=
  ((LinearMap.toContinuousLinearMap (π.incl b).toLinearMap).analyticAt _).comp
    ((h.isRegular_xiCartan i).analyticAt_regProd hη hu)

variable {s : ℂ} (hħ : ħ ≠ 0) (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
  (hs : IsGenericShift (P true) (P false) s)

include hħ h hs

/-- **The Cartan subalgebra of the tensor product lies in that of the pair.** -/
theorem RepPair.cartan_tensorHom_le :
    GTL.cartan (tensorHom hħ (h true) (h false) π.commute hs) ≤ π.cartan := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨⟨i, r⟩, rfl⟩
  simp only [tensorHom_xi, tensorXi, shiftedSeq, SetLike.mem_coe]
  have hmem : ∀ b r, xiSeq (π.rep b) i r ∈ π.cartan := fun b r =>
    Algebra.subset_adjoin ⟨(b, i, r), rfl⟩
  have hev : ∀ b f, evalSeq (xiSeq (π.rep b) i) f ∈ π.cartan := fun b f => by
    rw [show xiSeq (π.rep b) i = fun r => π.cartan.val (⟨_, hmem b r⟩ : π.cartan) from rfl]
    exact (map_evalSeq π.cartan.val.toLinearMap (fun r => (⟨_, hmem b r⟩ : π.cartan)) f) ▸
      SetLike.coe_mem _
  exact add_mem (add_mem (hev true _) (hmem false r))
    (π.cartan.smul_mem (sum_mem fun p _ => mul_mem (hev true _) (hmem false _)) ħ)

/-- The Cartan subalgebra of the tensor product inside that of the pair. -/
def RepPair.tensorIncl : GTL.cartan (tensorHom hħ (h true) (h false) π.commute hs) →ₐ[ℂ] π.cartan :=
  Subalgebra.inclusion (π.cartan_tensorHom_le hħ h hs)

/-- It does not change the element. -/
@[simp]
theorem RepPair.coe_tensorIncl (a : GTL.cartan (tensorHom hħ (h true) (h false) π.commute hs)) :
    (π.tensorIncl hħ h hs a : R) = (a : R) :=
  Subalgebra.coe_inclusion _ _

/-- The residue at infinity. -/
theorem RepPair.tensorIncl_xiResidue (i : I) :
    π.tensorIncl hħ h hs (xiResidue (tensorHom hħ (h true) (h false) π.commute hs) i) =
      π.log true i 0 + π.log false i 0 := by
  rw [π.log_zero, π.log_zero, ← smul_add, xiResidue, map_smul]
  congr 1
  refine Subtype.ext ?_
  change xiSeq (tensorHom hħ (h true) (h false) π.commute hs) i 0 =
    xiSeq (π.rep true) i 0 + xiSeq (π.rep false) i 0
  simp [tensorHom_xi, tensorXi, shiftedSeq, ← evalSeq_X_pow (xiSeq (π.rep true) i) 0]

/-- **The series of the tensor product.** -/
theorem RepPair.tensorIncl_xiCartan (i : I) {u : ℂ}
    (hu : u ∉ (P true i).image (· + s) ∪ P false i) :
    π.tensorIncl hħ h hs (xiCartan (tensorHom hħ (h true) (h false) π.commute hs)
        (fun j => (P true j).image (· + s) ∪ P false j) K i u) =
      π.xiPair P K true i (u - s) * π.xiPair P K false i u := by
  simp only [Finset.mem_union, mem_image, not_or, not_exists, not_and] at hu
  refine Subtype.ext ?_
  rw [π.coe_tensorIncl, coe_xiCartan, MulMemClass.coe_mul,
    xiVal_tensorHom hħ (h true) (h false) π.commute hs i
      (fun hp => hu.1 _ hp (sub_add_cancel u s)) hu.2, RepPair.xiPair, RepPair.xiPair,
    RepPair.coe_incl, RepPair.coe_incl, coe_xiCartan, coe_xiCartan]

/-- **The regularised products of the tensor product.** -/
theorem RepPair.tensorIncl_gCartan {η : ℂ} (hη : η = 1 ∨ η = -1) (i : I) {u : ℂ}
    (hu : u ∈ regSet η ((P true i).image (· + s) ∪ P false i)) :
    π.tensorIncl hħ h hs (gCartan (tensorHom hħ (h true) (h false) π.commute hs)
        (fun j => (P true j).image (· + s) ∪ P false j) K η i u) =
      π.incl true (gCartan (π.rep true) (P true) K η i (u - s)) *
        π.incl false (gCartan (π.rep false) (P false) K η i u) := by
  obtain ⟨hu₁, hu₂⟩ := mem_regSet_of_union hu
  rw [gCartan, ← ((isPoleBound_tensorHom hħ (h true) (h false) π.commute hs).isRegular_xiCartan
      i).regProd_map (π.tensorIncl hħ h hs) hη hu, π.tensorIncl_xiResidue,
    regProd_congr hu fun z hz => π.tensorIncl_xiCartan hħ h hs i hz,
    ((π.isRegular_xiPair (h true) i).comp_sub_const s).regProd_mul
      (π.isRegular_xiPair (h false) i) hη (fun n hn => hu n (mem_union_left _ hn)) hu₂,
    regProd_comp_sub_const, RepPair.regProd_xiPair h true i hη hu₁,
    RepPair.regProd_xiPair h false i hη hu₂,
    gCartan, gCartan]

omit hħ in
/-- The jets of `ξ₁_i(u - s)` at the poles of the second representation. -/
theorem RepPair.xiJet_left {i : I} {q : ℂ} (hq : q ∈ P false i) (n : ℕ) :
    xiJet ħ (xiSeq (π.rep true) i) (P true i) K (q - s) n =
      ((jet (fun z => π.xiPair P K true i (z - s)) q n : π.cartan) : R) := by
  have hqs : q - s ∉ P true i := fun hp => hs i i _ hp (by rwa [sub_add_cancel])
  have ha : AnalyticAt ℂ (fun z => π.xiPair P K true i (z - s)) q :=
    ((π.isRegular_xiPair (h true) i).analytic _ hqs).comp_of_eq (f := fun z => z - s)
      (by fun_prop) rfl
  rw [← π.coeCLM_apply, ← jet_clm π.coeCLM ha, ← (h true).jet_xiVal i s hqs]
  simp only [π.coeCLM_apply, ← coe_xiCartan]
  rfl

omit hħ in
/-- The jets of `ξ₂_i(u)` at the translated poles of the first representation. -/
theorem RepPair.xiJet_right {i : I} {p : ℂ} (hp : p ∈ P true i) (n : ℕ) :
    xiJet ħ (xiSeq (π.rep false) i) (P false i) K (p + s) n =
      ((jet (π.xiPair P K false i) (p + s) n : π.cartan) : R) := by
  have hps : p + s - 0 ∉ P false i := by simpa using hs i i p hp
  have := (h false).jet_xiVal i 0 hps n
  simp only [sub_zero] at this
  rw [← π.coeCLM_apply, ← jet_clm π.coeCLM
    ((π.isRegular_xiPair (h false) i).analytic _ (hs i i p hp)), ← this]
  simp only [π.coeCLM_apply, ← coe_xiCartan]
  rfl

/-- The part of `x⁺` of the product at a pole of the first representation. -/
theorem RepPair.xPart_tensorHom_true_left {i : I} {p : ℂ} (hp : p ∈ P true i) {l : ℕ}
    (hl : l < K) :
    xPart (tensorHom hħ (h true) (h false) π.commute hs)
        (fun j => (P true j).image (· + s) ∪ P false j) K true i (p + s) l =
      xPart (π.rep true) (P true) K true i p l := by
  have hps : ∀ q ∈ P false i, q ≠ p + s := fun q hq e => hs i i p hp (e ▸ hq)
  rw [xPart, part, evalSeq_tensorHom_x_true, sum_eq_zero fun q hq => sum_eq_zero fun n _ => by
    rw [(h false true i).evalSeq_mul_interp hq, sum_eq_zero fun m hm => by
      rw [taylor_interp (mem_union_right _ hq) (mem_range.1 hm), if_neg fun e => hps q hq e.1,
        zero_smul], mul_zero], add_zero, (h true true i).evalSeq_eq_sum]
  simp only [← taylor_apply, taylor_taylor]
  rw [sum_eq_single_of_mem p hp fun x hx hxp => sum_eq_zero fun n hn => by
    rw [taylor_interp (mem_union_left _ (mem_image_of_mem (· + s) hx)) (mem_range.1 hn),
      if_neg fun e => hxp (add_right_cancel e.1), zero_smul],
    sum_eq_single_of_mem l (mem_range.2 hl) fun n hn hnl => by
      rw [taylor_interp (mem_union_left _ (mem_image_of_mem (· + s) hp)) (mem_range.1 hn),
        if_neg fun e => hnl e.2, zero_smul],
    taylor_interp (mem_union_left _ (mem_image_of_mem (· + s) hp)) hl, if_pos ⟨rfl, rfl⟩, one_smul]
  rfl

/-- The part of `x⁺` of the product at a pole of the second representation. -/
theorem RepPair.xPart_tensorHom_true_right {i : I} {q : ℂ} (hq : q ∈ P false i) {l : ℕ}
    (hl : l < K) :
    xPart (tensorHom hħ (h true) (h false) π.commute hs)
        (fun j => (P true j).image (· + s) ∪ P false j) K true i q l =
      ∑ n ∈ range K,
        ((jet (fun z => π.xiPair P K true i (z - s)) q n : π.cartan) : R) *
          xPart (π.rep false) (P false) K true i q (n + l) := by
  rw [xPart, part, evalSeq_tensorHom_x_true, (h true true i).evalSeq_eq_sum]
  simp only [← taylor_apply, taylor_taylor]
  rw [sum_eq_zero fun x hx => sum_eq_zero fun n hn => by
    rw [taylor_interp (mem_union_left _ (mem_image_of_mem (· + s) hx)) (mem_range.1 hn),
      if_neg fun e => hs i i x hx (by rw [e.1]; exact hq), zero_smul], zero_add,
    sum_eq_single_of_mem q hq fun x hx hxq => sum_eq_zero fun n _ => by
      rw [(h false true i).evalSeq_mul_interp hx, sum_eq_zero fun m hm => by
        rw [taylor_interp (mem_union_right _ hx) (mem_range.1 hm), if_neg fun e => hxq e.1,
          zero_smul], mul_zero]]
  refine sum_congr rfl fun n _ => ?_
  rw [π.xiJet_left h hs hq, (h false true i).evalSeq_mul_interp hq,
    sum_eq_single_of_mem l (mem_range.2 hl) fun m hm hml => by
      rw [taylor_interp (mem_union_right _ hq) (mem_range.1 hm), if_neg fun e => hml e.2,
        zero_smul],
    taylor_interp (mem_union_right _ hq) hl, if_pos ⟨rfl, rfl⟩, one_smul]
  rfl

/-- The part of `x⁻` of the product at a pole of the second representation. -/
theorem RepPair.xPart_tensorHom_false_right {i : I} {q : ℂ} (hq : q ∈ P false i) {l : ℕ}
    (hl : l < K) :
    xPart (tensorHom hħ (h true) (h false) π.commute hs)
        (fun j => (P true j).image (· + s) ∪ P false j) K false i q l =
      xPart (π.rep false) (P false) K false i q l := by
  rw [xPart, part, evalSeq_tensorHom_x_false, sum_eq_zero fun x hx => sum_eq_zero fun n _ => by
    rw [(h true false i).evalSeq_mul_interp hx]
    simp only [← taylor_apply, taylor_taylor]
    rw [sum_eq_zero fun m hm => by
      rw [taylor_interp (mem_union_left _ (mem_image_of_mem (· + s) hx)) (mem_range.1 hm),
        if_neg fun e => hs i i x hx (by rw [e.1]; exact hq), zero_smul], mul_zero],
    add_zero, (h false false i).evalSeq_eq_sum,
    sum_eq_single_of_mem q hq fun x hx hxq => sum_eq_zero fun n hn => by
      rw [taylor_interp (mem_union_right _ hx) (mem_range.1 hn), if_neg fun e => hxq e.1,
        zero_smul],
    sum_eq_single_of_mem l (mem_range.2 hl) fun n hn hnl => by
      rw [taylor_interp (mem_union_right _ hq) (mem_range.1 hn), if_neg fun e => hnl e.2,
        zero_smul],
    taylor_interp (mem_union_right _ hq) hl, if_pos ⟨rfl, rfl⟩, one_smul]
  rfl

/-- The part of `x⁻` of the product at a pole of the first representation. -/
theorem RepPair.xPart_tensorHom_false_left {i : I} {p : ℂ} (hp : p ∈ P true i) {l : ℕ}
    (hl : l < K) :
    xPart (tensorHom hħ (h true) (h false) π.commute hs)
        (fun j => (P true j).image (· + s) ∪ P false j) K false i (p + s) l =
      ∑ n ∈ range K, ((jet (π.xiPair P K false i) (p + s) n : π.cartan) : R) *
        xPart (π.rep true) (P true) K false i p (n + l) := by
  have hps : ∀ x ∈ P false i, x ≠ p + s := fun x hx e => hs i i p hp (e ▸ hx)
  rw [xPart, part, evalSeq_tensorHom_x_false, (h false false i).evalSeq_eq_sum,
    sum_eq_zero fun x hx => sum_eq_zero fun n hn => by
      rw [taylor_interp (mem_union_right _ hx) (mem_range.1 hn), if_neg fun e => hps x hx e.1,
        zero_smul], zero_add]
  rw [sum_eq_single_of_mem p hp fun x hx hxp => sum_eq_zero fun n _ => by
    rw [(h true false i).evalSeq_mul_interp hx]
    simp only [← taylor_apply, taylor_taylor]
    rw [sum_eq_zero fun m hm => by
      rw [taylor_interp (mem_union_left _ (mem_image_of_mem (· + s) hx)) (mem_range.1 hm),
        if_neg fun e => hxp (add_right_cancel e.1), zero_smul], mul_zero]]
  refine sum_congr rfl fun n _ => ?_
  rw [π.xiJet_right h hs hp, (h true false i).evalSeq_mul_interp hp]
  simp only [← taylor_apply, taylor_taylor]
  rw [sum_eq_single_of_mem l (mem_range.2 hl) fun m hm hml => by
      rw [taylor_interp (mem_union_left _ (mem_image_of_mem (· + s) hp)) (mem_range.1 hm),
        if_neg fun e => hml e.2, zero_smul],
    taylor_interp (mem_union_left _ (mem_image_of_mem (· + s) hp)) hl, if_pos ⟨rfl, rfl⟩, one_smul]
  rfl

/-- The currents of the product near a pole. -/
theorem RepPair.jet_current_tensorHom (ε : Bool) {i : I}
    (hP : Complex.IsNonCongruent (((P true i).image (· + s) ∪ P false i : Finset ℂ) : Set ℂ))
    (k : ℤ) {p : ℂ} (hp : p ∈ (P true i).image (· + s) ∪ P false i)
    (l : ℕ) :
    AnalyticAt ℂ (fun u => cycExp (k * u) •
        (π.incl true (gCartan (π.rep true) (P true) K (sgn ε) i (u - s)) *
          π.incl false (gCartan (π.rep false) (P false) K (sgn ε) i u))) p ∧
      jet (fun u => (current (tensorHom hħ (h true) (h false) π.commute hs)
          (fun j => (P true j).image (· + s) ∪ P false j) K ε i k u : R)) p l =
        ((jet (fun u => cycExp (k * u) •
          (π.incl true (gCartan (π.rep true) (P true) K (sgn ε) i (u - s)) *
           π.incl false (gCartan (π.rep false) (P false) K (sgn ε) i u))) p l : π.cartan) : R) := by
  have hη := sgn_eq_one_or ε
  have hreg := mem_regSet_of_mem hP hη hp
  obtain ⟨h₁, h₂⟩ := mem_regSet_of_union hreg
  have ha : AnalyticAt ℂ (fun u => cycExp (k * u) •
      (π.incl true (gCartan (π.rep true) (P true) K (sgn ε) i (u - s)) *
        π.incl false (gCartan (π.rep false) (P false) K (sgn ε) i u))) p :=
    ((analyticAt_cycExp _).comp_of_eq (f := fun u => (k : ℂ) * u) (by fun_prop) rfl).fun_smul
      (((π.analyticAt_incl_gCartan (h true) hη i h₁).comp_of_eq (f := fun u => u - s)
        (by fun_prop) rfl).fun_mul (π.analyticAt_incl_gCartan (h false) hη i h₂))
  refine ⟨ha, ?_⟩
  rw [← π.coeCLM_apply, ← jet_clm π.coeCLM ha]
  refine jet_congr ?_ l
  filter_upwards [(isOpen_regSet hη _).mem_nhds hreg] with u hu
  rw [π.coeCLM_apply, ← π.tensorIncl_gCartan hħ h hs hη i hu]
  rfl

/-- **The loop current `X⁺_{i,k}` of the tensor product.** -/
theorem RepPair.loopX_tensorHom_true (c : Bool → I → ℂ) {i : I}
    (hP : Complex.IsNonCongruent (((P true i).image (· + s) ∪ P false i : Finset ℂ) : Set ℂ))
    (k : ℤ) :
    loopX (tensorHom hħ (h true) (h false) π.commute hs)
        (fun j => (P true j).image (· + s) ∪ P false j) K c true i k = (c true i * ħ) •
      (applyFun (π.rep true) (P true) K true i (fun u => ((cycExp (k * (u + s)) •
          (π.incl true (gCartan (π.rep true) (P true) K 1 i u) *
            π.incl false (gCartan (π.rep false) (P false) K 1 i (u + s))) : π.cartan) : R)) +
        applyFun (π.rep false) (P false) K true i (fun u => ((cycExp (k * u) •
          (π.incl true (gCartan (π.rep true) (P true) K 1 i (u - s)) *
            π.xiPair P K true i (u - s) *
            π.incl false (gCartan (π.rep false) (P false) K 1 i u)) : π.cartan) : R))) := by
  rw [loopX, applyFun, applyFun, applyFun, sum_union (hs.disjoint i i),
    sum_image fun x _ y _ e => add_right_cancel e]
  congr 2
  · refine sum_congr rfl fun p hp => sum_congr rfl fun l hl => ?_
    obtain ⟨ha, hj⟩ := π.jet_current_tensorHom hħ h hs true hP k
      (mem_union_left _ (mem_image_of_mem (· + s) hp)) l
    rw [hj, π.xPart_tensorHom_true_left hħ h hs hp (mem_range.1 hl), ← π.coeCLM_apply,
      ← jet_clm π.coeCLM ha, ← jet_comp_add_const ((π.coeCLM.analyticAt _).fun_comp ha)]
    simp only [RepPair.coeCLM_apply, add_sub_cancel_right, sgn, if_true]
  · refine sum_congr rfl fun q hq => ?_
    have hqs : q - s ∉ P true i := fun hp => hs i i _ hp (by rwa [sub_add_cancel])
    have hG : AnalyticAt ℂ (fun z => π.xiPair P K true i (z - s)) q :=
      ((π.isRegular_xiPair (h true) i).analytic _ hqs).comp_of_eq (f := fun z => z - s)
        (by fun_prop) rfl
    have ha := (π.jet_current_tensorHom hħ h hs true hP k (mem_union_right _ hq) 0).1
    rw [sum_congr rfl fun l hl => by
      rw [(π.jet_current_tensorHom hħ h hs true hP k (mem_union_right _ hq) l).2,
        π.xPart_tensorHom_true_right hħ h hs hq (mem_range.1 hl)],
      sum_mul_sum_mul_shift (x := fun n => xPart (π.rep false) (P false) K true i q n)
        fun n hn => part_eq_zero fun _ => hn]
    refine sum_congr rfl fun N _ => ?_
    simp only [← MulMemClass.coe_mul, ← AddSubmonoidClass.coe_finsetSum, ← jet_mul ha hG]
    rw [← π.coeCLM_apply, ← jet_clm π.coeCLM (ha.fun_mul hG)]
    simp only [RepPair.coeCLM_apply, sgn, if_true, smul_mul_assoc, mul_right_comm]

/-- **The loop current `X⁻_{i,k}` of the tensor product.** -/
theorem RepPair.loopX_tensorHom_false (c : Bool → I → ℂ) {i : I}
    (hP : Complex.IsNonCongruent (((P true i).image (· + s) ∪ P false i : Finset ℂ) : Set ℂ))
    (k : ℤ) :
    loopX (tensorHom hħ (h true) (h false) π.commute hs)
        (fun j => (P true j).image (· + s) ∪ P false j) K c false i k = (c false i * ħ) •
      (applyFun (π.rep true) (P true) K false i (fun u => ((cycExp (k * (u + s)) •
          (π.xiPair P K false i (u + s) *
            π.incl false (gCartan (π.rep false) (P false) K (-1) i (u + s)) *
            π.incl true (gCartan (π.rep true) (P true) K (-1) i u)) : π.cartan) : R)) +
        applyFun (π.rep false) (P false) K false i (fun u => ((cycExp (k * u) •
          (π.incl true (gCartan (π.rep true) (P true) K (-1) i (u - s)) *
            π.incl false (gCartan (π.rep false) (P false) K (-1) i u)) : π.cartan) : R))) := by
  rw [loopX, applyFun, applyFun, applyFun, sum_union (hs.disjoint i i),
    sum_image fun x _ y _ e => add_right_cancel e]
  congr 2
  · refine sum_congr rfl fun p hp => ?_
    have hp' : p + s ∈ (P true i).image (· + s) ∪ P false i :=
      mem_union_left _ (mem_image_of_mem (· + s) hp)
    have hG : AnalyticAt ℂ (π.xiPair P K false i) (p + s) :=
      (π.isRegular_xiPair (h false) i).analytic _ (hs i i p hp)
    have ha := (π.jet_current_tensorHom hħ h hs false hP k hp' 0).1
    rw [sum_congr rfl fun l hl => by
      rw [(π.jet_current_tensorHom hħ h hs false hP k hp' l).2,
        π.xPart_tensorHom_false_left hħ h hs hp (mem_range.1 hl)],
      sum_mul_sum_mul_shift (x := fun n => xPart (π.rep true) (P true) K false i p n)
        fun n hn => part_eq_zero fun _ => hn]
    refine sum_congr rfl fun N _ => ?_
    simp only [← MulMemClass.coe_mul, ← AddSubmonoidClass.coe_finsetSum, ← jet_mul ha hG]
    rw [← π.coeCLM_apply, ← jet_clm π.coeCLM (ha.fun_mul hG),
      ← jet_comp_add_const ((π.coeCLM.analyticAt _).fun_comp (ha.fun_mul hG))]
    simp only [RepPair.coeCLM_apply, sgn, Bool.false_eq_true, if_false, smul_mul_assoc,
      add_sub_cancel_right]
    congr 2
    funext u
    congr 2
    ring
  · refine sum_congr rfl fun q hq => sum_congr rfl fun l hl => ?_
    obtain ⟨ha, hj⟩ := π.jet_current_tensorHom hħ h hs false hP k (mem_union_right _ hq) l
    rw [hj, π.xPart_tensorHom_false_right hħ h hs hq (mem_range.1 hl), ← π.coeCLM_apply,
      ← jet_clm π.coeCLM ha]
    simp only [RepPair.coeCLM_apply, sgn, Bool.false_eq_true, if_false]

end QuantumGroup.GTL
