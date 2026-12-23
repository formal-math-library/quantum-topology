/-
The trace along a coil of the twisted braid representation.
-/
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Canon.Lemmas.Braid.Coil
import Canon.Lemmas.Lie.Cabling.Contraction
import Canon.Lemmas.StrandChord.BraidRepStabilise
import Canon.Lemmas.StrandChord.CoilClosure
import Canon.Lemmas.StrandChord.LieWeight.QuantumTrace
import Canon.Lemmas.StrandChord.LieWeight.Trace

/-!
# The trace along a coil

Let `R = ∑ α ⊗ β` be the twisted R-matrix and `κ` a series over `U(g)` such that `M = ∑ β κ α`
has central coefficients.  The copies of `κ` in all the factors times the twisted image of the
coil on `m + 1` strands multiply along the cycle of the coil to `κ M ^ m`
(`StrandChord.mulCycle_copiesProd_coil`), and the trace of this product of operators is the trace
of `κ M ^ m` (`StrandChord.trace_copiesProd_coil`).  On an irreducible module over an algebraically
closed field it is `θ ^ m` times the trace of `κ` for a scalar series `θ`
(`StrandChord.exists_trace_copiesProd_coil`).
-/

open scoped TensorProduct
open SemidirectProduct Braid Braid.BraidGroup UniversalEnvelopingAlgebra

noncomputable section

namespace StrandChord

universe u v

section Cycle

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

variable (k g) in
/-- The product of the factors along the cycle of the coil: the first, then the others from the
last to the second. -/
def mulCycle (n : ℕ) :
    (⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g) →ₗ[k]
      UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin k (n + 1)
    (UniversalEnvelopingAlgebra k g)).domDomCongr (Equiv.neg (Fin (n + 1))))

/-- Negation of a nonzero number of `Fin (n + 1)` reverses the order. -/
theorem neg_succ_eq_succ_rev {n : ℕ} (j : Fin n) : -(j.succ : Fin (n + 1)) = (Fin.rev j).succ := by
  refine Fin.ext ?_
  rw [Fin.val_neg', Fin.val_succ, Fin.val_succ, Fin.val_rev, Nat.mod_eq_of_lt] <;> omega

/-- The product along the cycle of a pure tensor. -/
theorem mulCycle_tprod {n : ℕ} (m : Fin (n + 1) → UniversalEnvelopingAlgebra k g) :
    mulCycle k g n (PiTensorProduct.tprod k m) =
      m 0 * (List.ofFn fun j : Fin n => m (Fin.rev j).succ).prod := by
  simp [mulCycle, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, neg_succ_eq_succ_rev]

/-- The first and the last factor lie over the two factors, in the other order. -/
def far (n : ℕ) : Fin (n + 2) → Option (Fin 2) := fun c =>
  if c = 0 then some 1 else if c = Fin.last (n + 1) then some 0 else none

/-- One more step along the cycle multiplies the first factor by a contraction. -/
theorem mulCycle_addLast {n : ℕ} (a : ⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g)
    (c : UniversalEnvelopingAlgebra k g) (z : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    mulCycle k g (n + 1) (pull k g (BraidRep.addLast (n + 1)) a *
        (factor k g (Fin.last (n + 1)) c * pull k g (far n) z)) =
      mulCycle k g n (a * factor k g 0
        (mulThree k g (factor k g 1 c * pull k g ![some 1, none, some 0] z))) := by
  induction a using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | smul_tprod s y =>
  induction z using PiTensorProduct.induction_on with
  | add x z hx hz => simp only [map_add, mul_add, hx, hz]
  | smul_tprod r w =>
  have h1 := pull_tprod_of_injective k g (BraidRep.addLast (n + 1)) Fin.castSucc
    (fun c j => by
      induction c using Fin.lastCases with
      | last => simp [BraidRep.addLast_last, (Fin.castSucc_lt_last j).ne']
      | cast i => simp [BraidRep.addLast_castSucc]) y
  have h2 := pull_tprod_of_injective k g (far n) ![Fin.last (n + 1), 0]
    (fun c j => by
      unfold far
      rcases eq_or_ne c 0 with rfl | h0
      · fin_cases j <;> simp [Fin.last_pos.ne]
      · rcases eq_or_ne c (Fin.last (n + 1)) with rfl | hL
        · fin_cases j <;> simp [Fin.last_pos.ne']
        · fin_cases j <;> simp [h0, hL]) w
  have h3 := pull_tprod_of_injective k g (![some 1, none, some 0] : Fin 3 → Option (Fin 2))
    ![2, 0] (by decide) w
  simp only [map_smul, h1, h2, h3, mul_smul_comm, smul_mul_assoc]
  refine congrArg (r • ·) (congrArg (s • ·) ?_)
  show mulCycle k g (n + 1) (_ * (PiTensorProduct.tprod k (Pi.mulSingle (Fin.last (n + 1)) c) * _))
    = mulCycle k g n (_ * PiTensorProduct.tprod k (Pi.mulSingle (0 : Fin (n + 1))
      (mulThree k g (PiTensorProduct.tprod k (Pi.mulSingle (1 : Fin 3) c) * _))))
  simp only [PiTensorProduct.tprod_mul_tprod, mulThree_tprod, mulCycle_tprod]
  rw [List.ofFn_succ]
  have hfun : ∀ i : Fin n, (UniversalEnvelopingAlgebra.pullFun (BraidRep.addLast (n + 1)) y *
      (Pi.mulSingle (M := fun _ : Fin (n + 2) => UniversalEnvelopingAlgebra k g)
          (Fin.last (n + 1)) c * UniversalEnvelopingAlgebra.pullFun (far n) w) :
        Fin (n + 2) → UniversalEnvelopingAlgebra k g)
        (Fin.rev i.succ).succ = y (Fin.rev i).succ := fun i => by
    rw [Fin.rev_succ, Fin.succ_castSucc]
    have h1 : ((Fin.rev i).succ.castSucc : Fin (n + 2)) ≠ Fin.last (n + 1) :=
      (Fin.castSucc_lt_last _).ne
    have h2 : ((Fin.rev i).succ.castSucc : Fin (n + 2)) ≠ 0 := fun e =>
      Fin.succ_ne_zero _ (Fin.castSucc_injective _ (e.trans Fin.castSucc_zero.symm))
    simp [-Fin.castSucc_succ, UniversalEnvelopingAlgebra.pullFun, far, BraidRep.addLast_castSucc,
      h1, h2]
  rw [congrArg List.ofFn (funext hfun)]
  have hl : (Fin.last (n + 1) : Fin (n + 2)) ≠ 0 := Fin.last_pos.ne'
  have h0 : BraidRep.addLast (n + 1) (0 : Fin (n + 2)) = some 0 :=
    BraidRep.addLast_castSucc (n + 1) 0
  simp [UniversalEnvelopingAlgebra.pullFun, far, BraidRep.addLast_last, hl, hl.symm, h0, mul_assoc]

/-- A central element in the first factor leaves the product along the cycle. -/
theorem mulCycle_mul_factor {n : ℕ} (a : ⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g)
    {z : UniversalEnvelopingAlgebra k g}
    (hz : z ∈ Subalgebra.center k (UniversalEnvelopingAlgebra k g)) :
    mulCycle k g n (a * factor k g 0 z) = mulCycle k g n a * z := by
  induction a using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | smul_tprod s y =>
    simp only [map_smul, smul_mul_assoc]
    refine congrArg (s • ·) ?_
    show mulCycle k g n (_ * PiTensorProduct.tprod k (Pi.mulSingle (0 : Fin (n + 1)) z)) = _
    rw [PiTensorProduct.tprod_mul_tprod, mulCycle_tprod, mulCycle_tprod]
    simp [mul_assoc, Subalgebra.mem_center_iff.mp hz]

end Cycle

section Coil

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {d : ℕ}
  {b : Fin d → g} (hx : Raw.IsInvariantFamily k fun a => UniversalEnvelopingAlgebra.ι k (b a))
  [Algebra ℚ k] {Φ : CompletedChordAlgebra k (Fin 3)} (h : IsAssociator k Φ)
  {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
  (hΦ : ∀ m, PowerSeries.coeff m (CompletedChordAlgebra.lieWeightSeries k hx Φ) ∈
    invariants k g 3)
  (ht : ∀ z : g, ⁅z, ∑ a, b a ⊗ₜ[k] b a⁆ = 0)
  (hJ : twistedAssociator k g F⁻¹ (CompletedChordAlgebra.lieWeightSeries k hx Φ) = 1)
  (R : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
  (hR : R.val = PowerSeries.map
      (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom F.val *
    expHalf k g (∑ a, b a ⊗ₜ[k] b a) * (F⁻¹).val)

include hΦ ht hJ hR

/-- A further strand does not change the twisted representation of a braid. -/
theorem left_twistedBraidRep_inclSucc (n : ℕ) (β : BraidGroup n) :
    (twistedBraidRep hx h F (n + 1) (inclSucc n β)).left =
      seriesPullU k g (BraidRep.addLast n) (twistedBraidRep hx h F n β).left := by
  have hright : ∀ m (γ : BraidGroup m), (twistedBraidRep hx h F m γ).right = toPerm m γ := by
    intro m γ
    rw [twistedBraidRep_apply]
    simp
  let ψ : BraidGroup n →*
      (PowerSeries (⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g))ˣ
        ⋊[seriesPermAut k g (Fin (n + 1))] Equiv.Perm (Fin (n + 1)) :=
    { toFun := fun γ => ⟨seriesPullU k g (BraidRep.addLast n) (twistedBraidRep hx h F n γ).left,
        toPerm (n + 1) (inclSucc n γ)⟩
      map_one' := SemidirectProduct.ext (by simp) (by simp)
      map_mul' := fun γ δ => SemidirectProduct.ext (by
        simp only [map_mul, SemidirectProduct.mul_left, hright]
        refine congrArg (_ * ·) ?_
        rw [seriesPermAut_seriesPullU k g _ _
            (fun c => (BraidRep.addLast n c).map (toPerm n γ).symm)
            (BraidRep.addLast_toPerm n γ)]
        exact seriesPullU_seriesPullU k g _ _ (fun c => by
          cases BraidRep.addLast n c <;> rfl) _) (by simp) }
  suffices key : (twistedBraidRep hx h F (n + 1)).comp (inclSucc n) = ψ from
    congrArg SemidirectProduct.left (DFunLike.congr_fun key β)
  refine BraidGroup.hom_ext fun i => SemidirectProduct.ext ?_ (hright _ _)
  have hi := i.isLt
  have hs : ∀ c, BraidRep.addLast n ((adjSwap (n + 1) ⟨i.val, by omega⟩).symm c) =
      (BraidRep.addLast n c).map (adjSwap n i).symm := by
    have := BraidRep.addLast_toPerm n (σ i)
    rwa [inclSucc_σ, toPerm_σ, toPerm_σ] at this
  show (twistedBraidRep hx h F (n + 1) (inclSucc n (σ i))).left =
    seriesPullU k g _ (twistedBraidRep hx h F n (σ i)).left
  rw [inclSucc_σ, twistedBraidRep_σ hx h hΦ ht hJ R hR, twistedBraidRep_σ hx h hΦ ht hJ R hR,
    SemidirectProduct.mul_left, SemidirectProduct.mul_left]
  simp only [SemidirectProduct.left_inr, SemidirectProduct.right_inr, SemidirectProduct.left_inl,
    one_mul]
  rw [← seriesPullU_seriesPullU k g (BraidRep.pair n i.val) (BraidRep.addLast n)
    (BraidRep.addLast_bind_pair n i.val (by omega))]
  rw [seriesPermAut_seriesPullU k g _ _
      (fun c => (BraidRep.addLast n c).map (adjSwap n i).symm) hs]
  exact (seriesPullU_seriesPullU k g _ _ (fun c => by
    cases BraidRep.addLast n c <;> rfl) _).symm

/-- The coil is the coil on one strand fewer times `R` between the first and the last strand. -/
theorem left_twistedBraidRep_coil_succ (n : ℕ) :
    (twistedBraidRep hx h F (n + 2) (BraidRep.coil (n + 1))).left =
      seriesPullU k g (BraidRep.addLast (n + 1))
          (twistedBraidRep hx h F (n + 1) (BraidRep.coil n)).left *
        seriesPullU k g (far n) R := by
  have hright : (twistedBraidRep hx h F (n + 2) (inclSucc (n + 1) (BraidRep.coil n))).right =
      toPerm (n + 2) (inclSucc (n + 1) (BraidRep.coil n)) := by
    rw [twistedBraidRep_apply]
    simp
  rw [BraidRep.coil_succ, map_mul, SemidirectProduct.mul_left,
    left_twistedBraidRep_inclSucc hx h hΦ ht hJ R hR, hright,
    twistedBraidRep_σ hx h hΦ ht hJ R hR]
  refine congrArg (_ * ·) ?_
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    SemidirectProduct.left_inl, one_mul]
  rw [← MulAut.mul_apply, ← map_mul]
  refine seriesPermAut_seriesPullU k g _ _ _ (fun c => ?_) R
  have hγ : toPerm (n + 2) (inclSucc (n + 1) (BraidRep.coil n)) *
      adjSwap (n + 2) (Fin.last n) = finRotate (n + 2) := by
    rw [← BraidRep.toPerm_coil, BraidRep.coil_succ, map_mul, toPerm_σ]
  rw [hγ]
  unfold BraidRep.pair far
  induction c using Fin.cases with
  | zero =>
    rw [show (finRotate (n + 2)).symm 0 = Fin.last (n + 1) by
      rw [Equiv.symm_apply_eq, finRotate_last]]
    rw [if_pos rfl, if_neg (by simp), if_pos (by simp)]
  | succ j =>
    rw [show (finRotate (n + 2)).symm j.succ = j.castSucc by
      rw [Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]]
    rw [if_neg (Fin.succ_ne_zero j), Fin.val_castSucc]
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · rw [if_pos rfl, if_pos (Fin.succ_last n)]
    · have hj' := Fin.val_lt_last hj
      rw [if_neg (by simp only [Fin.val_last]; omega), if_neg (by simp only [Fin.val_last]; omega),
        if_neg (fun e => hj (Fin.succ_injective _ (e.trans (Fin.succ_last n).symm)))]

/-- **The product along the coil.**  It is `κ M ^ m` for `M = ∑ β κ α` with central
coefficients. -/
theorem mulCycle_copiesProd_coil (κ : (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ)
    (hM : ∀ e, PowerSeries.coeff e (seriesContraction k g κ.val R) ∈
      Subalgebra.center k (UniversalEnvelopingAlgebra k g)) (m : ℕ) :
    PowerSeries.mapCoeffs (mulCycle k g m)
        (copiesProd k g (Units.map (PowerSeries.map (factor k g (0 : Fin 1)).toRingHom).toMonoidHom
            κ) (m + 1) (m + 1) *
          (twistedBraidRep hx h F (m + 1) (BraidRep.coil m)).left).val =
      κ.val * seriesContraction k g κ.val R ^ m := by
  set x := Units.map (PowerSeries.map (factor k g (0 : Fin 1)).toRingHom).toMonoidHom κ
  induction m with
  | zero =>
    rw [BraidRep.coil_zero, map_one, SemidirectProduct.one_left, mul_one, pow_zero, mul_one,
      copiesProd, copiesProd, one_mul]
    show PowerSeries.mapCoeffs _ (PowerSeries.map (pull k g (only 1 0)).toRingHom
      (PowerSeries.map (factor k g (0 : Fin 1)).toRingHom κ.val)) = _
    rw [map_pull_factor (only 1 0) 0 0 (by decide)]
    ext e
    show mulCycle k g 0 (PiTensorProduct.tprod k (Pi.mulSingle (0 : Fin 1) _)) = _
    simp [mulCycle_tprod]
  | succ m ih =>
    have hcopies : ∀ j ≤ m + 1, seriesPullU k g (BraidRep.addLast (m + 1))
        (copiesProd k g x (m + 1) j) = copiesProd k g x (m + 2) j := by
      intro j hj
      induction j with
      | zero => exact map_one _
      | succ j ihj =>
        rw [copiesProd, copiesProd, map_mul, ihj (by omega)]
        refine congrArg (_ * ·) (seriesPullU_seriesPullU k g _ _ (fun c => ?_) x)
        induction c using Fin.lastCases with
        | last => simp [BraidRep.addLast_last, only]; omega
        | cast i => simp [BraidRep.addLast_castSucc, only]
    have hy : copiesProd k g x (m + 2) (m + 2) *
        (twistedBraidRep hx h F (m + 2) (BraidRep.coil (m + 1))).left =
        seriesPullU k g (BraidRep.addLast (m + 1)) (copiesProd k g x (m + 1) (m + 1) *
            (twistedBraidRep hx h F (m + 1) (BraidRep.coil m)).left) *
          (seriesPullU k g (only (m + 2) (m + 1)) x * seriesPullU k g (far m) R) := by
      rw [left_twistedBraidRep_coil_succ hx h hΦ ht hJ R hR, copiesProd, ← hcopies _ le_rfl,
        map_mul]
      simp only [mul_assoc]
      refine congrArg (_ * ·) ?_
      rw [← mul_assoc, ← mul_assoc]
      refine congrArg (· * _) (commute_seriesPullU_of_disjoint k g _ _ (fun c => ?_) x _).eq
      induction c using Fin.lastCases with
      | last => exact Or.inr (BraidRep.addLast_last _)
      | cast i => exact Or.inl (if_neg (by simp; omega))
    rw [hy, pow_succ, ← mul_assoc κ.val, ← ih]
    generalize copiesProd k g x (m + 1) (m + 1) *
      (twistedBraidRep hx h F (m + 1) (BraidRep.coil m)).left = Y
    simp only [Units.val_mul, val_seriesPullU]
    show PowerSeries.mapCoeffs _ (_ * (PowerSeries.map _ (PowerSeries.map _ κ.val) * _)) = _
    rw [map_pull_factor (only (m + 2) (m + 1)) 0 (Fin.last (m + 1))
      (fun c => by simp [only, Fin.ext_iff])]
    ext e
    simp only [PowerSeries.mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mul, PowerSeries.coeff_map, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Eq.trans ?_ (mulCycle_mul_factor _ (hM p.2))
    simp only [seriesContraction, PowerSeries.mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_map, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun q _ => mulCycle_addLast _ _ _

end Coil

section Trace

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L] {V : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (η : UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K V)

/-- The trace of operators followed by the move of the coil is the trace of the product along the
cycle. -/
theorem trace_tensorEnd_mul_permEnd_finRotate {n : ℕ}
    (w : ⨂[K] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra K L) :
    LinearMap.trace K _ (tensorEnd η w * permEnd (finRotate (n + 1))) =
      LinearMap.trace K V (η (mulCycle K L n w)) := by
  induction w using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | smul_tprod r m =>
    simp only [map_smul, smul_mul_assoc]
    refine congrArg (r • ·) ?_
    have hneg : Function.Injective fun j : Fin (n + 1) => -j := neg_injective
    rw [trace_tensorEnd_tprod_mul_permEnd η (finRotate (n + 1)) m (k := 1) (comp := fun _ => 0)
      (o := fun _ => List.ofFn fun j : Fin (n + 1) => -j)
      (fun a i => iff_of_true (List.mem_ofFn.mpr ⟨-a, neg_neg a⟩) (Subsingleton.elim _ _))
      (fun _ => List.nodup_ofFn.mpr hneg) (fun _ => by simp) (fun _ => ?_), Fin.prod_univ_one,
      List.map_ofFn, mulCycle_tprod, List.ofFn_succ]
    · rw [List.prod_cons, map_mul η, map_list_prod η, List.map_ofFn]
      refine congrArg (LinearMap.trace K V) (congrArg₂ (· * ·) ?_ ?_)
      · exact congrArg (fun a => η (m a)) (neg_zero (G := Fin (n + 1)))
      · exact congrArg (fun f => (List.ofFn f).prod)
          (funext fun j => congrArg (fun a => η (m a)) (neg_succ_eq_succ_rev j))
    · refine List.ext_getElem (by simp) fun j hj _ => ?_
      rw [List.getElem_map, List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn,
        Equiv.symm_apply_eq, finRotate_apply]
      have e : (⟨(j + 1) % (List.ofFn fun j : Fin (n + 1) => -j).length % (n + 1),
          Nat.mod_lt _ n.succ_pos⟩ : Fin (n + 1)) = ⟨j, by simpa using hj⟩ + 1 :=
        Fin.ext (by simp [Fin.val_add])
      simp only [List.length_ofFn, Nat.mod_mod] at e ⊢
      rw [show (⟨(j + 1) % (n + 1), _⟩ : Fin (n + 1)) = ⟨j, by simpa using hj⟩ + 1 from e]
      abel

variable [Algebra ℚ K] {d : ℕ} {b : Fin d → L}
  (hx : Raw.IsInvariantFamily K fun a => UniversalEnvelopingAlgebra.ι K (b a))
  {Φ : CompletedChordAlgebra K (Fin 3)} (h : IsAssociator K Φ)
  {F : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K L))ˣ}
  (hΦ : ∀ m, PowerSeries.coeff m (CompletedChordAlgebra.lieWeightSeries K hx Φ) ∈
    invariants K L 3)
  (ht : ∀ z : L, ⁅z, ∑ a, b a ⊗ₜ[K] b a⁆ = 0)
  (hJ : twistedAssociator K L F⁻¹ (CompletedChordAlgebra.lieWeightSeries K hx Φ) = 1)
  (R : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K L))ˣ)
  (hR : R.val = PowerSeries.map
      (pull K L (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom F.val *
    expHalf K L (∑ a, b a ⊗ₜ[K] b a) * (F⁻¹).val)

include hΦ ht hJ hR in
/-- **The trace along the coil.**  It is the trace of `κ M ^ m`. -/
theorem trace_copiesProd_coil (κ : (PowerSeries (UniversalEnvelopingAlgebra K L))ˣ)
    (hM : ∀ e, PowerSeries.coeff e (seriesContraction K L κ.val R) ∈
      Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (m : ℕ) :
    PowerSeries.mapCoeffs (LinearMap.trace K (⨂[K] (_ : Fin (m + 1)), V))
        (PowerSeries.map (tensorEnd η).toRingHom
            (copiesProd K L (Units.map (PowerSeries.map (factor K L (0 : Fin 1)).toRingHom).toMonoidHom
              κ) (m + 1) (m + 1)).val *
          (operatorHom η (twistedBraidRep hx h F (m + 1) (BraidRep.coil m))).val) =
      PowerSeries.mapCoeffs (LinearMap.trace K V)
        (PowerSeries.map η.toRingHom (κ.val * seriesContraction K L κ.val R ^ m)) := by
  rw [← mulCycle_copiesProd_coil hx h hΦ ht hJ R hR κ hM m]
  set g' := twistedBraidRep hx h F (m + 1) (BraidRep.coil m) with hg
  have hr : g'.right = finRotate (m + 1) := by
    rw [hg, twistedBraidRep_apply, ← BraidRep.toPerm_coil]
    simp
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g', map_mul (operatorHom η),
    operatorHom_inl,
    operatorHom_inr, hr]
  simp only [Units.val_mul, ← mul_assoc]
  show PowerSeries.mapCoeffs _ (PowerSeries.map (tensorEnd η).toRingHom _ *
    PowerSeries.map (tensorEnd η).toRingHom _ * PowerSeries.C (permEnd (finRotate (m + 1)))) = _
  rw [← map_mul]
  ext e
  simp only [PowerSeries.mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_map, PowerSeries.coeff_mul_C]
  exact trace_tensorEnd_mul_permEnd_finRotate η _

include hΦ ht hJ hR in
/-- **The trace along the coil on an irreducible module.**  It is `θ ^ m` times the trace of `κ`
for a scalar series `θ`. -/
theorem exists_trace_copiesProd_coil [IsAlgClosed K]
    (κ : (PowerSeries (UniversalEnvelopingAlgebra K L))ˣ)
    (hM : ∀ e, PowerSeries.coeff e (seriesContraction K L κ.val R) ∈
      Subalgebra.center K (UniversalEnvelopingAlgebra K L))
    (hirr : ∀ S : Submodule K V, (∀ a, ∀ w ∈ S, η a w ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ θ : PowerSeries K, ∀ m, PowerSeries.mapCoeffs (LinearMap.trace K (⨂[K] (_ : Fin (m + 1)), V))
        (PowerSeries.map (tensorEnd η).toRingHom
            (copiesProd K L (Units.map (PowerSeries.map (factor K L (0 : Fin 1)).toRingHom).toMonoidHom
              κ) (m + 1) (m + 1)).val *
          (operatorHom η (twistedBraidRep hx h F (m + 1) (BraidRep.coil m))).val) =
      θ ^ m * PowerSeries.mapCoeffs (LinearMap.trace K V) (PowerSeries.map η.toRingHom κ.val) := by
  set M := seriesContraction K L κ.val R
  have hscalar : ∀ e, ∃ c : K, η (PowerSeries.coeff e M) = algebraMap K _ c := by
    intro e
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (η (PowerSeries.coeff e M))
    refine ⟨c, LinearMap.ext fun w => ?_⟩
    rcases hirr ((η (PowerSeries.coeff e M)).eigenspace c) (fun a v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [← Module.End.mul_apply, ← map_mul, ← Subalgebra.mem_center_iff.mp (hM e) a, map_mul,
        Module.End.mul_apply, hv, map_smul]) with h0 | h0
    · exact absurd h0 hc
    · rw [Module.algebraMap_end_apply]
      exact Module.End.mem_eigenspace_iff.mp (h0 ▸ Submodule.mem_top)
  choose c hc using hscalar
  refine ⟨PowerSeries.mk c, fun m => ?_⟩
  have hM' : PowerSeries.map η.toRingHom M =
      PowerSeries.map (algebraMap K (Module.End K V)) (PowerSeries.mk c) := by
    ext1 e
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact hc e
  rw [trace_copiesProd_coil η hx h hΦ ht hJ R hR κ hM, map_mul, map_pow, hM', ← map_pow]
  generalize PowerSeries.map η.toRingHom κ.val = x
  ext e
  simp only [PowerSeries.mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_map]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rfl

end Trace

end StrandChord

end
