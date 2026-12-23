import Canon.NumberTheory.PAdicHodge.LubinTate
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.Algebra.CharP.Quotient

open Polynomial TensorProduct FilteredPhiRNModule
noncomputable section

namespace PAdicHodge.LubinTateSanity

variable (p : ℕ)

section Filtered

variable {K₀ : Type*} [Field K₀] (σ : K₀ ≃+* K₀) (r : ℕ) (K : Type*) [Field K] [Algebra K₀ K]

/-- Test (`D_{st,r}(ℚ_{p^r}) = K₀`): `K₀` with `φ_r = σ^r`, `N = 0` and the trivial filtrations
is a filtered `(φ^r, N)`-module. -/
theorem exists_unit : ∃ M : FilteredPhiRNModule p σ r K K₀,
    (∀ a, M.phiR a = (σ ^ r) a) ∧ M.monodromy = 0 :=
  ⟨{ phiR :=
      { toFun := fun a ↦ (σ ^ r) a
        map_add' := map_add (σ ^ r)
        map_smul' := fun a b ↦ map_mul (σ ^ r) a b }
     monodromy := 0
     monodromy_phiR := fun d ↦ by simp
     fil := fun _ i ↦ if i ≤ 0 then ⊤ else ⊥
     fil_antitone := fun _ i j hij ↦ by
       dsimp only
       split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
     iSup_fil := fun _ ↦ eq_top_iff.2 (le_iSup_of_le 0 (by simp))
     iInf_fil := fun _ ↦ eq_bot_iff.2 (iInf_le_of_le 1 (by simp)) }, fun _ ↦ rfl, rfl⟩

/-- A module with `N ≠ 0`: `Δ = K₀²`, `φ_r(a, b) = (p^r σ^r a, σ^r b)`, `N(a, b) = (0, a)` satisfies
`N φ_r = p^r φ_r N` (the Tate-curve shape). -/
theorem exists_nonzero_monodromy : ∃ M : FilteredPhiRNModule p σ r K (K₀ × K₀),
    M.monodromy (1, 0) = (0, 1) ∧ M.phiR (1, 0) = ((p : K₀) ^ r, 0) :=
  ⟨{ phiR :=
      { toFun := fun d ↦ ((p : K₀) ^ r * (σ ^ r) d.1, (σ ^ r) d.2)
        map_add' := fun d e ↦ by ext <;> simp [mul_add]
        map_smul' := fun a d ↦ by ext <;> simp [mul_left_comm] }
     monodromy := LinearMap.inr K₀ K₀ K₀ ∘ₗ LinearMap.fst K₀ K₀ K₀
     monodromy_phiR := fun d ↦ by ext <;> simp [nsmul_eq_mul]
     fil := fun _ i ↦ if i ≤ 0 then ⊤ else ⊥
     fil_antitone := fun _ i j hij ↦ by
       dsimp only
       split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
     iSup_fil := fun _ ↦ eq_top_iff.2 (le_iSup_of_le 0 (by simp))
     iInf_fil := fun _ ↦ eq_bot_iff.2 (iInf_le_of_le 1 (by simp)) }, by simp, by simp⟩

variable {σ r K} {Δ : Type*} [AddCommGroup Δ] [Module K₀ Δ]

/-- For `r = 2`: `φ(1 ⊗ d) = φ ⊗ d` and `φ(φ ⊗ d) = 1 ⊗ φ_2 d` in `D = ℚ_p[φ] ⊗_{ℚ_p[φ²]} Δ`. -/
theorem inducedPhi_two (M : FilteredPhiRNModule p σ 2 K Δ) (x : Induced σ 2 Δ) :
    M.inducedPhi x 1 = x 0 ∧ M.inducedPhi x 0 = M.phiR (x 1) := by
  constructor <;> rfl

/-- For `r = 2`: `N(φ ⊗ d) = p φ ⊗ N d` in `D` (`N φ = p φ N`). -/
theorem inducedMonodromy_two (M : FilteredPhiRNModule p σ 2 K Δ) (x : Induced σ 2 Δ) :
    M.inducedMonodromy x 1 = p ^ 1 • M.monodromy (x 1) :=
  rfl

/-- The filtration of `D_K` is decreasing. -/
theorem inducedFil_antitone (M : FilteredPhiRNModule p σ r K Δ) : Antitone M.inducedFil :=
  fun _ _ h ↦ Submodule.comap_mono fun _ hy m _ ↦ M.fil_antitone m h (hy m trivial)

/-- `N φ = p φ N` on `D = ℚ_p[φ] ⊗_{ℚ_p[φ^r]} Δ` (from `N φ_r = p^r φ_r N` on `Δ`). -/
theorem inducedMonodromy_inducedPhi (M : FilteredPhiRNModule p σ r K Δ) (x : Induced σ r Δ) :
    M.inducedMonodromy (M.inducedPhi x) = p • M.inducedPhi (M.inducedMonodromy x) := by
  funext m
  have hr : 1 ≤ r := by have := m.2; omega
  simp [FilteredPhiRNModule.inducedMonodromy, FilteredPhiRNModule.inducedPhi, Twist.mapLinear]
  by_cases hm : (m : ℕ) = 0
  · simp only [hm, pow_zero, ↓reduceIte]
    have H : ∀ y : Δ,
        1 • M.monodromy (M.phiR y) = p • M.phiR (p ^ (r - 1) • M.monodromy y) := by
      intro y
      rw [one_smul, M.monodromy_phiR, map_nsmul, smul_smul, ← pow_succ', Nat.sub_add_cancel hr]
    exact H _
  · simp only [hm, ↓reduceIte]
    have H : ∀ y : Δ, p ^ (m : ℕ) • y = p • p ^ ((m : ℕ) - 1) • y := fun y ↦ by
      rw [smul_smul, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
    exact H _

omit [AddCommGroup Δ] [Module K₀ Δ] in
/-- Degenerate: for `r = 0`, `D = ⊕_{m<0} φ^m ⊗ Δ` is zero. -/
theorem induced_zero_subsingleton : Subsingleton (Induced σ 0 Δ) :=
  ⟨fun _ _ ↦ funext fun m ↦ m.elim0⟩

end Filtered

/-- A tensor product with a zero factor is zero. -/
theorem subsingleton_tensor {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Subsingleton N] : Subsingleton (M ⊗[R] N) :=
  ⟨fun x y ↦ by
    have h : ∀ z : M ⊗[R] N, z = 0 := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul m n => rw [Subsingleton.elim n 0, tmul_zero]
      | add y z hy hz => rw [hy, hz, add_zero]
    rw [h x, h y]⟩

variable [Fact p.Prime]

section Rep

variable {Kbar : Type*} [Field Kbar] [Algebra ℚ_[p] Kbar] {G : Type} [Group G] [TopologicalSpace G]
  [MulSemiringAction G Kbar] [SMulCommClass G ℚ_[p] Kbar] [IsAlgClosed Kbar] {r : ℕ}

/-- A `ℚ_{p^r}`-representation has a `ℚ_{p^r}`-structure in the sense of Definition 7.35. -/
theorem unramifiedRep_hasUnramifiedStructure (V : UnramifiedRep p Kbar G r) :
    HasUnramifiedStructure p Kbar r V.toFDRep :=
  ⟨V.scalar, V.semilinear⟩

/-- If `G` fixes `ℚ_{p^r}` (the source's `ℚ_{p^r} ⊆ K`), the action is `ℚ_{p^r}`-linear. -/
theorem unramifiedRep_linear_of_fixed (V : UnramifiedRep p Kbar G r)
    (hfix : ∀ (g : G) (a : UnramifiedExt p Kbar r), g • (a : Kbar) = a) (g : G)
    (a : UnramifiedExt p Kbar r) : V.toFDRep.ρ g * V.scalar a = V.scalar a * V.toFDRep.ρ g :=
  V.semilinear g a a (hfix g a).symm

/-- Degenerate (`r = 0`): `ℚ_{p^0} = ℚ_p` (the roots of `X − X = 0` generate nothing), so a
`ℚ_{p^0}`-representation is a `p`-adic representation: every `scalar a` is a `ℚ_p`-multiple
of `1`. -/
theorem unramifiedRep_zero_scalar (V : UnramifiedRep p Kbar G 0) (a : UnramifiedExt p Kbar 0) :
    ∃ q : ℚ_[p], V.scalar a = algebraMap ℚ_[p] (Module.End ℚ_[p] V.toFDRep) q := by
  have ha : (a : Kbar) ∈ (⊥ : IntermediateField ℚ_[p] Kbar) := by
    have h := a.2
    simp only [pow_zero, pow_one, sub_self, Polynomial.rootSet_zero,
      IntermediateField.adjoin_empty] at h
    exact h
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 ha
  exact ⟨q, by rw [show a = algebraMap ℚ_[p] _ q from Subtype.ext hq.symm, AlgHom.commutes]⟩

variable {A : Type*} [CommRing A] {π : A} [Valued Kbar NNReal] [Algebra A (Valued.integer Kbar)]
  [Algebra A (UnramifiedExt p Kbar r)]

/-- The uniformizer of `V(r)` is `±p`, so `π² = p²`. -/
theorem lubinTateRep_uniformizer_sq (V : LubinTateRep p Kbar G r A π) : π ^ 2 = (p : A) ^ 2 := by
  rcases V.uniformizer with h | h <;> rw [h]
  rw [neg_sq]

/-- `V(r)` is a `ℚ_{p^r}`-representation in the sense of Definition 7.35. -/
theorem lubinTateRep_hasUnramifiedStructure (V : LubinTateRep p Kbar G r A π) :
    HasUnramifiedStructure p Kbar r V.toFDRep :=
  ⟨V.scalar, V.semilinear⟩

/-- The Galois action on `V(r)` is coordinatewise on `V_p(LT) ⊆ LT(K̄)^ℕ`: two elements of `G`
acting alike on `K̄` act alike on `V(r)`. -/
theorem lubinTateRep_act_eq (V : LubinTateRep p Kbar G r A π) (g h : G)
    (hgh : ∀ x : Kbar, g • x = h • x) (v : V.toFDRep) : V.toFDRep.ρ g v = V.toFDRep.ρ h v := by
  apply V.equiv.injective
  apply Subtype.ext
  funext n
  have h1 := V.equiv_act g v n
  have h2 := V.equiv_act h v n
  rw [hgh] at h1
  exact FormalGroup.IdealPoint.ext (Subtype.ext (h1.trans h2.symm))

end Rep

section Periods

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {Bcris : Type*}
  [CommRing Bcris] [Algebra ℚ_[p] Bcris] {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris]
  {G : Type} [Group G] [MulSemiringAction G Kbar] {BdR : Type*} [Field BdR]
  [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K BdR] [Algebra ℚ_[p] K₀]
  [IsScalarTower ℚ_[p] K₀ Bcris] [TopologicalSpace G] (P : PeriodData p K₀ K Kbar G Bcris BdR)

/-- `N φ = p φ N` on `B_st`. -/
theorem monodromy_bstFrobenius (v : KbarValuation p Kbar) (x : Bst Bcris) :
    Bst.monodromy p v (P.bstFrobenius p x) =
      (p : Bst Bcris) * P.bstFrobenius p (Bst.monodromy p v x) := by
  unfold Bst.monodromy PeriodData.bstFrobenius
  simp only [LinearMap.smul_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Polynomial.coe_mapAlgHom]
  set c := -(algebraMap ℚ_[p] Bcris) ((WithTop.untopD 0 (v.toAddValuation p) : ℚ) : ℚ_[p])
    with hcdef
  have hc : P.frobenius c = c := by
    rw [hcdef]; simp
  rw [← Polynomial.comp_eq_aeval, ← Polynomial.comp_eq_aeval]
  simp [Polynomial.derivative_comp, Polynomial.derivative_map, hc, Polynomial.smul_eq_C_mul]
  ring

/-- `N φ = p φ N` on `D_st(V)`. -/
theorem dstMonodromy_dstFrobenius (v : KbarValuation p Kbar) {W : Type*} [AddCommGroup W]
    [Module ℚ_[p] W] (ρ : Representation ℚ_[p] G W)
    (x : PeriodData.invariants p (P.bstAction p) ρ) :
    dstMonodromy p P v ρ (dstFrobenius p P ρ x) =
      p • dstFrobenius p P ρ (dstMonodromy p P v ρ x) := by
  apply Subtype.ext
  suffices h : ∀ y : Bst Bcris ⊗[ℚ_[p]] W,
      AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀)
        (LinearMap.id : W →ₗ[ℚ_[p]] W) ((P.bstFrobenius p).toLinearMap.rTensor W y) =
      p • (P.bstFrobenius p).toLinearMap.rTensor W (AlgebraTensorModule.map
        ((Bst.monodromy p v).restrictScalars K₀) (LinearMap.id : W →ₗ[ℚ_[p]] W) y) from h x.1
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul b w =>
    simp only [LinearMap.rTensor_tmul, AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply,
      LinearMap.coe_restrictScalars, LinearMap.id_coe, id_eq, monodromy_bstFrobenius,
      ← nsmul_eq_mul, smul_tmul']
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz, smul_add]

/-- The Frobenius `φ` of `B_st` is injective (`φ` of `B_cris` is, and `u ↦ p u`, `p` a unit). -/
theorem bstFrobenius_injective : Function.Injective (P.bstFrobenius p) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hp : ((p : ℕ) : Bcris) ∈ nonZeroDivisors Bcris := by
    rw [← map_natCast (algebraMap ℚ_[p] Bcris)]
    exact ((isUnit_iff_ne_zero.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).map
      (algebraMap ℚ_[p] Bcris)).mem_nonZeroDivisors
  simp only [PeriodData.bstFrobenius, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Polynomial.coe_mapAlgHom, ← Polynomial.comp_eq_aeval] at hf
  rw [Polynomial.comp_C_mul_X_eq_zero_iff hp] at hf
  exact Polynomial.map_injective (P.frobenius : Bcris →+* Bcris) P.frobenius_injective
    (hf.trans (Polynomial.map_zero _).symm)

/-- `φ^{a+b} = φ^a ∘ φ^b` on `D_st(V)`. -/
theorem dstFrobeniusPow_add {W : Type*} [AddCommGroup W] [Module ℚ_[p] W]
    (ρ : Representation ℚ_[p] G W) (a b : ℕ) (x : PeriodData.invariants p (P.bstAction p) ρ) :
    dstFrobeniusPow p P ρ (a + b) x = dstFrobeniusPow p P ρ a (dstFrobeniusPow p P ρ b x) := by
  simp [dstFrobeniusPow, Function.iterate_add_apply]

/-- `N φ^n = p^n φ^n N` on `D_st(V)`. -/
theorem dstMonodromy_iterate_dstFrobenius (v : KbarValuation p Kbar) {W : Type*}
    [AddCommGroup W] [Module ℚ_[p] W] (ρ : Representation ℚ_[p] G W) (n : ℕ)
    (x : PeriodData.invariants p (P.bstAction p) ρ) :
    dstMonodromy p P v ρ ((dstFrobenius p P ρ)^[n] x) =
      p ^ n • (dstFrobenius p P ρ)^[n] (dstMonodromy p P v ρ x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dstMonodromy_dstFrobenius, ih,
      map_nsmul, smul_smul, ← pow_succ']

variable [SMulCommClass G ℚ_[p] Kbar] [IsAlgClosed Kbar] {r : ℕ}
  {ι : UnramifiedExt p Kbar r →ₐ[ℚ_[p]] Bcris}
  {hι : ∀ a, algebraMap Bcris BdR (ι a) = algebraMap Kbar BdR a} {V : UnramifiedRep p Kbar G r}

/-- `D_{st,r}(V) ⊆ D_st(V)`. -/
theorem dstR_le_invariants :
    dstR p P ι hι V ≤ PeriodData.invariants p (P.bstAction p) V.toFDRep.ρ :=
  inf_le_left

/-- On `D_{st,r}(V)` the two actions of `ℚ_{p^r}` agree. -/
theorem dstR_diag {x : Bst Bcris ⊗[ℚ_[p]] V.toFDRep} (hx : x ∈ dstR p P ι hι V)
    (a : UnramifiedExt p Kbar r) :
    AlgebraTensorModule.map (LinearMap.mulLeft K₀ (C (ι a) : Bst Bcris)) LinearMap.id x =
      AlgebraTensorModule.map (LinearMap.id : Bst Bcris →ₗ[K₀] Bst Bcris) (V.scalar a) x :=
  (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hx).2 a

/-- Degenerate: the zero representation has `D_{st,r}(V) = 0`. -/
theorem dstR_eq_bot_of_subsingleton [Subsingleton V.toFDRep] : dstR p P ι hι V = ⊥ := by
  haveI : Subsingleton (Bst Bcris ⊗[ℚ_[p]] V.toFDRep) := subsingleton_tensor
  exact eq_bot_iff.2 fun x _ ↦ (Submodule.mem_bot K₀).2 (Subsingleton.elim x 0)

/-- If `ℚ_{p^r} = ℚ_p` inside `K̄` (as for `r = 1`, `p = 2`), the two actions of `ℚ_{p^r}` agree on
all of `B_st ⊗ V` (both are the `ℚ_p`-action), so `D_{st,r}(V) = D_st(V)`. -/
theorem dstR_eq_invariants_of_eq_bot
    (hbot : IntermediateField.adjoin ℚ_[p] ((X ^ p ^ r - X : ℚ_[p][X]).rootSet Kbar) = ⊥) :
    dstR p P ι hι V = PeriodData.invariants p (P.bstAction p) V.toFDRep.ρ := by
  refine inf_eq_left.2 (le_iInf fun a x hx ↦ ?_)
  clear hx
  have ha : (a : Kbar) ∈ (⊥ : IntermediateField ℚ_[p] Kbar) := hbot ▸ a.2
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 ha
  obtain rfl : a = algebraMap ℚ_[p] _ q := Subtype.ext hq.symm
  rw [LinearMap.mem_eqLocus, AlgHom.commutes, AlgHom.commutes]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b w =>
    rw [AlgebraTensorModule.map_tmul, AlgebraTensorModule.map_tmul, LinearMap.mulLeft_apply,
      LinearMap.id_apply, LinearMap.id_apply, Module.algebraMap_end_apply, ← smul_eq_C_mul,
      algebraMap_smul, smul_tmul]
  | add y z hy hz => rw [map_add, map_add, hy, hz]

/-- `N` on `D_{st,r}(V)` is `N` of `D_st(V)`. -/
theorem dstRMonodromy_val (v : KbarValuation p Kbar) (x : dstR p P ι hι V) :
    (dstRMonodromy p P v x).1 =
      (dstMonodromy p P v V.toFDRep.ρ ⟨x.1, (Submodule.mem_inf.1 x.2).1⟩).1 :=
  rfl

/-- `φ_r` on `D_{st,r}(V)` is `φ^r` of `D_st(V)`. -/
theorem dstRFrobenius_val (hφ : ∀ a, P.frobenius^[r] (ι a) = ι a) (x : dstR p P ι hι V) :
    (dstRFrobenius p P hφ x).1 =
      ((dstFrobenius p P V.toFDRep.ρ)^[r] ⟨x.1, (Submodule.mem_inf.1 x.2).1⟩).1 :=
  rfl

/-- Degenerate (`r = 0`): `φ_0 = φ^0` is the identity of `D_{st,0}(V)`. -/
theorem dstRFrobenius_zero (hφ : ∀ a, P.frobenius^[r] (ι a) = ι a) (hr : r = 0)
    (x : dstR p P ι hι V) : dstRFrobenius p P hφ x = x := by
  subst hr
  rfl

/-- `N φ_r = p^r φ_r N` on `D_{st,r}(V)`. -/
theorem dstRMonodromy_dstRFrobenius (v : KbarValuation p Kbar)
    (hφ : ∀ a, P.frobenius^[r] (ι a) = ι a) (x : dstR p P ι hι V) :
    dstRMonodromy p P v (dstRFrobenius p P hφ x) =
      p ^ r • dstRFrobenius p P hφ (dstRMonodromy p P v x) := by
  apply Subtype.ext
  exact (congrArg Subtype.val (dstMonodromy_iterate_dstFrobenius p P v V.toFDRep.ρ r
    ⟨x.1, (Submodule.mem_inf.1 x.2).1⟩) :)

variable [Algebra K₀ K] (σ : K₀ ≃+* K₀) (hσ : ∀ a, σ a = P.sigma a)

/-- For `m = 0` the map `Δ⁽⁰⁾ → K ⊗ D_st(V)` is `d ↦ 1 ⊗ d`. -/
theorem dstRTwistMap_zero (d : Twist (σ⁻¹ ^ 0) (dstR p P ι hι V)) :
    dstRTwistMap (K := K) p P σ hσ 0 d =
      (1 : K) ⊗ₜ ⟨(@id (dstR p P ι hι V) d).1,
        (Submodule.mem_inf.1 (@id (dstR p P ι hι V) d).2).1⟩ :=
  rfl

/-- `d ↦ 1 ⊗ φ^m d` is injective (`φ ⊗ 1` is injective on `B_st ⊗ V`, and `K` is free over the
field `K₀`). -/
theorem dstRTwistMap_injective (m : ℕ) :
    Function.Injective (dstRTwistMap (K := K) (ι := ι) (hι := hι) (V := V) p P σ hσ m) := by
  have hT : Function.Injective ((P.bstFrobenius p).toLinearMap.rTensor V.toFDRep) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (bstFrobenius_injective p P)
  have hF : ∀ n (z : PeriodData.invariants p (P.bstAction p) V.toFDRep.ρ),
      ((dstFrobenius p P V.toFDRep.ρ)^[n] z).1 =
        ((P.bstFrobenius p).toLinearMap.rTensor V.toFDRep)^[n] z.1 := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K₀ K)
    (LinearMap.ker_eq_bot.2 (algebraMap K₀ K).injective)
  have h1 : ∀ y : PeriodData.invariants p (P.bstAction p) V.toFDRep.ρ,
      TensorProduct.lid K₀ _ (f.rTensor _ ((1 : K) ⊗ₜ y)) = y := fun y ↦ by
    have : f 1 = 1 := by simpa using LinearMap.congr_fun hf 1
    rw [LinearMap.rTensor_tmul, this, TensorProduct.lid_tmul, one_smul]
  intro d e hde
  have h2 := congrArg (fun z ↦ TensorProduct.lid K₀ _ (f.rTensor _ z)) hde
  simp only [dstRTwistMap, LinearMap.coe_mk, AddHom.coe_mk, h1] at h2
  have h3 := congrArg Subtype.val h2
  simp only [dstFrobeniusPow, LinearMap.coe_mk, AddHom.coe_mk] at h3
  rw [hF, hF] at h3
  exact Subtype.ext (hT.iterate m h3)

variable [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [Algebra K Kbar] [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar]

/-- `Fil^i Δ_{K,m}` is the preimage of `Fil^i (K ⊗ D_st(V))`. -/
theorem mem_dstRFil (log : GaloisLogarithm p Kbar G) (m : Fin r) (i : ℤ)
    (y : K ⊗[K₀] Twist (σ⁻¹ ^ (m : ℕ)) (dstR p P ι hι V)) :
    y ∈ dstRFil p P σ hσ log m i ↔
      (dstRTwistMap p P σ hσ m).liftBaseChange K y ∈ dstFil p P log V.toFDRep.ρ i :=
  Iff.rfl

/-- Each filtration `Fil^• Δ_{K,m}` of `D_{st,r}(V)` is decreasing (as `Fil^• B_dR` is). -/
theorem dstRFil_antitone (log : GaloisLogarithm p Kbar G) (m : Fin r) :
    Antitone (dstRFil p P σ hσ log m (ι := ι) (hι := hι) (V := V)) := fun _ _ hij ↦
  Submodule.comap_mono (Submodule.comap_mono (Submodule.span_mono (by
    rintro x ⟨b, hb, w, rfl⟩
    exact ⟨b, P.fil_antitone hij hb, w, rfl⟩)))

omit [SMulCommClass G ℚ_[p] Kbar] [IsAlgClosed Kbar] in
/-- An admissible `Δ` has injective `φ` on `D = ℚ_p[φ] ⊗_{ℚ_p[φ^r]} Δ` (as `φ ⊗ 1` is injective on
`B_st ⊗ V`). -/
theorem isAdmissible_inducedPhi_injective (v : KbarValuation p Kbar)
    (log : GaloisLogarithm p Kbar G) {σ : K₀ ≃+* K₀} {r : ℕ} {Δ : Type*} [AddCommGroup Δ]
    [Module K₀ Δ] (M : FilteredPhiRNModule p σ r K Δ) (h : M.IsAdmissible p P v log) :
    Function.Injective M.inducedPhi := by
  obtain ⟨-, V, -, e, hφ, -⟩ := h
  have hT : Function.Injective ((P.bstFrobenius p).toLinearMap.rTensor V) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (bstFrobenius_injective p P)
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h1 := hφ (e.symm y)
  rw [e.apply_symm_apply, hy, map_zero, Submodule.coe_zero] at h1
  have h2 : e.symm y = 0 := Subtype.ext (hT (h1.symm.trans (map_zero _).symm))
  simpa using congrArg e h2

/-- The zero representation. -/
def zeroFDRep (G : Type) [Group G] : FDRep ℚ_[p] G :=
  FDRep.of (Representation.trivial ℚ_[p] G PUnit)

instance (G : Type) [Group G] : Subsingleton (zeroFDRep p G) :=
  inferInstanceAs (Subsingleton PUnit)

omit [SMulCommClass G ℚ_[p] Kbar] [IsAlgClosed Kbar] in
/-- The zero representation is semi-stable, for all period data. -/
theorem zeroFDRep_mem_repSt : repSt p P (zeroFDRep p G) := by
  haveI : Subsingleton (Bst Bcris ⊗[ℚ_[p]] zeroFDRep p G) := subsingleton_tensor
  refine ⟨fun w ↦ ?_, fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  let _ : TopologicalSpace (zeroFDRep p G) := moduleTopology ℚ_[p] _
  exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _

omit [SMulCommClass G ℚ_[p] Kbar] [IsAlgClosed Kbar] in
/-- Degenerate (`r = 0`, outside the source's `r ≥ 1`): `D = 0`, so `Δ` is admissible iff `σ` is the
Frobenius of `P`, whatever `Δ` is (through the zero representation). -/
theorem isAdmissible_zero_iff (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    {σ : K₀ ≃+* K₀} {Δ : Type*} [AddCommGroup Δ] [Module K₀ Δ]
    (M : FilteredPhiRNModule p σ 0 K Δ) :
    M.IsAdmissible p P v log ↔ (σ : K₀ →+* K₀) = P.sigma := by
  haveI : Subsingleton (Bst Bcris ⊗[ℚ_[p]] zeroFDRep p G) := subsingleton_tensor
  haveI : Subsingleton (Induced σ 0 Δ) := induced_zero_subsingleton
  haveI : Subsingleton (K ⊗[K₀] Induced σ 0 Δ) := subsingleton_tensor
  haveI : Subsingleton (Submodule K (K ⊗[K₀] Induced σ 0 Δ)) :=
    (Submodule.subsingleton_iff K).2 inferInstance
  exact ⟨fun h ↦ h.1, fun hσ ↦ ⟨hσ, zeroFDRep p G, zeroFDRep_mem_repSt p P,
    LinearEquiv.ofSubsingleton _ _, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ Subsingleton.elim _ _⟩⟩

end Periods

section TateCurve

/-- The filtration `Fil^i = ⊤, K (1 ⊗ e₀), 0` for `i ≤ 0`, `i = 1`, `i ≥ 2`, on
`Δ_{K,m} = K ⊗ Δ⁽ᵐ⁾`. -/
def tateFil (m : Fin 1) (i : ℤ) :
    Submodule ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] Twist ((RingEquiv.refl ℚ_[2])⁻¹ ^ (m : ℕ)) (ℚ_[2] × ℚ_[2])) :=
  if i ≤ 0 then ⊤ else if i = 1 then
    Submodule.span ℚ_[2] {(1 : ℚ_[2]) ⊗ₜ (show Twist ((RingEquiv.refl ℚ_[2])⁻¹ ^ (m : ℕ))
      (ℚ_[2] × ℚ_[2]) from ((1 : ℚ_[2]), (0 : ℚ_[2])))}
  else ⊥

/-- The filtered `(φ, N)`-module of Tate-curve shape over `ℚ₂`: `φ(a, b) = (2a, b)`,
`N(a, b) = (0, a)`, `Fil¹` the line of `e₀`.
See more: Fontaine–Ouyang, Definition 7.25, `r = 1`. -/
def tateCurveModule :
    FilteredPhiRNModule 2 (RingEquiv.refl ℚ_[2]) 1 ℚ_[2] (ℚ_[2] × ℚ_[2]) where
  phiR :=
    { toFun := fun d ↦ (2 * d.1, d.2)
      map_add' := fun d e ↦ by ext <;> simp [mul_add]
      map_smul' := fun a d ↦ by ext <;> simp [mul_left_comm] }
  monodromy := LinearMap.inr ℚ_[2] ℚ_[2] ℚ_[2] ∘ₗ LinearMap.fst ℚ_[2] ℚ_[2] ℚ_[2]
  monodromy_phiR := fun d ↦ by ext <;> simp [nsmul_eq_mul]
  fil := tateFil
  fil_antitone := fun _ i j hij ↦ by
    unfold tateFil
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  iSup_fil := fun _ ↦ eq_top_iff.2 (le_iSup_of_le 0 (by simp [tateFil]))
  iInf_fil := fun _ ↦ eq_bot_iff.2 (iInf_le_of_le 2 (by simp [tateFil]))

/-- `N ≠ 0` on `tateCurveModule`. -/
theorem tateCurveModule_monodromy : tateCurveModule.monodromy (1, 0) = (0, 1) := by
  simp [tateCurveModule]

/-- `Fil¹ ≠ ⊥`: the filtration jumps at `1`. -/
theorem tateCurveModule_fil_one_ne_bot : tateCurveModule.fil 0 1 ≠ ⊥ := by
  change tateFil 0 1 ≠ ⊥
  simp only [tateFil, Int.reduceLE, if_false, if_true, ne_eq, Submodule.span_singleton_eq_bot]
  intro h
  have := congrArg (TensorProduct.lid ℚ_[2] _) h
  erw [TensorProduct.lid_tmul, map_zero, one_smul] at this
  exact one_ne_zero (congrArg (fun x : ℚ_[2] × ℚ_[2] ↦ x.1) this)

end TateCurve

end PAdicHodge.LubinTateSanity

namespace PAdicHodge.LubinTateSanity.Models

open FilteredPhiRNModule PAdicHodge

section Unramified

/-- `ℚ̄₂`. -/
abbrev Kbar : Type := PadicAlgCl 2

/-- `G = Gal(ℚ̄₂/ℚ₂)` with its Krull topology. -/
abbrev Gal2 : Type := Kbar ≃ₐ[ℚ_[2]] Kbar

instance isSplittingField_unramifiedExt (r : ℕ) :
    Polynomial.IsSplittingField ℚ_[2] (UnramifiedExt 2 Kbar r) (Polynomial.X ^ 2 ^ r - .X) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance normal_unramifiedExt (r : ℕ) : Normal ℚ_[2] (UnramifiedExt 2 Kbar r) :=
  Normal.of_isSplittingField (Polynomial.X ^ 2 ^ r - Polynomial.X)

instance finiteDimensional_unramifiedExt (r : ℕ) :
    FiniteDimensional ℚ_[2] (UnramifiedExt 2 Kbar r) :=
  Polynomial.IsSplittingField.finiteDimensional _ (Polynomial.X ^ 2 ^ r - Polynomial.X)

/-- `ℚ_{2^r}` with `Gal(ℚ̄₂/ℚ₂)` acting by restriction. -/
def galRep (r : ℕ) : Representation ℚ_[2] Gal2 (UnramifiedExt 2 Kbar r) where
  toFun g := (AlgEquiv.restrictNormalHom (UnramifiedExt 2 Kbar r) g).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

/-- Restriction to a finite normal subextension is locally constant in the Krull topology, hence
continuous for any topology on the target. -/
theorem continuous_restrictNormalHom (E : IntermediateField ℚ_[2] Kbar) [FiniteDimensional ℚ_[2] E]
    [Normal ℚ_[2] E] (v : E) [TopologicalSpace E] :
    Continuous fun g : Gal2 ↦ AlgEquiv.restrictNormalHom E g v := by
  refine IsLocallyConstant.continuous ?_
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun h ↦ g⁻¹ * h) ⁻¹' (E.fixingSubgroup : Set Gal2),
    E.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id), by simp, ?_⟩
  intro h hh
  have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh (v : Kbar) v.2
  apply Subtype.ext
  simp only [AlgEquiv.restrictNormalHom_apply]
  have hg : g ((g⁻¹ * h) (v : Kbar)) = h v := by
    rw [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply g, mul_inv_cancel, AlgEquiv.one_apply]
  rw [← hg, show (g⁻¹ * h) (v : Kbar) = v from hfix]

/-- `ℚ₄ = ℚ_{2²} ⊆ ℚ̄₂`, with `Gal(ℚ̄₂/ℚ₂)` acting by restriction (semilinearly for the
multiplication of `ℚ₄` on itself): the source's first example of a `ℚ_{p^r}`-representation.
See more: Fontaine–Ouyang, §7.2.8, Examples (1). -/
def q4Rep : UnramifiedRep 2 Kbar Gal2 2 where
  toFDRep := FDRep.of (galRep 2)
  scalar := Algebra.lmul ℚ_[2] (UnramifiedExt 2 Kbar 2)
  semilinear g a b hab := LinearMap.ext fun v ↦ by
    change AlgEquiv.restrictNormalHom _ g (a * v) = b * AlgEquiv.restrictNormalHom _ g v
    have hb : AlgEquiv.restrictNormalHom (UnramifiedExt 2 Kbar 2) g a = b :=
      Subtype.ext ((AlgEquiv.restrictNormalHom_apply _ g a).trans hab.symm)
    rw [map_mul, hb]
  continuous v :=
    @continuous_restrictNormalHom _ _ _ v (moduleTopology ℚ_[2] _)

end Unramified

section Gm

open FormalGroup (𝔾ₘ 𝔾ₘ_toPowerSeries)

variable (p : ℕ) [hp : Fact p.Prime]

/-- `(1 + X)^a ∈ ℤ_p[[X]]`, `a ∈ ℤ_p`. -/
abbrev binom (a : ℤ_[p]) : PowerSeries ℤ_[p] := PowerSeries.binomialSeries ℤ_[p] a

/-- A family of multivariate power series over `ℤ_p` whose coefficients depend continuously on
the parameter. -/
def CoeffCont {σ : Type*} (φ : ℤ_[p] → MvPowerSeries σ ℤ_[p]) : Prop :=
  ∀ e, Continuous fun t ↦ MvPowerSeries.coeff e (φ t)

variable {p}

lemma CoeffCont.add {σ : Type*} {φ ψ : ℤ_[p] → MvPowerSeries σ ℤ_[p]} (hφ : CoeffCont p φ)
    (hψ : CoeffCont p ψ) : CoeffCont p fun t ↦ φ t + ψ t := fun e ↦
  ((hφ e).add (hψ e)).congr fun _ ↦ (map_add _ _ _).symm

lemma CoeffCont.mul {σ : Type*} {φ ψ : ℤ_[p] → MvPowerSeries σ ℤ_[p]} (hφ : CoeffCont p φ)
    (hψ : CoeffCont p ψ) : CoeffCont p fun t ↦ φ t * ψ t := fun e ↦ by
  classical
  have h (t : ℤ_[p]) : MvPowerSeries.coeff e (φ t * ψ t) = ∑ x ∈ Finset.antidiagonal e,
      MvPowerSeries.coeff x.1 (φ t) * MvPowerSeries.coeff x.2 (ψ t) :=
    MvPowerSeries.coeff_mul _ _ _
  simp_rw [h]
  exact continuous_finsetSum _ fun x _ ↦ (hφ x.1).mul (hψ x.2)

/-- Substitution of a fixed series is coefficientwise continuous in the substituted series. -/
lemma CoeffCont.subst {τ : Type} {g : MvPowerSeries τ ℤ_[p]} (hg : PowerSeries.HasSubst g)
    {φ : ℤ_[p] → PowerSeries ℤ_[p]} (hφ : ∀ d, Continuous fun t ↦ PowerSeries.coeff d (φ t)) :
    CoeffCont p fun t ↦ (φ t).subst g := fun e ↦ by
  have hfin : (Function.support fun d ↦ MvPowerSeries.coeff e (g ^ d)).Finite := by
    have h := PowerSeries.coeff_subst_finite hg (PowerSeries.mk fun _ ↦ (1 : ℤ_[p])) e
    simp only [Function.HasFiniteSupport, PowerSeries.coeff_mk, one_smul] at h
    exact h
  have key (f : PowerSeries ℤ_[p]) : MvPowerSeries.coeff e (f.subst g) =
      ∑ d ∈ hfin.toFinset, PowerSeries.coeff d f • MvPowerSeries.coeff e (g ^ d) := by
    rw [PowerSeries.coeff_subst hg]
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Set.Finite.coe_toFinset, Function.mem_support]
    exact right_ne_zero_of_smul hd
  simp_rw [key, smul_eq_mul]
  exact continuous_finsetSum _ fun d _ ↦ (hφ d).mul continuous_const

/-- The same for a substitution into one-variable power series. -/
lemma continuous_coeff_subst {g : PowerSeries ℤ_[p]} (hg : PowerSeries.HasSubst g)
    {φ : ℤ_[p] → PowerSeries ℤ_[p]} (hφ : ∀ d, Continuous fun t ↦ PowerSeries.coeff d (φ t))
    (e : ℕ) : Continuous fun t ↦ PowerSeries.coeff e ((φ t).subst g) := by
  have hfin : (Function.support fun d ↦ PowerSeries.coeff e (g ^ d)).Finite := by
    have h := PowerSeries.coeff_subst_finite' hg (PowerSeries.mk fun _ ↦ (1 : ℤ_[p])) e
    simp only [Function.HasFiniteSupport, PowerSeries.coeff_mk, one_smul] at h
    exact h
  have key (f : PowerSeries ℤ_[p]) : PowerSeries.coeff e (f.subst g) =
      ∑ d ∈ hfin.toFinset, PowerSeries.coeff d f • PowerSeries.coeff e (g ^ d) := by
    rw [PowerSeries.coeff_subst' hg]
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Set.Finite.coe_toFinset, Function.mem_support]
    exact right_ne_zero_of_smul hd
  simp_rw [key, smul_eq_mul]
  exact continuous_finsetSum _ fun d _ ↦ (hφ d).mul continuous_const

/-- Two coefficientwise continuous families agreeing at every `n ∈ ℕ` agree everywhere. -/
lemma CoeffCont.eq_of_natCast {σ : Type*} {φ ψ : ℤ_[p] → MvPowerSeries σ ℤ_[p]}
    (hφ : CoeffCont p φ) (hψ : CoeffCont p ψ) (h : ∀ n : ℕ, φ n = ψ n) (t : ℤ_[p]) :
    φ t = ψ t := by
  ext e
  exact congr_fun (PadicInt.denseRange_natCast.equalizer (hφ e) (hψ e)
    (funext fun n ↦ by simp [h n])) t

/-- The one-variable version of `CoeffCont.eq_of_natCast`. -/
lemma eq_of_natCast {φ ψ : ℤ_[p] → PowerSeries ℤ_[p]}
    (hφ : ∀ d, Continuous fun t ↦ PowerSeries.coeff d (φ t))
    (hψ : ∀ d, Continuous fun t ↦ PowerSeries.coeff d (ψ t)) (h : ∀ n : ℕ, φ n = ψ n)
    (t : ℤ_[p]) : φ t = ψ t := by
  ext d
  exact congr_fun (PadicInt.denseRange_natCast.equalizer (hφ d) (hψ d)
    (funext fun n ↦ by simp [h n])) t

lemma continuous_coeff_binom_sub_one (d : ℕ) :
    Continuous fun a : ℤ_[p] ↦ PowerSeries.coeff d (binom p a - 1) := by
  simp_rw [map_sub, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  exact (PadicInt.continuous_choose d).sub continuous_const

lemma constantCoeff_binom_sub_one (a : ℤ_[p]) : (binom p a - 1).constantCoeff = 0 := by
  rw [map_sub, PowerSeries.binomialSeries_constantCoeff, map_one, sub_self]

lemma hasSubst_binom_sub_one (a : ℤ_[p]) : PowerSeries.HasSubst (binom p a - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_binom_sub_one a)

lemma binom_natCast (n : ℕ) : binom p (n : ℤ_[p]) = (1 + PowerSeries.X) ^ n :=
  PowerSeries.binomialSeries_nat n

lemma binom_add (a b : ℤ_[p]) : binom p (a + b) = binom p a * binom p b :=
  PowerSeries.binomialSeries_add a b

lemma binom_natCast_mul (n : ℕ) (b : ℤ_[p]) : binom p (n * b) = binom p b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, binom_add, ih, pow_succ]

/-- `((1 + X)^n - 1)(g) = (1 + g)^n - 1`. -/
lemma subst_one_add_X_pow_sub_one {τ : Type} {g : MvPowerSeries τ ℤ_[p]}
    (hg : PowerSeries.HasSubst g) (n : ℕ) :
    ((1 + PowerSeries.X) ^ n - 1 : PowerSeries ℤ_[p]).subst g = (1 + g) ^ n - 1 := by
  rw [← PowerSeries.coe_substAlgHom hg, map_sub, map_pow, map_add, map_one,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X hg]

/-- `𝔾̂_m(f, g) = f + g + f g`. -/
lemma subst_𝔾ₘ {τ : Type} (f : Fin 2 → MvPowerSeries τ ℤ_[p]) (hf : MvPowerSeries.HasSubst f) :
    (𝔾ₘ (R := ℤ_[p])).toPowerSeries.subst f = f 0 + f 1 + f 0 * f 1 := by
  rw [𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hf, MvPowerSeries.subst_add hf,
    MvPowerSeries.subst_mul hf, MvPowerSeries.subst_X hf, MvPowerSeries.subst_X hf]

lemma hasSubst_𝔾ₘ : PowerSeries.HasSubst (𝔾ₘ (R := ℤ_[p])).toPowerSeries :=
  PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := ℤ_[p])).zero_constantCoeff

lemma hasSubst_binom_X (a : ℤ_[p]) : MvPowerSeries.HasSubst fun i : Fin 2 ↦
    (binom p a - 1).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ_[p]) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
    PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
      (constantCoeff_binom_sub_one a)

/-- `[a]` is an endomorphism of `𝔾̂_m`: `(1 + 𝔾̂_m(X, Y))^a = (1 + X)^a (1 + Y)^a`. -/
lemma binom_map_add (a : ℤ_[p]) : (binom p a - 1).subst (𝔾ₘ (R := ℤ_[p])).toPowerSeries =
    (𝔾ₘ (R := ℤ_[p])).toPowerSeries.subst fun i ↦
      (binom p a - 1).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ_[p]) := by
  let u (i : Fin 2) (t : ℤ_[p]) : MvPowerSeries (Fin 2) ℤ_[p] :=
    (binom p t - 1).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ_[p])
  have hu (i : Fin 2) : CoeffCont p (u i) :=
    CoeffCont.subst (PowerSeries.HasSubst.X i) continuous_coeff_binom_sub_one
  rw [subst_𝔾ₘ _ (hasSubst_binom_X a)]
  refine CoeffCont.eq_of_natCast (φ := fun t ↦ (binom p t - 1).subst
      (𝔾ₘ (R := ℤ_[p])).toPowerSeries) (ψ := fun t ↦ u 0 t + u 1 t + u 0 t * u 1 t)
    (CoeffCont.subst hasSubst_𝔾ₘ continuous_coeff_binom_sub_one)
    (((hu 0).add (hu 1)).add ((hu 0).mul (hu 1))) (fun n ↦ ?_) a
  simp only [u, binom_natCast]
  rw [subst_one_add_X_pow_sub_one hasSubst_𝔾ₘ, subst_one_add_X_pow_sub_one (.X 0),
    subst_one_add_X_pow_sub_one (.X 1), 𝔾ₘ_toPowerSeries,
    show (1 + (MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) :
      MvPowerSeries (Fin 2) ℤ_[p]) = (1 + MvPowerSeries.X 0) * (1 + MvPowerSeries.X 1) by ring,
    mul_pow]
  ring

/-- `[a b] = [a] ∘ [b]`: `(1 + ((1 + X)^b - 1))^a = (1 + X)^{a b}`. -/
lemma binom_mul (a b : ℤ_[p]) : binom p (a * b) - 1 = (binom p a - 1).subst (binom p b - 1) := by
  refine eq_of_natCast (φ := fun t ↦ binom p (t * b) - 1)
    (ψ := fun t ↦ (binom p t - 1).subst (binom p b - 1))
    (fun d ↦ (continuous_coeff_binom_sub_one d).comp (continuous_id.mul continuous_const))
    (continuous_coeff_subst (hasSubst_binom_sub_one b) continuous_coeff_binom_sub_one)
    (fun n ↦ ?_) a
  simp only [binom_natCast, subst_one_add_X_pow_sub_one (hasSubst_binom_sub_one b),
      add_sub_cancel, binom_natCast_mul]

/-- The Lubin–Tate formal `ℤ_p`-module `𝔾̂_m` as a formal `ℤ_p`-module over `ℤ_p`. -/
def multiplicative : FormalAModule ℤ_[p] ℤ_[p] where
  law := { toFormalGroup := 𝔾ₘ }
  smul a := binom p a - 1
  constantCoeff_smul := constantCoeff_binom_sub_one
  smul_map_add := binom_map_add
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst ![binom p a - 1, binom p b - 1] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        exacts [constantCoeff_binom_sub_one a, constantCoeff_binom_sub_one b]
    show _ = (𝔾ₘ (R := ℤ_[p])).toPowerSeries.subst _
    rw [subst_𝔾ₘ _ hs, binom_add]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  smul_mul := binom_mul
  smul_one := by
    rw [show (1 : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) from Nat.cast_one.symm, binom_natCast, pow_one,
      add_sub_cancel_left]
  coeff_one_smul a := by
    rw [map_sub, PowerSeries.binomialSeries_coeff, Ring.choose_one_right, PowerSeries.coeff_one,
      if_neg one_ne_zero, sub_zero, smul_eq_mul, mul_one, Algebra.algebraMap_self_apply]

lemma card_quot_padicInt : Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) = p := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod p)

/-- `[p](X) = (1 + X)^p - 1 ∈ ℰ_p`: `pX` modulo degree `2`, `X^p` modulo `p`. -/
theorem multiplicative_smul_mem_lubinTateSeries :
    (multiplicative (p := p)).smul (p : ℤ_[p]) ∈ PowerSeries.lubinTateSeries (p : ℤ_[p]) := by
  have hp' : p.Prime := hp.out
  have hcoeff (n : ℕ) : PowerSeries.coeff n ((1 + PowerSeries.X) ^ p - 1 : PowerSeries ℤ_[p]) =
      (p.choose n : ℤ_[p]) - if n = 0 then 1 else 0 := by
    rw [map_sub, PowerSeries.coeff_one, ← Polynomial.coe_X, ← Polynomial.coe_one,
      ← Polynomial.coe_add, ← Polynomial.coe_pow, Polynomial.coeff_coe,
      Polynomial.coeff_one_add_X_pow]
  show binom p (p : ℤ_[p]) - 1 ∈ _
  rw [binom_natCast, PowerSeries.lubinTateSeries, Set.mem_ofPred_eq, card_quot_padicInt]
  refine ⟨by simp, ?_, fun n ↦ ?_⟩
  · rw [hcoeff, Nat.choose_one_right, if_neg one_ne_zero, sub_zero]
  · rw [hcoeff, PowerSeries.coeff_X_pow, Ideal.mem_span_singleton]
    rcases Nat.lt_trichotomy n p with h | h | h
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, if_pos rfl, if_neg hp'.ne_zero.symm, Nat.choose_zero_right, Nat.cast_one,
          sub_self, sub_zero]
        exact dvd_zero _
      · rw [if_neg h0.ne', if_neg h.ne, sub_zero, sub_zero]
        exact Nat.cast_dvd_cast (hp'.dvd_choose_self h0.ne' h)
    · rw [h, if_neg hp'.ne_zero, if_pos rfl, Nat.choose_self, Nat.cast_one, sub_zero, sub_self]
      exact dvd_zero _
    · rw [if_neg (by omega), if_neg h.ne', Nat.choose_eq_zero_of_lt h, Nat.cast_zero, sub_zero,
        sub_zero]
      exact dvd_zero _

/-- The Lubin–Tate formal `ℤ_p`-module `𝔾̂_m` for `ϖ = p`: `F_e` with `e(X) = (1 + X)^p - 1`,
`[a](X) = (1 + X)^a - 1` for `a ∈ ℤ_p` (Hazewinkel (32.1.2); Milne, CFT, Ch. I, Example 2.13).
-/
def lubinTateMultiplicative : LubinTateModule ℤ_[p] (p : ℤ_[p]) where
  toFormalAModule := multiplicative
  smul_mem_lubinTateSeries := multiplicative_smul_mem_lubinTateSeries

end Gm

section Psi

variable (p : ℕ) [hp : Fact p.Prime]

/-- `ζ_p, ζ_{p^2}, …` in `ℚ̄_p`. -/
def zetaAux : ℕ → PadicAlgCl p
  | 0 => (HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p).choose
  | n + 1 => (IsAlgClosed.exists_pow_nat_eq (zetaAux n) hp.out.pos).choose

/-- `ζ_{p^m} ∈ ℚ̄_p`, with `ζ_1 = 1` and `ζ_{p^{m+1}}^p = ζ_{p^m}`. -/
def zeta : ℕ → PadicAlgCl p
  | 0 => 1
  | n + 1 => zetaAux p n

lemma zeta_succ_pow (m : ℕ) : zeta p (m + 1) ^ p = zeta p m := by
  cases m with
  | zero =>
    exact (HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p).choose_spec.pow_eq_one
  | succ n => exact (IsAlgClosed.exists_pow_nat_eq (zetaAux p n) hp.out.pos).choose_spec

lemma zeta_add_pow (m j : ℕ) : zeta p (m + j) ^ p ^ j = zeta p m := by
  induction j with
  | zero => simp
  | succ j ih => rw [← add_assoc, pow_succ', pow_mul, zeta_succ_pow, ih]

lemma zeta_pow (m : ℕ) : zeta p m ^ p ^ m = 1 := by
  have h := zeta_add_pow p 0 m
  rwa [zero_add] at h

lemma zeta_one_ne_one : zeta p 1 ≠ 1 :=
  (HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p).choose_spec.ne_one hp.out.one_lt

/-- `ζ_{p^m}` is a primitive `p^m`-th root of unity. -/
lemma isPrimitiveRoot_zeta (m : ℕ) : IsPrimitiveRoot (zeta p m) (p ^ m) := by
  cases m with
  | zero => rw [zeta, pow_zero]; exact IsPrimitiveRoot.one
  | succ k =>
    have h := orderOf_eq_prime_pow (p := p) (n := k) (x := zeta p (k + 1))
      (by rw [add_comm, zeta_add_pow]; exact zeta_one_ne_one p) (zeta_pow p (k + 1))
    rw [← h]
    exact IsPrimitiveRoot.orderOf _

lemma zeta_ne_zero (m : ℕ) : zeta p m ≠ 0 :=
  (isPrimitiveRoot_zeta p m).ne_zero (pow_ne_zero _ hp.out.ne_zero)

lemma zeta_pow_val {k m : ℕ} {c : ZMod (p ^ k)} (h : (m : ZMod (p ^ k)) = c) :
    zeta p k ^ c.val = zeta p k ^ m := by
  rw [← h, ZMod.val_natCast, ← pow_eq_pow_mod m (zeta_pow p k)]

lemma toZModPow_eq_natCast {n m : ℕ} {u : ℤ_[p]} (h : (p : ℤ_[p]) ^ n ∣ u - m) :
    PadicInt.toZModPow n u = m := by
  rw [← sub_eq_zero, ← map_natCast (PadicInt.toZModPow (p := p) n) m, ← map_sub,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact h

lemma dvd_sub_val (n : ℕ) (u : ℤ_[p]) :
    (p : ℤ_[p]) ^ n ∣ u - ((PadicInt.toZModPow n u).val : ℕ) := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_natCast, ZMod.natCast_zmod_val, sub_self]

/-- `ζ_{p^k}^{u mod p^k}`. -/
def psiAux (k : ℕ) (u : ℤ_[p]) : PadicAlgCl p := zeta p k ^ (PadicInt.toZModPow k u).val

lemma psiAux_natCast {k m : ℕ} {u : ℤ_[p]} (h : (p : ℤ_[p]) ^ k ∣ u - m) :
    psiAux p k u = zeta p k ^ m :=
  zeta_pow_val p (toZModPow_eq_natCast p h).symm

lemma psiAux_add (k : ℕ) (u w : ℤ_[p]) : psiAux p k (u + w) = psiAux p k u * psiAux p k w := by
  rw [psiAux_natCast p (m := (PadicInt.toZModPow k u).val + (PadicInt.toZModPow k w).val), pow_add]
  · rfl
  · have := dvd_add (dvd_sub_val p k u) (dvd_sub_val p k w)
    push_cast at this ⊢
    convert this using 1
    ring

lemma psiAux_shift (k j : ℕ) (u : ℤ_[p]) : psiAux p (k + j) (p ^ j * u) = psiAux p k u := by
  rw [psiAux_natCast p (m := p ^ j * (PadicInt.toZModPow k u).val), pow_mul, zeta_add_pow]
  · rfl
  · obtain ⟨t, ht⟩ := dvd_sub_val p k u
    exact ⟨t, by push_cast; rw [← mul_sub, ht]; ring⟩

lemma exists_rep (v : ℚ_[p]) : ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * v‖ ≤ 1 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖v‖ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)
  refine ⟨k, ?_⟩
  rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
  have h0 : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.out.pos) k
  rw [inv_mul_le_iff₀ h0, mul_one]
  exact hk.le

/-- An element of `ℚ_p` of norm `≤ 1` as an element of `ℤ_p`. -/
def ofNormLe (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ℤ_[p] := ⟨x, h⟩

@[simp] lemma coe_ofNormLe (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : (ofNormLe p x h : ℚ_[p]) = x := rfl

/-- The additive character `ψ : ℚ_p → ℚ̄_p^×`, `ψ(u / p^k) = ζ_{p^k}^u`; its kernel is `ℤ_p`. -/
def psi (v : ℚ_[p]) : PadicAlgCl p :=
  psiAux p (exists_rep p v).choose (ofNormLe p _ (exists_rep p v).choose_spec)

lemma psi_eq {v : ℚ_[p]} (k : ℕ) (u : ℤ_[p]) (h : (u : ℚ_[p]) = (p : ℚ_[p]) ^ k * v) :
    psi p v = psiAux p k u := by
  set k₀ := (exists_rep p v).choose
  have e : (p : ℤ_[p]) ^ k * ofNormLe p _ (exists_rep p v).choose_spec =
      (p : ℤ_[p]) ^ k₀ * u := Subtype.ext (by push_cast [coe_ofNormLe]; rw [h]; ring)
  rw [psi, ← psiAux_shift p k₀ k, e, add_comm, psiAux_shift]

lemma psi_add (v w : ℚ_[p]) : psi p (v + w) = psi p v * psi p w := by
  obtain ⟨k, hk⟩ := exists_rep p v
  obtain ⟨l, hl⟩ := exists_rep p w
  let u : ℤ_[p] := (p : ℤ_[p]) ^ l * ofNormLe p _ hk
  let u' : ℤ_[p] := (p : ℤ_[p]) ^ k * ofNormLe p _ hl
  have hu : (u : ℚ_[p]) = (p : ℚ_[p]) ^ (k + l) * v := by
    simp only [u]; push_cast [coe_ofNormLe]; ring
  have hu' : (u' : ℚ_[p]) = (p : ℚ_[p]) ^ (k + l) * w := by
    simp only [u']; push_cast [coe_ofNormLe]; ring
  have huu : ((u + u' : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ (k + l) * (v + w) := by
    push_cast; rw [hu, hu']; ring
  rw [psi_eq p _ _ hu, psi_eq p _ _ hu', psi_eq p _ _ huu, psiAux_add]

lemma psi_zero : psi p 0 = 1 := by
  rw [psi_eq p 0 0 (by simp), psiAux, zeta, one_pow]

lemma psi_of_norm_le_one {v : ℚ_[p]} (hv : ‖v‖ ≤ 1) : psi p v = 1 := by
  rw [psi_eq p 0 (ofNormLe p v hv) (by simp), psiAux, zeta, one_pow]

lemma psi_nsmul (n : ℕ) (v : ℚ_[p]) : psi p (n * v) = psi p v ^ n := by
  induction n with
  | zero => simp [psi_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, psi_add, ih, pow_succ]

lemma psi_pow_eq_one {v : ℚ_[p]} {k : ℕ} (hv : ‖(p : ℚ_[p]) ^ k * v‖ ≤ 1) :
    psi p v ^ p ^ k = 1 := by
  rw [← psi_nsmul, Nat.cast_pow, psi_of_norm_le_one p hv]

lemma norm_le_one_of_psi_eq_one {v : ℚ_[p]} (h : psi p v = 1) : ‖v‖ ≤ 1 := by
  obtain ⟨k, hk⟩ := exists_rep p v
  rw [psi_eq p k (ofNormLe p _ hk) rfl, psiAux, (isPrimitiveRoot_zeta p k).pow_eq_one_iff_dvd] at h
  have h0 : PadicInt.toZModPow k (ofNormLe p _ hk) = 0 := by
    rw [← ZMod.val_eq_zero]
    exact Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h0
  obtain ⟨t, ht⟩ := h0
  have ht' := congrArg (fun x : ℤ_[p] ↦ (x : ℚ_[p])) ht
  simp only [coe_ofNormLe, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at ht'
  have hp0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [mul_right_inj' hp0] at ht'
  rw [ht']
  exact t.norm_le_one

/-- `ψ(a v) = ψ(v)^{a mod p^N}` for `a ∈ ℤ_p` and `p^N v ∈ ℤ_p`. -/
lemma psi_smul (a : ℤ_[p]) {v : ℚ_[p]} {N : ℕ} (hv : ‖(p : ℚ_[p]) ^ N * v‖ ≤ 1) :
    psi p (a * v) = psi p v ^ (PadicInt.toZModPow N a).val := by
  obtain ⟨t, ht⟩ := dvd_sub_val p N a
  have ha : (a : ℚ_[p]) = ((PadicInt.toZModPow N a).val : ℚ_[p]) + (p : ℚ_[p]) ^ N * t := by
    have := congrArg (fun x : ℤ_[p] ↦ (x : ℚ_[p])) ht
    push_cast at this
    rw [← this]
    ring
  rw [ha, add_mul, psi_add, psi_nsmul, mul_comm ((p : ℚ_[p]) ^ N), mul_assoc,
    psi_of_norm_le_one p (v := (t : ℚ_[p]) * _), mul_one]
  rw [norm_mul]
  exact mul_le_one₀ t.norm_le_one (norm_nonneg _) hv

end Psi

section Points

open scoped NNReal
open FormalGroup (𝔾ₘ 𝔾ₘ_toPowerSeries)

variable (p : ℕ) [hp : Fact p.Prime]

/-- `ℤ_p → 𝒪[ℚ̄_p]`. -/
instance algebraIntegersAlgCl : Algebra ℤ_[p] (Valued.integer (PadicAlgCl p)) :=
  Valued.integerAlgebra ℚ_[p] ℤ_[p] (fun a ↦ PadicInt.norm_le_one a) (PadicAlgCl p) fun k ↦ by
    rw [PadicAlgCl.valuation_def]
    exact NNReal.eq (PadicAlgCl.norm_extends p k)

lemma coe_algebraMap_integer (a : ℤ_[p]) :
    ((algebraMap ℤ_[p] (Valued.integer (PadicAlgCl p)) a : Valued.integer (PadicAlgCl p)) :
      PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) a := rfl

lemma mem_maximalIdeal_iff (x : Valued.integer (PadicAlgCl p)) :
    x ∈ Valued.maximalIdeal (PadicAlgCl p) ↔ ‖(x : PadicAlgCl p)‖ < 1 := by
  change x ∈ IsLocalRing.maximalIdeal _ ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers _).isUnit_iff_valuation_eq_one, PadicAlgCl.valuation_def]
  have hx : ‖(x : PadicAlgCl p)‖ ≤ 1 := by
    have := x.2
    rw [Valuation.mem_integer_iff, PadicAlgCl.valuation_def] at this
    exact_mod_cast this
  constructor
  · intro h
    exact lt_of_le_of_ne hx fun h' ↦ h (NNReal.eq (by rw [coe_nnnorm]; exact h'))
  · intro h h'
    have := congrArg NNReal.toReal h'
    simp only [coe_nnnorm, NNReal.coe_one] at this
    exact h.ne this

variable {p} in
lemma norm_one_add_le {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) : ‖1 + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) hy)

variable {p} in
lemma norm_geom_sum_le {z : PadicAlgCl p} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, z ^ i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz

variable {p} in
lemma norm_one_add_pow_sub_one_le {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖(1 + y) ^ n - 1‖ ≤ ‖y‖ := by
  rw [← geom_sum_mul, add_sub_cancel_left, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_geom_sum_le (norm_one_add_le hy) n)

lemma norm_natCast_eq_one {d : ℕ} (hd : ¬ p ∣ d) : ‖(d : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hd

/-- A root of unity of order prime to `p` in `1 + 𝓂` is `1`. -/
lemma eq_zero_of_one_add_pow_eq_one {y : PadicAlgCl p} (hy : ‖y‖ < 1) {d : ℕ} (hd : ¬ p ∣ d)
    (h : (1 + y) ^ d = 1) : y = 0 := by
  by_contra hy0
  have hS : (∑ i ∈ Finset.range d, (1 + y) ^ i) * y = 0 := by
    have := geom_sum_mul (1 + y) d
    rwa [add_sub_cancel_left, h, sub_self] at this
  have hS' : ∑ i ∈ Finset.range d, (1 + y) ^ i = 0 := (mul_eq_zero.1 hS).resolve_right hy0
  have hd' : (d : PadicAlgCl p) = -∑ i ∈ Finset.range d, ((1 + y) ^ i - 1) := by
    rw [Finset.sum_sub_distrib, hS']
    simp
  have := norm_natCast_eq_one p hd
  rw [hd', norm_neg] at this
  have hle : ‖∑ i ∈ Finset.range d, ((1 + y) ^ i - 1)‖ ≤ ‖y‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ ↦
      norm_one_add_pow_sub_one_le hy.le i
  linarith

/-- A torsion point `x` of `𝔾̂_m` (`(1 + x)^n = 1`, `‖x‖ < 1`) has `p`-power order. -/
lemma exists_pow_eq_one {x : PadicAlgCl p} (hx : ‖x‖ < 1) {n : ℕ} (hn : n ≠ 0)
    (h : (1 + x) ^ n = 1) : ∃ j, (1 + x) ^ p ^ j = 1 := by
  obtain ⟨j, d, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  refine ⟨j, ?_⟩
  have h0 := eq_zero_of_one_add_pow_eq_one p (y := (1 + x) ^ p ^ j - 1)
    ((norm_one_add_pow_sub_one_le hx.le _).trans_lt hx) hd (by rw [add_sub_cancel, ← pow_mul, h])
  rwa [sub_eq_zero] at h0

/-- `x +_F y = x + y + x y` for `F = 𝔾̂_m`. -/
lemma evalAdd_gm (x y : Valued.integer (PadicAlgCl p)) :
    (multiplicative (p := p)).law.toFormalGroup.evalAdd x y = x + y + x * y := by
  have h : ((multiplicative (p := p)).law.toFormalGroup.map
      (algebraMap ℤ_[p] (Valued.integer (PadicAlgCl p)))).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) (Valued.integer (PadicAlgCl p))) :
        MvPowerSeries (Fin 2) (Valued.integer (PadicAlgCl p))) := by
    rw [FormalGroup.map_toPowerSeries]
    change MvPowerSeries.map _ (𝔾ₘ (R := ℤ_[p])).toPowerSeries = _
    rw [𝔾ₘ_toPowerSeries]
    simp
  rw [FormalGroup.evalAdd, h, MvPowerSeries.eval₂_coe]
  simp

/-- `[n]_F(x) = (1 + x)^n - 1` for `F = 𝔾̂_m`, computed by iterating `+_F`. -/
lemma nsmulEval_gm (x : Valued.integer (PadicAlgCl p)) (n : ℕ) :
    (multiplicative (p := p)).law.toFormalGroup.nsmulEval x n = (1 + x) ^ n - 1 := by
  induction n with
  | zero => simp [FormalGroup.nsmulEval]
  | succ n ih => rw [FormalGroup.nsmulEval, evalAdd_gm, ih]; ring

lemma norm_psi (v : ℚ_[p]) : ‖psi p v‖ = 1 := by
  obtain ⟨k, hk⟩ := exists_rep p v
  have h := congrArg norm (psi_pow_eq_one p hk)
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 h

/-- `ψ(v) ∈ 𝒪[ℚ̄_p]`. -/
def psiInt (v : ℚ_[p]) : Valued.integer (PadicAlgCl p) :=
  ⟨psi p v, by
    rw [Valuation.mem_integer_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_one, coe_nnnorm,
      norm_psi]⟩

lemma coe_psiInt (v : ℚ_[p]) : (psiInt p v : PadicAlgCl p) = psi p v := rfl

lemma natCast_not_isUnit_algCl : ¬ IsUnit (p : Valued.integer (PadicAlgCl p)) := by
  rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one]
  push_cast
  rw [PadicAlgCl.valuation_p]
  intro h
  have h1 : (1 : ℝ≥0) < p := by exact_mod_cast hp.out.one_lt
  rw [one_div, inv_eq_one] at h
  exact h1.ne' h

/-- `ζ - 1 ∈ 𝓂` for a `p`-power root of unity `ζ`: mod `p`, `(ζ - 1)^{p^m} = ζ^{p^m} - 1`. -/
lemma sub_one_mem_maximalIdeal {z : Valued.integer (PadicAlgCl p)} {m : ℕ} (hz : z ^ p ^ m = 1) :
    z - 1 ∈ Valued.maximalIdeal (PadicAlgCl p) := by
  have hpn : (p : Valued.integer (PadicAlgCl p)) ∈ nonunits _ := natCast_not_isUnit_algCl p
  have := CharP.quotient (Valued.integer (PadicAlgCl p)) p hpn
  have h0 : Ideal.Quotient.mk (Ideal.span {(p : Valued.integer (PadicAlgCl p))})
      ((z - 1) ^ p ^ m) = 0 := by
    rw [map_pow, map_sub, map_one, sub_pow_char_pow, ← map_pow, hz, map_one, one_pow, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  have hmax : (p : Valued.integer (PadicAlgCl p)) ∈ Valued.maximalIdeal (PadicAlgCl p) := hpn
  exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime.mem_of_pow_mem _
    ((Valued.maximalIdeal (PadicAlgCl p)).mem_of_dvd h0 hmax)

lemma psiInt_pow_eq_one {v : ℚ_[p]} {k : ℕ} (hv : ‖(p : ℚ_[p]) ^ k * v‖ ≤ 1) :
    psiInt p v ^ p ^ k = 1 :=
  Subtype.ext (by simpa [coe_psiInt] using psi_pow_eq_one p hv)

/-- The point `ψ(v) - 1` of `𝔾̂_m(ℚ̄_p)`. -/
def psiPt (v : ℚ_[p]) : (multiplicative (p := p)).law.toFormalGroup.Points (PadicAlgCl p) :=
  ⟨psiInt p v - 1, sub_one_mem_maximalIdeal p (psiInt_pow_eq_one p
    (exists_rep p v).choose_spec)⟩

/-- `v ↦ (ψ(v / p^n) - 1)_n`, the map `ℚ_p → V_p(𝔾̂_m)`. -/
def phiSeq (v : ℚ_[p]) : ℕ → (multiplicative (p := p)).law.toFormalGroup.Points (PadicAlgCl p) :=
  fun n ↦ psiPt p (v / (p : ℚ_[p]) ^ n)

lemma norm_pow_mul_div {v : ℚ_[p]} {k : ℕ} (hk : ‖(p : ℚ_[p]) ^ k * v‖ ≤ 1) (n : ℕ) :
    ‖(p : ℚ_[p]) ^ (n + k) * (v / (p : ℚ_[p]) ^ n)‖ ≤ 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e : (p : ℚ_[p]) ^ (n + k) * (v / (p : ℚ_[p]) ^ n) = (p : ℚ_[p]) ^ k * v := by
    field_simp
    ring
  rwa [e]

lemma phiSeq_mem (v : ℚ_[p]) :
    phiSeq p v ∈ (multiplicative (p := p)).law.toFormalGroup.rationalTateModule
      (PadicAlgCl p) p := by
  obtain ⟨k, hk⟩ := exists_rep p v
  refine ⟨fun n ↦ ⟨p ^ (n + k), pow_pos hp.out.pos _, ?_⟩, fun n ↦ ?_⟩
  · change FormalGroup.nsmulEval _ (psiInt p _ - 1) _ = 0
    rw [nsmulEval_gm, add_sub_cancel, psiInt_pow_eq_one p (norm_pow_mul_div p hk n), sub_self]
  · change FormalGroup.nsmulEval _ (psiInt p _ - 1) _ = psiInt p _ - 1
    rw [nsmulEval_gm, add_sub_cancel]
    congr 1
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, coe_psiInt]
    rw [← psi_nsmul]
    congr 1
    have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    field_simp
    ring

end Points

section Bijection

variable (p : ℕ) [hp : Fact p.Prime]

lemma psi_neg_mul (v : ℚ_[p]) : psi p (-v) * psi p v = 1 := by
  rw [← psi_add, neg_add_cancel, psi_zero]

lemma psi_ne_zero (v : ℚ_[p]) : psi p v ≠ 0 := fun h ↦ by
  simpa [h] using psi_neg_mul p v

lemma phiSeq_val (v : ℚ_[p]) (n : ℕ) :
    (((phiSeq p v n).val : Valued.integer (PadicAlgCl p)) : PadicAlgCl p) =
      psi p (v / (p : ℚ_[p]) ^ n) - 1 := rfl

lemma phiSeq_injective : Function.Injective (phiSeq p) := by
  intro v w h
  have hn (n : ℕ) : ‖(v - w) / (p : ℚ_[p]) ^ n‖ ≤ 1 := by
    have e := congrArg (fun x ↦ (((x n).val : Valued.integer (PadicAlgCl p)) : PadicAlgCl p)) h
    simp only [phiSeq_val, sub_left_inj] at e
    apply norm_le_one_of_psi_eq_one p
    have e2 : psi p (v / (p : ℚ_[p]) ^ n) =
        psi p (w / (p : ℚ_[p]) ^ n) * psi p ((v - w) / (p : ℚ_[p]) ^ n) := by
      rw [← psi_add]; congr 1; ring
    rw [e] at e2
    exact (mul_right_eq_self₀.1 e2.symm).resolve_right (psi_ne_zero p _)
  by_contra hvw
  have hpos : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hvw)
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hpos
  have h1 := hn k
  have hp0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [norm_div, Padic.norm_p_pow, div_le_one (zpow_pos (by exact_mod_cast hp.out.pos) _)] at h1
  exact absurd hk (not_lt.2 h1)

lemma phiSeq_surjective (x : ℕ → (multiplicative (p := p)).law.toFormalGroup.Points (PadicAlgCl p))
    (hx : x ∈ (multiplicative (p := p)).law.toFormalGroup.rationalTateModule (PadicAlgCl p) p) :
    ∃ v, phiSeq p v = x := by
  set z : ℕ → PadicAlgCl p := fun n ↦ 1 + (((x n).val : Valued.integer (PadicAlgCl p)) :
    PadicAlgCl p) with hzdef
  have hnorm (n : ℕ) : ‖(((x n).val : Valued.integer (PadicAlgCl p)) : PadicAlgCl p)‖ < 1 :=
    (mem_maximalIdeal_iff p _).1 (x n).mem
  have hz (n : ℕ) : z (n + 1) ^ p = z n := by
    have e := congrArg (fun y : Valued.integer (PadicAlgCl p) ↦ (y : PadicAlgCl p)) (hx.2 n)
    simp only [nsmulEval_gm] at e
    push_cast at e
    simp only [hzdef]
    rw [← e]
    ring
  obtain ⟨m, hm0, hm⟩ := hx.1 0
  obtain ⟨J, hJ⟩ : ∃ J, z 0 ^ p ^ J = 1 := by
    refine exists_pow_eq_one p (hnorm 0) hm0.ne' ?_
    have e := congrArg (fun y : Valued.integer (PadicAlgCl p) ↦ (y : PadicAlgCl p)) hm
    simp only [nsmulEval_gm] at e
    push_cast at e
    rwa [sub_eq_zero] at e
  have hzn (n : ℕ) : z n ^ p ^ (n + J) = 1 := by
    induction n with
    | zero => rwa [zero_add]
    | succ n ih => rw [show n + 1 + J = n + J + 1 by omega, pow_succ', pow_mul, hz, ih]
  have hc (n : ℕ) : ∃ c : ℕ, c < p ^ (n + J) ∧ zeta p (n + J) ^ c = z n :=
    haveI : NeZero (p ^ (n + J)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    (isPrimitiveRoot_zeta p (n + J)).eq_pow_of_pow_eq_one (hzn n)
  choose c hclt hcz using hc
  have hcomp (n : ℕ) : ((p : ℤ) ^ (n + J)) ∣ (c (n + 1) : ℤ) - c n := by
    have e : zeta p (n + J) ^ c (n + 1) = zeta p (n + J) ^ c n := by
      rw [hcz, ← hz, ← hcz, ← pow_mul, mul_comm, pow_mul,
        show n + 1 + J = n + J + 1 by omega, zeta_succ_pow]
    have e2 : zeta p (n + J) ^ ((c (n + 1) : ℤ) - c n) = 1 := by
      rw [zpow_sub₀ (zeta_ne_zero p _), zpow_natCast, zpow_natCast, e, div_self (pow_ne_zero _
        (zeta_ne_zero p _))]
    have := ((isPrimitiveRoot_zeta p (n + J)).zpow_eq_one_iff_dvd _).1 e2
    exact_mod_cast this
  let f : ℕ → ℤ := fun i ↦ if i < J then c 0 else c (i - J)
  have hf (i : ℕ) : (p : ℤ) ^ i ∣ f (i + 1) - f i := by
    by_cases h1 : i + 1 < J
    · simp [f, h1, show i < J by omega]
    by_cases h2 : i < J
    · simp [f, h1, h2, show i + 1 - J = 0 by omega]
    · simp only [f, h1, h2, if_false]
      have := hcomp (i - J)
      rwa [show i - J + 1 = i + 1 - J by omega, show i - J + J = i by omega] at this
  set u := PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f p hf)
  have hu (n : ℕ) : PadicInt.toZModPow (n + J) u = ((c n : ℕ) : ZMod (p ^ (n + J))) := by
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p hf]
    simp [f]
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨(u : ℚ_[p]) / (p : ℚ_[p]) ^ J, funext fun n ↦ ?_⟩
  apply FormalGroup.IdealPoint.ext
  apply Subtype.ext
  change psi p _ - 1 = _
  rw [psi_eq p (n + J) u (by field_simp; ring), psiAux, zeta_pow_val p (hu n).symm, hcz]
  simp only [hzdef]
  ring

/-- `ℚ_p ≃ V_p(𝔾̂_m) ⊆ 𝔾̂_m(ℚ̄_p)^ℕ`, `v ↦ (ψ(v / p^n) - 1)_n`. -/
def tateEquiv : ℚ_[p] ≃ (multiplicative (p := p)).law.toFormalGroup.rationalTateModule
    (PadicAlgCl p) p :=
  Equiv.ofBijective (fun v ↦ ⟨phiSeq p v, phiSeq_mem p v⟩)
    ⟨fun _ _ h ↦ phiSeq_injective p (congrArg Subtype.val h),
      fun x ↦ (phiSeq_surjective p x.1 x.2).imp fun _ h ↦ Subtype.ext h⟩

end Bijection

section Eval

open Filter Topology
open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

variable (p : ℕ) [hp : Fact p.Prime]

/-- The ideal `{x : ‖x‖ < ε}` of `𝒪[ℚ̄_p]`. -/
def ballIdeal (ε : ℝ) (hε : 0 < ε) : Ideal (Valued.integer (PadicAlgCl p)) where
  carrier := {x | ‖(x : PadicAlgCl p)‖ < ε}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at hx hy ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  zero_mem' := by simpa using hε
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at hx ⊢
    have hc : ‖(c : PadicAlgCl p)‖ ≤ 1 := by
      have := c.2
      rw [Valuation.mem_integer_iff, PadicAlgCl.valuation_def] at this
      exact_mod_cast this
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hx

instance isLinearTopology_integer :
    IsLinearTopology (Valued.integer (PadicAlgCl p)) (Valued.integer (PadicAlgCl p)) := by
  have h : (𝓝 (0 : Valued.integer (PadicAlgCl p))).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ ((↑) : Valued.integer (PadicAlgCl p) → PadicAlgCl p) ⁻¹' Metric.ball 0 ε) := by
    rw [nhds_subtype]
    exact Metric.nhds_basis_ball.comap _
  refine IsLinearTopology.mk_of_hasBasis (Valued.integer (PadicAlgCl p))
    (s := fun ε : {ε : ℝ // 0 < ε} ↦ ballIdeal p ε.1 ε.2) (p := fun _ ↦ True) ?_
  refine ⟨fun t ↦ ?_⟩
  rw [h.mem_iff]
  constructor
  · rintro ⟨ε, hε, ht⟩
    exact ⟨⟨ε, hε⟩, trivial, fun x hx ↦ ht (by simpa [ballIdeal] using hx)⟩
  · rintro ⟨⟨ε, hε⟩, -, ht⟩
    exact ⟨ε, hε, fun x hx ↦ ht (by simpa [ballIdeal] using hx)⟩

lemma hasEval_of_norm_lt_one {x : Valued.integer (PadicAlgCl p)} (hx : ‖(x : PadicAlgCl p)‖ < 1) :
    PowerSeries.HasEval x := by
  rw [PowerSeries.hasEval_def, IsTopologicallyNilpotent, nhds_subtype, tendsto_comap_iff]
  simpa [Function.comp_def] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx

local notation "𝒪ₚ" => Valued.integer (PadicAlgCl p)

/-- `f = g + q h` with `q(x) = 0` evaluates to `g(x)`. -/
lemma eval₂_add_mul {x : 𝒪ₚ} (hx : ‖(x : PadicAlgCl p)‖ < 1)
    (g q : Polynomial (𝒪ₚ))
    (h : PowerSeries (𝒪ₚ)) (hq : q.eval x = 0) :
    PowerSeries.eval₂ (RingHom.id _) x ((g : PowerSeries _) + (q : PowerSeries _) * h) =
      g.eval x := by
  classical
  set f : PowerSeries 𝒪ₚ := (g : PowerSeries 𝒪ₚ) + (q : PowerSeries 𝒪ₚ) * h
  let T : MvPolynomial Unit 𝒪ₚ → 𝒪ₚ := MvPolynomial.eval₂ (RingHom.id 𝒪ₚ) (fun _ ↦ x)
  let P : ℕ → MvPolynomial Unit 𝒪ₚ := fun k ↦
    (MvPolynomial.uniqueAlgEquiv 𝒪ₚ Unit).symm (g + q * PowerSeries.trunc k h)
  have hPe (k : ℕ) : ((P k : MvPolynomial Unit 𝒪ₚ) : MvPowerSeries Unit 𝒪ₚ) =
      ((g + q * PowerSeries.trunc k h : Polynomial 𝒪ₚ) : PowerSeries 𝒪ₚ) := by
    rw [MvPolynomial.toMvPowerSeries_pUnitAlgEquiv]
    simp only [P, AlgEquiv.apply_symm_apply]
  have hPT (k : ℕ) : T (P k) = g.eval x := by
    simp only [T, P, MvPolynomial.eval₂_const_uniqueAlgEquiv_symm, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_id, hq]
    simp
  have hPt : Tendsto (fun k ↦ ((P k : MvPolynomial Unit 𝒪ₚ) : MvPowerSeries Unit 𝒪ₚ)) atTop
      (𝓝 f) := by
    simp_rw [hPe]
    push_cast
    exact tendsto_const_nhds.add
      (tendsto_const_nhds.mul (PowerSeries.WithPiTopology.tendsto_trunc_atTop 𝒪ₚ h))
  have hT : UniformContinuous T := MvPolynomial.toMvPowerSeries_uniformContinuous continuous_id
    (PowerSeries.hasEval (hasEval_of_norm_lt_one p hx))
  have hDI := MvPolynomial.toMvPowerSeries_isDenseInducing (σ := Unit) (R := 𝒪ₚ)
  have hUI := MvPolynomial.toMvPowerSeries_isUniformInducing (σ := Unit) (R := 𝒪ₚ)
  have hP : Tendsto P atTop (comap MvPolynomial.toMvPowerSeries (𝓝 f)) :=
    tendsto_comap_iff.2 hPt
  have hTP : T ∘ P = fun _ ↦ g.eval x := funext hPT
  change MvPowerSeries.eval₂ (RingHom.id 𝒪ₚ) (fun _ ↦ x) f = _
  unfold MvPowerSeries.eval₂
  split_ifs with H
  · have h1 : Tendsto P atTop (𝓝 H.choose) := by
      rw [hDI.isInducing.tendsto_nhds_iff]
      change Tendsto (fun k ↦ ((P k : MvPolynomial Unit 𝒪ₚ) : MvPowerSeries Unit 𝒪ₚ)) atTop _
      rwa [H.choose_spec]
    have h2 := (hT.continuous.tendsto _).comp h1
    rw [hTP] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  · refine hDI.extend_eq_of_tendsto ?_
    have := hDI.comap_nhds_neBot f
    have hcau : Cauchy (map T (comap MvPolynomial.toMvPowerSeries (𝓝 f))) :=
      ((cauchy_nhds).comap' hUI.comap_uniformity.le inferInstance).map hT
    refine le_nhds_of_cauchy_adhp hcau ?_
    have h3 : Tendsto (fun _ : ℕ ↦ g.eval x) atTop
        (map T (comap MvPolynomial.toMvPowerSeries (𝓝 f))) := by
      rw [← hTP]
      exact tendsto_map.comp hP
    rw [ClusterPt]
    refine neBot_of_le (f := pure (g.eval x)) (le_inf (pure_le_nhds _) ?_)
    rw [Tendsto, Filter.map_const] at h3
    exact h3

/-- `(1 + X)^a - 1 = ((1 + X)^m - 1) + ((1 + X)^{p^N} - 1) h` for `m = a mod p^N`. -/
lemma binom_sub_one_decomp (a : ℤ_[p]) (N : ℕ) : ∃ h : PowerSeries ℤ_[p],
    binom p a - 1 = ((1 + PowerSeries.X) ^ (PadicInt.toZModPow N a).val - 1) +
      ((1 + PowerSeries.X) ^ p ^ N - 1) * h := by
  obtain ⟨t, ht⟩ := dvd_sub_val p N a
  set m := (PadicInt.toZModPow N a).val
  have ha : a = (m : ℤ_[p]) + t * ((p ^ N : ℕ) : ℤ_[p]) := by
    rw [← sub_eq_iff_eq_add', ht]; push_cast; ring
  obtain ⟨k, hk⟩ := PowerSeries.X_dvd_iff.2 (constantCoeff_binom_sub_one t)
  have hQ : PowerSeries.HasSubst (binom p ((p ^ N : ℕ) : ℤ_[p]) - 1) := hasSubst_binom_sub_one _
  have e := binom_mul t ((p ^ N : ℕ) : ℤ_[p])
  rw [hk, ← PowerSeries.coe_substAlgHom hQ, map_mul, PowerSeries.coe_substAlgHom hQ,
    PowerSeries.subst_X hQ, binom_natCast] at e
  refine ⟨(1 + PowerSeries.X) ^ m *
    PowerSeries.subst ((1 + PowerSeries.X) ^ p ^ N - 1 : PowerSeries ℤ_[p]) k, ?_⟩
  rw [ha, binom_add, binom_natCast, eq_add_of_sub_eq' e]
  ring

lemma sub_one_norm_lt {z : 𝒪ₚ} {N : ℕ} (hz : z ^ p ^ N = 1) :
    ‖((z - 1 : 𝒪ₚ) : PadicAlgCl p)‖ < 1 :=
  (mem_maximalIdeal_iff p _).1 (sub_one_mem_maximalIdeal p hz)

/-- `[a]_F(z - 1) = z^{a mod p^N} - 1` for `F = 𝔾̂_m` and `z^{p^N} = 1`. -/
lemma evalSMul_sub_one (a : ℤ_[p]) {z : 𝒪ₚ} {N : ℕ}
    (hz : z ^ p ^ N = 1) :
    (multiplicative (p := p)).evalSMul (PadicAlgCl p) a (z - 1) =
      z ^ (PadicInt.toZModPow N a).val - 1 := by
  obtain ⟨h, hh⟩ := binom_sub_one_decomp p a N
  set m := (PadicInt.toZModPow N a).val
  have e : PowerSeries.map (algebraMap ℤ_[p] 𝒪ₚ) ((multiplicative (p := p)).smul a) =
      (((1 + Polynomial.X) ^ m - 1 : Polynomial 𝒪ₚ) : PowerSeries 𝒪ₚ) +
      (((1 + Polynomial.X) ^ p ^ N - 1 : Polynomial 𝒪ₚ) : PowerSeries 𝒪ₚ) *
        PowerSeries.map (algebraMap ℤ_[p] 𝒪ₚ) h := by
    change PowerSeries.map _ (binom p a - 1) = _
    rw [hh]
    simp
  rw [FormalAModule.evalSMul, e, eval₂_add_mul p (sub_one_norm_lt p hz)]
  · simp
  · simp [hz]

end Eval

section Model

/-- `ℚ_{2^1} = ℚ₂` inside `ℚ̄₂`: the roots of `X² - X` are `0` and `1`. -/
theorem unramifiedExt_one_eq_bot :
    IntermediateField.adjoin ℚ_[2]
      ((Polynomial.X ^ 2 ^ 1 - Polynomial.X : Polynomial ℚ_[2]).rootSet Kbar) = ⊥ := by
  rw [IntermediateField.adjoin_eq_bot_iff]
  intro x hx
  rw [Polynomial.mem_rootSet] at hx
  have h := hx.2
  simp only [pow_one, map_sub, map_pow, Polynomial.aeval_X] at h
  have h' : x * (x - 1) = 0 := by rw [← h]; ring
  rcases mul_eq_zero.1 h' with h0 | h1
  · rw [h0]; exact zero_mem _
  · rw [sub_eq_zero.1 h1]; exact one_mem _

/-- `ℚ_{2^1} ≃ ℚ₂`. -/
def unramifiedExtOneEquiv : UnramifiedExt 2 Kbar 1 ≃ₐ[ℚ_[2]] ℚ_[2] :=
  (IntermediateField.equivOfEq unramifiedExt_one_eq_bot).trans (IntermediateField.botEquiv _ _)

/-- The `2`-adic cyclotomic character `χ : Gal(ℚ̄₂/ℚ₂) → ℤ₂^× ⊆ ℚ₂`. -/
def chi : Gal2 →* ℚ_[2] :=
  ((PadicInt.Coe.ringHom (p := 2) : ℤ_[2] →+* ℚ_[2]) : ℤ_[2] →* ℚ_[2]).comp
    ((Units.coeHom ℤ_[2]).comp
      ((cyclotomicCharacter Kbar 2).comp (MulSemiringAction.toRingAut Gal2 Kbar)))

lemma continuous_chi : Continuous chi := by
  have hc : Continuous fun x : ℤ_[2] ↦ (x : ℚ_[2]) :=
    (Isometry.of_dist_eq (f := fun x : ℤ_[2] ↦ (x : ℚ_[2])) fun _ _ ↦ rfl).continuous
  exact hc.comp ((Units.continuous_val (M := ℤ_[2])).comp
    (cyclotomicCharacter.continuous 2 ℚ_[2] Kbar))

/-- `ℚ₂(1)`: `ℚ_{2^1} = ℚ₂` with `g` acting by `χ(g)`. -/
def cycRep : Representation ℚ_[2] Gal2 (UnramifiedExt 2 Kbar 1) :=
  (algebraMap ℚ_[2] (Module.End ℚ_[2] (UnramifiedExt 2 Kbar 1))).toMonoidHom.comp chi

lemma cycRep_apply (g : Gal2) (v : UnramifiedExt 2 Kbar 1) : cycRep g v = chi g • v := rfl

/-- The bijection `ℚ_{2^1} ≃ V₂(𝔾̂_m)`, `v ↦ (ψ(v / 2^n) - 1)_n`. -/
def cycEquiv : UnramifiedExt 2 Kbar 1 ≃
    (lubinTateMultiplicative (p := 2)).law.toFormalGroup.rationalTateModule Kbar 2 :=
  unramifiedExtOneEquiv.toEquiv.trans (tateEquiv 2)

lemma cycEquiv_val (v : UnramifiedExt 2 Kbar 1) (n : ℕ) :
    ((cycEquiv v).1 n).val = psiInt 2 (unramifiedExtOneEquiv v / (2 : ℚ_[2]) ^ n) - 1 := by
  rfl

lemma psi_pow_two_pow (w : ℚ_[2]) : ∃ N, psi 2 w ^ 2 ^ N = 1 :=
  ⟨_, psi_pow_eq_one 2 (exists_rep 2 w).choose_spec⟩

/-- `ℤ₂ → ℚ_{2^1}` factors through `ℚ₂`. -/
theorem algebraMap_padicInt_unramifiedExt (a : ℤ_[2]) :
    algebraMap ℤ_[2] (UnramifiedExt 2 Kbar 1) a = algebraMap ℚ_[2] _ (a : ℚ_[2]) :=
  IsScalarTower.algebraMap_apply ℤ_[2] ℚ_[2] (UnramifiedExt 2 Kbar 1) a

/-- `V(1) = V₂(𝔾̂_m) = ℚ₂(1)`: the `ℚ_{2^r}`-representation attached to the Lubin–Tate formal
`ℤ₂`-module `𝔾̂_m` (`π = 2`, `r = 1`, `[a](X) = (1 + X)^a - 1`), with `Gal(ℚ̄₂/ℚ₂)` acting by the
cyclotomic character; `v ∈ ℚ₂` corresponds to `(ψ(v / 2^n) - 1)_n ∈ V₂(𝔾̂_m)`, `ψ` the
character `ℚ₂ → μ_{2^∞}` with `ψ(2^{-n}) = ζ_{2^n}`.
See more: Fontaine–Ouyang, §7.2.8, Examples (2), `r = 1`. -/
def ltV1Rep : LubinTateRep 2 Kbar Gal2 1 ℤ_[2] ((2 : ℕ) : ℤ_[2]) where
  toFDRep := FDRep.of cycRep
  scalar := Algebra.lmul ℚ_[2] (UnramifiedExt 2 Kbar 1)
  semilinear g a b hab := LinearMap.ext fun v ↦ by
    have ha : (a : Kbar) ∈ (⊥ : IntermediateField ℚ_[2] Kbar) :=
      unramifiedExt_one_eq_bot ▸ a.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 ha
    have hb : b = a := Subtype.ext (by
      rw [hab, ← hq]
      exact AlgEquiv.commutes g q)
    subst hb
    change cycRep g (b * v) = b * cycRep g v
    rw [cycRep_apply, cycRep_apply, mul_smul_comm]
  continuous v := by
    let _ : TopologicalSpace (UnramifiedExt 2 Kbar 1) := moduleTopology ℚ_[2] _
    have : IsModuleTopology ℚ_[2] (UnramifiedExt 2 Kbar 1) := ⟨rfl⟩
    exact continuous_chi.smul continuous_const
  valuation_extends x := by
    rw [PadicAlgCl.valuation_def]
    exact NNReal.eq (PadicAlgCl.norm_extends 2 x)
  algebraMap_injective a b h := by
    rw [algebraMap_padicInt_unramifiedExt, algebraMap_padicInt_unramifiedExt] at h
    exact Subtype.ext ((algebraMap ℚ_[2] _).injective h)
  mem_range_iff x := by
    have hx : (x : Kbar) ∈ (⊥ : IntermediateField ℚ_[2] Kbar) := unramifiedExt_one_eq_bot ▸ x.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hx
    obtain rfl : x = algebraMap ℚ_[2] _ q := Subtype.ext hq.symm
    change _ ↔ Valued.v (algebraMap ℚ_[2] Kbar q) ≤ 1
    rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_one, coe_nnnorm, PadicAlgCl.norm_extends]
    constructor
    · rintro ⟨a, ha⟩
      rw [algebraMap_padicInt_unramifiedExt] at ha
      rw [← (algebraMap ℚ_[2] _).injective ha]
      exact a.norm_le_one
    · intro h
      exact ⟨⟨q, h⟩, algebraMap_padicInt_unramifiedExt _⟩
  algebraMap_compat a := by
    rw [coe_algebraMap_integer, algebraMap_padicInt_unramifiedExt]
    rfl
  uniformizer := Or.inl rfl
  lt := lubinTateMultiplicative
  equiv := cycEquiv
  equiv_add v w n := by
    change ((cycEquiv (v + w)).1 n).val = _
    rw [cycEquiv_val, cycEquiv_val, cycEquiv_val]
    change _ = (multiplicative (p := 2)).law.toFormalGroup.evalAdd _ _
    rw [evalAdd_gm]
    apply Subtype.ext
    simp only [AddSubgroupClass.coe_sub, AddMemClass.coe_add, MulMemClass.coe_mul,
      OneMemClass.coe_one, coe_psiInt, map_add, add_div, psi_add]
    ring
  equiv_smul a v n := by
    change ((cycEquiv (algebraMap ℤ_[2] (UnramifiedExt 2 Kbar 1) a * v)).1 n).val = _
    rw [cycEquiv_val, cycEquiv_val]
    obtain ⟨k, hk⟩ := exists_rep 2 (unramifiedExtOneEquiv v / (2 : ℚ_[2]) ^ n)
    change _ = (multiplicative (p := 2)).evalSMul Kbar a _
    rw [evalSMul_sub_one 2 a (psiInt_pow_eq_one 2 hk)]
    congr 1
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, coe_psiInt, coe_psiInt, ← psi_smul 2 a hk, map_mul,
      mul_div_assoc]
    congr 2
    exact unramifiedExtOneEquiv.commutes (a : ℚ_[2])
  equiv_act g v n := by
    change (((cycEquiv (cycRep g v)).1 n).val : Kbar) = _
    rw [cycEquiv_val, cycEquiv_val]
    obtain ⟨k, hk⟩ := exists_rep 2 (unramifiedExtOneEquiv v / (2 : ℚ_[2]) ^ n)
    simp only [AddSubgroupClass.coe_sub, OneMemClass.coe_one, coe_psiInt, smul_sub, smul_one]
    congr 1
    rw [cycRep_apply, Algebra.smul_def, map_mul, AlgEquiv.commutes,
      Algebra.algebraMap_self_apply, mul_div_assoc]
    have hs := cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut Gal2 Kbar g) _
      (psi_pow_eq_one 2 hk)
    rw [MulSemiringAction.toRingAut_apply] at hs
    change _ = g • psi 2 _
    rw [MulSemiringAction.toRingEquiv_apply_apply] at hs
    rw [hs]
    exact psi_smul 2 _ hk

end Model

/-- `ℚ₄` is a one-dimensional `ℚ₄`-representation
(free of rank one over `ℚ₄` through `scalar`, on the generator `1`). -/
theorem q4Rep_oneDim :
    ∃ v : q4Rep.toFDRep, v ≠ 0 ∧ ∀ w, ∃ a, w = q4Rep.scalar a v := by
  refine ⟨(1 : UnramifiedExt 2 Kbar 2), ?_, fun w ↦ ⟨w, ?_⟩⟩
  · exact (one_ne_zero : (1 : UnramifiedExt 2 Kbar 2) ≠ 0)
  · exact ((mul_one (show UnramifiedExt 2 Kbar 2 from w)).symm :)

/-- `V(1) = ℚ₂(1)` is one-dimensional over `ℚ_{2^1}` (through `scalar`, on the generator `1`). -/
theorem ltV1Rep_oneDim :
    ∃ v : ltV1Rep.toFDRep, v ≠ 0 ∧ ∀ w, ∃ a, w = ltV1Rep.scalar a v := by
  refine ⟨(1 : UnramifiedExt 2 Kbar 1), ?_, fun w ↦ ⟨w, ?_⟩⟩
  · exact (one_ne_zero : (1 : UnramifiedExt 2 Kbar 1) ≠ 0)
  · exact ((mul_one (show UnramifiedExt 2 Kbar 1 from w)).symm :)

end PAdicHodge.LubinTateSanity.Models
