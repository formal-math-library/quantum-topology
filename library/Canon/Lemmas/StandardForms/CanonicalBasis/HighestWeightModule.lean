/-
An integrable highest weight module is Lusztig's quotient of `f`.
-/
import Canon.Lemmas.StandardForms.CanonicalBasis.NegativePart
import Canon.Lemmas.Crystal.Loop.Simple
import Canon.Lemmas.Crystal.UqString
import Canon.Lemmas.QuantumGroup.IntegrableRootFormBar
import Canon.QuantumGroup.WeightModule

/-!
# Integrable highest weight modules of a lattice datum

Let `V` be a module over `U` with a vector `v` of weight `wt`, `wt (root i) = d_i n_i`, killed
by the `E_i`.  When each `F_i` is locally nilpotent, `F_i ^ (n_i + 1) v = 0`, so `P ↦ φ P • v`
factors through `f / ∑ f θ_i^(n_i + 1)` and is a map of modules over `U`; that module is simple,
so the map is injective if `v ≠ 0` and bijective if moreover `v` generates.

## Main results

* `StandardForms.CanonicalBasis.exists_hom`: the map from the quotient of `f`.
* `StandardForms.CanonicalBasis.negHom_smul_eq_zero_iff`: the kernel of `P ↦ φ P • v`.
* `StandardForms.CanonicalBasis.exists_negHom_smul_eq`: it is surjective.
-/

namespace StandardForms.CanonicalBasis

open QuantumGroup QuantumGroup.IntegrableModule

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ}
  {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ) R) V]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) R) V]
  {n : I → ℕ} {wt : Λ →+ ℤ} {v : V}

/-- A highest weight vector of weight `wt` in a module on which `F_i` is locally nilpotent is
killed by `F_i ^ (n_i + 1)`. -/
theorem F_pow_succ_smul_highest (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (hv : IsHighestWeightVector (genericParameter ℚ) R V wt v) (i : I)
    (hnF : ∀ x : V, ∃ N : ℕ, Uq.F (RatFunc ℚ) (genericParameter ℚ) R i ^ N • x = 0) :
    Uq.F (RatFunc ℚ) (genericParameter ℚ) R i ^ (n i + 1) • v = 0 := by
  refine Uq.F_pow_succ_smul_eq_zero i ?_ hnF (hv.2.2 i) ?_
  · intro m hm h
    have hd : ((C.d i : ℤ) * m).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact mul_ne_zero (Int.natCast_ne_zero.mpr (C.d_pos i).ne') hm
    rw [← zpow_natCast, ← zpow_mul] at h
    rcases Int.natAbs_eq ((C.d i : ℤ) * m) with e | e <;> rw [e] at h
    · rw [zpow_natCast] at h
      refine ratFunc_X_pow_ne_one hd ?_
      simpa using congrArg Units.val h
    · rw [zpow_neg, inv_eq_one, zpow_natCast] at h
      refine ratFunc_X_pow_ne_one hd ?_
      simpa using congrArg Units.val h
  · rw [hv.2.1 (R.root i), hwt i, zpow_mul, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The map `P • v_λ ↦ φ P • v` from the quotient of `f` commutes with the quantum group. -/
theorem exists_hom (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (φ : LusztigAlgebraB C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) R)
    (hφ : ∀ i, φ (LusztigAlgebraB.theta C i) = Uq.F (RatFunc ℚ) (genericParameter ℚ) R i)
    (hK : v ∈ QuantumGroup.weightSpace (genericParameter ℚ) R V wt)
    (hE : ∀ i, Uq.E (RatFunc ℚ) (genericParameter ℚ) R i • v = 0)
    (hF : ∀ i, Uq.F (RatFunc ℚ) (genericParameter ℚ) R i ^ (n i + 1) • v = 0) :
    ∃ Φ : Carrier C n →ₗ[RatFunc ℚ] V,
      (∀ P : LusztigAlgebraB C, Φ (P • Carrier.vector C n) = φ P • v) ∧
      ∀ (u : Uq (RatFunc ℚ) (genericParameter ℚ) R) x, Φ (rep C n R hwt u x) = u • Φ x := by
  let g : LusztigAlgebraB C →ₗ[RatFunc ℚ] V :=
    { toFun := fun P => φ P • v
      map_add' := fun P Q => by rw [map_add, add_smul]
      map_smul' := fun c P => by rw [map_smul, smul_assoc, RingHom.id_apply] }
  have hker : ∀ P ∈ relations C n, g P = 0 := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      show φ (LusztigAlgebraB.theta C i ^ (n i + 1)) • v = 0
      rw [map_pow, hφ, hF i]
    | zero => exact map_zero g
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx =>
      show φ (a • x) • v = 0
      rw [smul_eq_mul, map_mul, mul_smul, show φ x • v = 0 from hx, smul_zero]
  let Φ : Carrier C n →ₗ[RatFunc ℚ] V :=
    ((relations C n).restrictScalars (RatFunc ℚ)).liftQ g (fun P hP => hker P hP) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv (RatFunc ℚ) (relations C n)).symm.toLinearMap
  have hΦ : ∀ P : LusztigAlgebraB C, Φ (P • Carrier.vector C n) = φ P • v := fun P => by
    rw [← mk_eq_smul_vector]
    rfl
  have hΦF : ∀ i x, Φ (opF C n i x) = Uq.F (RatFunc ℚ) (genericParameter ℚ) R i • Φ x := by
    intro i x
    obtain ⟨P, rfl⟩ := exists_smul_vector C n x
    rw [opF_apply, ← mul_smul, hΦ, hΦ, map_mul, mul_smul, hφ]
  have hword : ∀ {p : Carrier C n → Prop} (_highest : p (Carrier.vector C n))
      (_lower : ∀ i x, p x → p (opF C n i x)) (_add : ∀ x y, p x → p y → p (x + y))
      (_scale : ∀ (c : RatFunc ℚ) x, p x → p (c • x)), ∀ x, p x := by
    intro p h0 hF' hadd hsmul x
    induction x using RootForm.induction_word_smul_vector C n with
    | hw w =>
      induction w with
      | nil => rw [LusztigFree.word_nil, map_one, one_smul]; exact h0
      | cons i w ih =>
        rw [LusztigFree.word_cons, map_mul, LusztigAlgebraB.mk_ι, mul_smul]
        exact hF' i _ ih
    | hadd x y hx hy => exact hadd x y hx hy
    | hsmul c x hx => exact hsmul c x hx
  have hΦK : ∀ μ x,
      Φ (opTorus C n R wt μ x) = Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ • Φ x := by
    intro μ x
    induction x using hword with
    | _highest =>
      rw [opTorus_vector, map_smul]
      have h1 := hΦ 1
      rw [one_smul, map_one, one_smul] at h1
      rw [h1, hK μ, val_mk0_X_zpow]
    | _lower i x hx =>
      have h : opTorus C n R wt μ (opF C n i x) =
          (((genericParameter ℚ) ^ (-R.pairing i μ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
            opF C n i (opTorus C n R wt μ x) :=
        LinearMap.congr_fun (opTorus_mul_opF C n R wt μ i) x
      rw [h, map_smul, hΦF, hx, hΦF, ← mul_smul, ← mul_smul, Uq.K_mul_F, smul_assoc]
    | _add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | _scale c x hx => simp only [map_smul, hx, smul_comm c]
  have hΦE : ∀ i x, Φ (opE C n i x) = Uq.E (RatFunc ℚ) (genericParameter ℚ) R i • Φ x := by
    intro i x
    induction x using hword with
    | _highest =>
      rw [opE_vector, map_zero]
      have h1 := hΦ 1
      rw [one_smul, map_one, one_smul] at h1
      rw [h1, hE i]
    | _lower j x hx =>
      by_cases hij : i = j
      · subst hij
        have h := LinearMap.congr_fun (opE_mul_opF_sub_opTorus C n R hwt i) x
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
        rw [sub_eq_iff_eq_add'] at h
        rw [h, map_add, hΦF, hx, map_smul, map_sub, hΦK, hΦK, hΦF, ← mul_smul, ← mul_smul,
          ← sub_smul, ← smul_assoc, ← add_smul]
        rw [← Uq.E_mul_F_sub, add_sub_cancel]
      · rw [opE_opF_of_ne C n (Ne.symm hij), hΦF, hx, hΦF, ← mul_smul, ← mul_smul,
          Uq.E_mul_F_comm hij]
    | _add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | _scale c x hx => simp only [map_smul, hx, smul_comm c]
  refine ⟨Φ, hΦ, fun u => ?_⟩
  induction u using Uq.induction_on with
  | algebraMap r =>
    intro x
    rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, algebraMap_smul]
  | E i =>
    intro x
    rw [rep_E]
    exact hΦE i x
  | F i =>
    intro x
    rw [rep_F]
    exact hΦF i x
  | K μ =>
    intro x
    rw [rep_K]
    exact hΦK μ x
  | add a b ha hb =>
    intro x
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, add_smul]
  | mul a b ha hb =>
    intro x
    rw [map_mul, Module.End.mul_apply, ha, hb, mul_smul]

/-- In a module over `U`, for a nonzero vector `v` of weight `wt` killed by the `E_i` and the
`F_i ^ (n_i + 1)`, the element `φ P` kills `v` exactly when `P` lies in the left ideal generated
by the `θ_i ^ (n_i + 1)`. -/
theorem negHom_smul_eq_zero_iff (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (φ : LusztigAlgebraB C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) R)
    (hφ : ∀ i, φ (LusztigAlgebraB.theta C i) = Uq.F (RatFunc ℚ) (genericParameter ℚ) R i)
    (hv : IsHighestWeightVector (genericParameter ℚ) R V wt v)
    (hF : ∀ i, Uq.F (RatFunc ℚ) (genericParameter ℚ) R i ^ (n i + 1) • v = 0)
    (P : LusztigAlgebraB C) : φ P • v = 0 ↔ P • Carrier.vector C n = 0 := by
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_hom hwt φ hφ hv.2.1 hv.2.2 hF
  refine ⟨fun h => ?_, fun h => by rw [← hΦ, h, map_zero]⟩
  by_contra hne
  have hmem : P • Carrier.vector C n ∈ LinearMap.ker Φ := by
    rw [LinearMap.mem_ker, hΦ, h]
  have hvec := RootForm.vector_mem_of_opE_mem C n (N := LinearMap.ker Φ) (fun i y hy => by
    rw [LinearMap.mem_ker] at hy ⊢
    rw [← rep_E C n R hwt i, hΦu, hy, smul_zero]) hmem hne
  rw [LinearMap.mem_ker, ← one_smul (LusztigAlgebraB C) (RootForm.vector C n)] at hvec
  have h1 := (hΦ 1).symm.trans hvec
  rw [map_one, one_smul] at h1
  exact hv.1 h1

/-- If the vector `v` generates the module, every vector is `φ P • v` for some `P` in `f`. -/
theorem exists_negHom_smul_eq (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (φ : LusztigAlgebraB C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) R)
    (hφ : ∀ i, φ (LusztigAlgebraB.theta C i) = Uq.F (RatFunc ℚ) (genericParameter ℚ) R i)
    (hK : v ∈ QuantumGroup.weightSpace (genericParameter ℚ) R V wt)
    (hE : ∀ i, Uq.E (RatFunc ℚ) (genericParameter ℚ) R i • v = 0)
    (hF : ∀ i, Uq.F (RatFunc ℚ) (genericParameter ℚ) R i ^ (n i + 1) • v = 0)
    (hspan : Submodule.span (Uq (RatFunc ℚ) (genericParameter ℚ) R) {v} = ⊤) (x : V) :
    ∃ P : LusztigAlgebraB C, φ P • v = x := by
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_hom hwt φ hφ hK hE hF
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ _)
  have h1 : Φ (Carrier.vector C n) = v := by
    simpa using hΦ 1
  obtain ⟨P, hP⟩ := exists_smul_vector C n (rep C n R hwt u (Carrier.vector C n))
  exact ⟨P, by rw [← hΦ, hP, hΦu, h1]⟩

end StandardForms.CanonicalBasis
