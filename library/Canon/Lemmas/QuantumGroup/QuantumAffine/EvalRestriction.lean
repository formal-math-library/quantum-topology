import Canon.QuantumGroup.QuantumAffineRestriction
import Canon.Lemmas.QuantumGroup.HighestWeight.LengthGrading
import Canon.Lemmas.QuantumGroup.HighestWeight.MultiplicityHom
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.VermaLift

/-!
# The evaluation module restricted to quantum `sl(2)`

The two-dimensional evaluation module of quantum affine `sl(2)` is finite-dimensional, its
restriction to quantum `sl(2)` does not depend on the evaluation parameter, and the simple
module of highest weight one occurs in it exactly once.

## Main results

* `QuantumGroup.QuantumAffine.finite_repModule_evalEnd`: finiteness.
* `QuantumGroup.QuantumAffine.evalEnd_comp_ofFinite_eq`: independence of the parameter.
* `QuantumGroup.QuantumAffine.multiplicity_restrict_evalEnd`: the multiplicity is one.
-/

namespace QuantumGroup

namespace QuantumAffine

variable (D : CartanDatum (Fin 1)) (q a : ℂˣ)
  (hv : (qPow D q 0 : ℂ) - ((qPow D q 0)⁻¹ : ℂˣ) ≠ 0)

/-- The evaluation module is finite-dimensional. -/
instance finite_repModule_evalEnd : Module.Finite ℂ (RepModule (evalEnd D q a hv)) :=
  Module.Finite.equiv (RepModule.of (evalEnd D q a hv))

variable {D q a hv}

/-- On the evaluation module `E` is the upper shift, whatever the parameter. -/
theorem evalEnd_ofFinite_E (i : Fin 1) (w : Fin 2 → ℂ) :
    evalEnd D q a hv (ofFinite D q (Uq.E ℂ q (RootDatum.rootLattice D) i)) w = ![w 1, 0] := by
  rw [show ofFinite D q (Uq.E ℂ q (RootDatum.rootLattice D) i) = x D q 1 i 0 from Uq.lift_E ..,
    Subsingleton.elim i 0]
  funext j
  fin_cases j <;> simp [evalEnd_apply, evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- On the evaluation module `F` is the lower shift, whatever the parameter. -/
theorem evalEnd_ofFinite_F (i : Fin 1) (w : Fin 2 → ℂ) :
    evalEnd D q a hv (ofFinite D q (Uq.F ℂ q (RootDatum.rootLattice D) i)) w = ![0, w 0] := by
  rw [show ofFinite D q (Uq.F ℂ q (RootDatum.rootLattice D) i) = x D q (-1) i 0 from Uq.lift_F ..,
    Subsingleton.elim i 0]
  funext j
  fin_cases j <;> simp [evalEnd_apply, evalRep, x, freeX, evalGen, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- On the evaluation module `K` is `diag (v, v⁻¹)`, whatever the parameter. -/
theorem evalEnd_ofFinite_K (i : Fin 1) (w : Fin 2 → ℂ) :
    evalEnd D q a hv (ofFinite D q (Uq.K ℂ q (RootDatum.rootLattice D) (Finsupp.single i 1))) w =
      ![(qPow D q 0 : ℂ) * w 0, ((qPow D q 0)⁻¹ : ℂˣ) * w 1] := by
  rw [show ofFinite D q (Uq.K ℂ q (RootDatum.rootLattice D) (Finsupp.single i 1)) =
      (kMonomial D q (Finsupp.single i 1) : QuantumAffine D q) from Uq.lift_K ..,
    kMonomial_single, zpow_one, Subsingleton.elim i 0]
  funext j
  fin_cases j <;> simp [evalEnd_apply, evalRep, kUnit, k, freeK, evalGen, Matrix.mulVec_diagonal]

/-- The restriction of the evaluation module to quantum `sl(2)` does not depend on the
parameter. -/
theorem evalEnd_comp_ofFinite_eq (b : ℂˣ) :
    (evalEnd D q a hv).comp (ofFinite D q) = (evalEnd D q b hv).comp (ofFinite D q) := by
  refine Uq.hom_ext_rootLattice (fun i => LinearMap.ext fun w => ?_)
    (fun i => LinearMap.ext fun w => ?_) fun i => LinearMap.ext fun w => ?_
  · exact (evalEnd_ofFinite_E i w).trans (evalEnd_ofFinite_E i w).symm
  · exact (evalEnd_ofFinite_F i w).trans (evalEnd_ofFinite_F i w).symm
  · exact (evalEnd_ofFinite_K i w).trans (evalEnd_ofFinite_K i w).symm

/-- The simple module of highest weight one occurs exactly once in the restriction of the
evaluation module. -/
theorem multiplicity_restrict_evalEnd :
    Uq.multiplicity q (RootDatum.rootLattice D)
      (restrict D q (RepModule (evalEnd D q a hv))) (D.weight fun _ => 1) = 1 := by
  set R := RootDatum.rootLattice D
  set wt := D.weight fun _ : Fin 1 => (1 : ℤ)
  set σ := (evalEnd D q a hv).comp (ofFinite D q)
  set e₀ : RepModule σ := RepModule.of σ ![1, 0]
  have hE : ∀ i, Uq.E ℂ q R i • e₀ = 0 := fun i => by
    show RepModule.of σ (evalEnd D q a hv (ofFinite D q (Uq.E ℂ q R i)) ![1, 0]) = 0
    rw [evalEnd_ofFinite_E]
    simp
  have hK : ∀ μ, Uq.K ℂ q R μ • e₀ = ((q ^ wt μ : ℂˣ) : ℂ) • e₀ := by
    intro μ
    induction μ using Finsupp.induction_linear with
    | zero => simp [Uq.K_zero]
    | add μ ν hμ hν =>
      rw [← Uq.K_mul_K, mul_smul, hν, smul_comm, hμ, smul_smul, map_add, zpow_add, Units.val_mul,
        mul_comm]
    | single i n =>
      have base : Uq.K ℂ q R (Finsupp.single i 1) • e₀ = (qPow D q 0 : ℂ) • e₀ := by
        show RepModule.of σ
          (evalEnd D q a hv (ofFinite D q (Uq.K ℂ q R (Finsupp.single i 1))) ![1, 0]) = _
        rw [evalEnd_ofFinite_K, ← map_smul]
        simp
      have hw : wt (Finsupp.single i n) = (D.d 0 : ℤ) * n := by
        simp [wt, CartanDatum.weight, Subsingleton.elim i 0, mul_comm]
      rw [hw, zpow_mul, zpow_natCast]
      change _ = (((qPow D q 0) ^ n : ℂˣ) : ℂ) • e₀
      clear hw
      induction n with
      | zero => simp [Uq.K_zero]
      | succ n ih =>
        rw [Finsupp.single_add, ← Uq.K_mul_K, mul_smul, base, smul_comm, ih, smul_smul,
          zpow_add_one, Units.val_mul, mul_comm]
      | pred n ih =>
        have e : (qPow D q 0 : ℂ) • (Uq.K ℂ q R (Finsupp.single i (-↑n - 1)) • e₀) =
            (((qPow D q 0) ^ (-↑n : ℤ) : ℂˣ) : ℂ) • e₀ := by
          rw [← smul_comm (Uq.K ℂ q R _), ← base, ← mul_smul, Uq.K_mul_K, ← Finsupp.single_add,
            sub_add_cancel, ih]
        rw [zpow_sub_one, Units.val_mul, mul_comm, mul_smul, ← e, smul_smul, Units.inv_mul,
          one_smul]
  set f := VermaModuleB.lift q R wt e₀ hE hK
  have hlow : ∀ m ∈ VermaModuleB.lowerSpan q R wt, (RepModule.of σ).symm (f m) 0 = 0 := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      obtain ⟨j, w, rfl⟩ := List.exists_cons_of_ne_nil hw
      rw [List.map_cons, List.prod_cons, mul_smul, map_smul]
      exact (congrFun (evalEnd_ofFinite_F (a := a) (hv := hv) j
        ((RepModule.of σ).symm (f ((w.map (Uq.F ℂ q R)).prod • vermaVac q R wt)))) 0).trans rfl
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, add_zero]
    | smul c x _ hx =>
      rw [LinearMap.map_smul_of_tower, map_smul, Pi.smul_apply, hx, smul_zero]
  have hker : VermaModuleB.maximalSubmodule q R wt ≤ LinearMap.ker f := fun m hm => by
    have h0 := hlow m (VermaModuleB.mem_lowerSpan_of_mem_maximalSubmodule q R wt hm)
    have h1 := hlow _ (VermaModuleB.mem_lowerSpan_of_mem_maximalSubmodule q R wt
      ((VermaModuleB.maximalSubmodule q R wt).smul_mem (Uq.E ℂ q R 0) hm))
    rw [map_smul] at h1
    change evalEnd D q a hv (ofFinite D q (Uq.E ℂ q R 0)) ((RepModule.of σ).symm (f m)) 0 = 0 at h1
    rw [evalEnd_ofFinite_E] at h1
    refine LinearMap.mem_ker.2 ((RepModule.of σ).symm.injective ?_)
    funext j
    fin_cases j
    · simpa using h0
    · simpa using h1
  set g : SimpleModule q R wt →ₗ[Uq ℂ q R] RepModule σ :=
    Submodule.liftQ (VermaModuleB.maximalSubmodule q R wt) f hker
  have hg : g (simpleVac q R wt) = e₀ :=
    (VermaModuleB.lift_vermaVac : f (vermaVac q R wt) = e₀)
  set φ : SimpleModule q R wt →ₗ[ℂ] (restrict D q (RepModule (evalEnd D q a hv))).V :=
    g.restrictScalars ℂ
  have hφ : φ ∈ Uq.homFromSimple q R (restrict D q (RepModule (evalEnd D q a hv))) wt :=
    fun z => LinearMap.ext fun u => map_smul g z u
  have hsurj : Function.Surjective g := fun x => by
    have hF : Uq.F ℂ q R 0 • e₀ = RepModule.of σ ![0, 1] := by
      show RepModule.of σ (evalEnd D q a hv (ofFinite D q (Uq.F ℂ q R 0)) ![1, 0]) = _
      rw [evalEnd_ofFinite_F]
      simp
    refine ⟨((RepModule.of σ).symm x) 0 • simpleVac q R wt +
      ((RepModule.of σ).symm x) 1 • (Uq.F ℂ q R 0 • simpleVac q R wt), ?_⟩
    rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, map_smul, hg, hF,
      ← map_smul, ← map_smul, ← map_add]
    refine (congrArg (RepModule.of σ) ?_).trans ((RepModule.of σ).apply_symm_apply x)
    funext j
    fin_cases j <;> simp
  have hinj : Function.Injective g := by
    have hs : IsSimpleModule (Uq ℂ q R) (SimpleModule q R wt) := SimpleModule.isSimpleModule q R wt
    refine LinearMap.ker_eq_bot.1 ((IsSimpleOrder.eq_bot_or_eq_top _).resolve_right fun h => ?_)
    have h0 : g (simpleVac q R wt) = 0 := LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
    rw [hg] at h0
    exact one_ne_zero (congrFun h0 0)
  have : IsSimpleModule (Uq ℂ q R)
      (RepModule (restrict D q (RepModule (evalEnd D q a hv))).ρ) :=
    have := SimpleModule.isSimpleModule q R wt
    IsSimpleModule.congr (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩).symm
  rw [Uq.multiplicity_eq_finrank_hom, finrank_eq_one_iff']
  refine ⟨⟨φ, hφ⟩, fun h => ?_, fun ψ => ?_⟩
  · have h' : g (simpleVac q R wt) = 0 :=
      LinearMap.congr_fun (congrArg Subtype.val h) (simpleVac q R wt)
    rw [hg] at h'
    exact one_ne_zero (congrFun h' 0)
  · obtain ⟨ψ, hψ⟩ := ψ
    let P : SimpleModule q R wt →ₗ[Uq ℂ q R] RepModule σ :=
      { toFun := ψ, map_add' := ψ.map_add, map_smul' := fun z u => LinearMap.congr_fun (hψ z) u }
    set p : Fin 2 → ℂ := (RepModule.of σ).symm (P (simpleVac q R wt))
    have hKp := congrArg P (K_smul_simpleVac q R wt (Finsupp.single 0 1))
    rw [map_smul, LinearMap.map_smul_of_tower] at hKp
    change evalEnd D q a hv (ofFinite D q (Uq.K ℂ q R (Finsupp.single 0 1))) p = _ • p at hKp
    rw [evalEnd_ofFinite_K] at hKp
    have hw : wt (Finsupp.single 0 1) = (D.d 0 : ℤ) := by simp [wt, CartanDatum.weight]
    rw [hw, zpow_natCast] at hKp
    have hp1 : p 1 = 0 := by
      have e := congrFun hKp 1
      change ((qPow D q 0)⁻¹ : ℂˣ) * p 1 = (qPow D q 0 : ℂ) * p 1 at e
      by_contra hne
      exact hv (sub_eq_zero.2 (mul_right_cancel₀ hne e).symm)
    refine ⟨p 0, Subtype.ext (LinearMap.ext fun u => ?_)⟩
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1
      ((span_simpleVac q R wt).symm ▸ Submodule.mem_top (x := u))
    show p 0 • g (z • simpleVac q R wt) = P (z • simpleVac q R wt)
    rw [map_smul, map_smul, hg, smul_comm]
    congr 1
    refine (RepModule.of σ).symm.injective (funext fun j => ?_)
    fin_cases j
    · show p 0 * 1 = p 0
      exact mul_one _
    · show p 0 * 0 = p 1
      rw [hp1, mul_zero]

end QuantumAffine

end QuantumGroup
