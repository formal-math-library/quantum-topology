/-
Base change of forgetting along forgetting in degree two, by the degree on a fibre.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetDegree.FibreIntegral
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Kappa
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.PsiComparison

/-!
# Degree two commutes with forgetting another point

A class of degree two pushing forward to a number has it as integral over a smooth curve.  The
fibre of forgetting the last point over that curve with a further point is the same curve, carried
to the same fibre by forgetting the point before the last.  So the pull-back pushes forward to the
same number.

Route: the degree on the fibre, at one curve with a free further point.

## Main results

* `StableMappingClass.Recon.isPushforward_pullback_forgetPenultimate_smul_one`.
-/

open AlgebraicTopology Set Metric Topology Function DirectSum
open ModuliIntersectionData StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n d : ℕ}

/-- Forgetting the older of two further marks of a smooth curve. -/
theorem forgetClass_relabelMap_extraMark (h' : 2 < 2 * g + (n + 1)) {C : StableNodalCurve g n}
    (hC : C.nodes = 0) {x y : C.carrier} (hx : x ∉ range C.mark) (hy : y ∉ range C.mark)
    (hy' : y ∉ range (extraMark C hC x hx).mark) :
    forgetClass h' (relabelMap g (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))
      (.mk (extraMark (extraMark C hC x hx) hC y hy'))) = .mk (extraMark C hC y hy) := by
  have hxy : x ∉ range (extraMark C hC y hy).mark := by
    rintro ⟨j, hj⟩
    induction j using Fin.lastCases with
    | last =>
      rw [show (extraMark C hC y hy).mark (Fin.last n) = y from
        Fin.snoc_last (α := fun _ => C.carrier) _ _] at hj
      exact hy' ⟨Fin.last n, (Fin.snoc_last (α := fun _ => C.carrier) _ _).trans hj.symm⟩
    | cast j => exact hx ⟨j, (Fin.snoc_castSucc (α := fun _ => C.carrier) _ _ _).symm.trans hj⟩
  obtain ⟨D, hD, hDp⟩ := exists_presented_relabelMap
    (isPresented_self (extraMark (extraMark C hC x hx) hC y hy'))
    (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))
  rw [hD, hDp.mk_eq (isPresented_self (extraMark (extraMark C hC y hy) hC x hxy))
    ((nodePairs_eq_empty hC).trans (nodePairs_eq_empty hC).symm) fun j => ?_,
    forgetClass_extraMark h' (show (extraMark C hC y hy).nodes = 0 from hC) hxy]
  rw [Equiv.symm_swap]
  show Fin.snoc (α := fun _ => C.carrier) (Fin.snoc C.mark x) y
      (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) j) =
    Fin.snoc (α := fun _ => C.carrier) (Fin.snoc C.mark y) x j
  induction j using Fin.lastCases with
  | last => rw [Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
  | cast k =>
    induction k using Fin.lastCases with
    | last => rw [Equiv.swap_apply_left, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
    | cast i =>
      rw [Equiv.swap_apply_of_ne_of_ne
        ((Fin.castSucc_injective _).ne (Fin.castSucc_lt_last i).ne)
        (Fin.castSucc_lt_last _).ne, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.snoc_castSucc]

/-- **Degree two commutes with forgetting another point**: the pull-back of a class pushing
forward to `lam` pushes forward to `lam`. -/
theorem isPushforward_pullback_forgetPenultimate_smul_one (hM : M.IsDeligneMumford)
    (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1))
    {α : singularCohomologyB ℂ (M.space g (n + 1)) ℂ 2} {lam : ℂ}
    (hα : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (ComplexCohomology.of 2 α) (lam • 1)) :
    IsPushforward (M.forget h') (M.integral g (n + 2)) (M.integral g (n + 1))
      (ComplexCohomology.pullback (forgetPenultimate M h') (ComplexCohomology.of 2 α))
      (lam • 1) := by
  classical
  obtain ⟨e, hr, -, -, hf, hcount⟩ := exists_moduliHomeomorph hM
  obtain ⟨ε, rfl⟩ := singularCohomologyB.exists_mk_eq α
  set u := singularCocycleMap ℂ ℂ 2 (forgetPenultimate M h') ε
  have hu : ComplexCohomology.pullback (forgetPenultimate M h')
      (ComplexCohomology.of 2 (Submodule.Quotient.mk ε)) =
        ComplexCohomology.of 2 (Submodule.Quotient.mk u) :=
    (singularCohomologyRingMap_of ℂ _ _ _).trans
      (congrArg _ (singularCohomologyB.map_mk ℂ ℂ _ _ ε))
  obtain ⟨μ, hμ⟩ := exists_isPushforward_forget_smul_one hM h' (Submodule.Quotient.mk u)
  rw [hu]
  suffices hlam : μ = lam by rwa [← hlam]
  -- a curve at the centre of a local universal family and a free point of it
  have := connectedSpace_space hM h
  have hchart : ∀ C : StableNodalCurve g n,
      ∃ c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n),
        c.toFun 0 = StableNodalCurve.Moduli.mk C ∧ HasFamilies c :=
    fun C => (exists_orbifoldChart h C).imp fun _ hc => ⟨hc.1, hc.2.2.1⟩
  obtain ⟨d, hd⟩ : ∃ d, 3 * g + n - 3 = d := ⟨_, rfl⟩
  rw [hd] at hchart
  obtain ⟨B, hφ⟩ : ∃ B : BallFamilyData g n d,
      IsOpenEmbedding fun b => StableNodalCurve.Moduli.mk (B.curve b) := by
    obtain ⟨φ, P, ⟨hφ, hφP, hP⟩, -⟩ := exists_isLocalFamily hchart isOpen_univ
      (O := univ) ⟨e g n (Classical.arbitrary _), trivial⟩
    obtain ⟨B, rfl⟩ := BallFamilyData.exists_of_isBallFamily hP
    exact ⟨B, (funext hφP : φ = _) ▸ hφ⟩
  have hC : (B.curve (ballCentre d)).nodes = 0 := B.nodes_eq _
  have := (B.curve (ballCentre d)).compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero _ hC
  obtain ⟨F, hF, hmarks, hfix⟩ := exists_finite_forall_fixed h hC
  obtain ⟨x, -, hxF⟩ := ((infinite_of_isOpen_mem
    (isOpen_univ (X := (B.curve (ballCentre d)).carrier))
    (mem_univ (Classical.arbitrary (B.curve (ballCentre d)).carrier))).sdiff hF).nonempty
  have hx : x ∉ range (B.curve (ballCentre d)).mark := fun hm => hxF (hmarks hm)
  obtain ⟨r, hr', hsub, P, Ψ, ρ, hloc, -, -, hmem, hΨ, -, -, -, -, hP⟩ :=
    exists_isLocalFamily_extraMark h hd B hφ hx fun f hf' => hfix f hf' x hxF
  have hP0 : P.curve (ballCentre (d + 1)) = extraMark _ hC x hx := by
    obtain ⟨y, hy, hc, hyi⟩ := hP (ballCentre (d + 1))
    rw [hc]
    have hc0 : ballShift hr' hsub (baseFst (ballCentre (d + 1))) = ballCentre d := by
      refine Subtype.ext (funext fun i => ?_)
      simp [ballShift, baseFst]
    have hz : ((ρ : ℂ) * (baseSnd (ballCentre (d + 1)) : Fin 1 → ℂ) 0,
        (r : ℂ) • (baseFst (ballCentre (d + 1)) : Fin d → ℂ)) = ((0 : ℂ), (0 : Fin d → ℂ)) :=
      Prod.ext (mul_zero _) (smul_zero _)
    rw [hz, ← hΨ, Ψ.left_inv hmem] at hyi
    clear hc
    revert y hy
    rw [hc0]
    intro y hy hyi
    obtain rfl := (B.isFibre_incl _).2.1 hyi
    rfl
  -- the two maps of the curve
  obtain ⟨π₀, -, -, hπ₀⟩ := exists_fibreMap h _ hC
  obtain ⟨π₁, -, -, hπ₁⟩ := exists_fibreMap h' (extraMark _ hC x hx) hC
  let π : C((B.curve (ballCentre d)).carrier, M.space g (n + 1)) :=
    ⟨(e g (n + 1)).symm ∘ π₀, (e g (n + 1)).symm.continuous.comp π₀.continuous⟩
  let π' : C((B.curve (ballCentre d)).carrier, M.space g (n + 2)) :=
    ⟨(e g (n + 2)).symm ∘ π₁, (e g (n + 2)).symm.continuous.comp π₁.continuous⟩
  have := StableMappingClass.Moduli.t2Space g (n + 1)
  have := (e g (n + 1)).symm.t2Space
  have hcomp : (forgetPenultimate M h').comp π' = π := by
    refine ContinuousMap.coe_injective (Continuous.ext_on
      (dense_compl_of_finite (finite_range (extraMark _ hC x hx).mark))
      (ContinuousMap.continuous _) π.continuous fun y hy => (e g (n + 1)).injective ?_)
    have hy0 : y ∉ range (B.curve (ballCentre d)).mark := fun ⟨j, hj⟩ =>
      hy ⟨j.castSucc, (Fin.snoc_castSucc (α := fun _ => _) _ _ _).trans hj⟩
    show e g (n + 1) (M.forget h' (M.relabel (g := g) _ ((e g (n + 2)).symm (π₁ y)))) =
      e g (n + 1) ((e g (n + 1)).symm (π₀ y))
    rw [hf, hr, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hπ₁ y hy, hπ₀ y hy0]
    exact forgetClass_relabelMap_extraMark h' hC hx hy0 hy
  obtain ⟨J, hJ⟩ := exists_countsDiscs (S := (B.curve (ballCentre d)).carrier)
  let w : singularCocyclesB ℂ (B.curve (ballCentre d)).carrier ℂ 2 :=
    ⟨singularCochainTransport ℂ π 2 ε.1,
      singularCochainTransport_mem_singularCocyclesB π ε.2⟩
  have hJlam : J (ComplexCohomology.of 2 (Submodule.Quotient.mk w)) = lam :=
    apply_eq_of_isPushforward hM e hf hcount h hd B hφ
      (fun y hy => ((e g (n + 1)).apply_symm_apply _).trans (hπ₀ y hy)) hJ hα rfl
  -- the same with the point of the family upstairs
  have hgen : ∀ (C : StableNodalCurve g (n + 1)), P.curve (ballCentre (d + 1)) = C →
      ∀ (hC : C.nodes = 0) (π : C(C.carrier, M.space g (n + 2))),
        (∀ y hy, e g (n + 2) (π y) = .mk (extraMark C hC y hy)) →
        ∀ (J : ComplexCohomology C.carrier →ₗ[ℂ] ℂ), CountsDiscs J →
          ∀ v : singularCocyclesB ℂ C.carrier ℂ 2, v.1 = singularCochainTransport ℂ π 2 u.1 →
            J (ComplexCohomology.of 2 (Submodule.Quotient.mk v)) = μ := by
    rintro _ rfl hC π hπ J hJ v hv
    exact apply_eq_of_isPushforward hM e hf hcount h' (by omega) P hloc.1 hπ hJ hμ hv
  rw [← hJlam]
  refine (hgen _ hP0 hC π' (fun y hy => ((e g (n + 2)).apply_symm_apply _).trans (hπ₁ y hy)) J hJ w
    ?_).symm
  show singularCochainTransport ℂ π 2 ε.1 =
    singularCochainTransport ℂ π' 2 (singularCocycleMap ℂ ℂ 2 (forgetPenultimate M h') ε).1
  rw [coe_singularCocycleMap, ← singularCochainTransport_eq_map (forgetPenultimate M h'),
    singularCochainTransport_comp, hcomp]

end StableMappingClass.Recon
