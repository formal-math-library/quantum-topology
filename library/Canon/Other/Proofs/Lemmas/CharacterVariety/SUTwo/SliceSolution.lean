import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.RelatorDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Solving the relator and slice equations

Near a tuple with product of commutators one and no common centraliser but the scalars, the
solutions of the relator and slice equations are the graph of a smooth map of `6g - 6` parameters.
-/

noncomputable section

open Matrix Filter
open scoped Matrix.Norms.Operator Topology ContDiff

namespace Canon.CharacterVariety

variable {g : ℕ}

/-- The coordinates of a tuple at `A`. -/
def coordsAt (A : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] Fin g × Fin 2 → Fin 3 → ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun p => toCoords ∘ₗ
    LinearMap.mulRight ℝ (star (A p : Matrix (Fin 2) (Fin 2) ℂ)) ∘ₗ LinearMap.proj p)

theorem coordsAt_apply (A : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
    (τ : Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (p : Fin g × Fin 2) :
    coordsAt A τ p = toCoords (τ p * star (A p : Matrix (Fin 2) (Fin 2) ℂ)) := rfl

variable {A : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}

theorem coordsAt_pointMatrices {s : Fin g × Fin 2 → Fin 3 → ℝ}
    (hs : s ∈ coordBall (Fin g × Fin 2)) : coordsAt A (pointMatrices A s) = s := by
  funext p
  rw [coordsAt_apply, pointMatrices, deformation, FreeGroup.lift_apply_of, Submonoid.coe_mul,
    mul_assoc, self_mul_star_suTwo, mul_one, coe_nearOne (hs p).le, toCoords_nearOneMatrix]

theorem chartEquations_zero (hW : FreeGroup.lift A (SurfaceWord.orientableWord g) = 1) :
    chartEquations A 0 = 0 := by
  refine Prod.ext ?_ ?_
  · show toCoords (deformation A 0 (SurfaceWord.orientableWord g) : Matrix (Fin 2) (Fin 2) ℂ) = 0
    rw [deformation_zero, hW]
    ext i; fin_cases i <;> simp [toCoords]
  · show sliceMap A (pointMatrices A 0) = 0
    funext m
    rw [pointMatrices_zero, sliceMap_apply, sliceForm_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [tupleCoe, sub_mul, trace_sub, mul_assoc, self_mul_star_suTwo, mul_one,
      Complex.sub_re]
    rw [trace_mul_comm (A p : Matrix (Fin 2) (Fin 2) ℂ), mul_assoc, star_mul_self_suTwo,
      mul_one, sub_self]

/-- The equations and a complementary projection have bijective derivative at the centre. -/
theorem exists_complement (hA : IsIrreducibleTuple A)
    (hW : FreeGroup.lift A (SurfaceWord.orientableWord g) = 1) :
    ∃ (P : (Fin g × Fin 2 → Fin 3 → ℝ) →L[ℝ] Fin (6 * g - 6) → ℝ)
      (D : (Fin g × Fin 2 → Fin 3 → ℝ) ≃L[ℝ]
        ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin (6 * g - 6) → ℝ)),
      (D : (Fin g × Fin 2 → Fin 3 → ℝ) →L[ℝ] _) = (fderiv ℝ (chartEquations A) 0).prod P := by
  set dG := fderiv ℝ (chartEquations A) 0
  have hsurj : Function.Surjective dG := fderiv_chartEquations_surjective hA hW
  have h1 := LinearMap.finrank_range_add_finrank_ker dG.toLinearMap
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h1
  have hker : Module.finrank ℝ (LinearMap.ker dG.toLinearMap) = 6 * g - 6 := by
    simp [Module.finrank_pi_fintype, Module.finrank_prod] at h1
    omega
  rw [hker] at h1
  obtain ⟨P₀, hP₀⟩ := (LinearMap.ker dG.toLinearMap).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let eK := LinearEquiv.ofFinrankEq (R := ℝ) (LinearMap.ker dG.toLinearMap)
    (Fin (6 * g - 6) → ℝ) (by rw [hker, Module.finrank_fin_fun])
  let P : (Fin g × Fin 2 → Fin 3 → ℝ) →L[ℝ] Fin (6 * g - 6) → ℝ :=
    LinearMap.toContinuousLinearMap (eK.toLinearMap ∘ₗ P₀)
  have hinj : Function.Injective (dG.prod P) := by
    refine (injective_iff_map_eq_zero _).2 fun e he => ?_
    have h1 : dG e = 0 := congrArg Prod.fst he
    have h2 : eK (P₀ e) = 0 := congrArg Prod.snd he
    have h3 := LinearMap.congr_fun hP₀ ⟨e, h1⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply] at h3
    rw [(LinearEquiv.map_eq_zero_iff eK).1 h2] at h3
    exact (congrArg Subtype.val h3).symm
  have hdim : Module.finrank ℝ (Fin g × Fin 2 → Fin 3 → ℝ) =
      Module.finrank ℝ (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin (6 * g - 6) → ℝ)) := by
    rw [Module.finrank_prod (M' := Fin (6 * g - 6) → ℝ), Module.finrank_fin_fun, ← h1]
  exact ⟨P, (LinearEquiv.ofBijective (dG.prod P).toLinearMap ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
        hinj⟩).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- An inverse of the equations with a complementary projection, on parameters with positive
relator and with generators in a given open set. -/
theorem exists_chartHomeomorph (hA : IsIrreducibleTuple A)
    (hW : FreeGroup.lift A (SurfaceWord.orientableWord g) = 1)
    {O : Set (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)} (hO : IsOpen O) (hAO : tupleCoe A ∈ O) :
    ∃ (P : (Fin g × Fin 2 → Fin 3 → ℝ) →L[ℝ] Fin (6 * g - 6) → ℝ)
      (Φ : OpenPartialHomeomorph (Fin g × Fin 2 → Fin 3 → ℝ)
        (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin (6 * g - 6) → ℝ))),
      (Φ : (Fin g × Fin 2 → Fin 3 → ℝ) → _) = (fun s => (chartEquations A s, P s)) ∧
        0 ∈ Φ.source ∧
        (∀ s ∈ Φ.source, s ∈ coordBall (Fin g × Fin 2) ∧
          0 < ((deformation A s (SurfaceWord.orientableWord g) :
            Matrix (Fin 2) (Fin 2) ℂ) 0 0).re ∧ pointMatrices A s ∈ O) ∧
        ∀ z ∈ Φ.target, ContDiffAt ℝ ∞ Φ.symm z := by
  obtain ⟨P, D, hD⟩ := exists_complement hA hW
  set Ψ : (Fin g × Fin 2 → Fin 3 → ℝ) → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin (6 * g - 6) → ℝ) :=
    fun s => (chartEquations A s, P s) with hΨ
  have hc : ∀ s ∈ coordBall (Fin g × Fin 2), ContDiffAt ℝ ∞ Ψ s := fun s hs =>
    (contDiffAt_chartEquations hs).prodMk P.contDiff.contDiffAt
  have hd : HasFDerivAt Ψ (D : (Fin g × Fin 2 → Fin 3 → ℝ) →L[ℝ] _) 0 := by
    rw [hD]
    exact ((contDiffAt_chartEquations (A := A) zero_mem_coordBall).differentiableAt
      (by simp)).hasFDerivAt.prodMk P.hasFDerivAt
  have hval : ContinuousOn (fun s => ((deformation A s (SurfaceWord.orientableWord g) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) (coordBall (Fin g × Fin 2)) :=
    Complex.continuous_re.comp_continuousOn ((entryCLM 0 0).continuous.comp_continuousOn
      fun s hs => (contDiffAt_deformation A hs _).continuousAt.continuousWithinAt)
  let S₁ := coordBall (Fin g × Fin 2) ∩ (fun s => fderiv ℝ Ψ s) ⁻¹'
    Set.range ((↑) : ((Fin g × Fin 2 → Fin 3 → ℝ) ≃L[ℝ]
      ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin (6 * g - 6) → ℝ)) → _)
  have hS₁ : IsOpen S₁ := (ContDiffOn.continuousOn_fderiv_of_isOpen
    (fun s hs => (hc s hs).contDiffWithinAt) isOpen_coordBall (by simp)).isOpen_inter_preimage
    isOpen_coordBall ContinuousLinearEquiv.isOpen
  let S₂ := coordBall (Fin g × Fin 2) ∩ (fun s => ((deformation A s (SurfaceWord.orientableWord g) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) ⁻¹' Set.Ioi 0
  have hS₂ : IsOpen S₂ := hval.isOpen_inter_preimage isOpen_coordBall isOpen_Ioi
  let S₃ := coordBall (Fin g × Fin 2) ∩ pointMatrices A ⁻¹' O
  have hS₃ : IsOpen S₃ := ContinuousOn.isOpen_inter_preimage (fun s hs =>
    (contDiffAt_pointMatrices hs).continuousAt.continuousWithinAt) isOpen_coordBall hO
  let Φ₀ := (hc 0 zero_mem_coordBall).toOpenPartialHomeomorph Ψ hd (by simp)
  let Φ := Φ₀.restrOpen (S₁ ∩ S₂ ∩ S₃) ((hS₁.inter hS₂).inter hS₃)
  have hsrc : Φ.source = Φ₀.source ∩ (S₁ ∩ S₂ ∩ S₃) := rfl
  refine ⟨P, Φ, rfl, ?_, fun s hs => ?_, fun z hz => ?_⟩
  · rw [hsrc]
    refine ⟨(hc 0 zero_mem_coordBall).mem_toOpenPartialHomeomorph_source hd (by simp),
      ⟨⟨zero_mem_coordBall, D, hd.fderiv.symm⟩, zero_mem_coordBall, ?_⟩, zero_mem_coordBall, ?_⟩
    · simp [deformation_zero, hW]
    · rw [Set.mem_preimage, pointMatrices_zero]; exact hAO
  · rw [hsrc] at hs
    exact ⟨hs.2.2.1, hs.2.1.2.2, hs.2.2.2⟩
  · have hs : Φ.symm z ∈ Φ.source := Φ.map_target hz
    rw [hsrc] at hs
    obtain ⟨e, he⟩ := hs.2.1.1.2
    refine Φ.contDiffAt_symm hz (f₀' := e) ?_ (hc _ hs.2.1.1.1)
    rw [he]
    exact ((hc _ hs.2.1.1.1).differentiableAt (by simp)).hasFDerivAt

/-- The parameters `t` whose solution `sol t` of the equations is smooth, near and on the
slice; they are independent modulo conjugation and reach every nearby solution up to it. -/
structure IsSliceSolution (A : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
    (U : Set (Fin (6 * g - 6) → ℝ))
    (sol : (Fin (6 * g - 6) → ℝ) → Fin g × Fin 2 → Fin 3 → ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The centre is in the domain. -/
  zero_mem : 0 ∈ U
  /-- The centre goes to the centre. -/
  sol_zero : sol 0 = 0
  /-- The solution stays where the deformation is smooth. -/
  mem_ball : ∀ t ∈ U, sol t ∈ coordBall (Fin g × Fin 2)
  /-- The solution is smooth. -/
  contDiffAt : ∀ t ∈ U, ContDiffAt ℝ ∞ sol t
  /-- The relator holds. -/
  relator : ∀ t ∈ U, deformation A (sol t) (SurfaceWord.orientableWord g) = 1
  /-- Each solution has no centraliser but the scalars. -/
  irreducible : ∀ t ∈ U, IsIrreducibleTuple fun p => deformation A (sol t) (FreeGroup.of p)
  /-- Conjugate solutions are equal. -/
  eq_of_conj : ∀ t₁ ∈ U, ∀ t₂ ∈ U, ∀ k : specialUnitaryGroup (Fin 2) ℂ,
    (∀ p, k * deformation A (sol t₁) (FreeGroup.of p) =
      deformation A (sol t₂) (FreeGroup.of p) * k) → t₁ = t₂
  /-- No velocity but zero is a coboundary. -/
  independent : ∀ t ∈ U, ∀ (c : Fin (6 * g - 6) → ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ),
    IsSUTwoMatrix X → (∀ p, velocityAt (deformation A) (sol t) (fderiv ℝ sol t c) (FreeGroup.of p) =
      adjointCoboundary (deformation A (sol t)) X (FreeGroup.of p)) → c = 0
  /-- At the centre the velocities are the kernel of the equations. -/
  tangent : ∀ e, fderiv ℝ (chartEquations A) 0 e = 0 → ∃ c, fderiv ℝ sol 0 c = e
  /-- Solutions of the relator near the centre are conjugate to solutions near the centre. -/
  fill : ∀ N ∈ 𝓝 (0 : Fin (6 * g - 6) → ℝ), ∀ᶠ τ in 𝓝 A,
    FreeGroup.lift τ (SurfaceWord.orientableWord g) = 1 → ∃ k, ∃ t ∈ N ∩ U,
      deformation A (sol t) = FreeGroup.lift fun p => k * τ p * k⁻¹

/-- A tuple at which the linearised conjugation is transverse to the slice has no centraliser
but the scalars. -/
theorem isIrreducibleTuple_of_injective {τ : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (h : Function.Injective (orbitSlice A (tupleCoe τ) 1)) : IsIrreducibleTuple τ := by
  intro X hX hc
  refine hX.eq_zero (h ?_)
  rw [map_zero, orbitSlice_apply, hX.ofCoords_toCoords,
    show (fun p => (X * tupleCoe τ p - tupleCoe τ p * X) * 1) = 0 from
      funext fun p => by simp [tupleCoe, hc p], map_zero]

theorem exists_isSliceSolution (hA : IsIrreducibleTuple A)
    (hW : FreeGroup.lift A (SurfaceWord.orientableWord g) = 1) :
    ∃ U sol, IsSliceSolution A U sol := by
  obtain ⟨O, hO, hAO, hOinj, hOuniq⟩ := exists_slice_nhds hA
  obtain ⟨P, Φ, hΦ, h0, hsrc, hsym⟩ := exists_chartHomeomorph hA hW hO hAO
  have hemb : Continuous fun t : Fin (6 * g - 6) → ℝ =>
      (((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)), t) := by fun_prop
  set U : Set (Fin (6 * g - 6) → ℝ) := {t | (((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)), t) ∈ Φ.target}
    with hUdef
  set sol := fun t : Fin (6 * g - 6) → ℝ => Φ.symm (((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)), t)
    with hsoldef
  have hU : IsOpen U := Φ.open_target.preimage hemb
  have hmem : ∀ t ∈ U, sol t ∈ Φ.source := fun t ht => Φ.map_target ht
  have heq : ∀ t ∈ U, (chartEquations A (sol t), P (sol t)) =
      (((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)), t) := fun t ht => by
    have := Φ.right_inv ht
    rwa [hΦ] at this
  have hslice : ∀ t ∈ U, sliceMap A (pointMatrices A (sol t)) = 0 := fun t ht =>
    congrArg (fun z => z.1.2) (heq t ht)
  have hΦ0 : Φ 0 = (((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)), 0) := by
    rw [hΦ]; simp [chartEquations_zero hW]; rfl
  have hU0 : (0 : Fin (6 * g - 6) → ℝ) ∈ U := by
    rw [hUdef, Set.mem_ofPred_eq, ← hΦ0]; exact Φ.map_source h0
  have hsol0 : sol 0 = 0 := by
    show Φ.symm _ = 0
    rw [← hΦ0, Φ.left_inv h0]
  have hsolc : ∀ t ∈ U, ContDiffAt ℝ ∞ sol t := fun t ht =>
    (hsym _ ht).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hderiv : ∀ t ∈ U, ∀ c, (fderiv ℝ (chartEquations A) (sol t) (fderiv ℝ sol t c),
      P (fderiv ℝ sol t c)) = (((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)), c) := fun t ht c => by
    have h1 := ((((contDiffAt_chartEquations (A := A) (hsrc _ (hmem t ht)).1).differentiableAt
      (by simp)).hasFDerivAt.prodMk P.hasFDerivAt).comp t
        ((hsolc t ht).differentiableAt (by simp)).hasFDerivAt)
    have h2 : ((fun s => (chartEquations A s, P s)) ∘ sol) =ᶠ[𝓝 t]
        fun s => (((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)), s) := by
      filter_upwards [hU.mem_nhds ht] with s hs using heq s hs
    exact DFunLike.congr_fun (h1.unique
      (((hasFDerivAt_const _ t).prodMk (hasFDerivAt_id t)).congr_of_eventuallyEq h2)) c
  refine ⟨U, sol, hU, hU0, hsol0, fun t ht => (hsrc _ (hmem t ht)).1, hsolc, fun t ht => ?_,
    fun t ht => isIrreducibleTuple_of_injective (hOinj _ (hsrc _ (hmem t ht)).2.2), ?_, ?_, ?_, ?_⟩
  · have e1 : toCoords (deformation A (sol t) (SurfaceWord.orientableWord g) :
        Matrix (Fin 2) (Fin 2) ℂ) = 0 := congrArg (fun z => z.1.1) (heq t ht)
    rw [← nearOne_toCoords (A := deformation A (sol t) _) (hsrc _ (hmem t ht)).2.1, e1,
      nearOne_zero]
  · -- conjugate solutions
    intro t₁ h₁ t₂ h₂ k hk
    have e := hOuniq _ _ (hsrc _ (hmem t₁ h₁)).2.2 (hsrc _ (hmem t₂ h₂)).2.2 k hk
      ((hslice t₁ h₁).trans (hslice t₂ h₂).symm)
    have es : sol t₁ = sol t₂ := by
      rw [← coordsAt_pointMatrices (A := A) (hsrc _ (hmem t₁ h₁)).1,
        ← coordsAt_pointMatrices (A := A) (hsrc _ (hmem t₂ h₂)).1]
      exact congrArg (fun τ => coordsAt A (tupleCoe τ)) e
    have := (heq t₁ h₁).symm.trans ((by rw [es] : (chartEquations A (sol t₁), P (sol t₁)) =
      (chartEquations A (sol t₂), P (sol t₂))).trans (heq t₂ h₂))
    exact (Prod.ext_iff.1 this).2
  · -- independence
    intro t ht c X hX hc
    have hball := (hsrc _ (hmem t ht)).1
    have hp := ((contDiffAt_pointMatrices (A := A) hball).differentiableAt (by simp)).hasFDerivAt
    have hpt : fderiv ℝ (pointMatrices A) (sol t) (fderiv ℝ sol t c) =
        -(fun p => (ofCoords (toCoords X) * pointMatrices A (sol t) p -
          pointMatrices A (sol t) p * ofCoords (toCoords X)) * 1) := by
      funext p
      rw [fderiv_pointMatrices hball, hc, adjointCoboundary, adjointMap, Pi.neg_apply,
        hX.ofCoords_toCoords, mul_one, sub_mul, mul_assoc, star_mul_self_suTwo]
      simp [pointMatrices]
    have h2 : (fderiv ℝ (chartEquations A) (sol t) (fderiv ℝ sol t c)).2 =
        sliceMap A (fderiv ℝ (pointMatrices A) (sol t) (fderiv ℝ sol t c)) :=
      DFunLike.congr_fun ((((contDiffAt_chartEquations (A := A) hball).differentiableAt
        (by simp)).hasFDerivAt.snd).unique ((sliceMap A).hasFDerivAt.comp (sol t) hp)) _
    have hz : (fderiv ℝ (chartEquations A) (sol t) (fderiv ℝ sol t c)).2 = 0 :=
      congrArg (fun z => z.1.2) (hderiv t ht c)
    rw [hz, hpt, map_neg, eq_comm, neg_eq_zero, ← orbitSlice_apply] at h2
    rw [show toCoords X = 0 from hOinj _ (hsrc _ (hmem t ht)).2.2
      (h2.trans (map_zero _).symm)] at hpt
    have h3 : coordsAt A (fderiv ℝ (pointMatrices A) (sol t) (fderiv ℝ sol t c)) =
        fderiv ℝ sol t c := by
      have h1 : (fun s => coordsAt A (pointMatrices A s)) =ᶠ[𝓝 (sol t)] id := by
        filter_upwards [isOpen_coordBall.mem_nhds hball] with s hs using coordsAt_pointMatrices hs
      exact DFunLike.congr_fun (((coordsAt A).hasFDerivAt.comp (sol t) hp).unique
        ((hasFDerivAt_id _).congr_of_eventuallyEq h1)) _
    have hc0 : fderiv ℝ sol t c = 0 := by
      rw [← h3, hpt, ← map_zero (coordsAt A)]
      congr 1
      funext p; simp
    have := congrArg Prod.snd (hderiv t ht c)
    rw [hc0] at this
    simpa using this.symm
  · -- tangents at the centre
    intro e he
    refine ⟨P e, ?_⟩
    have hinj : ∀ v, fderiv ℝ (chartEquations A) 0 v = 0 → P v = 0 → v = 0 := fun v h1 h2 => by
      have hl : (fun s => Φ.symm (chartEquations A s, P s)) =ᶠ[𝓝 0] id := by
        filter_upwards [Φ.open_source.mem_nhds h0] with s hs
        have := Φ.left_inv hs
        rwa [hΦ] at this
      have hz := hsym _ (Φ.map_source h0)
      rw [hΦ] at hz
      have hd := ((hz.differentiableAt (by simp)).hasFDerivAt.comp 0
        (((contDiffAt_chartEquations (A := A) zero_mem_coordBall).differentiableAt
          (by simp)).hasFDerivAt.prodMk P.hasFDerivAt)).unique
        ((hasFDerivAt_id 0).congr_of_eventuallyEq hl)
      have := DFunLike.congr_fun hd v
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h1, h2,
        ContinuousLinearMap.id_apply] at this
      rw [← this]
      exact map_zero _
    refine sub_eq_zero.1 (hinj _ ?_ ?_)
    · have := congrArg Prod.fst (hderiv 0 hU0 (P e))
      rw [hsol0] at this
      rw [map_sub, he, sub_zero]
      exact this
    · have := congrArg Prod.snd (hderiv 0 hU0 (P e))
      rw [map_sub, sub_eq_zero]
      exact this
  · -- nearby solutions
    intro N hN
    obtain ⟨N', hN'sub, hN'o, hN'0⟩ := mem_nhds_iff.1 (Filter.inter_mem hN (hU.mem_nhds hU0))
    set O' : Set (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :=
      (⋂ p, {τ | 0 < ((τ p * star (A p : Matrix (Fin 2) (Fin 2) ℂ)) 0 0).re}) ∩
        coordsAt A ⁻¹' (Φ.source ∩ P ⁻¹' N')
    have hO' : IsOpen O' := (isOpen_iInter_of_finite fun p => isOpen_lt continuous_const
      (Complex.continuous_re.comp ((entryCLM 0 0).continuous.comp
        ((continuous_apply p).mul continuous_const)))).inter
      ((Φ.open_source.inter (hN'o.preimage P.continuous)).preimage (coordsAt A).continuous)
    have hAO' : tupleCoe A ∈ O' := by
      refine ⟨Set.mem_iInter.2 fun p => ?_, ?_⟩
      · simp [tupleCoe, self_mul_star_suTwo]
      · rw [Set.mem_preimage, ← pointMatrices_zero, coordsAt_pointMatrices zero_mem_coordBall]
        exact ⟨h0, by rw [Set.mem_preimage, map_zero]; exact hN'0⟩
    filter_upwards [exists_conj_mem_slice hO' hAO'] with τ hτ hrel
    obtain ⟨k, ⟨hpos, hsS, hP⟩, hsl⟩ := hτ
    set s := coordsAt A (conjTuple k τ) with hs
    have hpt : ∀ p, nearOne (s p) * A p = k * τ p * k⁻¹ := fun p => by
      have h1 : nearOne (toCoords ((k * τ p * k⁻¹ * (A p)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ)) = k * τ p * k⁻¹ * (A p)⁻¹ :=
        nearOne_toCoords (Set.mem_iInter.1 hpos p)
      rw [show s p = toCoords ((k * τ p * k⁻¹ * (A p)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) from rfl, h1, inv_mul_cancel_right]
    have hdef : deformation A s = FreeGroup.lift fun p => k * τ p * k⁻¹ :=
      FreeGroup.ext_hom _ _ fun p => by
        rw [deformation, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, hpt]
    have hR : deformation A s (SurfaceWord.orientableWord g) = 1 := by
      have e : (FreeGroup.lift fun p => k * τ p * k⁻¹) =
          (MulAut.conj k).toMonoidHom.comp (FreeGroup.lift τ) :=
        FreeGroup.ext_hom _ _ fun p => by simp
      rw [hdef, e, MonoidHom.comp_apply, hrel, map_one]
    have h1 : (chartEquations A s, P s) = (((0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)), P s) := by
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · show toCoords (deformation A s _ : Matrix (Fin 2) (Fin 2) ℂ) = 0
        rw [hR]; ext i; fin_cases i <;> simp [toCoords]
      · show sliceMap A (pointMatrices A s) = 0
        rw [show pointMatrices A s = conjTuple k τ from funext fun p => by
          rw [pointMatrices, deformation, FreeGroup.lift_apply_of, hpt]; rfl]
        exact hsl
    have hsolP : sol (P s) = s := by
      have := Φ.left_inv hsS
      simp only [hΦ, h1] at this
      exact this
    exact ⟨k, P s, hN'sub hP, by rw [hsolP, hdef]⟩

end Canon.CharacterVariety

end
