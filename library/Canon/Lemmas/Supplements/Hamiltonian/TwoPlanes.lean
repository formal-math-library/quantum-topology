/-
Two symplectic planes glued along `SL₂`.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearIntegral
import Canon.Lemmas.Hamiltonian.PowerGluing
import Canon.Lemmas.Supplements.Hamiltonian.Exchange
import Canon.Lemmas.Supplements.Hamiltonian.SlTwoPlanes

/-!
# Two planes glued along `SL₂`

Two symplectic planes glued along `SL₂` are a point.  If the zero locus of the moment map is not
reduced, the determinant of the two vectors remains as a nilpotent function.

## Main results

* `Supplements.Hamiltonian.isGluingAlong_slPlaneVariety`: the planes glue to a point.
* `Supplements.Hamiltonian.not_isReduced_of_isGluingAlong`: as Hamiltonian Poisson schemes they
  glue to a scheme that is not reduced.
-/

noncomputable section

open TensorProduct HopfAlgebra HamiltonianAlgebra HamiltonianWitness PoissonPlane
open FurtherTheorems.MooreTachikawa FurtherNotions.Hamiltonian GarsideBaxter.MooreTachikawa

namespace Supplements.Hamiltonian

/-- The ideal of the moment map of the planes. -/
theorem momentIdeal_slPlaneVariety : momentIdeal (toFactor slPlaneVariety ()).underlying
    (fromFactor slPlaneVariety ()).underlying = twoPlaneIdeal :=
  congrArg Ideal.span (Set.ext fun _ ↦ ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨η, hη⟩ ↦ ⟨⟨(), η⟩, hη⟩⟩)

/-- The functions on two planes that `SL₂` fixes. -/
abbrev slPlaneInvariants : Subalgebra ℂ (Plane ℂ ⊗[ℂ] Plane ℂ) :=
  invariantsModulo (toFactor slPlaneVariety ()).underlying
    (fromFactor slPlaneVariety ()).underlying ⊥

theorem mem_slPlaneInvariants (z : Plane ℂ ⊗[ℂ] Plane ℂ) :
    z ∈ slPlaneInvariants ↔ ∀ k g, diagonalAct (toFactor slPlaneVariety ()).underlying
      (fromFactor slPlaneVariety ()).underlying k g z = z :=
  mem_invariantsModulo_bot

/-- A function that `SL₂` fixes is constant where the moment map vanishes. -/
theorem sub_mem_radical_of_mem {z : Plane ℂ ⊗[ℂ] Plane ℂ} (hz : z ∈ slPlaneInvariants) :
    z - algebraMap ℂ _ (twoPlaneValue 0 0 z) ∈ twoPlaneIdeal.radical :=
  sub_mem_radical_twoPlaneIdeal fun g ↦ slPlaneAction_act g ▸ (mem_slPlaneInvariants z).1 hz () g

/-- A derivation at the origin of two planes changes sign under the central symmetry. -/
theorem derivation_centralSymmetry {σ : Plane ℂ ⊗[ℂ] Plane ℂ →ₐ[ℂ] Plane ℂ ⊗[ℂ] Plane ℂ}
    {e : Plane ℂ ⊗[ℂ] Plane ℂ →ₐ[ℂ] ℂ} {D : Plane ℂ ⊗[ℂ] Plane ℂ → ℂ}
    (hadd : ∀ a b, D (a + b) = D a + D b) (hneg : ∀ a, D (-a) = -D a)
    (hone : ∀ c : ℂ, D (algebraMap ℂ _ c) = 0)
    (hmul : ∀ a b, D (a * b) = e a * D b + e b * D a)
    (hl : ∀ i, e ((MvPolynomial.X i : Plane ℂ) ⊗ₜ[ℂ] (1 : Plane ℂ)) = 0)
    (hr : ∀ i, e ((1 : Plane ℂ) ⊗ₜ[ℂ] (MvPolynomial.X i : Plane ℂ)) = 0)
    (hσl : ∀ i, σ ((MvPolynomial.X i : Plane ℂ) ⊗ₜ[ℂ] (1 : Plane ℂ)) =
      -((MvPolynomial.X i : Plane ℂ) ⊗ₜ[ℂ] (1 : Plane ℂ)))
    (hσr : ∀ i, σ ((1 : Plane ℂ) ⊗ₜ[ℂ] (MvPolynomial.X i : Plane ℂ)) =
      -((1 : Plane ℂ) ⊗ₜ[ℂ] (MvPolynomial.X i : Plane ℂ)))
    (a : Plane ℂ ⊗[ℂ] Plane ℂ) : D (σ a) = -D a := by
  obtain ⟨S, hS⟩ : ∃ S : Subalgebra ℂ (Plane ℂ ⊗[ℂ] Plane ℂ),
      ∀ a, a ∈ S ↔ (e (σ a) = e a ∧ D (σ a) = -D a) :=
    ⟨{ carrier := {a | e (σ a) = e a ∧ D (σ a) = -D a}
       mul_mem' := by
         rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
         refine ⟨by simp only [map_mul, ha, hb], ?_⟩
         rw [map_mul, hmul, hmul, ha, hb, ha', hb']
         ring
       add_mem' := by
         rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
         refine ⟨by simp only [map_add, ha, hb], ?_⟩
         rw [map_add, hadd, hadd, ha', hb']
         ring
       algebraMap_mem' := fun c ↦
         ⟨by rw [σ.commutes], by rw [σ.commutes, hone, neg_zero]⟩ }, fun _ ↦ Iff.rfl⟩
  have hL : ∀ p : Plane ℂ, p ⊗ₜ[ℂ] (1 : Plane ℂ) ∈ S := fun p ↦ by
    induction p using MvPolynomial.induction_on
    · rename_i c
      first
        | exact S.algebraMap_mem c
        | (rw [MvPolynomial.C_eq_smul_one, ← smul_tmul']; exact S.smul_mem S.one_mem c)
    · rename_i p q hp hq
      rw [add_tmul]
      exact S.add_mem hp hq
    · rename_i p i hp
      have hX : (MvPolynomial.X i : Plane ℂ) ⊗ₜ[ℂ] (1 : Plane ℂ) ∈ S :=
        (hS _).2 ⟨by rw [hσl, map_neg, hl, neg_zero], by rw [hσl, hneg]⟩
      have h := S.mul_mem hp hX
      rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
  have hR : ∀ p : Plane ℂ, (1 : Plane ℂ) ⊗ₜ[ℂ] p ∈ S := fun p ↦ by
    induction p using MvPolynomial.induction_on
    · rename_i c
      first
        | (rw [MvPolynomial.C_eq_smul_one, tmul_smul]; exact S.smul_mem S.one_mem c)
        | (have h := S.algebraMap_mem c
           rwa [Algebra.TensorProduct.algebraMap_apply', MvPolynomial.algebraMap_eq] at h)
    · rename_i p q hp hq
      rw [tmul_add]
      exact S.add_mem hp hq
    · rename_i p i hp
      have hX : (1 : Plane ℂ) ⊗ₜ[ℂ] (MvPolynomial.X i : Plane ℂ) ∈ S :=
        (hS _).2 ⟨by rw [hσr, map_neg, hr, neg_zero], by rw [hσr, hneg]⟩
      have h := S.mul_mem hp hX
      rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
  refine ((hS a).1 ?_).2
  refine TensorProduct.induction_on a S.zero_mem (fun p q ↦ ?_) fun _ _ hp hq ↦ S.add_mem hp hq
  have h := S.mul_mem (hL p) (hR q)
  rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h

/-- The bracket of functions that `SL₂` fixes vanishes at the origin. -/
theorem twoPlaneValue_bracket {z w : Plane ℂ ⊗[ℂ] Plane ℂ} (_hz : z ∈ slPlaneInvariants)
    (hw : w ∈ slPlaneInvariants) :
    twoPlaneValue 0 0 ((planePoisson.tensorProduct planePoisson).bracket z w) = 0 := by
  have leib : ∀ a b c : Plane ℂ ⊗[ℂ] Plane ℂ,
      (planePoisson.tensorProduct planePoisson).bracket a (b * c) =
        b * (planePoisson.tensorProduct planePoisson).bracket a c +
          c * (planePoisson.tensorProduct planePoisson).bracket a b := by
    intro a b c
    generalize planePoisson.tensorProduct planePoisson = P
    obtain ⟨B, h₁, h₂, h₃⟩ := P
    try dsimp only
    first
      | linear_combination h₁ a b c
      | linear_combination h₂ a b c
      | linear_combination h₃ a b c
      | have hs : ∀ x y, B x y = -B y x := by
          intro x y
          first
            | linear_combination h₁ x y
            | linear_combination h₂ x y
            | linear_combination h₃ x y
            | have h := h₁ (x + y)
              simp only [map_add, LinearMap.add_apply, h₁] at h
              linear_combination h
        first
          | linear_combination hs a (b * c) - h₁ b c a - b * hs a c - c * hs a b
          | linear_combination hs a (b * c) - h₂ b c a - b * hs a c - c * hs a b
          | linear_combination hs a (b * c) - h₃ b c a - b * hs a c - c * hs a b
  obtain ⟨g, hg⟩ : ∃ g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ,
      g.mapMatrix (SpecialLinearFunctions.generic ℂ 2) = -1 := by
    let f : MvPolynomial (Fin 2 × Fin 2) ℂ →ₐ[ℂ] ℂ :=
      MvPolynomial.aeval fun p ↦ (-1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2
    refine ⟨Ideal.Quotient.liftₐ _ f fun a ha ↦ ?_, ?_⟩
    · refine (Ideal.span_le (I := RingHom.ker f)).2 ?_ ha
      rintro _ rfl
      change f _ = 0
      simp [f, specialLinearRelation, Matrix.det_fin_two, Matrix.mvPolynomialX, Matrix.one_apply]
    · ext i j
      exact MvPolynomial.aeval_X _ (i, j)
  have hact : ∀ i, slPlaneAct g (MvPolynomial.X i) = -MvPolynomial.X i := fun i ↦ by
    rw [slPlaneAct_X, hg]
    fin_cases i <;> simp [Matrix.adjugate_fin_two, Fin.sum_univ_two]
  have hw' : Algebra.TensorProduct.map (slPlaneAct g) (slPlaneAct g) w = w :=
    slPlaneAction_act g ▸ (mem_slPlaneInvariants w).1 hw () g
  have h : twoPlaneValue 0 0 ((planePoisson.tensorProduct planePoisson).bracket z
      (Algebra.TensorProduct.map (slPlaneAct g) (slPlaneAct g) w)) =
        -twoPlaneValue 0 0 ((planePoisson.tensorProduct planePoisson).bracket z w) :=
    derivation_centralSymmetry (e := twoPlaneValue 0 0)
      (σ := Algebra.TensorProduct.map (slPlaneAct g) (slPlaneAct g))
      (D := fun a ↦ twoPlaneValue 0 0 ((planePoisson.tensorProduct planePoisson).bracket z a))
      (fun a b ↦ by simp only [map_add]) (fun a ↦ by simp only [map_neg])
      (fun c ↦ by
        beta_reduce
        rw [Algebra.algebraMap_eq_smul_one, map_smul, (HamiltonianAction.bracket_one _ _).2,
          smul_zero, map_zero])
      (fun a b ↦ by
        beta_reduce
        rw [leib, map_add, map_mul, map_mul])
      (fun i ↦ by simp [twoPlaneValue]) (fun i ↦ by simp [twoPlaneValue])
      (fun i ↦ by rw [Algebra.TensorProduct.map_tmul, hact, map_one, neg_tmul])
      (fun i ↦ by rw [Algebra.TensorProduct.map_tmul, hact, map_one, tmul_neg]) w
  rw [hw'] at h
  linear_combination (1 / 2 : ℂ) * h

/-- **Two symplectic planes glued along `SL₂` are a point.** -/
theorem isGluingAlong_slPlaneVariety : slPlaneVariety.IsGluingAlong slPlaneVariety
    (pointVariety (ComplexAlgebraicGroup.specialLinear 2)) () () noFactorLeft := by
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_specialLinearGroup 2
  have : Algebra.Smooth ℂ (ComplexAlgebraicGroup.specialLinear 2).functions :=
    SpecialLinearFunctions.smooth
  let π : slPlaneInvariants →ₐ[ℂ] ℂ := (twoPlaneValue 0 0).comp slPlaneInvariants.val
  have hπ : ∀ z : slPlaneInvariants, π z = 0 ↔ z.1 ∈ twoPlaneIdeal.radical := fun z ↦
    ⟨fun h ↦ by simpa [show twoPlaneValue 0 0 z.1 = 0 from h] using sub_mem_radical_of_mem z.2,
      twoPlaneValue_zero_of_mem⟩
  refine isGluingAlong_symplectic_iff.2 ((isSymplecticComposite_iff_fixed
    (X := toFactor slPlaneVariety ()) (Y := fromFactor slPlaneVariety ()) (μ := fun _ ↦ μ)
      (fun _ ↦ hμ) mem_slPlaneInvariants).2 ⟨π, ⟨fun (x : ℂ) ↦ ⟨algebraMap ℂ slPlaneInvariants x,
        SetLike.coe_mem _, AlgHom.commutes π x⟩, momentIdeal_slPlaneVariety ▸ hπ,
          fun z w _ _ ↦ ?_, ?_, ?_⟩, fun h t z ↦ ?_⟩)
  · exact ⟨⟨_, (mem_slPlaneInvariants _).2 fun k g ↦ diagonalAct_bracket
      ((mem_slPlaneInvariants _).1 z.2 k g) ((mem_slPlaneInvariants _).1 w.2 k g)⟩, rfl,
        (twoPlaneValue_bracket z.2 w.2).trans (zeroBracket_apply (k := ℂ) _ _).symm⟩
  · rintro (⟨⟨⟩, h⟩ | ⟨⟨⟩, h⟩)
    all_goals exact absurd rfl h
  · rintro (⟨⟨⟩, h⟩ | ⟨⟨⟩, h⟩)
    all_goals exact absurd rfl h
  · have ht : (planeScaling 1 1 rfl).act t = weightAct (planeWeight 1 1) t :=
      AlgHom.ext (planeScaling_act rfl t)
    refine ⟨⟨_, (mem_slPlaneInvariants _).2 fun k g ↦ (diagonalAct_map_scaling
      (X := toFactor slPlaneVariety ()) (Y := fromFactor slPlaneVariety ()) h t k g _).trans
        (congrArg _ ((mem_slPlaneInvariants _).1 z.2 k g))⟩, rfl, Eq.trans ?_
          ((twoPlaneValue_zero_weightAct t z.1).trans (trivialScaling_act t (π z)).symm)⟩
    exact ht ▸ rfl

/-- Without their symplectic forms the planes glue to a scheme on which the determinant is
nilpotent. -/
theorem not_isReduced_of_isGluingAlong
    {Z : HamiltonianAlgebra fun _ : Empty ↦ ComplexAlgebraicGroup.specialLinear 2}
    (h : slPlaneVariety.underlying.IsGluingAlong slPlaneVariety.underlying Z () () noFactorLeft) :
    ¬ IsReduced Z.carrier := fun hZ ↦ by
  have : IsReduced (Z.reindex noFactorLeft).split.carrier := hZ
  obtain ⟨π, -, hπ, -⟩ := isGluingAlong_iff.1 h
  let d : invariantsModulo (toFactor slPlaneVariety ()).underlying
      (fromFactor slPlaneVariety ()).underlying (momentIdeal _ _) :=
    ⟨twoPlaneDet, fun _ g ↦ (sub_eq_zero.2 (map_twoPlaneDet g)).symm ▸ Ideal.zero_mem _⟩
  exact twoPlaneDet_notMem (momentIdeal_slPlaneVariety.le ((hπ d).1 (eq_zero_of_pow_eq_zero (n := 2)
    ((map_pow π d 2).symm.trans ((hπ (d ^ 2)).2
      (momentIdeal_slPlaneVariety.ge twoPlaneDet_sq_mem))))))

end Supplements.Hamiltonian

end
