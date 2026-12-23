/-
The sign of generating fields in the equivalence theorem for loop group spaces.
-/
import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceFibre
import Canon.Lemmas.Analysis.SobolevCircle.Shift

/-!
# The equivalence theorem fails for generating fields of `exp (-t ξ)`

The correspondence of Hamiltonian loop group spaces with quasi-Hamiltonian spaces is stated for
generating fields `ξ_N`, the velocities of `exp (t ξ) • x`.  Here it is shown that it is false if
`ξ_N` is read as the velocity of `exp (-t ξ) • x`, that is as the field of `-ξ`: on the fibre
product of a nonempty quasi-Hamiltonian space of a nontrivial group with the connections

* the form `pr₁^* ω - pr₂^* ϖ` does not satisfy `ι (ξ_N) σ = d⟨Ψ, ξ⟩` with that field, and
* no form `σ` that satisfies it has `σ + Ψ^* ϖ` horizontal for the based loops, so that this sum
  is not basic.

## Main results

* `StatementNotions.LoopGroup.exists_based_pairing_ne_zero`: a based loop pairs with a moment
  variation.
* `StatementNotions.LoopGroup.printed_moment_fails`,
  `StatementNotions.LoopGroup.printed_not_horizontal`: the two failures.

A space that satisfies the quasi-Hamiltonian axioms for both signs and so is a counterexample to
the converse construction is `StatementNotions.LoopGroup.exists_point_fibreProduct_opposite_ne`, in
`Lemmas.StatementNotions.LoopGroup.GeneratingFieldSign`.
-/

open Function SobolevCircle Module LieGroup
open scoped Manifold ContDiff

universe v

noncomputable section

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}

omit hs in
/-- A nonzero space of connections is infinite-dimensional. -/
theorem not_finiteDimensional_loopConnection (hE : 0 < finrank ℝ E) :
    ¬FiniteDimensional ℝ (LoopConnection E s) := fun _ => by
  obtain ⟨e⟩ := Vec.nonempty_prod_equiv hE (s - 1) ℝ
  have h := e.toLinearEquiv.finrank_eq
  rw [finrank_prod, finrank_self] at h
  omega

/-- At every point of a fibre product some tangent vector has a moment variation that pairs
nontrivially with the velocity of some based loop. -/
theorem exists_based_pairing_ne_zero (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hE : 0 < finrank ℝ E)
    {d : ℕ} {N : HamiltonianLoopSpace.{v} m s} {M : QuasiHamiltonianSpace.{v} m d}
    {q : N.carrier → M.carrier} (h : N.IsFibreProduct M q) (x : N.carrier) :
    ∃ (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s))
      (v : TangentSpace 𝓘(ℝ, N.Model) x),
      Vec.vals hs.out (SobolevLoop.velocity ξ) (0 : AddCircle (1 : ℝ)) = 0 ∧
        loopPairing m (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x v)
          (SobolevLoop.velocity ξ) ≠ 0 := by
  let B : LoopConnection E s →L[ℝ] E := mfderiv 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
    (fun a : LoopConnection E s => (loopHolonomy a 1 : G)) (N.momentMap x)
  let φ : LoopConnection E s →ₗ[ℝ] (Fin (finrank ℝ E) → ℝ) :=
    { toFun := fun α i => loopPairing m α (Vec.const (1 : ℝ) (finBasis ℝ E i))
      map_add' := fun α β => funext fun i => by simp [loopPairing]
      map_smul' := fun c α => funext fun i => by simp [loopPairing] }
  obtain ⟨α, hα, hα0⟩ : ∃ α, B.toLinearMap.prod φ α = 0 ∧ α ≠ 0 := by
    by_contra hno
    exact not_finiteDimensional_loopConnection (s := s) hE (FiniteDimensional.of_injective _
      ((injective_iff_map_eq_zero (B.toLinearMap.prod φ)).2 fun α hα =>
        not_not.1 fun h0 => hno ⟨α, hα, h0⟩))
  have hB : B α = 0 := congrArg Prod.fst hα
  have hφ : φ α = 0 := congrArg Prod.snd hα
  obtain ⟨v, ⟨-, hv⟩, -⟩ := (h.2.2.2 x 0 α).2 ((map_zero _).trans hB.symm)
  obtain ⟨η, hη⟩ : ∃ η, loopPairing m α η ≠ 0 := by
    by_contra hno
    exact hα0 (loopPairing_eq_zero hm fun η => not_not.1 fun h0 => hno ⟨η, h0⟩)
  have hconst : ∀ w : E, loopPairing m α (Vec.const (1 : ℝ) w : LoopAlgebra E s) = 0 := fun w => by
    let L : E →ₗ[ℝ] ℝ :=
      { toFun := fun w => loopPairing m α (Vec.const (1 : ℝ) w)
        map_add' := fun a b => by simp [loopPairing]
        map_smul' := fun c a => by simp [loopPairing] }
    exact LinearMap.congr_fun ((finBasis ℝ E).ext (f₁ := L) (f₂ := 0)
      fun i => congrFun hφ i) w
  obtain ⟨ξ, hξ⟩ := (SobolevLoop.bijective_velocity (E := E) (G := G) (s := s)).surjective
    (η - Vec.const (1 : ℝ) (Vec.vals hs.out η (0 : AddCircle (1 : ℝ))))
  refine ⟨ξ, v, ?_, ?_⟩
  · rw [hξ]
    simp [Vec.vals_const (T := (1 : ℝ)) hs.out]
  · rw [hv, hξ]
    have := hconst (Vec.vals hs.out η (0 : AddCircle (1 : ℝ)))
    simpa [loopPairing] using fun h0 => hη (by simp [loopPairing] at this h0 ⊢; linarith)

omit [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] in
/-- The pairing is odd in the loop algebra. -/
theorem loopPairing_neg (a : LoopConnection E s) (η : LoopAlgebra E s) :
    loopPairing m a (-η) = -loopPairing m a η := by
  simp [loopPairing]

/-- The field of `-ξ` is the negative of the field of `ξ`. -/
theorem generatingVectorField_neg (N : HamiltonianLoopSpace.{v} m s)
    (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s)) (x : N.carrier) :
    generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, N.Model) (-ξ) x =
      -generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, N.Model) ξ x :=
  map_neg _ ξ

/-- The form of a loop group space contracts with a reversed generating field to minus the
pairing. -/
theorem apply_generatingVectorField_neg (N : HamiltonianLoopSpace.{v} m s)
    (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s)) (x : N.carrier)
    (v : TangentSpace 𝓘(ℝ, N.Model) x) :
    N.form x ![generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, N.Model) (-ξ) x, v] =
      -loopPairing m (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x v)
        (SobolevLoop.velocity ξ) := by
  rw [N.isHamiltonian.apply_generatingVectorField, map_neg]
  exact loopPairing_neg _ _

/-- **The reversed sign, converse construction.**  The form `pr₁^* ω - pr₂^* ϖ` of a fibre product
does not satisfy the moment condition with the velocities of `exp (-t ξ) • x`. -/
theorem printed_moment_fails (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hE : 0 < finrank ℝ E)
    {d : ℕ} {N : HamiltonianLoopSpace.{v} m s} {M : QuasiHamiltonianSpace.{v} m d}
    {q : N.carrier → M.carrier} (h : N.IsFibreProduct M q) (x : N.carrier) :
    ∃ (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s))
      (v : TangentSpace 𝓘(ℝ, N.Model) x),
      N.form x ![generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, N.Model) (-ξ) x, v] ≠
        loopPairing m (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x v)
          (SobolevLoop.velocity ξ) := by
  obtain ⟨ξ, v, -, hp⟩ := exists_based_pairing_ne_zero hm hE h x
  refine ⟨ξ, v, fun he => hp ?_⟩
  rw [apply_generatingVectorField_neg] at he
  linarith

/-- **The reversed sign, direct construction.**  If a form `σ` satisfies the moment condition with
the velocities of `exp (-t ξ) • x`, then `σ + Ψ^* ϖ` does not vanish on the generating fields of
the based loops, so it is not pulled back from the quotient. -/
theorem printed_not_horizontal (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hE : 0 < finrank ℝ E)
    {d : ℕ} {N : HamiltonianLoopSpace.{v} m s} {M : QuasiHamiltonianSpace.{v} m d}
    {q : N.carrier → M.carrier} (h : N.IsFibreProduct M q)
    (σ : (x : N.carrier) → TangentSpace 𝓘(ℝ, N.Model) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hσ : ∀ (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s)) (x : N.carrier)
      (v : TangentSpace 𝓘(ℝ, N.Model) x),
      σ x ![generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, N.Model) (-ξ) x, v] =
        loopPairing m (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x v)
          (SobolevLoop.velocity ξ)) (x : N.carrier) :
    ∃ (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s))
      (v : TangentSpace 𝓘(ℝ, N.Model) x),
      Vec.vals hs.out (SobolevLoop.velocity ξ) (0 : AddCircle (1 : ℝ)) = 0 ∧
      (σ + Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap
        (loopConnectionForm m)) x
          ![generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, N.Model) (-ξ) x, v] ≠ 0 := by
  obtain ⟨ξ, v, h0, hp⟩ := exists_based_pairing_ne_zero hm hE h x
  refine ⟨ξ, v, h0, fun he => hp ?_⟩
  have hN := N.isHamiltonian
  have := hN.contMDiffSMul
  have hgen := mfderiv_comp_apply_of_eq (g := N.momentMap)
    (f := fun u : SobolevLoop E G s => u • x) (1 : SobolevLoop E G s)
    ((hN.contMDiff_momentMap x).mdifferentiableAt (by simp)) (mdifferentiableAt_orbitMap x 1)
    (one_smul _ x) (-ξ)
  rw [show N.momentMap ∘ (fun u : SobolevLoop E G s => u • x) =
    fun u => u.gaugeAction (N.momentMap x) from funext fun u => hN.momentMap_smul u x] at hgen
  have hc := loopConnectionForm_generatingVector m (N.momentMap x)
    (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x v) (-ξ)
  rw [hgen, show mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E)
      (SobolevLoop.evalHom (E := E) (G := G) (0 : AddCircle (1 : ℝ))) 1 (-ξ) = 0 by
    rw [map_neg, show mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E)
      (SobolevLoop.evalHom (E := E) (G := G) (0 : AddCircle (1 : ℝ))) 1 ξ = 0 from
      (SobolevLoop.existsUnique_velocity.choose_spec.1 ξ 0).symm.trans h0, neg_zero]] at hc
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, hσ, Manifold.pullback_apply] at he
  rw [show (fun i => mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x
      (![generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, N.Model) (-ξ) x, v] i)) =
    ![mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x
        (generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, N.Model) (-ξ) x),
      mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x v] from
    funext fun i => by fin_cases i <;> rfl] at he
  have he' := (congrArg (loopPairing m (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s)
      N.momentMap x v) (SobolevLoop.velocity ξ) + ·) hc.symm).trans he
  have hn : loopPairing m (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x v)
      (-SobolevLoop.velocity ξ) = -loopPairing m (mfderiv 𝓘(ℝ, N.Model)
        𝓘(ℝ, LoopConnection E s) N.momentMap x v) (SobolevLoop.velocity ξ) :=
    loopPairing_neg _ _
  rw [map_neg] at he'
  have hz := (congrArg (fun r => loopPairing m (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s)
    N.momentMap x v) (SobolevLoop.velocity ξ) + (-loopPairing m (mfderiv 𝓘(ℝ, N.Model)
      𝓘(ℝ, LoopConnection E s) N.momentMap x v) (-SobolevLoop.velocity ξ) + r))
    (mul_eq_zero_of_right (1 / 2 : ℝ) (LinearMap.map_zero _))).symm.trans he'
  linarith

end StatementNotions.LoopGroup

end
