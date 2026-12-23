/-
The sign of generating fields in the equivalence theorem for loop group spaces.
-/
import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceModels
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceObjects
import Canon.Lemmas.Geometry.Manifold.LoopGroup.HolonomyEquivariance
import Canon.Lemmas.Geometry.Manifold.LoopGroup.OneParameter
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Action

/-!
# The sign of generating fields

A moment map condition for generating fields of `exp (t ξ) • x` and the same condition for those
of `exp (-t ξ) • x` exclude each other on a loop group space over the trivial connection.  So with
the second convention and the signs of Alekseev, Malkin and Meinrenken's equivalence theorem the
fibre product of a quasi-Hamiltonian point with the connections is not a Hamiltonian loop group
space, for every group of positive dimension.

## Main results

* `StatementNotions.LoopGroup.exists_opposite_momentMap_ne`: the two conditions exclude each other.
* `StatementNotions.LoopGroup.exists_point_fibreProduct_opposite_ne`: the counterexample.
-/

noncomputable section

open SobolevCircle LieGroup
open scoped Manifold ContDiff

universe v

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

omit hs in
/-- Some element of the loop algebra has a derivative that is not zero. -/
theorem exists_deriv_ne_zero (hE : 0 < Module.finrank ℝ E) :
    ∃ b : LoopAlgebra E s, Vec.deriv (1 : ℝ) b ≠ 0 := by
  classical
  let c : ℤ → ℂ := fun n => if n.natAbs = 1 then 1 else 0
  have hc : c ∈ sobolevFamilies s := by
    refine ⟨fun n => ?_, memℓp_gen (summable_of_ne_finset_zero (s := {1, -1}) fun n hn => ?_)⟩
    · by_cases h : n.natAbs = 1 <;> simp [c, h]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      have h : ¬ n.natAbs = 1 := by omega
      simp [c, h]
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hE⟩
  refine ⟨(fun _ => (⟨c, hc⟩ : Space s) : LoopAlgebra E s), fun h => ?_⟩
  have h1 := Space.eq_of_deriv_eq_zero (1 : ℝ) (⟨c, hc⟩ : Space s) (congrFun h i₀) 1 one_ne_zero
  simp [Space.coeff, c] at h1

/-- The differential of a velocity-parametrised gauge orbit at the trivial connection. -/
theorem mfderiv_gaugeAction_zero
    (X : TangentSpace 𝓘(ℝ, LoopAlgebra E s) (1 : SobolevLoop E G s)) :
    mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopConnection E s)
        (fun u : SobolevLoop E G s => u.gaugeAction 0) 1 X =
      -Vec.deriv (1 : ℝ) (SobolevLoop.velocity X) := by
  rw [show (fun u : SobolevLoop E G s => u.gaugeAction 0) =
      -fun u : SobolevLoop E G s => u.rightLogDeriv from
    funext fun u => SobolevLoop.gaugeAction_zero u, mfderiv_neg]
  exact congrArg Neg.neg (SobolevLoop.mfderiv_rightLogDeriv_one X)

/-- Every element of the loop algebra is a velocity. -/
theorem surjective_velocity :
    Function.Surjective (SobolevLoop.velocity (E := E) (G := G) (s := s)) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  obtain ⟨D, hD, -⟩ := LoopGauge.exists_velocityEquiv (s := s) hι hinj hu h𝔤 he hAd
  exact fun b => ⟨D.symm b, (hD _).symm.trans (D.apply_symm_apply b)⟩

variable {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- Over the trivial connection the moment map condition of a Hamiltonian loop group space fails
for the opposite generating fields, those of `exp (-t ξ) • x`. -/
theorem exists_opposite_momentMap_ne (hE : 0 < Module.finrank ℝ E)
    (N : HamiltonianLoopSpace.{v} m s) (x : N.carrier) (hx : N.momentMap x = 0) :
    ∃ (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s))
      (v : TangentSpace 𝓘(ℝ, N.Model) x),
      N.form x ![-generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, N.Model) ξ x, v] ≠
        loopPairing m (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x v)
          (SobolevLoop.velocity ξ) := by
  by_contra hall
  push Not at hall
  have hN := N.isHamiltonian
  have := hN.contMDiffSMul
  have hneg : ∀ (u v : TangentSpace 𝓘(ℝ, N.Model) x),
      N.form x ![-u, v] = -N.form x ![u, v] := fun u v => by
    have h : N.form x (Function.update ![u, v] 0 ((-1 : ℝ) • u)) =
        (-1 : ℝ) • N.form x (Function.update ![u, v] 0 u) :=
      (N.form x).toMultilinearMap.map_update_smul ![u, v] 0 (-1 : ℝ) u
    have e : ∀ w, Function.update ![u, v] 0 w = ![w, v] := fun w => by
      funext j; fin_cases j <;> simp
    rw [e, e, neg_one_smul, neg_one_smul] at h
    exact h
  have hz : ∀ ξ, generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, N.Model) ξ x = 0 := fun ξ =>
    hN.eq_zero_of_forall x _ fun v => by
      have h1 := hN.apply_generatingVectorField ξ x v
      have h2 := hall ξ v
      rw [hneg] at h2
      linarith
  obtain ⟨b, hb⟩ := exists_deriv_ne_zero (E := E) (s := s) hE
  obtain ⟨ξ, hξ⟩ := surjective_velocity (E := E) (G := G) (s := s) b
  refine hb ?_
  have hΨ : MDifferentiableAt 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x :=
    (hN.contMDiff_momentMap x).mdifferentiableAt (by simp)
  have hd : mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x
      (generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, N.Model) ξ x) =
      -Vec.deriv (1 : ℝ) (SobolevLoop.velocity ξ) := by
    refine Eq.trans ?_ (mfderiv_gaugeAction_zero ξ)
    refine (mfderiv_comp_apply_of_eq (g := N.momentMap)
      (f := fun u : SobolevLoop E G s => u • x) 1 hΨ (mdifferentiableAt_orbitMap x 1)
      (one_smul _ x) ξ).symm.trans ?_
    rw [show N.momentMap ∘ (fun u : SobolevLoop E G s => u • x) = fun u => u.gaugeAction 0 from
      funext fun u => (hN.momentMap_smul u x).trans (by rw [hx])]
  rw [hz ξ, map_zero, hξ] at hd
  exact neg_eq_zero.1 hd.symm

/-- **The opposite convention fails.** For every group of positive dimension there is a compact
quasi-Hamiltonian space, a point over the unit, on which the moment map condition holds for both
conventions of generating fields, while none of its fibre products with the connections satisfies
the moment map condition for the fields of `exp (-t ξ) • x`. -/
theorem exists_point_fibreProduct_opposite_ne (hE : 0 < Module.finrank ℝ E)
    (m : OrthogonalStructure 𝓘(ℝ, E) G) :
    ∃ M : QuasiHamiltonianSpace.{0} m 0, CompactSpace M.carrier ∧
      (∀ (ξ : GroupLieAlgebra 𝓘(ℝ, E) G) (p : M.carrier) (v : TangentSpace (𝓡 0) p),
        M.form p ![-generatingVectorField 𝓘(ℝ, E) (𝓡 0) ξ p, v] = 1 / 2 * m.form
          (show E from Manifold.pullback (𝓡 0) 𝓘(ℝ, E) M.momentMap
            (leftMaurerCartan 𝓘(ℝ, E) + rightMaurerCartan 𝓘(ℝ, E)) p ![v]) ξ) ∧
      ∀ (N : HamiltonianLoopSpace.{0} m s) (q : N.carrier → M.carrier), N.IsFibreProduct M q →
        ∃ (x : N.carrier) (ξ : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s))
          (v : TangentSpace 𝓘(ℝ, N.Model) x),
          N.form x ![-generatingVectorField 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, N.Model) ξ x, v] ≠
            loopPairing m (mfderiv 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection E s) N.momentMap x v)
              (SobolevLoop.velocity ξ) := by
  let := trivialAction G (EuclideanSpace ℝ (Fin 0))
  have hM : IsQuasiHamiltonian (𝓡 0) m 0 (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : G)) :=
    isQuasiHamiltonian_of_central m (𝓡 0) (fun g => by rw [mul_one, mul_inv_cancel]) fun _ _ => rfl
  refine ⟨⟨EuclideanSpace ℝ (Fin 0), 0, fun _ => 1, hM⟩, ?_, fun ξ p v => ?_, fun N q hq => ?_⟩
  · show CompactSpace (EuclideanSpace ℝ (Fin 0))
    infer_instance
  · have h := hM.apply_generatingVectorField ξ p v
    rw [show -generatingVectorField 𝓘(ℝ, E) (𝓡 0) ξ p =
      generatingVectorField 𝓘(ℝ, E) (𝓡 0) ξ p from
        Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _]
    exact h
  · have h0 : (loopHolonomy (0 : LoopConnection E s) 1 : G) = 1 := by
      have h := ((existsUnique_isHolonomy (E := E) (G := G) (s := s)).choose_spec.1).apply_const
        (c := fun _ : ℝ => (1 : G)) contMDiff_const (fun _ _ => (one_mul 1).symm) (v := (0 : E))
        (by rw [mfderiv_const]; rfl) 1
      rwa [map_zero] at h
    obtain ⟨x, hx⟩ := (hq.2.2.1 ((0 : EuclideanSpace ℝ (Fin 0)), 0)).2 h0.symm
    exact ⟨x, exists_opposite_momentMap_ne hE N x (congrArg Prod.snd hx)⟩

end StatementNotions.LoopGroup

end
