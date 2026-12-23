import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreMeridianValue
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.QuantumInvariant.CGP.PhaseCharacter

/-!
# The cores of a surgery carried by a homeomorphism homotopic to the identity

A homeomorphism homotopic to the identity carries the new cores of a surgery to disjoint embedded
circles on which a class of the surgery takes the values of a meridian lift, when each is run in
the direction of the positive meridian. So the phase character takes them to the numbers
`exp (π i a)`, none of them `1` when no `a` is an even integer.

## Main results

* `Canon.SpatialFramedLink.IsMeridianLift.exists_carried_cores`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff Real

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The phase character takes a loop class with the value of `a` to `exp (π i a)`. -/
theorem phaseCharacter_of_eq_mk {G : Type*} [CommGroup G]
    {χ : Additive G →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {g : G} {a : ℂ}
    (h : χ (Additive.ofMul g) = QuotientAddGroup.mk a) :
    phaseCharacter χ (MonoidAlgebra.of ℤ G g) = Complex.exp (π * Complex.I * a) := by
  show MonoidAlgebra.lift ℤ ℂ _ _ (MonoidAlgebra.of ℤ _ g) = _
  rw [MonoidAlgebra.lift_of]
  show ((Additive.toMul (phase (χ (Additive.ofMul g))) : ℂˣ) : ℂ) = _
  rw [h]
  rfl

/-- The exponential `exp (π i a)` is `1` only at the even integers. -/
theorem exp_pi_mul_I_mul_ne_one {a : ℂ} (h : ∀ j : ℤ, a ≠ 2 * j) :
    Complex.exp (π * Complex.I * a) ≠ 1 := fun h1 => by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  refine h n (mul_left_cancel₀ (b := a) (c := 2 * (n : ℂ))
    (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero) ?_)
  rw [hn]
  ring

/-- The new cores carried by a homeomorphism homotopic to the identity, as disjoint embedded
circles with the directions of the positive meridians, and the values there of a class with a
meridian lift. -/
theorem SpatialFramedLink.IsMeridianLift.exists_carried_cores {a : Fin L.numComponents → ℂ}
    {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (ha : L.IsMeridianLift ψ c a) (g : L.toLink.IsSurgeryGluing o τ ψ σ) (h : M ≃ₜ M)
    (hh : (h : C(M, M)).Homotopic (ContinuousMap.id M)) :
    ∃ (ε : Fin L.numComponents → ℤˣ) (δ : Fin L.numComponents → C(Circle, M)),
      (∀ i, ((ε i : ℤ) : ℝ) = tubeSign (τ i)) ∧
      (∀ i (t : ℝ), δ i (Circle.exp (2 * π * t)) = h (σ i (((ε i : ℤ) : ℝ) * t, 0))) ∧
      (∀ i, range (δ i) = h '' range fun t => σ i (t, 0)) ∧
      (∀ i, Function.Injective (δ i)) ∧
      (Pairwise fun i j => Disjoint (range (δ i)) (range (δ j))) ∧
      ∀ i (x : M) (γ : Abelianization (FundamentalGroup M x)),
        hurewiczHom x (Additive.ofMul γ) = loopHomologyClass (δ i) →
          phaseCharacter (c.comp (hurewiczHom x)) (MonoidAlgebra.of ℤ _ γ) =
            Complex.exp (π * Complex.I * a i) := by
  obtain ⟨hT, hTd, -, -⟩ := g.exists_coresHomeomorph
  choose ε hsign hε using fun i => ha.exists_apply_core g i
  let r : Fin L.numComponents → C(Circle, Circle) := fun i =>
    if ε i = 1 then ContinuousMap.id Circle else ⟨fun w => w⁻¹, continuous_inv⟩
  have hr : ∀ i (t : ℝ), r i (Circle.exp (2 * π * t)) =
      Circle.exp (2 * π * (((ε i : ℤ) : ℝ) * t)) := fun i t => by
    rcases Int.units_eq_one_or (ε i) with e | e <;> simp [r, e, ← Circle.exp_neg]
  have hrinj : ∀ i, Function.Bijective (r i) := fun i => by
    by_cases e : ε i = 1
    · simpa [r, e] using Function.bijective_id
    · simpa [r, e] using inv_involutive.bijective
  let core : Fin L.numComponents → C(Circle, M) := fun i =>
    ⟨fun w => Link.newSolidTorus σ i (r i w, ⟨0, Metric.mem_closedBall_self zero_le_one⟩),
      (hT i).continuous.comp ((r i).continuous.prodMk continuous_const)⟩
  have hcore : ∀ i (t : ℝ), core i (Circle.exp (2 * π * t)) = σ i (((ε i : ℤ) : ℝ) * t, 0) :=
    fun i t => by
      show Link.onSolidTorus (σ i) (r i (Circle.exp (2 * π * t)), ((0 : ℂ))) = _
      rw [hr]
      exact Link.onSolidTorus_tubeCover (g.solid_periodic i) (((ε i : ℤ) : ℝ) * t, 0)
  have hexp : ∀ w : Circle, ∃ t : ℝ, w = Circle.exp (2 * π * t) := fun w =>
    ⟨Complex.arg w / (2 * π), by
      rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), Circle.exp_arg]⟩
  have hrange : ∀ i, range (core i) = range fun t : ℝ => σ i (t, 0) := fun i => by
    refine Subset.antisymm (range_subset_iff.2 fun w => ?_) (range_subset_iff.2 fun t => ?_)
    · obtain ⟨t, rfl⟩ := hexp w
      exact ⟨_, (hcore i t).symm⟩
    · refine ⟨Circle.exp (2 * π * (((ε i : ℤ) : ℝ) * t)), (hcore i _).trans ?_⟩
      rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
  refine ⟨ε, fun i => (h : C(M, M)).comp (core i), hsign, fun i t => congrArg h (hcore i t), fun i
      => ?_,
    fun i => h.injective.comp fun w w' e => ?_, fun i j hij => ?_, fun i x γ hγ => ?_⟩
  · rw [← hrange, ← range_comp]
    rfl
  · exact (hrinj i).1 (congrArg Prod.fst ((hT i).injective e))
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, rfl⟩ ⟨w', e⟩
    exact hij (hTd i j _ _ (h.injective e).symm)
  · refine phaseCharacter_of_eq_mk ?_
    rw [AddMonoidHom.comp_apply, hγ, loopHomologyClass_eq_of_homotopic
      (hh.comp (ContinuousMap.Homotopic.refl (core i))), ContinuousMap.id_comp]
    exact hε i (core i) (hcore i)

end Canon

end
