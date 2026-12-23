import Canon.Other.Proofs.Lemmas.FiniteType.PositiveTriple
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes
import Canon.Other.Proofs.Manifold.Surgery.Charge

/-!
# Surgery gluings with positive tubes

A tube of a link is positive everywhere or negative everywhere, and `tubeSign` says which. With
the discs of the negative tubes conjugated and their new cores reversed a gluing keeps its
exterior map and its framings, and all its tubes are positive.

## Main results

* `Canon.Link.IsOpenTubeFamily.preservesOrientationAt_of_tubeSign`
* `Canon.Link.IsSurgeryGluing.signed`
* `Canon.Link.IsSurgeryGluing.exists_positiveGluing`
-/

noncomputable section

open Set Function Module ComplexConjugate
open scoped Manifold ContDiff

namespace Canon

open SolidTorus (coverManifoldOrientation coverBasis coverOrientation)

/-- The disc of a tube conjugated when the sign is negative. -/
def signedDisc (ε : ℤˣ) : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  if ε = 1 then ContinuousLinearEquiv.refl ℝ _ else discReflection

/-- The core of a tube reversed when the sign is negative. -/
def signedCore (ε : ℤˣ) : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  if ε = 1 then ContinuousLinearEquiv.refl ℝ _ else coreReflection

theorem signedDisc_axis (ε : ℤˣ) (t x : ℝ) : signedDisc ε (t, (x : ℂ)) = (t, (x : ℂ)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [signedDisc]

theorem signedDisc_polar (ε : ℤˣ) (t u r : ℝ) :
    signedDisc ε (t, r * unitPoint u) = (t, r * unitPoint ((ε : ℤ) * u)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [signedDisc]
  · simp [signedDisc, unitPoint, ← Complex.exp_conj, Complex.conj_ofNat, Complex.exp_neg]

theorem signedCore_apply (ε : ℤˣ) (t : ℝ) (z : ℂ) :
    signedCore ε (t, z) = ((ε : ℤ) * t, z) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [signedCore]

namespace Link

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

namespace IsOpenTubeFamily

/-- A tube is positive everywhere or negative everywhere, according to its sign. -/
theorem preservesOrientationAt_of_tubeSign (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) :
    (tubeSign (τ i) = 1 ∧
      ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) p) ∨
    (tubeSign (τ i) = -1 ∧
      ∀ p, PreservesOrientationAt coverManifoldOrientation (-standardOrientation 3) (τ i) p) := by
  have hd : ∀ p, differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i) p = fderiv ℝ (τ i) p :=
    fun p => mfderiv_eq_fderiv
  have hbij : ∀ p, Bijective (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i) p) := fun p => by
    rw [hd]
    exact h.deriv_bijective i p
  have hall : ∀ o₁ : ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      PreservesOrientationAt coverManifoldOrientation o₁ (τ i) (0, 0) →
      ∀ p, PreservesOrientationAt coverManifoldOrientation o₁ (τ i) p := fun o₁ h0 p =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => ((h.smooth i).of_le (by simp)).contMDiff y) (fun y _ => hbij y) (mem_univ _) h0
      (mem_univ p)
  let e := fderiv ℝ (τ i) (0, 0)
  let T := tripleProduct (e (1, 0)) (e (0, 1)) (e (0, Complex.I))
  have key : ∀ (ε : ℤˣ), PreservesOrientation e.toLinearMap coverOrientation
      (if ε = 1 then euclideanOrientation 3 else -euclideanOrientation 3) →
        0 < ((ε : ℤ) : ℝ) * T := by
    intro ε ⟨hf, hiff⟩
    have h1 := (hiff (coverBasis.reindex (finCongr SolidTorus.finrank_cover.symm))).1
      (isPositiveFrame_orientation_self _)
    refine (isPositiveFrame_euclideanOrientation_iff ε (e (1, 0)) (e (0, 1)) (e (0, Complex.I))
      (finrank_euclideanSpace_fin (𝕜 := ℝ))).1 ?_
    convert h1 using 1
    funext k
    obtain ⟨k, rfl⟩ := (Fin.castOrderIso (finrank_euclideanSpace_fin (𝕜 := ℝ)
      (n := 3)).symm).surjective k
    fin_cases k <;> simp [frameMap, coverBasis] <;> rfl
  rcases preservesOrientationAt_or_neg (o := coverManifoldOrientation)
    (o' := standardOrientation 3) (hbij (0, 0)) with h' | h'
  · refine .inl ⟨Real.sign_of_pos ?_, hall _ h'⟩
    simpa using key 1 (by unfold PreservesOrientationAt at h'; rw [hd] at h'; exact h')
  · refine .inr ⟨Real.sign_of_neg ?_, hall _ h'⟩
    simpa using key (-1) (by unfold PreservesOrientationAt at h'; rw [hd] at h'; exact h')

/-- The sign of a tube as a unit. -/
theorem exists_unit_eq_tubeSign (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) :
    ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) = tubeSign (τ i) := by
  rcases h.preservesOrientationAt_of_tubeSign i with ⟨e, -⟩ | ⟨e, -⟩
  · exact ⟨1, by simp [e]⟩
  · exact ⟨-1, by simp [e]⟩

end IsOpenTubeFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {f : Fin L.numComponents → ℤ}

/-- With the discs of the negative tubes conjugated and their new cores reversed a gluing has the
same exterior map and framings and positive tubes only. -/
theorem IsSurgeryGluing.signed (g : L.IsSurgeryGluing o τ ψ σ)
    (hτ : L.HasTubeFramings τ f) {ε : Fin L.numComponents → ℤˣ}
    (hε : ∀ i, ((ε i : ℤ) : ℝ) = tubeSign (τ i)) :
    L.HasTubeFramings (fun i => τ i ∘ signedDisc (ε i)) f ∧
      L.IsSurgeryGluing o (fun i => τ i ∘ signedDisc (ε i)) ψ
        (fun i => σ i ∘ signedCore (ε i)) ∧
      ∀ i p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
        (τ i ∘ signedDisc (ε i)) p := by
  have hτt := g.tubes
  have hτ' : L.IsOpenTubeFamily fun i => τ i ∘ signedDisc (ε i) :=
    { smooth := fun i => (hτt.smooth i).comp (signedDisc (ε i)).contDiff
      periodic := fun i t z => by
        rcases Int.units_eq_one_or (ε i) with e | e <;>
          simpa [signedDisc, e] using hτt.periodic i t _
      deriv_bijective := fun i p => by
        rw [((hτt.smooth i).differentiable (by simp) _).hasFDerivAt.comp p
          (signedDisc (ε i)).hasFDerivAt |>.fderiv]
        exact (hτt.deriv_bijective i _).comp (signedDisc (ε i)).bijective
      eq_imp := fun i j p q e => by
        obtain ⟨hij, hz, k, hk⟩ := hτt.eq_imp i j _ _ e
        subst hij
        rcases Int.units_eq_one_or (ε i) with e' | e' <;> simp [signedDisc, e'] at hz hk
        exacts [⟨rfl, hz, k, hk⟩, ⟨rfl, (starRingEnd ℂ).injective hz, k, hk⟩]
      core := fun i t => by
        show τ i (signedDisc (ε i) (t, 0)) = _
        rw [show ((0 : ℂ)) = ((0 : ℝ) : ℂ) from Complex.ofReal_zero.symm, signedDisc_axis,
          Complex.ofReal_zero, hτt.core] }
  refine ⟨⟨hτ', fun i => ?_⟩, ?_, fun i p => ?_⟩
  · have e : (fun t => (τ i ∘ signedDisc (ε i)) (t, 1)) = fun t => τ i (t, 1) := funext fun t => by
      show τ i (signedDisc (ε i) (t, 1)) = _
      rw [show ((1 : ℂ)) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm, signedDisc_axis]
    rw [e]
    exact hτ.2 i
  · exact
    { tubes := hτ'
      exterior_localDiffeomorph := g.exterior_localDiffeomorph
      exterior_injective := g.exterior_injective
      exterior_oriented := g.exterior_oriented
      solid_localDiffeomorph := fun i p =>
        ((signedCore (ε i)).toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := M)
          (g.solid_localDiffeomorph i (signedCore (ε i) p))
      solid_periodic := fun i t z => by
        show σ i (signedCore (ε i) _) = σ i (signedCore (ε i) _)
        rw [signedCore_apply, signedCore_apply]
        rcases Int.units_eq_one_or (ε i) with e | e <;> simp only [e, Units.val_one, Units.val_neg,
          Int.cast_one, Int.cast_neg, one_mul, neg_mul]
        · exact g.solid_periodic i t z
        · rw [← g.solid_periodic i (-(t + 1)) z]
          ring_nf
      gluing := fun i t u r hr => by
        show σ i (signedCore (ε i) _) = ψ (toSphereThree (τ i (signedDisc (ε i) _)))
        rw [signedCore_apply, signedDisc_polar, g.gluing _ _ _ _ hr]
      core_eq_imp := fun i j s t e => by
        simp only [comp_apply, signedCore_apply] at e
        obtain ⟨hij, k, hk⟩ := g.core_eq_imp i j _ _ e
        subst hij
        refine ⟨rfl, (ε i : ℤ) * k, ?_⟩
        rcases Int.units_eq_one_or (ε i) with e' | e' <;> simp [e'] at hk ⊢ <;> linarith
      core_notMem := fun i t => by
        show σ i (signedCore (ε i) (t, 0)) ∉ _
        rw [signedCore_apply]
        exact g.core_notMem i _
      cover := fun x => (g.cover x).imp id fun ⟨i, t, ht⟩ => ⟨i, ((ε i : ℤ) : ℝ) * t, by
        show σ i (signedCore (ε i) _) = x
        rw [signedCore_apply, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
          one_mul, ht]⟩ }
  · rcases hτt.preservesOrientationAt_of_tubeSign i with ⟨e, hp⟩ | ⟨e, hp⟩
    · have h1 : ε i = 1 := by
        rcases Int.units_eq_one_or (ε i) with e' | e'
        · exact e'
        · have := hε i
          rw [e, e'] at this
          norm_num at this
      simpa [signedDisc, h1] using hp p
    · have h1 : ε i = -1 := by
        rcases Int.units_eq_one_or (ε i) with e' | e'
        · have := hε i
          rw [e, e'] at this
          norm_num at this
        · exact e'
      have h2 := preservesOrientationAt_neg_neg_iff.2 (hp (discReflection p))
      rw [neg_neg] at h2
      simpa [signedDisc, h1] using
        h2.comp (preservesOrientationAt_neg_cover det_discReflection_neg p)
          (((hτt.smooth i).differentiable (by simp) _).mdifferentiableAt)
          (discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt

/-- A gluing has one with the same exterior map and framings, positive tubes and the same cores,
reversed where the tube was negative. -/
theorem IsSurgeryGluing.exists_positiveGluing (g : L.IsSurgeryGluing o τ ψ σ)
    (hτ : L.HasTubeFramings τ f) {ε : Fin L.numComponents → ℤˣ}
    (hε : ∀ i, ((ε i : ℤ) : ℝ) = tubeSign (τ i)) :
    ∃ (τ' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σ' : Fin L.numComponents → ℝ × ℂ → M),
      L.HasTubeFramings τ' f ∧ L.IsSurgeryGluing o τ' ψ σ' ∧
      (∀ i p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ' i) p) ∧
      ∀ i t, σ' i (t, 0) = σ i ((ε i : ℤ) * t, 0) :=
  ⟨_, _, (g.signed hτ hε).1, (g.signed hτ hε).2.1, (g.signed hτ hε).2.2,
    fun i t => congrArg (σ i) (signedCore_apply _ t 0)⟩

end Link

end Canon

end
