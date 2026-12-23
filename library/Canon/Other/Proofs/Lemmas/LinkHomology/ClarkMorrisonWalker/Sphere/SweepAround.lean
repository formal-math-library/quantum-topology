import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.LoopsFromLines
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Finger
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Functor

/-!
# Sweeping around infinity

Where the swings of far arcs over and under the rest of a link agree, the meridians of all
crossings are forgotten. So are all vertical lines, hence all loops of the pole, and the classes
forget the loops of rotations.

## Main results

* `ClarkMorrisonWalker.SwingsAgree.forgetsRotationLoops`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (smoothTransition)

namespace Canon

open SphereTurn SphereIsotopy GeneralPosition

theorem SphereIsotopy.AvoidsPole.of_trans_trans {L₀ L₁ L₂ L₃ : SphereLink}
    {f : SphereIsotopy L₀ L₁} {g : SphereIsotopy L₁ L₂} {k : SphereIsotopy L₂ L₃}
    (h : ((f.trans g).trans k).AvoidsPole) (h₁ : L₁.AvoidsPole) : f.AvoidsPole := fun i s t => by
  rcases le_or_gt 1 s with hs | hs
  · rw [f.final_eq i s t hs]
    exact h₁ _ _
  · have := h i (s / 4) t
    simp only [SphereIsotopy.trans, if_pos (show s / 4 ≤ 1 / 2 by linarith),
      if_pos (show 2 * (s / 4) ≤ 1 / 2 by linarith), show 2 * (2 * (s / 4)) = s by ring] at this
    exact this

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}

/-- All loops of the pole off a link in general position are forgotten where the swings agree. -/
theorem SwingsAgree.isForgotten_of_isGeneric (hF : IsMovieFunctor hsq cls) (hS : SwingsAgree cls)
    {A : Link} (hA : A.IsGeneric) {p : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hp : (SphereIsotopy.refl A.toSphereLink).IsPolePath p) : IsForgotten cls A p :=
  isForgotten_of_lineLoops hF hA (fun q hq => isForgotten_lineLoop_of_meridians hF hA
    (fun _ _ _ _ h => hS.isForgotten_meridianLoop hF h) q hq) hp

/-- All loops of the pole off a link are forgotten where the swings agree. -/
theorem SwingsAgree.isForgotten (hF : IsMovieFunctor hsq cls) (hS : SwingsAgree cls) {A : Link}
    {p : ℝ → EuclideanSpace ℝ (Fin 4)} (hp : (SphereIsotopy.refl A.toSphereLink).IsPolePath p) :
    IsForgotten cls A p := by
  obtain ⟨δ, hδ, -, hne⟩ := (Link.isLoopOff_of_isPolePath hp).exists_margin
  -- small shears move the link little
  have hK : IsCompact (⋃ i, range (A.curve i)) := isCompact_iUnion fun i =>
    (A.periodic i).compact_of_continuous one_ne_zero (A.smooth i).continuous
  have hf : Continuous fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      ‖(toSphereThree (shearBy z.1 z.2)).1 - (toSphereThree z.2).1‖ := by
    have hs : Continuous fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => shearBy z.1 z.2 := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      fin_cases j <;> simp <;> fun_prop
    exact ((contDiff_coe_toSphereThree.continuous.comp hs).sub
      (contDiff_coe_toSphereThree.continuous.comp continuous_snd)).norm
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ × ℝ))
      (P := fun v x => ‖(toSphereThree (shearBy v x)).1 - (toSphereThree x).1‖ < δ)
      fun x _ => (hf.continuousAt (x := ((0 : ℝ × ℝ), x))).eventually
        (Iio_mem_nhds (by simpa [shearBy_zero] using hδ)))
  obtain ⟨v, hv₁, hv₂, hgen, -⟩ := exists_small_shear A A hε
  let g := SphereIsotopy.ofAmbient A (shearIsotopy v)
  have hoff : ∀ i τ s t, g.curve i τ t ≠ p s := fun i τ s t e => by
    have hle : ∀ r : ℝ, |r| < ε → |smoothTransition τ * r| < ε := fun r hr => by
      rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg τ)]
      exact (mul_le_of_le_one_left (abs_nonneg r) (smoothTransition.le_one τ)).trans_lt hr
    have := hsmall (y := smoothTransition τ • v) (by
      rw [dist_zero_right, Prod.norm_def, Prod.smul_fst, Prod.smul_snd, Real.norm_eq_abs,
        Real.norm_eq_abs, smul_eq_mul, smul_eq_mul, max_lt_iff]
      exact ⟨hle _ hv₁, hle _ hv₂⟩) (A.curve i t) (mem_iUnion.2 ⟨i, t, rfl⟩)
    rw [show (toSphereThree (shearBy (smoothTransition τ • v) (A.curve i t))).1 = p s from e,
      norm_sub_rev] at this
    exact (hne i s t).not_gt this
  have hp' : (SphereIsotopy.refl (A.move (shearIsotopy v)).toSphereLink).IsPolePath p :=
    ⟨hp.toIsRestingPath, fun i s t e => hoff i 1 s t (by
      rw [g.final_eq i 1 t le_rfl]
      exact e)⟩
  exact (isForgotten_iff_of_isotopy (avoidsPole_ofAmbient A _) hp.toIsRestingPath hoff).1
    (hS.isForgotten_of_isGeneric hF ((move_shearIsotopy A v).symm ▸ hgen) hp')

/-- The classes forget the loops of rotations where they agree on swings. -/
theorem SwingsAgree.forgetsRotationLoops (hF : IsMovieFunctor hsq cls) (hS : SwingsAgree cls) :
    ForgetsRotationLoops cls := fun X A a p hp h => by
  have ha : a.AvoidsPole := h.of_trans_trans A.avoidsPole_toSphereLink
  exact (isTrivialNear_iff_isTrivialLoop ha hp).1 (hS.isForgotten hF hp X a ha) hp h

end ClarkMorrisonWalker

end Canon

end
