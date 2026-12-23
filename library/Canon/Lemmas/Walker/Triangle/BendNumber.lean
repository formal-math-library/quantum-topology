/-
The numbers of irreducible meetings at the two ends of the sweep between two slopes.
-/
import Canon.Lemmas.Walker.Assembly.Induction
import Canon.Lemmas.Walker.Triangle.StandardLine
import Canon.Lemmas.Walker.Triangle.SweepNumber

/-!
# The numbers of irreducible meetings at the ends of a sweep

A pair of families of words is given, and the second handlebody is bent on one handle.

## Main results

* `ComparisonTheorems.Walker.compactIntersectionNumber_bend_eq`: how the number of irreducible meetings
  changes along the sweep.
-/

open Casson.IsCassonOrientation Function Set SU2Rep
open Matrix (specialUnitaryGroup)
open scoped Real Manifold

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {s : Fin g → ℤ × ℤ} {j : Fin g} {δ e : ℝ}

/-- The determinant of the exponent sums of the words of a first handlebody, and of a second one of
given slopes, for standard slopes on all handles but one. -/
theorem WordPair.det_pairMatrix_sideMatrix (U : WordPair g) (hs : ∀ i, s i = (1, 0)) {σ : ℤ × ℤ}
    (hσ : ∀ i, IsCoprime (update s j σ i).1 (update s j σ i).2) :
    (-1) ^ g * (Sweep.pairMatrix (Matrix.of fun n l =>
      (exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroup.lift U.u
        (standardTuple (evenTerms FreeGroup.of) (oddTerms FreeGroup.of) n)) l : ℝ))
      (Sweep.sideMatrix j σ.1 (-σ.2))).det = (U.withSlopes _ hσ).det := by
  have hs' : ∀ i ≠ j, update s j σ i = (1, 0) := fun i hi => by simp [hi, hs]
  have h3 : ∀ k, FreeGroup.lift (slopeWord (update s j σ)) (evenTerms FreeGroup.of k) =
      FreeGroup.of k ^ (update s j σ k).1 := fun k => by
    rw [← evenTerms_slopeWord]
    exact FreeGroup.lift_apply_of
  have h4 : ∀ k, FreeGroup.lift (slopeWord (update s j σ)) (oddTerms FreeGroup.of k) =
      FreeGroup.of k ^ (-(update s j σ k).2) := fun k => by
    rw [← oddTerms_slopeWord]
    exact FreeGroup.lift_apply_of
  have h5 : ∀ (k : Fin g) (n : ℤ), exponentSum (FreeGroupBasis.ofFreeGroup (Fin g))
      (FreeGroup.of k ^ n) = Pi.single k n := fun k n => by
    obtain ⟨q, hq⟩ := Casson.exponentSum_hom (FreeGroupBasis.ofFreeGroup (Fin g))
    rw [← hq, map_zpow, toAdd_zpow, hq, ← FreeGroupBasis.ofFreeGroup_apply, Casson.exponentSum_self,
      ← Pi.single_smul, zsmul_one]
    rfl
  have h2 := Sweep.exponentSum_eq_sideMatrix (i := j) (a := evenTerms FreeGroup.of)
    (b := oddTerms FreeGroup.of) (m := σ.1) (n := -σ.2) (FreeGroupBasis.ofFreeGroup (Fin g))
    (j := FreeGroup.lift (slopeWord (update s j σ))) (fun k hk => by rw [h3]; simp [hs' k hk])
    (fun k hk => by rw [h4]; simp [hs' k hk])
    (by rw [h3, h5, update_self]) (by rw [h4, h5, update_self])
  have h1 := Sweep.det_pairMatrix_exponentSum FreeGroup.of (FreeGroupBasis.ofFreeGroup (Fin g))
    (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroup.lift U.u)
    (FreeGroup.lift (slopeWord (update s j σ)))
  rw [h2, Int.cast_neg] at h1
  exact h1

/-- **The numbers of irreducible meetings at the two ends of the sweep** differ by half of the sum
of the changes of the indices at the common characters. -/
theorem compactIntersectionNumber_bend_eq (U : WordPair g) (hs : ∀ i, s i = (1, 0))
    (ha : ∀ i, IsCoprime (update s j (1, 0) i).1 (update s j (1, 0) i).2)
    (hb : ∀ i, IsCoprime (update s j (0, 1) i).1 (update s j (0, 1) i).2)
    (pa : 0 < (U.withSlopes _ ha).det) (pb : 0 < (U.withSlopes _ hb).det)
    {m : ℕ} {T : Fin m → HandleCurve (SurfaceGroup g) g}
    (hT : ∀ i, (T i).IsPositive
      (fun i => PresentedGroup.mk {boundaryWord g} (evenTerms FreeGroup.of i))
      fun i => PresentedGroup.mk {boundaryWord g} (oddTerms FreeGroup.of i)) (hTd : IsDetecting T)
    (he : |e| = 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    -- the slide (from `exists_slide_standard`)
    {η Θ : (FreeGroup (Fin (2 * g)) →* Circle) → C(ℝ, ℝ)}
    (hη : ∀ χ ∈ slopeCharacters U.u (update s j (1, 1)), ∀ t, η χ t ∈ Icc (-(1 / 2)) (1 / 2) ∧
        Sweep.bendAngle δ e t (2 * π * η χ t) / (2 * π) =
          turn (χ (evenTerms FreeGroup.of j)) + Θ χ t * slopeDet U.u (update s j (0, 1)) ∧
        -(Sweep.bendAngle δ (-e) t (2 * π * η χ t) / (2 * π)) =
          -turn (χ (evenTerms FreeGroup.of j)) + Θ χ t * slopeDet U.u (update s j (1, 0)))
    (hΘ : ∀ t, BijOn (fun χ => χ * character (Θ χ t • handleLine U.u s j))
        (slopeCharacters U.u (update s j (1, 1)))
        {χ | abelianRep χ ∈ movedRestrictions (PresentedGroup.mk {boundaryWord g})
            (wordHom U.u U.hu) id ∧
          abelianRep χ ∈ (fun ρ => ρ.comp (PresentedGroup.mk {boundaryWord g})) ''
            range fun σ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ =>
              Sweep.sideRep (isStandardGenerators_surfaceGroup g) j (Sweep.bendBy δ e t)
                (fun A => (Sweep.bendBy δ (-e) t A)⁻¹) (σ ∘ FreeGroup.of)})
    (hΘ' : ∀ χ ∈ slopeCharacters U.u (update s j (1, 1)), Θ χ 0 = 0 ∧
        ((∀ t γ, ((χ * character (Θ χ t • handleLine U.u s j)) γ : ℂ) ^ 2 = 1) ∨
          ∀ t, ∃ γ, ((χ * character (Θ χ t • handleLine U.u s j)) γ : ℂ) ^ 2 ≠ 1))
    -- the logarithms and the arguments of the normal vectors of the first side
    {v : (FreeGroup (Fin (2 * g)) →* Circle) → Additive (FreeGroup (Fin (2 * g))) →+ ℝ}
    (hv : ∀ χ ∈ slopeCharacters U.u (update s j (1, 1)), character (v χ) = χ ∧
      (∀ i ≠ j, v χ (.ofMul (oddTerms FreeGroup.of i)) = 0) ∧
      v χ (.ofMul (evenTerms FreeGroup.of j)) = turn (χ (evenTerms FreeGroup.of j)) ∧
      v χ (.ofMul (oddTerms FreeGroup.of j)) = -turn (χ (evenTerms FreeGroup.of j)))
    {A : (FreeGroup (Fin (2 * g)) →* Circle) → ℝ × (Fin m → ℝ) → ℝ}
    (hA : ∀ χ ∈ slopeCharacters U.u (update s j (1, 1)),
      IsArgument (evenTerms FreeGroup.of) (oddTerms FreeGroup.of)
        (fun q : ℝ × (Fin m → ℝ) => v χ + q.1 • handleLine U.u s j)
        (fun q => normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
          (wordHom U.u U.hu) (twistProd T q.2)) (character (v χ + q.1 • handleLine U.u s j))) (A χ))
    -- the positions at the two ends of the sweep
    {t₀ t₁ : Fin m → ℝ}
    (h₀ : ∀ χ : SurfaceGroup g →* Circle, abelianRep χ ∈ range (fun σ : FreeGroup (Fin g) →*
        specialUnitaryGroup (Fin 2) ℂ => σ.comp (wordHom U.u U.hu)) →
      abelianRep χ ∈ range (fun σ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ =>
        Sweep.sideRep (isStandardGenerators_surfaceGroup g) j (Sweep.bendBy δ e 0)
          (fun A => (Sweep.bendBy δ (-e) 0 A)⁻¹) (σ ∘ FreeGroup.of)) →
      MeetCleanly (twistProd T t₀ '' range fun σ : FreeGroup (Fin g) →*
        specialUnitaryGroup (Fin 2) ℂ => σ.comp (wordHom U.u U.hu))
        (range fun σ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ =>
          Sweep.sideRep (isStandardGenerators_surfaceGroup g) j (Sweep.bendBy δ e 0)
            (fun A => (Sweep.bendBy δ (-e) 0 A)⁻¹) (σ ∘ FreeGroup.of)) χ)
    (h₁ : ∀ χ : SurfaceGroup g →* Circle, abelianRep χ ∈ range (fun σ : FreeGroup (Fin g) →*
        specialUnitaryGroup (Fin 2) ℂ => σ.comp (wordHom U.u U.hu)) →
      abelianRep χ ∈ range (fun σ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ =>
        Sweep.sideRep (isStandardGenerators_surfaceGroup g) j (Sweep.bendBy δ e 1)
          (fun A => (Sweep.bendBy δ (-e) 1 A)⁻¹) (σ ∘ FreeGroup.of)) →
      MeetCleanly (twistProd T t₁ '' range fun σ : FreeGroup (Fin g) →*
        specialUnitaryGroup (Fin 2) ℂ => σ.comp (wordHom U.u U.hu))
        (range fun σ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ =>
          Sweep.sideRep (isStandardGenerators_surfaceGroup g) j (Sweep.bendBy δ e 1)
            (fun A => (Sweep.bendBy δ (-e) 1 A)⁻¹) (σ ∘ FreeGroup.of)) χ)
    -- the maps of irreducible classes
    {o₁ o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus (FreeGroup (Fin g)))}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus (SurfaceGroup g))}
    (ho₁ : IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin g)) (fun i : Fin 0 => i.elim0)
      (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin g)) (fun i : Fin 0 => i.elim0)
      (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation
      (fun i => PresentedGroup.mk {boundaryWord g} (evenTerms FreeGroup.of i))
      (fun i => PresentedGroup.mk {boundaryWord g} (oddTerms FreeGroup.of i)) oS)
    {R R' S S' : irreducibleLocus (FreeGroup (Fin g)) → irreducibleLocus (SurfaceGroup g)}
    (hR : IsMovedRestriction (wordHom U.u U.hu) (twistProd T t₀) R)
    (hR' : IsMovedRestriction (wordHom U.u U.hu) (twistProd T t₁) R')
    (hS : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus (FreeGroup (Fin g))),
      (S ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (Sweep.sideRep (isStandardGenerators_surfaceGroup g) j
        (Sweep.bendBy δ e 0) (fun A => (Sweep.bendBy δ (-e) 0 A)⁻¹) (τ ∘ FreeGroup.of)))
    (hS' : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus (FreeGroup (Fin g))),
      (S' ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (Sweep.sideRep
        (isStandardGenerators_surfaceGroup g) j (Sweep.bendBy δ e 1)
        (fun A => (Sweep.bendBy δ (-e) 1 A)⁻¹) (τ ∘ FreeGroup.of))) :
    (compactIntersectionNumber o₁ o₂ oS R' S' : ℝ) = compactIntersectionNumber o₁ o₂ oS R S +
      (∑ᶠ χ ∈ slopeCharacters U.u (update s j (1, 1)),
        (lineIndex (evenTerms FreeGroup.of) (oddTerms FreeGroup.of) j
            (v χ + Θ χ 1 • handleLine U.u s j)
            (normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
              (wordHom U.u U.hu) (twistProd T t₁))
                (character (v χ + Θ χ 1 • handleLine U.u s j))) (A χ (Θ χ 1, t₁))
            (Sweep.bendCoefficient δ e 1 (Gauge.torusSU2 (Circle.exp (2 * π * η χ 1))))
            (-Sweep.bendCoefficient δ (-e) 1 (Gauge.torusSU2 (Circle.exp (2 * π * η χ 1)))) -
          lineIndex (evenTerms FreeGroup.of) (oddTerms FreeGroup.of) j (v χ)
            (normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g})
              (wordHom U.u U.hu) (twistProd T t₀)) χ) (A χ (0, t₀)) 1 (-1))) / 2 := by
  have hp := PresentedGroup.mk_surjective {boundaryWord g}
  have hab := isStandardGenerators_surfaceGroup g
  have hu : Surjective (wordHom U.u U.hu) := fun y =>
    let ⟨x, hx⟩ := U.su y
    ⟨PresentedGroup.mk _ x, hx⟩
  obtain ⟨B, hBa, hBb⟩ : ∃ B : FreeGroupBasis (Fin g ⊕ Fin g) (FreeGroup (Fin (2 * g))),
      evenTerms FreeGroup.of = (fun i => B (Sum.inl i)) ∧
        oddTerms FreeGroup.of = fun i => B (Sum.inr i) :=
    exists_basis_evenTerms_oddTerms (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
  have hfin : (slopeCharacters U.u (update s j (1, 1))).Finite := by
    obtain ⟨ε, hε⟩ := U.exists_det_withSlopes
    have h1 : slopeDet U.u (update s j (1, 1)) =
        slopeDet U.u (update s j (1, 0)) + slopeDet U.u (update s j (0, 1)) := by
      have h := det_slopeMatrix_update (α := classMatrix (evenTerms U.u))
        (β := classMatrix (oddTerms U.u)) (s := s) j 1 1 (1, 0) (0, 1)
      rwa [one_smul, one_smul, one_mul, one_mul] at h
    have h2 : slopeDet U.u (update s j (1, 1)) ≠ 0 := fun h0 => by
      have h3 := add_pos pa pb
      rw [hε, hε, ← mul_add] at h3
      exact h3.ne' (mul_eq_zero_of_right _ (h1.symm.trans h0))
    exact Nat.finite_of_card_ne_zero (by
      rw [natCard_slopeCharacters U.su h2]
      exact Int.natAbs_ne_zero.2 h2)
  have := hfin.fintype
  have h1 := U.det_pairMatrix_sideMatrix hs ha
  have h2 := U.det_pairMatrix_sideMatrix hs hb
  simp only [Int.cast_one, Int.cast_zero, neg_zero] at h1 h2
  have key := compactIntersectionNumber_sub_sum_lineIndex_eq hBa hBb hp hab hu
    (FreeGroupBasis.ofFreeGroup (Fin g)) hT hTd (FreeGroupBasis.ofFreeGroup (Fin g)) (k := j) hδ hδ'
    he (fun n l => by
      obtain ⟨i, r⟩ := n
      fin_cases r <;> rfl) ((Int.cast_pos.2 pa).trans_eq h1.symm)
    ((Int.cast_pos.2 pb).trans_eq h2.symm) ho₁ ho₂ hoS
    (κ := slopeCharacters U.u (update s j (1, 1))) (v := fun χ => v χ.1)
    (y := integralClass (MonoidHom.id _) ((slopeMatrix (classMatrix (evenTerms U.u))
        (classMatrix (oddTerms U.u)) s).adjugate j)) (ℓ := handleLine U.u s j) rfl
    (θ := fun χ => η χ.1) (τ := fun χ => Θ χ.1) (fun χ => (hv χ.1 χ.2).2.1)
    (handleLine_standard hs).2.2 (fun χ t => (hη χ.1 χ.2 t).1)
    (fun χ t => by
      obtain ⟨-, h3, -⟩ := hη χ.1 χ.2 t
      obtain ⟨-, -, h4, -⟩ := hv χ.1 χ.2
      simp only [h3, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul,
        (handleLine_standard hs).1]
      rw [h4])
    (fun χ t => by
      obtain ⟨-, -, h3⟩ := hη χ.1 χ.2 t
      obtain ⟨-, -, -, h4⟩ := hv χ.1 χ.2
      simp only [h3, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul,
        (handleLine_standard hs).2.1]
      rw [h4])
    (fun t => by
      refine ((hΘ t).comp (t := slopeCharacters U.u (update s j (1, 1))) (s := univ)
        (f := Subtype.val) ⟨fun χ _ => χ.2, Subtype.val_injective.injOn,
          fun χ hχ => ⟨⟨χ, hχ⟩, trivial, rfl⟩⟩).congr fun χ _ => ?_
      change χ.1 * character (Θ χ.1 t • handleLine U.u s j) = _
      rw [character_add, (hv χ.1 χ.2).1])
    (fun χ => by
      simpa only [character_add, (hv χ.1 χ.2).1] using (hΘ' χ.1 χ.2).2)
    (A := fun χ => A χ.1) (fun χ => hA χ.1 χ.2) h₀ h₁ hR hR' hS hS'
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib]
  have h3 : ∀ χ : slopeCharacters U.u (update s j (1, 1)), Θ χ 0 = 0 := fun χ => (hΘ' χ.1 χ.2).1
  have h4 : ∀ χ : slopeCharacters U.u (update s j (1, 1)), character (v χ) = χ := fun χ =>
    (hv χ.1 χ.2).1
  simp only [h3, h4, zero_smul, add_zero, Sweep.bendCoefficient_zero] at key
  linear_combination -key

end ComparisonTheorems.Walker
