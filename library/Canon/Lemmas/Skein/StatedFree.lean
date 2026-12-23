/-
The stated skein module of a manifold whose dimension is not two has no relations; the linear
form reading the order of heights of its ends; an arc in a manifold of dimension three.
-/
import Canon.Skein.Stated
import Canon.Lemmas.Skein.TangleEndOrder

/-!
# Stated skein modules without relations

The relations of the stated skein module of `S` are given by oriented coordinate balls of the
thickening `S × ℝ` and by half-disc charts of `S`.  When the dimension of `S` is not two there are
none, so the stated skein module of `S` is the free module on the isotopy classes of stated
tangles.  If moreover the boundary of `S` is connected, the order of heights of the ends of a
stated tangle is invariant under isotopy, and a linear form on the stated skein module reads it
off.  This form tells the two orders of stacking apart; it is used to test which factor of a
product lies above the other.

The manifold of dimension three used for this is the thickened half-plane
`EuclideanHalfSpace 2 × ℝ` itself, whose boundary is a plane.

## Main definitions and results

* `Skein.not_isOrientedBall_of_finrank_ne`, `Skein.not_isOrientedHalfDisc_of_finrank_ne`: no
  oriented coordinate ball of `S × ℝ` and no half-disc chart of `S` when the dimension of `S` is
  not two.
* `Skein.statedSkeinSubmodule_eq_bot`: the submodule of relations is then zero.
* `Skein.StatedSkein.endAboveFunctional`, `Skein.StatedSkein.endAboveFunctional_mk`: the linear
  form that is `1` on the classes of the stated tangles with an end in the state `+` above all
  ends in the state `-`, and `0` on the other classes.
* `Skein.thickArc ε`: a stated tangle with one arc in the thickening of
  `EuclideanHalfSpace 2 × ℝ`, both of whose ends have the label `ε`.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Skein

section Dimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- If the dimension of `S` is not two, the thickening `S × ℝ` has no oriented coordinate ball:
its dimension is not three. -/
theorem not_isOrientedBall_of_finrank_ne (h : finrank ℝ E ≠ 2)
    (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) : ¬IsOrientedBall (thickenedOrientation o) φ := by
  rintro ⟨-, hφ, -⟩
  obtain ⟨A, -, -⟩ := hφ 0
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ (E × ℝ) := A.finrank_eq
  rw [finrank_euclideanSpace_fin, finrank_prod, finrank_self] at h1
  omega

omit [FiniteDimensional ℝ E] in
/-- If the dimension of `S` is not two, `S` has no half-disc chart. -/
theorem not_isOrientedHalfDisc_of_finrank_ne (h : finrank ℝ E ≠ 2)
    (ψ : EuclideanHalfSpace 2 → S) : ¬IsOrientedHalfDisc o ψ := by
  rintro ⟨-, hψ, -⟩
  obtain ⟨A, -, -⟩ := hψ 0
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ E := A.finrank_eq
  rw [finrank_euclideanSpace_fin] at h1
  exact h h1.symm

/-- If the dimension of `S` is not two, there is no skein triple and no trivial loop. -/
theorem tangleSkeinRelators_eq_empty (h : finrank ℝ E ≠ 2) (X : Set S) (L : Type*) (R : Type*)
    [CommRing R] (A : Rˣ) : tangleSkeinRelators o X L R A = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro x (⟨Tp, T0, Ti, ⟨φ, hφ, -⟩, -⟩ | ⟨T, T', ⟨φ, hφ, -⟩, -⟩)
  · exact not_isOrientedBall_of_finrank_ne o h φ hφ
  · exact not_isOrientedBall_of_finrank_ne o h φ hφ

/-- If the dimension of `S` is not two, the stated skein module of `S` has no relations. -/
theorem statedSkeinSubmodule_eq_bot (h : finrank ℝ E ≠ 2) (R : Type*) [CommRing R] (r : Rˣ) :
    statedSkeinSubmodule o R r = ⊥ := by
  rw [statedSkeinSubmodule, Submodule.span_eq_bot]
  rintro x (((hx | ⟨T, T', ⟨ψ, f, hψ, -⟩, -⟩) |
    ⟨T, T', (⟨ψ, f, hψ, -⟩ | ⟨ψ, f, hψ, -⟩), -⟩) | ⟨T₁, T₂, T₃, ⟨ψ, f, hψ, -⟩, -⟩)
  · rw [tangleSkeinRelators_eq_empty o h] at hx
    exact absurd hx (notMem_empty x)
  all_goals exact absurd hψ (not_isOrientedHalfDisc_of_finrank_ne o h ψ)

open Classical in
/-- For a manifold `S` whose dimension is not two and whose boundary is connected: the linear
form on the stated skein module of `S` that sends the class of a stated tangle to `1` if some end
in the state `+` lies above all ends in the state `-`, and to `0` otherwise. -/
def StatedSkein.endAboveFunctional (h : finrank ℝ E ≠ 2) (hX : IsPreconnected (I.boundary S))
    (R : Type*) [CommRing R] (r : Rˣ) : StatedSkein o R r →ₗ[R] R :=
  (statedSkeinSubmodule o R r).liftQ
    (Finsupp.linearCombination R
      (StatedTangle.endAboveWeight hX (show (1 : ℤˣ) ≠ -1 by decide) R))
    (by rw [statedSkeinSubmodule_eq_bot o h]; exact bot_le)

open Classical in
/-- The value of the linear form `Skein.StatedSkein.endAboveFunctional` on the class of a stated
tangle. -/
theorem StatedSkein.endAboveFunctional_mk (h : finrank ℝ E ≠ 2)
    (hX : IsPreconnected (I.boundary S)) (R : Type*) [CommRing R] (r : Rˣ)
    (T : StatedTangle I (I.boundary S) ℤˣ) :
    StatedSkein.endAboveFunctional o h hX R r (StatedSkein.mk o R r T) =
      if T.HasEndAbove 1 (-1) then 1 else 0 := by
  have h1 : Finsupp.linearCombination R
      (StatedTangle.endAboveWeight hX (show (1 : ℤˣ) ≠ -1 by decide) R)
      (Finsupp.single (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) 1) = _ :=
    Finsupp.linearCombination_single R 1 _
  exact h1.trans (one_smul _ _)

end Dimension

/-! ### An arc in the thickening of a manifold of dimension three -/

section ThickHalfPlane

/-- The dimension of the thickened half-plane is three, not two. -/
theorem finrank_thickHalfPlane_ne : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) ≠ 2 := by
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_self]
  norm_num

/-- The boundary of the thickened half-plane consists of the points over the boundary line. -/
theorem boundary_thickHalfPlane :
    ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) =
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ×ˢ univ :=
  ModelWithCorners.boundary_of_boundaryless_right

/-- The boundary of the thickened half-plane is connected. -/
theorem isPreconnected_boundary_thickHalfPlane :
    IsPreconnected (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)) := by
  rw [boundary_thickHalfPlane]
  exact isPreconnected_boundary_halfPlane.prod isPreconnected_univ

/-- The path `t ↦ ((t (1 - t), t), 0)` of the thickened half-plane: it leaves the boundary at
`t = 0`, runs through the interior and returns to the boundary at `t = 1`. -/
def thickPath (t : ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (arch id t, 0)

/-- The vertical band over the path `Skein.thickPath`, with heights going from `0` to `3` and
half-width `1 / 2`, is a boundary tangle of the thickening of the thickened half-plane. -/
theorem isTangleParam_thickPath :
    IsTangleParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand thickPath (fun t => 3 * t) (1 / 2)) := by
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      (thickPath t ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) ↔
        t = 0 ∨ t = 1) := by
    intro t ht
    rw [boundary_thickHalfPlane, ← arch_mem_boundary_iff id ht]
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  refine isTangleParam_verticalArc _ ?_ ?_ (by fun_prop) (by norm_num) ?_ hbd
    ((hbd 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    ((hbd 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)) (fun _ => by norm_num)
  · exact (contMDiffOn_arch contDiff_id).prodMk contMDiffOn_const
  · intro t ht
    have hsm : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ thickPath (Icc 0 1) :=
      (contMDiffOn_arch contDiff_id).prodMk contMDiffOn_const
    have hπ : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        (fun p : EuclideanHalfSpace 2 × ℝ => p.1.val 1) (thickPath t) :=
      (Manifold.mdifferentiableAt_halfSpace_coord (1 : Fin 2) _).comp _ mdifferentiableAt_fst
    refine Manifold.mfderivWithin_ne_zero_of_comp (c := 1) hπ
      (hsm.mdifferentiableOn (by simp) t ht) (uniqueDiffOn_Icc zero_lt_one t ht) ?_ one_ne_zero
    exact (hasDerivWithinAt_id t _).congr (fun s _ => rfl) rfl
  · intro t _ t' _ e
    exact injective_arch_id (congrArg Prod.fst e)

/-- The stated tangle with one arc in the thickening of the thickened half-plane, both of whose
ends have the label `ε`: the vertical band of half-width `1 / 2` over the path
`t ↦ ((t (1 - t), t), 0)`, with heights going from `0` to `3`. -/
def thickArc {L : Type*} (ε : L) :
    StatedTangle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)) L :=
  arcTangle isTangleParam_thickPath ε ε

/-- The arc `Skein.thickArc ε` has an end with the label `ε`. -/
theorem thickArc_ends_nonempty {L : Type*} (ε : L) : ((thickArc ε).1.2 ε).Nonempty :=
  arcTangle_snd_nonempty _ ε

/-- The arc `Skein.thickArc ε` has no end with another label. -/
theorem thickArc_ends_eq_empty {L : Type*} {ε l : L} (h : ε ≠ l) : (thickArc ε).1.2 l = ∅ :=
  arcTangle_snd_eq_empty _ h

/-- The points of the arc `Skein.thickArc ε`. -/
theorem thickArc_bands {L : Type*} (ε : L) :
    (thickArc ε).1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
      p.1.1.val 0 = t * (1 - t) ∧ p.1.1.val 1 = t ∧ p.1.2 = 0 ∧ p.2 = 3 * t + 1 / 2 * s} := by
  refine (arcTangle_bands _ ε ε).trans ?_
  ext p
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    refine ⟨t, ht, s, hs, ?_, rfl, rfl, rfl⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    simp [thickPath, arch_val_zero, max_eq_left h0]
  · rintro ⟨t, ht, s, hs, h0, h1, h2, h3⟩
    refine ⟨(t, s), ⟨ht, hs⟩, ?_⟩
    have ht0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    refine Prod.ext (Prod.ext (Subtype.ext ?_) h2.symm) h3.symm
    ext i
    fin_cases i
    · simpa [thickPath, arch_val_zero, max_eq_left ht0] using h0.symm
    · simpa [thickPath, arch_val_one] using h1.symm

end ThickHalfPlane

end Skein
