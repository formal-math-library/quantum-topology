/-
The value of the class of the origin of the plane on positive triangles.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Primitive.PlaneWinding
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Hyperplane

/-!
# The class of the origin on positive triangles

The class of the origin of `ℂ` has the value one on every positive triangle round the origin.  A
square with centre near the origin has the same value as the square with centre at the origin, and
only one of its two triangles contains the origin.

## Main results

* `OpenCochains.linearCombination_triangleChain_eq_one`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set StableMappingClass.Moduli
open FloerTheory.NegativeDefinite

noncomputable section

namespace OpenCochains

/-- The square moved by a part of `(- 1 + i) / 2`. -/
def moveSquare : C(unitInterval × (ℝ × ℝ), ℂ) :=
  ⟨fun p => squareMap p.2 + ((p.1 : ℝ) : ℂ) * ((-1 + Complex.I) / 2), by fun_prop⟩

/-- The real part of the moved square. -/
theorem re_moveSquare (t : unitInterval) (p : ℝ × ℝ) : (moveSquare (t, p)).re = p.1 - t / 2 := by
  simp [moveSquare, squareMap]
  ring

/-- The imaginary part of the moved square. -/
theorem im_moveSquare (t : unitInterval) (p : ℝ × ℝ) : (moveSquare (t, p)).im = p.2 + t / 2 := by
  simp [moveSquare, squareMap]
  ring

/-- The lines of the sides of the square. -/
def squareSides : Set (ℝ × ℝ) :=
  {p | |p.1| = 1 ∨ |p.2| = 1}

/-- The boundary of the square lies in the lines of the sides. -/
theorem singularChainBoundary_squareChain_id_mem_squareSides :
    singularChainBoundary (ℝ × ℝ) (1 + 1) (squareChain (ContinuousMap.id (ℝ × ℝ))) ∈
      singularChainsIn (ℝ × ℝ) squareSides 1 := by
  have h : ∀ P Q : ℝ × ℝ, (∀ t : ℝ, (1 - t) • P + t • Q ∈ squareSides) →
      Finsupp.single (SingularSimplex.seg (ContinuousMap.id (ℝ × ℝ)) P Q) (1 : ℤ) ∈
        singularChainsIn (ℝ × ℝ) squareSides 1 :=
    fun P Q h => single_seg_mem_singularChainsIn _ h
  have h1 := h (1, -1) (1, 1) fun t => Or.inl (by simp)
  have h2 := h (-1, -1) (-1, 1) fun t => Or.inl (by simp [show t - 1 + -t = -1 by ring])
  have h3 := h (-1, -1) (1, -1) fun t => Or.inr (by simp [show t - 1 + -t = -1 by ring])
  have h4 := h (-1, 1) (1, 1) fun t => Or.inr (by simp)
  rw [squareChain, map_sub, singularChainBoundary_single_tri, singularChainBoundary_single_tri]
  convert sub_mem (add_mem h1 h3) (add_mem h2 h4) using 1
  abel

/-- The value on a triangle of the moved square. -/
theorem apply_eq_one_of_moved {ε : relativeCocycles ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2}
    (hε : (Submodule.Quotient.mk ε : relativeCohomology ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2) = complexClass ℂ) :
    ε.1 (SingularSimplex.tri (homotopySlice moveSquare 1) (-1, -1) (1, -1) (1, 1)) = 1 := by
  have hrel : IsRelCocycleOn ({0} : Set ℂ) univ ε.1 :=
    ⟨(mem_relativeCochains_iff_isVanishingOn.1 ε.2.1).mono fun x hx h => hx.2 h, by
      rw [show singularCoboundary ℂ ℂ ℂ 2 ε.1 = 0 from ε.2.2]
      exact isVanishingOn_zero _ _⟩
  have h := hrel.value_eq_of_homotopy moveSquare (fun _ => mem_univ _) (A := squareSides)
    (fun p hp t h0 => ?_) singularChainBoundary_squareChain_id_mem_squareSides
  · have hpush : ∀ f : C(ℝ × ℝ, ℂ), Finsupp.linearCombination ℤ ε.1
        (singularChainPush 2 f (squareChain (ContinuousMap.id (ℝ × ℝ)))) =
          Finsupp.linearCombination ℤ ε.1 (squareChain f) := fun f => by
      rw [← linearCombination_singularCochainMap_eq (R := ℂ)]
      exact linearCombination_singularCochainMap_squareChain ℂ f _ ε.1
    have h0 : homotopySlice moveSquare 0 = squareMap :=
      ContinuousMap.ext fun p => by simp [homotopySlice, moveSquare]
    have h2 : ε.1 (SingularSimplex.tri (homotopySlice moveSquare 1) (-1, -1) (-1, 1) (1, 1)) = 0 :=
      mem_relativeCochains_iff_forall.1 ε.2.1 _ fun s hs => by
        rw [SingularSimplex.tri, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap] at hs
        have hs' : moveSquare (1, SingularSimplex.affine ![(-1, -1), (-1, 1), (1, 1)] s) = 0 := hs
        have hre := congrArg Complex.re hs'
        have him := congrArg Complex.im hs'
        rw [re_moveSquare] at hre
        rw [im_moveSquare] at him
        simp [SingularSimplex.affine_apply, Fin.sum_univ_three] at hre him
        have h1 : 0 ≤ s 1 := s.2.1 1
        linarith
    rw [hpush, hpush, h0, linearCombination_squareChain_eq_one ε hε, linearCombination_squareChain,
      h2, sub_zero] at h
    exact h
  · have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    rw [re_moveSquare] at hre
    rw [im_moveSquare] at him
    have ht0 := t.2.1
    have ht1 := t.2.2
    simp only [Complex.zero_re, Complex.zero_im] at hre him
    rcases hp with hp | hp
    · rw [show p.1 = t / 2 by linarith, abs_of_nonneg (by linarith)] at hp
      linarith
    · rw [show p.2 = -(t / 2) by linarith, abs_neg, abs_of_nonneg (by linarith)] at hp
      linarith

/-- **The class of the origin has the value one on positive triangles.** -/
theorem linearCombination_triangleChain_eq_one {ε : relativeCocycles ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2}
    (hε : (Submodule.Quotient.mk ε : relativeCohomology ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2) = complexClass ℂ)
    {a : Fin 3 → ℂ} (ha : IsPositiveTriangle a) :
    Finsupp.linearCombination ℤ ε.1 (triangleChain a) = 1 := by
  let b : Fin 3 → ℂ := ![⟨-3 / 2, -1 / 2⟩, ⟨1 / 2, -1 / 2⟩, ⟨1 / 2, 3 / 2⟩]
  have hb : IsPositiveTriangle b := by
    refine ⟨⟨![1 / 4, 1 / 2, 1 / 4], fun i => ?_, ?_, ?_⟩, ?_⟩
    · fin_cases i <;> simp
    · simp [Fin.sum_univ_three]
      norm_num
    · apply Complex.ext <;> simp [Fin.sum_univ_three, b] <;> norm_num
    · simp [b]
      norm_num
  rw [((isOrientationCycleAt_triangleChain ha).homologousRel
    (isOrientationCycleAt_triangleChain hb)).linearCombination_eq (R := ℂ)
      (mem_relativeCochains_iff_isVanishingOn.1 ε.2.1) ε.2.2, triangleChain,
    Finsupp.linearCombination_single, one_smul, ← apply_eq_one_of_moved hε]
  refine congrArg ε.1 (congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_))
  have h1 : t 0 + t 1 + t 2 = 1 := (Fin.sum_univ_three _).symm.trans t.2.2
  change SingularSimplex.affine b t = moveSquare (1, SingularSimplex.affine _ t)
  apply Complex.ext
  · rw [re_moveSquare]
    simp [SingularSimplex.affine_apply, Fin.sum_univ_three, b]
    linarith
  · rw [im_moveSquare]
    simp [SingularSimplex.affine_apply, Fin.sum_univ_three, b]
    linarith

end OpenCochains
