/-
Data of symplectic Khovanov cohomology whose Lagrangian is isotopic to its image.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.SignedData
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreComplex

/-!
# Braids that do not move the Lagrangian

If a Hamiltonian isotopy carries the Lagrangian of data for a braid onto its image, then the Floer
cohomology is that of the trivial braid, in shifted degrees.  For the trivial braid there always is
such an isotopy.

## Main results

* `SeidelSmith.areHamiltonianIsotopic_image_one`: the trivial braid.
* `SeidelSmith.exists_cohomologyOver_equiv_of_isotopic`
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov KhovanovStudies.SymplecticKhovanov SeidelSmith.Transport
open HeegaardFloer (CoherentOrientation)
open scoped ContDiff

noncomputable section

namespace SeidelSmith

section Shift

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Y : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}

/-- The data with the integer `m` added to the second grading. -/
def shiftSecond (D : FloerData Y η L₀ θ₀ L₁ θ₁) (m : ℤ) :
    FloerData Y η L₀ θ₀ L₁ fun y => θ₁ y + m where
  M := D.M
  finiteDimensional := D.finiteDimensional
  ι := D.ι
  isKahlerEmbedding := D.isKahlerEmbedding
  range_eq := D.range_eq
  isVolumeFormOn := D.isVolumeFormOn
  isGradedLagrangian_fst := D.isGradedLagrangian_fst
  isGradedLagrangian_snd := (shiftFloer D m).isGradedLagrangian_snd
  isCompact_fst := D.isCompact_fst
  isCompact_snd := D.isCompact_snd
  hamiltonian := D.hamiltonian
  flow := D.flow
  isHamiltonianFlow := D.isHamiltonianFlow
  grading := (shiftFloer D m).grading
  continuousOn_grading := (shiftFloer D m).continuousOn_grading
  grading_zero := (shiftFloer D m).grading_zero
  hasSquaredPhase := (shiftFloer D m).hasSquaredPhase
  J := D.J
  isRegularPath := D.isRegularPath

/-- The degrees move by the integer. -/
theorem hasDegree_shiftSecond (D : FloerData Y η L₀ θ₀ L₁ θ₁) (m : ℤ) (x : D.Generator) (k : ℤ) :
    (shiftSecond D m).HasDegree x (k + m) ↔ D.HasDegree x k := by
  have h : ∀ a b c s : ℝ, ((k + m : ℤ) : ℝ) = a + m - b + c - s ↔ (k : ℝ) = a - b + c - s :=
    fun a b c s => by
      push_cast
      constructor <;> intro h <;> linarith
  simp only [FloerData.HasDegree, HasMaslovDegree, shiftSecond, shiftFloer, h]

/-- The strips and their orientations are the same. -/
def shiftSecondOrientations (D : FloerData Y η L₀ θ₀ L₁ θ₁) (m : ℤ)
    (o : CoherentOrientation {D.J} D.firstSet D.secondSet) : CoherentOrientation
      {(shiftSecond D m).J} (shiftSecond D m).firstSet (shiftSecond D m).secondSet :=
  o

/-- The cohomology moves with the degrees. -/
theorem cohomologyOver_shiftSecond (D : FloerData Y η L₀ θ₀ L₁ θ₁) (m k : ℤ) (R : Type)
    [CommRing R] (o : CoherentOrientation {D.J} D.firstSet D.secondSet) :
    Nonempty ((shiftSecond D m).cohomologyOver R (shiftSecondOrientations D m o) (k + m) ≃ₗ[R]
      D.cohomologyOver R o k) :=
  nonempty_gradedCohomology_shift (D := D.differentialOver R o)
    (C := fun i => Finsupp.supported R R {x | (shiftSecond D m).HasDegree x i})
    (fun i => congrArg (Finsupp.supported R R)
      (Set.ext fun x => (hasDegree_shiftSecond D m x i).symm)) k

end Shift

variable {n : ℕ} {β : BraidGroup n}

/-- The image of the Lagrangian of data for the trivial braid is joined to it over the points at
rest. -/
theorem areJoined_image_one (hn : 1 ≤ n) (D : InvariantData n (1 : BraidGroup n)) :
    AreJoined (fibreVolume n) (fun _ => fibre n fun k => (D.points k : ℂ)) D.lagrangian D.grading
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) D.imageGrading := by
  have ha := isConfigurationOf_real D.strictMono
  have h1 := isBraidLoop_one D.strictMono D.sum_eq_zero
  have hγ := D.isBraidLoop
  rw [map_one] at hγ
  obtain ⟨p, hp⟩ := exists_hasTrace_loop hγ.1 ha
  obtain ⟨q, hq⟩ := exists_hasTrace_loop h1.1 ha
  exact (joinedAlong_image hn D hp).areJoined hn contDiff_const hq
    (homotopic_of_isBraidLoop D.strictMono h1 hγ hq hp)

/-- **The trivial braid** keeps the Lagrangian, up to a Hamiltonian isotopy. -/
theorem areHamiltonianIsotopic_image_one (hn : 1 ≤ n) (D : InvariantData n (1 : BraidGroup n)) :
    AreHamiltonianIsotopic (fibre n fun k => (D.points k : ℂ)) D.lagrangian
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) := by
  obtain ⟨f, θ, hf, -, h1, -⟩ := areJoined_image_one hn D
  exact AreExactIsotopic.areHamiltonianIsotopic (isRegularFibre_fibre hn
    (Complex.ofReal_injective.comp D.strictMono.injective)) ⟨f, hf.toIsExactPath, h1⟩

/-- **Braids that keep the Lagrangian**, up to a Hamiltonian isotopy, have the Floer cohomology of
the trivial braid, in shifted degrees. -/
theorem exists_cohomologyOver_equiv_of_isotopic (hn : 1 ≤ n) (D : InvariantData n β)
    (h : AreHamiltonianIsotopic (fibre n fun k => (D.points k : ℂ)) D.lagrangian
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian))
    (D₀ : InvariantData n (1 : BraidGroup n)) : ∃ m : ℤ, ∀ (R : Type) [CommRing R]
      (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
      (o₀ : CoherentOrientation {D₀.floer.J} D₀.floer.firstSet D₀.floer.secondSet) (k : ℤ),
      Nonempty (D₀.floer.cohomologyOver R o₀ (k + m) ≃ₗ[R] D.floer.cohomologyOver R o k) := by
  obtain ⟨D₁, h₁⟩ := exists_invariantData hn D.strictMono D.sum_eq_zero (1 : BraidGroup n)
  have hμ : Injective fun k => (D.points k : ℂ) :=
    Complex.ofReal_injective.comp D.strictMono.injective
  have hY := isRegularFibre_fibre hn hμ
  -- the first submanifolds are joined over the points at rest
  obtain ⟨a, hA⟩ := exists_areJoined_of_isNested hn (t := fun _ => D.points) contDiff_const
    (fun _ _ => D.strictMono) (h₁ ▸ D₁.isNestedMatchingLagrangian) D.isNestedMatchingLagrangian
    D₁.isGrading D.isGrading
  -- so are their images
  have hB := areJoined_image_one hn D₁
  rw [h₁] at hB
  obtain ⟨f, hf, hf1⟩ : AreExactIsotopic (2 * n) (fibre n fun k => (D.points k : ℂ))
      ((fun x => D₁.transport x (1 + D₁.rescaling)) '' D₁.lagrangian)
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) := by
    have hL := isExactPath_of_isNested D.isNestedMatchingLagrangian
    obtain ⟨k, hk, hkL⟩ := hL.exists_primitive
    obtain ⟨f, _, hf, -, hf1, -⟩ := id hA
    obtain ⟨g, _, hg, -, hg1, -⟩ := id hB
    exact (AreExactIsotopic.symm hY ⟨g, hg.toIsExactPath, hg1⟩).trans hY
      (AreExactIsotopic.trans hY ⟨f, hf.toIsExactPath, hf1⟩
        (hY.exists_isExactPath hL.isCompact hL.isSubmanifold hk hkL h))
  obtain ⟨p, hp⟩ := exists_hasTrace_loop D.isBraidLoop.1 (isConfigurationOf_real D.strictMono)
  have hg : IsGrading (fibreVolume n) (f 1 '' _) D.imageGrading := hf1 ▸
    ((joinedAlong_image hn D hp).areJoined hn D.isBraidLoop.1.1 hp (.refl p)).isGrading_right
  have := (simplyConnected_of_isSpherePower (isSpherePower_image hn D₁)).1
  obtain ⟨b, hB'⟩ : ∃ b : ℤ, AreJoined (fibreVolume n) (fun _ => fibre n fun k => (D.points k : ℂ))
      ((fun x => D₁.transport x (1 + D₁.rescaling)) '' D₁.lagrangian) D₁.imageGrading
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian)
      fun y => D.imageGrading y + a + b := by
    simp only [← level_fibreEquation hn] at hf ⊢
    rw [← hf1]
    exact hf.exists_areJoined (isTameFamily_fibreEquation hn) (isVolumeFamily_fibreEquation hn)
      (fun _ _ => hμ) (isPreconnected_iff_preconnectedSpace.2 inferInstance) hB.isGrading_right
      (isGrading_add_intCast hg a)
  refine ⟨b, fun R _ o o₀ k => ?_⟩
  have key := sameSigned_of_areJoined hn (c := fun _ k => (D.points k : ℂ)) contDiff_const
    (fun _ _ => hμ) hA (isSpherePower_of_isNested D₁.isNestedMatchingLagrangian) hB'
    (isSpherePower_image hn D₁) (by rw [h₁]) rfl D₁.floer (shiftSecond (shiftFloer D.floer a) b) R
  obtain ⟨o₁⟩ := key.1.1
  obtain ⟨e₀⟩ := nonempty_cohomologyOver_equiv_of_data hn R D₀ D₁ o₀ o₁ (k + b)
  obtain ⟨e₁⟩ := key.2 o₁ (shiftSecondOrientations _ b (shiftOrientations D.floer a o)) (k + b)
  obtain ⟨e₂⟩ := cohomologyOver_shiftSecond _ b k R (shiftOrientations D.floer a o)
  obtain ⟨e₃⟩ := cohomologyOver_shiftFloer D.floer a k R o
  exact ⟨((e₀.trans e₁).trans e₂).trans e₃⟩

end SeidelSmith
