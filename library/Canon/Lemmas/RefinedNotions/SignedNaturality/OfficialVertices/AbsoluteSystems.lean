/-
Systems of orientations of discs, compared with the absolute one.
-/
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.DiscSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter
import Canon.StatementNotions.SignedStepMap

/-!
# Systems with the absolute signs

A system of orientations of the discs between two tori has the absolute signs when it is, up to
signs of the generators, the absolute system times a character of classes.

## Main definitions

* `RefinedNotions.SignedNaturality.HasAbsoluteSigns`: systems with the absolute signs.
* `RefinedNotions.SignedNaturality.IsAbsolute`: the systems of a diagram.
* `RefinedNotions.SignedNaturality.IsAbsoluteFor`: those with the absolute signs between the generators
  of a `Spin^c` structure.

## Main results

* `RefinedNotions.SignedNaturality.HasAbsoluteSigns.disc_eq`: the character.
* `RefinedNotions.SignedNaturality.IsAbsolute.of_differBySigns`: equivalent systems.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open StatementNotions
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S}

/-- Over all classes of discs between the points in `G` the system `o` is the absolute one times the
character `χ`, up to the signs `ε` of the two ends. -/
def HasAbsoluteSigns (ha : IsSmoothFamily a) (hb : IsSmoothFamily b) (hab : Crosses a b)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))) (χ : ClassCharacter S d)
    (G : Set (Gen a b)) (ε : Gen a b → ℤˣ) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : Cls a b x y), ∀ J ∈ 𝒥, ∀ (r : StripRep d (SymmetricProductSpace S d))
    (β : StripBorder d), r.IsOver φ →
    β.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      o.sign φ J r β = (ε x * ε y * χ.disc φ : ℤˣ) * (discOrientation ha hb hab).sign φ J r β

section Characters

variable {ha : IsSmoothFamily a} {hb : IsSmoothFamily b} {hab : Crosses a b}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))} {χ χ' : ClassCharacter S d}
  {G : Set (Gen a b)} {ε η : Gen a b → ℤˣ}

/-- **The character** is determined up to signs of the ends. -/
theorem HasAbsoluteSigns.disc_eq (h : HasAbsoluteSigns ha hb hab o χ G ε)
    (h' : HasAbsoluteSigns ha hb hab o χ' G η)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : J ∈ 𝒥)
    (hJ' : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) {x y : Gen a b} (hx : x ∈ G)
    (hy : y ∈ G) (φ : Cls a b x y) : ε x * ε y * χ.disc φ = η x * η y * χ'.disc φ := by
  obtain ⟨F, hF⟩ := exists_framedTori ha.1 hb.1 hab ha.2 hb.2
  obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static
    (hasFlatCharts_tori ha.1 hb.1 hab ha.2 hb.2) hF x.2 y.2 φ 0
  obtain ⟨b, hb'⟩ := hJ'.exists_framing hF hr
  have e := (h x hx y hy φ J hJ r b hr hb').symm.trans (h' x hx y hy φ J hJ r b hr hb')
  have h0 := (discOrientation ha hb hab).sign_eq_one_or φ J r b hJ' hr hb'
  exact Units.ext (mul_right_cancel₀ (by rcases h0 with h0 | h0 <;> simp [h0]) e)

/-- **The signs of the points** are determined up to one sign. -/
theorem HasAbsoluteSigns.mul_eq_mul (h : HasAbsoluteSigns ha hb hab o χ G ε)
    (h' : HasAbsoluteSigns ha hb hab o χ G η)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : J ∈ 𝒥)
    (hJ' : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) {x y : Gen a b} (hx : x ∈ G)
    (hy : y ∈ G) (φ : Cls a b x y) : ε x * η x = ε y * η y :=
  (by decide : ∀ a b c d e : ℤˣ, a * b * e = c * d * e → a * c = b * d) _ _ _ _ _
    (h.disc_eq h' hJ hJ' hx hy φ)

/-- Characters that differ by signs of the ends. -/
theorem HasAbsoluteSigns.mul_of_disc_eq (h : HasAbsoluteSigns ha hb hab o χ G ε)
    (hη : ∀ {x y : Gen a b} (φ : Cls a b x y), χ.disc φ = η x * η y * χ'.disc φ) :
    HasAbsoluteSigns ha hb hab o χ' G (ε * η) := fun x hx y hy φ J hJ r β hr hβ => by
  rw [h x hx y hy φ J hJ r β hr hβ, hη φ]
  exact congrArg (fun u : ℤˣ => (u : ℤ) * _)
    ((by decide : ∀ a b c d e : ℤˣ, a * b * (c * d * e) = a * c * (b * d) * e) _ _ _ _ _)

/-- Characters with the same values on discs give the same absolute signs. -/
theorem HasAbsoluteSigns.of_disc_eq (h : HasAbsoluteSigns ha hb hab o χ G ε)
    (hχ : ∀ {x y : Gen a b} (φ : Cls a b x y), χ'.disc φ = χ.disc φ) :
    HasAbsoluteSigns ha hb hab o χ' G ε :=
  mul_one ε ▸ h.mul_of_disc_eq fun φ => (hχ φ).symm.trans (one_mul _).symm

end Characters

variable {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation)

/-- The circles of a diagram are smooth families that cross. -/
theorem isSmoothFamily_diagram :
    IsSmoothFamily D.lower ∧ IsSmoothFamily D.upper ∧ Crosses D.lower D.upper := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have key : ∀ c : Fin (D.genus + 1 - 1) → Circle → D.Surface,
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (D.inclusion ∘ c k)) → ∀ k,
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ) := fun c hc k =>
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      D.isDiagram.complexStructure.isEmbedding D.isDiagram.complexStructure.contMDiff
      D.isDiagram.complexStructure.injective_mfderiv (fun _ => rfl) (hc k)).1
  exact ⟨⟨ha, key _ D.isDiagram.lower_isSmoothEmbedding⟩,
    ⟨hb, key _ D.isDiagram.upper_isSmoothEmbedding⟩, hab⟩

variable {D}

/-- Between the generators in `G` the system `o` of the diagram `D` is the absolute one times the
character `χ`, up to the signs `ε` of the generators. -/
def IsAbsolute (o : D.Orientations) (χ : ClassCharacter D.Surface (D.genus + 1 - 1))
    (G : Set D.Generator) (ε : D.Generator → ℤˣ) : Prop :=
  HasAbsoluteSigns (isSmoothFamily_diagram D).1 (isSmoothFamily_diagram D).2.1
    (isSmoothFamily_diagram D).2.2 o χ G ε

/-- **Equivalent systems** are absolute together. -/
theorem IsAbsolute.of_differBySigns {o o' : D.Orientations}
    {χ : ClassCharacter D.Surface (D.genus + 1 - 1)} {G : Set D.Generator} {ε η : D.Generator → ℤˣ}
    (h : IsAbsolute o χ G ε) (h' : DifferBySigns o o' G η) : IsAbsolute o' χ G (η * ε) :=
  fun x hx y hy φ J hJ r β hr hβ => by
    refine (h' x hx y hy φ J r β hJ hr hβ).trans
      ((congrArg _ (h x hx y hy φ J hJ r β hr hβ)).trans ?_)
    simp only [Pi.mul_apply]
    push_cast
    ring

/-- The system `o` of the diagram `D` *has the absolute signs* between the generators of the
structure `s`, up to signs of the generators. -/
def IsAbsoluteFor (s : X.SpinClass) (o : D.Orientations) : Prop :=
  ∃ ε, IsAbsolute o 1 (D.spinGenerators s) ε

end RefinedNotions.SignedNaturality

end
