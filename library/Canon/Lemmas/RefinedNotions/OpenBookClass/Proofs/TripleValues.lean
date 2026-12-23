/-
The image of the homogeneous generators from values over the integers.
-/
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerTheory.ContactClass.Proofs.SubordinateReduction
import Canon.Lemmas.FloerAnalysis.Naturality.InducedReduction
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SignedHat
import Canon.Lemmas.RefinedNotions.OpenBookClass.TripleImage
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.HomogeneousBook
import Canon.Lemmas.StatementNotions.SignedContactElement.GeneratorClass

/-!
# The image of the homogeneous generators from values over the integers

When for every map modulo two of a two-handle turned around there is one over the integers with
coefficients that reduce to those of the first, the values over the integers give those modulo two.

## Main result

* `RefinedNotions.OpenBookClass.hasTripleImage_of_forall`: both values.
-/

open scoped Manifold ContDiff Polynomial
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation StatementNotions Finsupp
open ContactCurves.CobordismReduction
open FarFloer.ContactIndependence FurtherProofs.OpenBook FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- Up to sign, the class of a generator over the integers reduces only to its class modulo two. -/
theorem isGeneratorClass_of_isModTwoReduction {G : Type*} [Finite G] {κ : G → G → ℤ → ℤ}
    {κ₂ : G → G → ℤ → ZMod 2} (hκ : ∀ x y n, (κ x y n : ZMod 2) = κ₂ x y n) {x : G}
    {a b : levelHomology κ Flavour.hat.levels} (hb : IsGeneratorClass x b) (ha : a = b ∨ a = -b)
    {g : levelHomology κ₂ Flavour.hat.levels} (hg : IsModTwoReduction a g) :
    IsGeneratorClass x g := by
  obtain ⟨g', hg', hbg⟩ := exists_isModTwoReduction_of_isGeneratorClass hκ hb
  suffices IsModTwoReduction b g from
    (existsUnique_isModTwoReduction_hat hκ b).unique hbg this ▸ hg'
  obtain rfl | rfl := ha
  · exact hg
  · obtain ⟨v, w, hv, hvw, rfl⟩ := hg
    refine ⟨-v, w, (congrArg Neg.neg hv).trans (neg_neg b),
      hvw.trans (Finsupp.ext fun p => ?_), rfl⟩
    simp [ZModModule.neg_eq_self]

/-- **The value modulo two** from that over the integers. -/
theorem isGeneratorClass_modTwo {G Y : Type*} [Finite Y] {κ κ₀ : G → G → ℤ → ℤ} (hκ : κ = κ₀)
    {κ' : Y → Y → ℤ → ℤ} {κ₂ : G → G → ℤ → ZMod 2} {κ₂' : Y → Y → ℤ → ZMod 2}
    (hκ' : ∀ x y n, (κ' x y n : ZMod 2) = κ₂' x y n) {φ : G → Y → ℤ}
    {m : levelHomology κ₀ Flavour.hat.levels →ₗ[ℤ[X]] levelHomology κ' Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap (fun x y _ => φ x y) Flavour.hat.levels) m)
    {m₂ : levelHomology κ₂ Flavour.hat.levels →ₗ[(ZMod 2)[X]] levelHomology κ₂' Flavour.hat.levels}
    (hm₂ : InducesOnHomology (levelMap (fun x y _ => (φ x y : ZMod 2)) Flavour.hat.levels) m₂)
    {r : G → G → Prop} {v₀ : Y}
    (h : ∀ a, AnalyticDiagram.IsHomogeneousGenerator.model κ₀ r a →
      ∃ b, IsGeneratorClass v₀ b ∧ (m a = b ∨ m a = -b))
    {a : levelHomology κ Flavour.hat.levels}
    (ha : AnalyticDiagram.IsHomogeneousGenerator.model κ r a)
    {g : levelHomology κ₂ Flavour.hat.levels} (hg : IsModTwoReduction a g) :
    IsGeneratorClass v₀ (m₂ g) := by
  subst hκ
  obtain ⟨b, hb, hb'⟩ := h a ha
  exact isGeneratorClass_of_isModTwoReduction hκ' hb hb'
    (isModTwoReduction_of_inducesOnHomology (fun _ _ => rfl) hm hm₂ hg)

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}

open Classical in
/-- **The inclusion of a summand** in the group of all generators. -/
theorem exists_hasCoefficients_inclusion (o : D.Orientations) (J : D.StructurePath)
    (k : X.SpinClass) :
    ∃ ι : D.integralHomology o J .hat (D.spinGenerators k) →ₗ[ℤ[X]]
        D.integralHomology o J .hat univ,
      HasCoefficients (fun x y k => if x.1 = y.1 ∧ k = 0 then 1 else 0) ι := by
  refine exists_inducesOnHomology (f := levelMap (fun (x : D.spinGenerators k)
    (y : (univ : Set D.Generator)) (k : ℤ) => if x.1 = y.1 ∧ k = 0 then (1 : ℤ) else 0)
      Flavour.hat.levels) ?_ ?_
  · rw [levelMap_inclusion (subset_univ _)]
    exact LinearMap.ext fun v => mapDomain_signed_hat k v
  · rw [lowerLevel_hat_eq_zero, lowerLevel_hat_eq_zero, LinearMap.comp_zero, LinearMap.zero_comp]

/-- Systems with equal signs on a structure have the same coefficients there. -/
theorem signedCoefficients_eq_of_hasSignRatio {o o' : D.Orientations} {k : X.SpinClass}
    (h : ∀ ⦃x y : D.Generator⦄ (ψ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y),
      y ∈ D.spinGenerators k → HasSignRatio o o' ψ 1) :
    signedCoefficients o J (D.spinGenerators k) = signedCoefficients o' J (D.spinGenerators k) := by
  funext x y n
  have hd (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x.1 : D.SymProduct) y.1) (O) :
      CoherentOrientation.diskSign o' (x := x.1) (y := y.1) J φ O =
        CoherentOrientation.diskSign o (x := x.1) (y := y.1) J φ O :=
    (FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (h φ y.2) J O).trans (one_mul _)
  exact congrArg (fun w => AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1 w n)
      (funext fun φ => funext fun O => (hd φ O).symm)

section Triple

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J} {k : X₀.SpinClass} {v₀ : (univ : Set D.Generator)}

open Classical in
/-- The map on a structure. -/
theorem inducesOnHomology_comp_summand {o₀ : D₀.Orientations} {o : D.Orientations}
    {φ : D₀.Generator → D.Generator → ℤ}
    {m : D₀.integralHomology o₀ J₀ .hat univ →ₗ[ℤ[X]] D.integralHomology o J .hat univ}
    (hm : InducesOnHomology (levelMap (fun (x : (univ : Set D₀.Generator))
      (y : (univ : Set D.Generator)) (_ : ℤ) => φ x.1 y.1) Flavour.hat.levels) m)
    {ι : D₀.integralHomology o₀ J₀ .hat (D₀.spinGenerators k) →ₗ[ℤ[X]]
      D₀.integralHomology o₀ J₀ .hat univ}
    (hι : HasCoefficients (X := reversed X₀) (X' := reversed X₀)
      (fun x y k => if x.1 = y.1 ∧ k = 0 then 1 else 0) ι) :
    InducesOnHomology (levelMap (fun (x : D₀.spinGenerators k) (y : (univ : Set D.Generator))
      (_ : ℤ) => φ x.1 y.1) Flavour.hat.levels) (m ∘ₗ ι) :=
  inducesOnHomology_comp_inclusion (A := D₀.Generator) (B := ↥(univ : Set D.Generator))
    (G := D₀.spinGenerators k) (L := Flavour.hat.levels)
    (cA := fun x y => signedCoefficients (D := D₀) o₀ J₀ univ ⟨x, trivial⟩ ⟨y, trivial⟩)
    (cB := signedCoefficients (D := D) o J univ)
    (F := fun x y _ => φ x.1 y.1) (f := m) (ι := ι) hm hι

open Classical in
/-- **Both values from those over the integers**, with coefficients that reduce to the given ones
modulo two. -/
theorem hasTripleImage_of_forall (hred : ∀ o : D.Orientations, CountsReduce o J univ)
    (hmap : ∃ m, σ.IsMap (D₀.spinGenerators k) univ m)
    (hval : ∀ (o₁ : D₀.Orientations)
      (m₂ : D₀.homology J₀ .hat (D₀.spinGenerators k) →ₗ[(ZMod 2)[X]] D.homology J .hat univ),
      σ.IsMap (D₀.spinGenerators k) univ m₂ →
      ∃ (o₀ : D₀.Orientations) (o : D.Orientations)
        (m : D₀.integralHomology o₀ J₀ .hat univ →ₗ[ℤ[X]] D.integralHomology o J .hat univ)
        (φ : D₀.Generator → D.Generator → ℤ),
        (∀ ⦃x y : D₀.Generator⦄ (ψ : WhitneyClass (torus (range ∘ D₀.lower))
          (torus (range ∘ D₀.upper)) (x : D₀.SymProduct) y),
          y ∈ D₀.spinGenerators k → HasSignRatio o₁ o₀ ψ 1) ∧
        IsIntegralTwoHandleMap σ o₀ o m ∧
        InducesOnHomology (levelMap (fun (x : (univ : Set D₀.Generator))
          (y : (univ : Set D.Generator)) (_ : ℤ) => φ x.1 y.1) Flavour.hat.levels) m ∧
        InducesOnHomology (levelMap (fun (x : D₀.spinGenerators k) (y : (univ : Set D.Generator))
          (_ : ℤ) => (φ x.1 y.1 : ZMod 2)) Flavour.hat.levels) m₂ ∧
        ∀ a, D₀.IsHomogeneousGenerator o₀ J₀ (D₀.spinGenerators k) a →
          ∀ ι, HasCoefficients (X := reversed X₀) (X' := reversed X₀)
            (fun x y k => if x.1 = y.1 ∧ k = 0 then 1 else 0) ι →
            ∃ b, IsGeneratorClass v₀ b ∧ (m (ι a) = b ∨ m (ι a) = -b)) :
    HasTripleImage σ k v₀ where
  integral o₁ := hmap.elim fun m₂ hm₂ => (hval o₁ m₂ hm₂).imp fun _ => Exists.imp fun _ =>
    Exists.imp fun _ h => h.elim fun _ h => ⟨h.1, h.2.1, h.2.2.2.2⟩
  modTwo o₁ a g m₂ ha hg hm₂ := by
    have : Finite D.Generator := AnalyticBridge.finite_generator D
    refine (hval o₁ m₂ hm₂).elim fun o₀ h => h.elim fun o h => h.elim fun m h =>
      h.elim fun φ h => ?_
    refine (exists_hasCoefficients_inclusion (X := reversed X₀) o₀ J₀ k).elim fun ι hι => ?_
    exact isGeneratorClass_modTwo
      (signedCoefficients_eq_of_hasSignRatio (X := reversed X₀) (J := J₀) h.1) (hred o)
      (inducesOnHomology_comp_summand h.2.2.1 hι) h.2.2.2.1 (fun a ha => h.2.2.2.2 a ha ι hι) ha hg

end Triple

end RefinedNotions.OpenBookClass

end
