/-
Parts of the signed complex of a path that have no common generators.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedPaths

/-!
# Parts without common generators

A diffeomorphism carries two paths of the same circles, with different generators, to parts of the
complex of a third path.  The group of the first path is a direct summand there, and the group of
the second one goes to zero in it.  So the two groups have only zero in common.

## Main results

* `RefinedNotions.SignedNaturality.ClassComplex.IsCarriedBy.exists_retraction`: class complexes.
* `RefinedNotions.SignedNaturality.eq_zero_of_comp_circleCarry_eq`: paths.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Parts of a class complex** without common basis vectors: the first one splits off, and the
second one goes to zero there. -/
theorem ClassComplex.IsCarriedBy.exists_retraction {A B C : ClassComplex} {ι : A.basis → C.basis}
    {κ : B.basis → C.basis} {ε : A.basis → ℤˣ} {η : B.basis → ℤˣ} (h : A.IsCarriedBy C ι ε)
    (h' : B.IsCarriedBy C κ η) (hd : Disjoint (range ι) (range κ)) :
    ∃ (π : C.group ⟶ A.group) (h₀ : _), ClassComplex.hom _ h.isMap ≫ π = 𝟙 _ ∧
      ClassComplex.hom _ h'.isMap ≫ π = SignedGroup.homMk 0 h₀ := by
  have hp := isMap_partChains h.injective (fun _ _ => h.classes_iff.1) h.entry
    (fun _ _ hv => h.exists_eq (C.classes.symm (C.rel_of_ne hv)))
  have e : partChains h.injective ε ∘ₗ signedChains ι ε = LinearMap.id :=
    LinearMap.ext fun s => Finsupp.ext fun x => by
      rw [LinearMap.comp_apply, partChains_apply, signedChains_apply h.injective]
      linear_combination s x * Int.units_coe_mul_self (ε x)
  have e' : partChains h.injective ε ∘ₗ signedChains κ η = 0 :=
    LinearMap.ext fun s => Finsupp.ext fun x => by
      rw [LinearMap.comp_apply, partChains_apply, signedChains_apply_of_notMem fun y hy =>
        hd.ne_of_mem (mem_range_self x) (mem_range_self y) hy.symm]
      exact mul_zero _
  refine ⟨ClassComplex.hom _ hp, fun δ hδ => ⟨1, Submonoid.one_mem _, fun _ => map_zero δ⟩, ?_, ?_⟩
  · rw [ClassComplex.hom_comp, ClassComplex.hom_congr e (hg := e ▸ hp.comp h.isMap)]
    exact ClassComplex.hom_id _
  · rw [ClassComplex.hom_comp, ClassComplex.hom_congr e' (hg := e' ▸ hp.comp h'.isMap)]
    refine SignedGroup.homMk_eq_iff.2 ⟨1, Submonoid.one_mem _, fun x => ?_⟩
    obtain ⟨s, hs, rfl⟩ := ClassComplex.exists_cycleClass x
    exact (map_zero (Submodule.mkQ _)).symm

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {S S₁ : TupleSystem P} {a b : CircleFamily P} {ha : IsDiagramFamily P a}
  {hb : IsDiagramFamily P b} {hx : Crosses a b} {Z Z₁ : MarkedSurface P.Surface}
  {r : CirclePath S ha hb hx Z} {r₁ : CirclePath S₁ ha hb hx Z₁} {S' : TupleSystem Q}
  {a' b' : CircleFamily Q} {ha' : IsDiagramFamily Q a'} {hb' : IsDiagramFamily Q b'}
  {hx' : Crosses a' b'} {Z' : MarkedSurface Q.Surface} {r' : CirclePath S' ha' hb' hx' Z'}
  {W : C(P.Surface, Circle)} {W' : C(Q.Surface, Circle)} {m : Fin P.k} {m' : Fin Q.k}

/-- **Carried paths without common generators** have only zero in common. -/
theorem eq_zero_of_comp_circleCarry_eq (h : IsCarried Φ r r') (h₁ : IsCarried Φ r₁ r')
    (hd : ∀ x : (withCircles ha hb hx).Generator, x.1 ∈ S a b → x.1 ∉ S₁ a b) {hW hW₁}
    {A : SignedGroup.{0}} {z : A ⟶ (circleComplex W m r).group}
    {z₁ : A ⟶ (circleComplex W m r₁).group}
    (hz : z ≫ circleCarry (W' := W') m m' h hW = z₁ ≫ circleCarry m m' h₁ hW₁) :
    ∃ h₀, z = SignedGroup.homMk 0 h₀ := by
  obtain ⟨ε, hε⟩ := h.exists_isCarrySign hW
  obtain ⟨ε₁, hε₁⟩ := h₁.exists_isCarrySign hW₁
  rw [circleCarry_eq hε, circleCarry_eq hε₁] at hz
  obtain ⟨π, h₀, e, e₁⟩ := (hε.isCarriedBy h m m').exists_retraction (hε₁.isCarriedBy h₁ m m')
    (Set.disjoint_left.2 (by
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have e : y.1 = x.1 := h.diagram.generatorEquiv.injective (congrArg Subtype.val hy)
      exact hd x.1 x.2 (e ▸ y.2)))
  obtain ⟨f, hf, rfl⟩ := SignedGroup.exists_homMk z₁
  have e₂ := eq_whisker hz π
  rw [Category.assoc, e, Category.comp_id, Category.assoc, e₁, SignedGroup.homMk_comp] at e₂
  exact ⟨_, e₂⟩

end RefinedNotions.SignedNaturality
