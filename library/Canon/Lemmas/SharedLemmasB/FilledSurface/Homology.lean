/-
The Floer homology of curves on a Riemann surface and on a larger one that it lies in.
-/
import Canon.Lemmas.SharedLemmasB.FilledSurface.Discs
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.FloerApplications.Sutured.OrientationPullback

/-!
# Floer homology on a filled surface

For data on a Riemann surface and on a larger one that fill each other, with tori that correspond
and a connected outside, the complex of the smaller surface is the hat complex of the larger one
with a basepoint outside, over `ℤ` and over the field with two elements.

## Main results

* `SharedLemmasB.IsFilling.nonempty_signedHomology_equiv`: the groups over `ℤ`.
* `SharedLemmasB.IsFilling.nonempty_differentialHomology_equiv`: the spaces over `F₂`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis SymmetricProductSpace

noncomputable section

namespace SharedLemmasB.IsFilling

open FilledDiscs

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {e : OpenPartialHomeomorph S S'} {G : SymmetricProductSpace S d → SymmetricProductSpace S' d'}
  {V : Set (SymmetricProductSpace S d)} {V' : Set (SymmetricProductSpace S' d')}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
  (h : IsFilling e G V V' g g') {α β : Fin d → Circle → S} {α' β' : Fin d' → Circle → S'}
  (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
  (hαβ : CurveFamily.Crosses α β) (hα' : CurveFamily.IsCurveFamily α')
  (hβ' : CurveFamily.IsCurveFamily β') (hαβ' : CurveFamily.Crosses α' β')
  (ha : G '' torus (range ∘ α) = torus (range ∘ α'))
  (hb : G '' torus (range ∘ β) = torus (range ∘ β'))

/-- The class counts on the smaller surface: one is its only Maslov index. -/
abbrev IsRigidClass (α β : Fin d → Circle → S) {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y) : Prop :=
  ∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ α) (range ∘ β) φ μ ↔ μ = 1

/-- The class counts on the larger surface: also, its only multiplicity at `z` is zero. -/
abbrev IsHatClass (α' β' : Fin d' → Circle → S') (z : S') {x y : SymmetricProductSpace S' d'}
    (φ : WhitneyClass (torus (range ∘ α')) (torus (range ∘ β')) x y) : Prop :=
  AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ α') (range ∘ β') z
    φ 0

/-- The number modulo two of the discs is that of their orbits, when these are finite in number. -/
theorem diskCount_eq_card {a b : Fin d → Set S}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {x y : SymmetricProductSpace S d} {P Q : WhitneyClass (torus a) (torus b) x y → Prop}
    (h : ∀ φ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 ∧ P φ ↔ Q φ)
    (hQ : Finite (Orbits J Q)) :
    diskCount SymmetricProductSpace.mk a b J x y P = (Nat.card (Orbits J Q) : ZMod 2) := by
  obtain rfl : (fun φ => HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 ∧ P φ) = Q :=
    funext fun φ => propext (h φ)
  exact HatDifferential.diskCount_eq_natCard hQ

omit [Nonempty S'] in
include h ha hb in
/-- The generators correspond. -/
theorem exists_generatorEquiv :
    ∃ E : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) ≃ ↥(torus (range ∘ α') ∩ torus (range ∘ β')),
      ∀ x, (E x : SymmetricProductSpace S' d') = G x := by
  obtain rfl := h.size_eq
  obtain rfl : G = Stab.mapPoints d e := funext fun x => SymmetricProductSpace.ext (h.points_map x)
  have hinj : Function.Injective (Stab.mapPoints d e) := fun p q hpq =>
    (Stab.mapPoints d e).injOn (h.mem_source p) (h.mem_source q) hpq
  refine ⟨.ofBijective (fun x => ⟨Stab.mapPoints d e x, ha ▸ mem_image_of_mem _ x.2.1,
    hb ▸ mem_image_of_mem _ x.2.2⟩) ⟨fun x y hxy => Subtype.ext (hinj (congrArg Subtype.val hxy)),
      fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, hx, hxy⟩ := ha.ge y.2.1
  obtain ⟨x', hx', hxy'⟩ := hb.ge y.2.2
  exact ⟨⟨x, hx, hinj (hxy'.trans hxy.symm) ▸ hx'⟩, Subtype.ext hxy⟩

variable (hV' : IsOpen V') {z : S'} (hz : z ∉ e.target) (hcon : IsPreconnected e.targetᶜ)
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')}
  (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
  (hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J') (hc : CarriesPath G J J')

include h hα hβ hαβ hα' hβ' hαβ' ha hb hV' hz hcon hJ hJ' hc

/-- **The orbits of the counted discs correspond.** -/
theorem exists_equiv_orbits {x y : SymmetricProductSpace S d} {x' y' : SymmetricProductSpace S' d'}
    (hx : G x = x') (hy : G y = y') :
    ∃ T : Orbits J (IsRigidClass α β (x := x) (y := y)) ≃
        Orbits J' (IsHatClass α' β' z (x := x') (y := y')),
      ∀ t, ∃ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J _ _ _ _ t.1.1,
        ∃ u' ∈ moduliSpace 𝓘(ℝ, Fin d' → ℂ) J' _ _ _ _ (T t).1.1, (∀ w, u' w = G (u w)) ∧
          t.2.1 = {v | IsTranslate u v} ∧ (T t).2.1 = {v | IsTranslate u' v} := by
  obtain rfl := h.size_eq
  obtain rfl : G = Stab.mapPoints d e := funext fun x => SymmetricProductSpace.ext (h.points_map x)
  obtain ⟨T, hT⟩ := exists_orbits_equiv
    (h.bijOn_comp_tupleMap hα hβ hαβ hα' hβ' hαβ' ha hb hV' hz hcon hJ hJ' hc hx hy)
  refine ⟨T, fun t => ?_⟩
  obtain ⟨u, hu, ht⟩ := t.2.2
  have h' := GLUB.eq_setOf_isTranslate (T t).2.2 (hT t u (ht ▸ IsTranslate.refl u))
  exact ⟨u, hu, _, h'.2, fun _ => rfl, ht, h'.1⟩

/-- **The groups over `ℤ` are isomorphic**, for systems of orientations that give the counted discs
the signs of their images, when the larger surface has finitely many of them. -/
theorem nonempty_signedHomology_equiv
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β)))
    (o' : CoherentOrientation 𝒥' (torus (range ∘ α')) (torus (range ∘ β')))
    (hsign : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (x' y' : ↥(torus (range ∘ α') ∩ torus (range ∘ β')))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1)
      (φ' : WhitneyClass (torus (range ∘ α')) (torus (range ∘ β')) x'.1 y'.1),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J _ _ _ _ φ,
      ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin d' → ℂ) J' _ _ _ _ φ', (∀ w, u' w = G (u w)) →
        o.diskSign J φ {v | IsTranslate u v} = o'.diskSign J' φ' {v | IsTranslate u' v})
    (hfin : ∀ x y : ↥(torus (range ∘ α') ∩ torus (range ∘ β')),
      Finite (Orbits J' (IsHatClass α' β' z (x := x.1) (y := y.1))))
    {A : Set ↥(torus (range ∘ α) ∩ torus (range ∘ β))}
    {A' : Set ↥(torus (range ∘ α') ∩ torus (range ∘ β'))}
    (hA : ∀ x (x' : ↥(torus (range ∘ α') ∩ torus (range ∘ β'))), G x.1 = x' → (x ∈ A ↔ x' ∈ A')) :
    Nonempty (o.signedHomology J (fun _ _ φ => IsRigidClass α β φ) A ≃+
      o'.signedHomology J' (fun _ _ φ => IsHatClass α' β' z φ) A') := by
  obtain ⟨E, hE⟩ := h.exists_generatorEquiv ha hb
  refine FarFloer.Sutured.nonempty_cyclesModBoundaries_equiv
    (Finsupp.domLCongr (R := ℤ) (M := ℤ) (E.subtypeEquiv fun x => hA x (E x) (hE x).symm))
    (ComplexTransport.linearCombination_domLCongr _ fun x y => ?_)
  obtain ⟨T, hT⟩ := h.exists_equiv_orbits hα hβ hαβ hα' hβ' hαβ' ha hb hV' hz hcon hJ hJ' hc
    (hE x.1).symm (hE y.1).symm
  have := hfin (E x.1) (E y.1)
  refine (FarFloer.Signs.signedCount_eq_finsum o' (hfin _ _)).trans (Eq.symm ?_)
  refine (FarFloer.Signs.signedCount_eq_finsum o (Finite.of_equiv _ T.symm)).trans
    (finsum_eq_of_bijective T T.bijective fun t => ?_)
  obtain ⟨u, hu, u', hu', huu, ht, hTt⟩ := hT t
  rw [ht, hTt]
  exact hsign _ _ _ _ _ _ u hu u' hu' huu

/-- **The spaces over the field with two elements are isomorphic**, when the larger surface has
finitely many counted discs. -/
theorem nonempty_differentialHomology_equiv
    (hfin : ∀ x y : ↥(torus (range ∘ α') ∩ torus (range ∘ β')),
      Finite (Orbits J' (IsHatClass α' β' z (x := x.1) (y := y.1)))) :
    Nonempty (differentialHomology (Finsupp.linearCombination (ZMod 2)
        fun x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) =>
          ∑ᶠ y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)), Finsupp.single y
            (diskCount SymmetricProductSpace.mk (range ∘ α) (range ∘ β) J x.1 y.1
              (IsRigidClass α β))) ≃ₗ[ZMod 2]
      hatFloerHomology (range ∘ α') (range ∘ β') (fun _ : Fin 1 => z) J') := by
  obtain ⟨E, hE⟩ := h.exists_generatorEquiv ha hb
  unfold hatFloerHomology hatFloerHomology.model
  refine ComplexTransport.nonempty_differentialHomology_equiv (Finsupp.domLCongr E) fun v => ?_
  refine ComplexTransport.linearCombination_domLCongr E (fun x y => ?_) v
  obtain ⟨T, -⟩ := h.exists_equiv_orbits hα hβ hαβ hα' hβ' hαβ' ha hb hV' hz hcon hJ hJ' hc
    (hE x).symm (hE y).symm
  have := hfin (E x) (E y)
  refine (diskCount_eq_card (Q := IsHatClass α' β' z) (fun φ => ?_) (hfin _ _)).trans
    ((congrArg Nat.cast (Nat.card_congr T.symm)).trans (diskCount_eq_card
      (fun φ => ⟨And.right, fun hφ => ⟨(hφ 1).2 rfl, hφ⟩⟩) (Finite.of_equiv _ T.symm)).symm)
  exact ⟨fun h => ⟨fun μ => ⟨h.2.1 μ, fun e => e ▸ h.1⟩, h.2.2 z ⟨0, rfl⟩⟩, fun h =>
    ⟨(h.1 1).2 rfl, fun μ => (h.1 μ).1, forall_mem_range.2 fun _ => h.2⟩⟩

end SharedLemmasB.IsFilling
