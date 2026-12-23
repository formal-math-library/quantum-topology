/-
The triangle maps of the finger moves of the standard torus.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.Reduction
import Canon.Lemmas.FloerTheory.TriangleEdges.StepTriple
import Canon.Models.FurtherNotions.GenusOneTriangles.GenericTop
import Canon.Models.FurtherNotions.GenusOneTriangles.Steps
import Canon.Models.FurtherNotions.GenusOneTriangles.UpperCoefficient

/-!
# Triangle maps of the finger moves in genus one

For generic choices the triangle map of the finger of the longitude, and that of the finger of the
meridian, has the coefficient one at level difference zero and zero at all others.  So it carries
the one generator of the standard diagram to the one generator of the diagram with the finger.

## Main results

* `FurtherNotions.GenusOneTriangles.holdsForGenericPath_coefficient_upper`,
  `FurtherNotions.GenusOneTriangles.holdsForGenericPath_coefficient_lower`: the coefficients.
* `FurtherNotions.GenusOneTriangles.isMap_upperStep_iff`,
  `FurtherNotions.GenusOneTriangles.isMap_lowerStep_iff`: the maps.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FingerSteps FloerTheory.TriangleEdges
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle FloerTheory.CliffordMoves
open FurtherNotions.UnbrokenTriangles
open StabilisationExample (baseSphere)

noncomputable section

namespace FurtherNotions.GenusOneTriangles

section Generic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c a' b' : Fin d → Set S} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc : (ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) →
    ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- When a property `C` of the families holds for generic choices and a property `E` means `R` for
the families with `C`, then `E` holds for generic choices just when `R` is true. -/
theorem holdsForGeneric_iff (hab : ∃ F, IsNearlySymmetric a b B V g F)
    (hbc : ∃ F, IsNearlySymmetric b c B V g F) {h : ∃ F, IsNearlySymmetric a' b' B V g F}
    {Θ : Type*} {T : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Θ → Prop}
    {C E : Θ → (ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop} {R : Prop}
    (hC : HoldsForGenericPath h fun J => (∃ θ, T J θ) ∧ ∀ θ, T J θ →
      HoldsForGenericTriangleFamily a b c B V g (Jab J) (Jbc J) Jac (C θ))
    (hE : ∀ θ A, C θ A → (E θ A ↔ R)) :
    (HoldsForGenericPath h fun J => (∃ θ, T J θ) ∧ ∀ θ, T J θ →
      HoldsForGenericTriangleFamily a b c B V g (Jab J) (Jbc J) Jac (E θ)) ↔ R := by
  refine ⟨fun H => ?_, fun hR => ?_⟩
  · obtain ⟨J, ⟨⟨θ, hθ⟩, hJ⟩, -, hJ'⟩ := (hC.and_of_compactSpace H).exists_path
    obtain ⟨A, hA, hA'⟩ := exists_family_and hab hbc (hJ θ hθ) (hJ' θ hθ)
    exact (hE θ A hA).1 hA'
  · obtain ⟨G, hG, hGd, hGP⟩ := hC
    refine ⟨G, hG, hGd, fun J hJ => ⟨(hGP J hJ).1, fun θ hθ T hT => ?_⟩⟩
    obtain ⟨hex, G', hG', hGd', hGP'⟩ := (hGP J hJ).2 θ hθ T hT
    exact ⟨hex, G', hG', hGd', fun A hA => (hE θ _ (hGP' A hA)).2 hR⟩

end Generic

/-- With one generator on each side a count with coefficient one at level difference zero carries
the generator along at each level. -/
theorem linearCombination_eq_lmapDomain {G G' : Type*} {L : Set ℤ} {x : G} {y : G'}
    (hx : ∀ x', x' = x) (hy : ∀ y', y' = y) {c : G → G' → ℤ → ZMod 2}
    (hc : ∀ k, c x y k = if k = 0 then 1 else 0) :
    (Finsupp.linearCombination (ZMod 2) fun p : G × L => ∑ᶠ q : G' × L,
        Finsupp.single q (c p.1 q.1 ((p.2 : ℤ) - q.2))) =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p : G × L => (y, p.2) := by
  refine Finsupp.lhom_ext' fun ⟨x', i⟩ => LinearMap.ext_ring ?_
  obtain rfl := hx x'
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
    one_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [finsum_eq_single _ (y, i)]
  · simp [hc]
  · rintro ⟨y', j⟩ hne
    obtain rfl := hy y'
    have : (i : ℤ) - j ≠ 0 := fun h => hne (Prod.ext rfl (Subtype.ext (sub_eq_zero.1 h).symm))
    simp [hc, this]

section Upper

variable (f : Flavour) (s : baseSphere.SpinClass) {J K : upperBase.StructurePath}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk upperData.nearDiagonal
    upperData.metric J)
  (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk upperData.nearDiagonal
    upperData.metric K)

/-- **The coefficients of the finger of the longitude**: for a generic path and a generic family
over the triangle the one from the crossing of the standard circles to that of the meridian and the
finger is one at level difference zero and zero at all others. -/
theorem holdsForGenericPath_coefficient_upper :
    HoldsForGenericPath (a := range ∘ upperBase.upper) (b := range ∘ upperData.third)
      (B := upperData.marked) (V := upperData.nearDiagonal) (g := upperData.metric)
      (upperData.exists_isNearlySymmetric.imp fun _ h => h.2.1) fun J₂ =>
        (∃ θ, IsTopGenerator (range ∘ upperBase.upper) (range ∘ upperData.third)
          upperBase.basepoint J₂ θ) ∧
        ∀ θ, IsTopGenerator (range ∘ upperBase.upper) (range ∘ upperData.third)
            upperBase.basepoint J₂ θ →
          HoldsForGenericTriangleFamily (range ∘ upperBase.lower) (range ∘ upperBase.upper)
            (range ∘ upperData.third) upperData.marked upperData.nearDiagonal upperData.metric J J₂
            K fun A => ∀ n, (upperStep f s hJ hK).coefficient A θ (upperSource s) (upperTarget s)
              n = if n = 0 then 1 else 0 := by
  set Δ := tripleData upperData (by norm_num [upperBase, diagramAt])
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨G, hG, hGd, hGP⟩ := holdsForGenericPath_isTopGenerator_finger
    (upperData.exists_isNearlySymmetric.imp fun _ h => h.2.1)
    (Δ.pairData 1 2 h12).meetsEveryRegion (Δ.w_mem 0)
    (Δ.pairData 1 2 h12).disjoint_closure upperTheta.2
  refine ⟨G, hG, hGd, fun J₂ h₂ => ⟨⟨_, (hGP J₂ h₂ _).2 rfl⟩, fun θ hθ T hT => ?_⟩⟩
  obtain rfl := (hGP J₂ h₂ θ).1 hθ
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hL : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      ((![J, J₂.1, K] : Fin 3 → upperBase.StructurePath) m) :=
    Fin.forall_fin_succ.2 ⟨hJ, Fin.forall_fin_succ.2 ⟨J₂.2.1, Fin.forall_fin_one.2 hK⟩⟩
  obtain ⟨hex, G', hG', hGd', hGP'⟩ := holdsForGenericTriangleFamily_regular Δ (i := 0) (j := 1)
    (l := 2) (by decide) (by decide) (by decide) (p := 4) (by norm_num) (by norm_num) hL T hT
  refine ⟨hex, G', hG', hGd', fun A hA n => ?_⟩
  obtain ⟨T', hA', hreg⟩ := hGP' A hA
  obtain ⟨u, k, hk, -⟩ := exists_unique_triangle_finger
  have hv := ((hk k u).2 ⟨rfl, rfl⟩).1.vertices_mem.2.2
  have hcarries : Carries (upperStep f s hJ hK).surfaceEquiv vCorner (upperTarget s).1.1 :=
    ⟨fun _ => _, Equiv.refl _, rfl, rfl⟩
  refine (finsum_eq_single _ ⟨vCorner, hv⟩ fun v hne =>
    absurd (Subtype.ext (eq_vCorner v.2)) hne).trans ?_
  refine (if_pos hcarries).trans ((Finsupp.sum_single_index (zero_mul _)).trans
    ((one_mul _).trans ?_))
  refine Eq.trans (congrArg (fun m => triangleLevelCount (S := upperBase.Surface)
    (range ∘ upperBase.lower) (range ∘ upperBase.upper) (range ∘ finger) point A.1 xCorner
    thetaCorner vCorner m) (add_zero n)) ?_
  exact triangleLevelCount_upper _ _ _ _ _ _ _ _ Δ (p := 4) (by norm_num) (by norm_num) hL hA'
    hreg n

variable {f s}

/-- **The map of the finger of the longitude** carries the generator of the standard diagram to that
of the diagram with the finger, at each level. -/
theorem isMap_upperStep_iff (m : upperBase.homology J f (upperBase.spinGenerators s) →ₗ[(ZMod 2)[X]]
    upperImage.homology K f (upperImage.spinGenerators s)) :
    (upperStep f s hJ hK).IsMap m ↔ InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
      fun p : upperBase.spinGenerators s × f.levels => (upperTarget s, p.2)) m := by
  have : CompactSpace upperBase.Surface := inferInstanceAs (CompactSpace AngleTorus)
  refine holdsForGeneric_iff (Jab := fun _ => J) (Jbc := fun J₂ => J₂)
    (upperData.exists_isNearlySymmetric.imp fun _ h => h.1)
    (upperData.exists_isNearlySymmetric.imp fun _ h => h.2.1)
    (holdsForGenericPath_coefficient_upper f s hJ hK) fun θ A hA => ?_
  rw [linearCombination_eq_lmapDomain (x := upperSource s) (fun x => eq_upperSource x)
    (fun y => eq_upperTarget y) hA]

end Upper

section Lower

variable (f : Flavour) (s : baseSphere.SpinClass) {J K : lowerBase.StructurePath}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk lowerData.nearDiagonal
    lowerData.metric J)
  (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk lowerData.nearDiagonal
    lowerData.metric K)

/-- **The coefficients of the finger of the meridian**: for a generic path and a generic family over
the triangle the one from the crossing of the standard circles to that of the finger and the
longitude is one at level difference zero and zero at all others. -/
theorem holdsForGenericPath_coefficient_lower :
    HoldsForGenericPath (a := range ∘ lowerData.third) (b := range ∘ lowerBase.lower)
      (B := lowerData.marked) (V := lowerData.nearDiagonal) (g := lowerData.metric)
      (lowerData.exists_isNearlySymmetric.imp fun _ h => h.2.2) fun J₂ =>
        (∃ θ, IsTopGenerator (range ∘ lowerData.third) (range ∘ lowerBase.lower)
          lowerBase.basepoint J₂ θ) ∧
        ∀ θ, IsTopGenerator (range ∘ lowerData.third) (range ∘ lowerBase.lower)
            lowerBase.basepoint J₂ θ →
          HoldsForGenericTriangleFamily (range ∘ lowerData.third) (range ∘ lowerBase.lower)
            (range ∘ lowerBase.upper) lowerData.marked lowerData.nearDiagonal lowerData.metric J₂ J
            K fun A => ∀ n, (lowerStep f s hJ hK).coefficient A θ (lowerSource s) (lowerTarget s)
              n = if n = 0 then 1 else 0 := by
  set Δ := tripleData lowerData (by norm_num [lowerBase, diagramAt])
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  obtain ⟨G, hG, hGd, hGP⟩ := holdsForGenericPath_isTopGenerator_finger'
    (lowerData.exists_isNearlySymmetric.imp fun _ h => h.2.2)
    (Δ.pairData 2 0 h20).meetsEveryRegion (Δ.w_mem 0)
    (Δ.pairData 2 0 h20).disjoint_closure lowerTheta.2
  refine ⟨G, hG, hGd, fun J₂ h₂ => ⟨⟨_, (hGP J₂ h₂ _).2 rfl⟩, fun θ hθ T hT => ?_⟩⟩
  obtain rfl := (hGP J₂ h₂ θ).1 hθ
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hL : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      ((![J₂.1, J, K] : Fin 3 → lowerBase.StructurePath) m) :=
    Fin.forall_fin_succ.2 ⟨J₂.2.1, Fin.forall_fin_succ.2 ⟨hJ, Fin.forall_fin_one.2 hK⟩⟩
  obtain ⟨hex, G', hG', hGd', hGP'⟩ := holdsForGenericTriangleFamily_regular Δ (i := 2) (j := 0)
    (l := 1) (by decide) (by decide) (by decide) (p := 4) (by norm_num) (by norm_num) hL T hT
  refine ⟨hex, G', hG', hGd', fun A hA n => ?_⟩
  obtain ⟨T', hA', hreg⟩ := hGP' A hA
  obtain ⟨u, k, hk, -⟩ := exists_unique_triangle_finger'
  have hv := ((hk k u).2 ⟨rfl, rfl⟩).1.vertices_mem.2.2
  have hcarries : Carries (lowerStep f s hJ hK).surfaceEquiv lowerVCorner (lowerTarget s).1.1 :=
    ⟨fun _ => _, Equiv.refl _, rfl, rfl⟩
  refine (finsum_eq_single _ ⟨lowerVCorner, hv⟩ fun v hne =>
    absurd (Subtype.ext (eq_lowerVCorner v.2)) hne).trans ?_
  refine (if_pos hcarries).trans ((Finsupp.sum_single_index (zero_mul _)).trans
    ((one_mul _).trans ?_))
  refine Eq.trans (congrArg (fun m => triangleLevelCount (S := lowerBase.Surface)
    (range ∘ finger') (range ∘ lowerBase.lower) (range ∘ lowerBase.upper) (swap point) A.1
    lowerThetaCorner xCorner lowerVCorner m) (add_zero n)) ?_
  exact triangleLevelCount_lower _ _ _ _ _ _ _ _ Δ (p := 4) (by norm_num) (by norm_num) hL hA'
    hreg n

variable {f s}

/-- **The map of the finger of the meridian** carries the generator of the standard diagram to that
of the diagram with the finger, at each level. -/
theorem isMap_lowerStep_iff (m : lowerBase.homology J f (lowerBase.spinGenerators s) →ₗ[(ZMod 2)[X]]
    lowerImage.homology K f (lowerImage.spinGenerators s)) :
    (lowerStep f s hJ hK).IsMap m ↔ InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
      fun p : lowerBase.spinGenerators s × f.levels => (lowerTarget s, p.2)) m := by
  have : CompactSpace lowerBase.Surface := inferInstanceAs (CompactSpace AngleTorus)
  refine holdsForGeneric_iff (Jab := fun J₂ => J₂) (Jbc := fun _ => J)
    (lowerData.exists_isNearlySymmetric.imp fun _ h => h.2.2)
    (lowerData.exists_isNearlySymmetric.imp fun _ h => h.1)
    (holdsForGenericPath_coefficient_lower f s hJ hK) fun θ A hA => ?_
  rw [linearCombination_eq_lmapDomain (x := lowerSource s) (fun x => eq_lowerSource x)
    (fun y => eq_lowerTarget y) hA]

end Lower

end FurtherNotions.GenusOneTriangles

end
