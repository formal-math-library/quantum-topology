import Canon.AlgebraicGeometry.GromovWitten.TautologicalPullback
import Canon.Lemmas.FurtherNotions.StableMap.ConstantMap
import Canon.Lemmas.StatementNotions.GromovWitten.TailMaps
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The automorphisms of a curve with a contracted tail

A map from a curve to the projective line that is constant on a line at the end of the curve has
infinitely many automorphisms: the translations of the line that fix the node.

## Main results

* `StatementNotions.GromovWitten.infinite_automorphisms_of_section`.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial FurtherNotions.StableMap

attribute [local instance] MvPolynomial.gradedAlgebra

namespace StatementNotions.GromovWitten

/-- The points outside a chart of the projective line are equal. -/
theorem eq_of_notMem_standardChart {i : Fin 2} {x y : (projectiveLine ℂ).left}
    (hx : x ∉ GromovWitten.standardChart ℂ i) (hy : y ∉ GromovWitten.standardChart ℂ i) :
    x = y := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, i = j + 1 := ⟨i + 1, by fin_cases i <;> rfl⟩
  have key {x : (projectiveLine ℂ).left} (hx : x ∉ GromovWitten.standardChart ℂ (j + 1)) :
      ∃ v : PrimeSpectrum (MvPolynomial (Fin 1) ℂ), projectiveLine.chart ℂ j v = x ∧
        v.asIdeal = RingHom.ker (eval fun _ : Fin 1 => (0 : ℂ)) := by
    replace hx : x ∉ (projectiveLine.chart ℂ (j + 1)).opensRange := by
      rwa [projectiveLine.opensRange_chart]
    obtain ⟨m, hm⟩ := TopologicalSpace.Opens.mem_iSup.1
      ((projectiveLine.iSup_opensRange_chart ℂ).ge (Set.mem_univ x))
    obtain rfl | rfl : m = j ∨ m = j + 1 := by fin_cases j <;> fin_cases m <;> simp
    · obtain ⟨v, rfl⟩ := hm
      rw [chart_mem_opensRange_iff, not_not] at hx
      exact ⟨v, rfl, (projectiveLine.X_sub_C_mem_iff ℂ 0 v).1 (by simpa using hx)⟩
    · exact absurd hm hx
  obtain ⟨v, rfl, hv⟩ := key hx
  obtain ⟨w, rfl, hw⟩ := key hy
  rw [PrimeSpectrum.ext (hv.trans hw.symm)]

/-- A translation of the projective line fixes every point outside the chart that it preserves. -/
theorem shearMap_apply_of_notMem (c : ℂ) {i : Fin 2} {x : (projectiveLine ℂ).left}
    (hx : x ∉ GromovWitten.standardChart ℂ i) : projectiveLine.shearMap c i x = x := by
  refine eq_of_notMem_standardChart (fun h => hx ?_) hx
  change x ∈ Proj.basicOpen (grading 1 ℂ) (projectiveLine.shear c i (X i)) at h
  rwa [projectiveLine.shear_X_self] at h

variable {C : Scheme.{0}}

/-- **A map that is constant on a line at the end of a curve has infinitely many automorphisms.** -/
theorem infinite_automorphisms_of_section (φ : C ⟶ (projectiveLine ℂ).left)
    [IsProper (φ ≫ (projectiveLine ℂ).hom)] [IsReduced C] (ζ : C ⟶ (projectiveLine ℂ).left)
    (e : (projectiveLine ℂ).left ⟶ C)
    (hζ : ζ ≫ (projectiveLine ℂ).hom = φ ≫ (projectiveLine ℂ).hom) (he : e ≫ ζ = 𝟙 _) {Z : Set C}
    (hZ : IsClosed Z) (hcov : Z ∪ Set.range e = Set.univ)
    (hZp : ∀ z ∈ Z, ζ z ∉ GromovWitten.standardChart ℂ 1) {p : (projectiveLine ℂ).left}
    (hp : ∀ y, φ (e y) = p) : Infinite {m : C ≅ C // m.hom ≫ φ = φ} := by
  have := projectiveLine.isSmoothProjectiveCurve_hom ℂ
  have := ClassicalLanglands.CurveBridge.isIntegral (projectiveLine ℂ).hom
  let f := φ ≫ (projectiveLine ℂ).hom
  let σ (c : ℂ) := projectiveLine.shearMap c 1
  have hσ (c : ℂ) : σ c ≫ (projectiveLine ℂ).hom = (projectiveLine ℂ).hom :=
    projectiveLine.shearMap_hom c 1
  have hζe (y) : ζ (e y) = y := by
    rw [← Scheme.Hom.comp_apply, he]
    rfl
  have hep : e ≫ f = (projectiveLine ℂ).hom := by
    rw [show f = ζ ≫ (projectiveLine ℂ).hom from hζ.symm, reassoc_of% he]
  have key (c : ℂ) : ∃ m : C ⟶ C, m ≫ f = f ∧ (∀ z ∈ Z, IsClosed {z} → m z = z) ∧
      ∀ y, IsClosed {y} → m (e y) = e (σ c y) := by
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ ∉ GromovWitten.standardChart ℂ 1 :=
      ⟨projectiveLine.chartPoint ℂ 0 0 default, fun h => by
        have h' := (projectiveLine.chartPoint_mem_opensRange_succ ℂ 0 0).1 (by
          rw [projectiveLine.opensRange_chart]
          exact h)
        exact h' rfl⟩
    exact exists_hom_of_section f (projectiveLine ℂ).hom ζ e hζ he hZ hcov
      (fun z hz => eq_of_notMem_standardChart (hZp z hz) hp₀) (hσ c)
      (shearMap_apply_of_notMem c hp₀)
  choose m hm hmZ hme using key
  have hcase {x : C} (hx : IsClosed {x}) : x ∈ Z ∨ ∃ y, IsClosed {y} ∧ e y = x := by
    rcases (Set.ext_iff.1 hcov x).2 trivial with h | ⟨y, rfl⟩
    · exact .inl h
    · have h := hx.preimage e.continuous
      rw [← Set.image_singleton, Set.preimage_image_eq _ (Function.LeftInverse.injective hζe)] at h
      exact .inr ⟨y, h, rfl⟩
  have hσy (c : ℂ) {y} (hy : IsClosed {y}) : IsClosed {σ c y} := by
    simpa using (σ c).homeomorph.isClosedMap _ hy
  have : IsProper f := ‹_›
  have hinv (c : ℂ) : m c ≫ m (-c) = 𝟙 C := by
    have h1 : (m c ≫ m (-c)) ≫ f = f := by rw [Category.assoc, hm, hm]
    have : LocallyOfFiniteType ((m c ≫ m (-c)) ≫ f) := by rw [h1]; infer_instance
    refine ext_of_apply_eq f Set.univ isClosed_univ.isLocallyClosed dense_univ (fun x _ hx => ?_)
      (h1.trans (Category.id_comp f).symm)
    rw [Scheme.Hom.comp_apply]
    rcases hcase hx with h | ⟨y, hy, rfl⟩
    · rw [hmZ c x h hx, hmZ (-c) x h hx]
      rfl
    · rw [hme c y hy, hme (-c) _ (hσy c hy), ← Scheme.Hom.comp_apply (σ c),
        projectiveLine.shearMap_comp]
      rfl
  have hφ (c : ℂ) : m c ≫ φ = φ := by
    have h1 : (m c ≫ φ) ≫ (projectiveLine ℂ).hom = f := by rw [Category.assoc]; exact hm c
    have : LocallyOfFiniteType ((m c ≫ φ) ≫ (projectiveLine ℂ).hom) := by rw [h1]; infer_instance
    refine ext_of_apply_eq (projectiveLine ℂ).hom Set.univ isClosed_univ.isLocallyClosed dense_univ
      (fun x _ hx => ?_) h1
    rw [Scheme.Hom.comp_apply]
    rcases hcase hx with h | ⟨y, hy, rfl⟩
    · rw [hmZ c x h hx]
    · rw [hme c y hy, hp, hp]
  refine .of_injective (fun c : ℂ => (⟨⟨m c, m (-c), hinv c, by simpa using hinv (-c)⟩, hφ c⟩ :
    {m : C ≅ C // m.hom ≫ φ = φ})) fun c d h => ?_
  have h1 : m c = m d := congrArg (fun a => a.1.hom) h
  refine shearMap_injective ℂ 1 (ext_of_apply_eq (projectiveLine ℂ).hom Set.univ
    isClosed_univ.isLocallyClosed dense_univ (fun y _ hy => ?_) ((hσ c).trans (hσ d).symm))
  refine Function.LeftInverse.injective hζe ?_
  rw [← hme c y hy, h1, hme d y hy]

end StatementNotions.GromovWitten
