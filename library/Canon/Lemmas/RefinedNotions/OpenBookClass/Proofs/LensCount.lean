/-
One disc in the lens between the falling and the returning longitude.
-/
import Canon.Lemmas.FloerApplications.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LensClass
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LensDiscs

/-!
# The count of a lens

For every path of almost complex structures near the complex structure the classes with the domain
of a lens have one orbit of discs from the generator where the wound longitude falls to the radius
to the one where it returns.  At the complex structure all discs below the lens are lens discs,
these differ by translations, and they are regular; so their number persists.

## Main result

* `RefinedNotions.OpenBookClass.eventually_ncard_lens`: the count.
-/

open Set Metric Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.Surgery Manifold3
open Complex (I)
open scoped Manifold Topology Real ENNReal

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {D : PointedDiagram} (A : AnalyticData D)

/-- A disc of the complex structure avoids the points off the curves where a domain vanishes that
bounds its multiplicities at the marked points. -/
theorem notMem_points_of_le_marked {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    {p q : SymmetricProductSpace D.Surface D.d}
    {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q}
    (hχ : ∀ z ∈ A.marked, ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z χ n → n ≤ f z)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q χ) {r : D.Surface}
    (hr : r ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (h0 : f r = 0)
    (z : closedBall (0 : ℂ) 1) : r ∉ SymmetricProductSpace.points (u z) := by
  obtain ⟨F, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨g, hg, hpos⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV
    A.isPath_complexStructurePath.2.1 hu
  have hr' : r ∉ ⋃ k, range (D.lower k) ∪ range (D.upper k) := by rwa [iUnion_union_distrib]
  obtain ⟨s, hs, hsc⟩ := A.meetsEveryRegion r hr'
  have hmem : s ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun hm =>
    connectedComponentIn_subset _ _ hsc (by rwa [iUnion_union_distrib])
  have key : ∀ {a b : SymmetricProductSpace D.Surface D.d}
      {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b}
      {h : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ h → h s = h r :=
    fun {a b ψ h} hh => ((hh s hmem _).1 (CLS.hasClassMultiplicity_of_mem_connectedComponentIn
      (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hr' hsc
      ((hh r hr _).2 rfl))).symm
  have h1 := hχ s hs _ ((hg s hmem _).2 rfl)
  rw [key hg, key hf, h0] at h1
  have h2 := (hg r hr 0).2 (le_antisymm h1 (hpos r hr)).symm
  obtain ⟨-, hW, rfl, hol⟩ := hu
  exact Stab.notMem_points_of_multiplicity_zero
    (fun k hk => hr' (mem_iUnion.2 ⟨k, Or.inl hk⟩)) (fun k hk => hr' (mem_iUnion.2 ⟨k, Or.inr hk⟩))
    ⟨univ, isOpen_univ, fun _ _ => trivial, fun _ _ _ _ _ => rfl⟩ hW hol h2 z

section Diagram

variable {n k : ℕ} {F : WindingFrame D.Surface D.d} (hl : D.lower = F.lower)
  (hu : D.upper = F.wound (bumpShift n)) {σ : Fin D.d → Circle}
  (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n) {x y : D.Generator}
  (hx : x.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j))
  (hy : y.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.returnTuple n σ k j))

include hl hu hσ hk

/-- **Discs below a lens.**  The discs of the complex structure whose multiplicities at the marked
points are at most those of a lens are lens discs. -/
theorem exists_isLensDisc_of_le_marked
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ
      (lensMultiplicity F n (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k)))
    {p q : SymmetricProductSpace D.Surface D.d}
    {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q}
    (hχ : ∀ z ∈ A.marked, ∀ m, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z χ m →
      m ≤ lensMultiplicity F n (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k) z)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hm : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q χ) (hne : ∃ z z', u z ≠ u z') :
    ∃ τ m w, IsCrossingTuple (range ∘ F.lower) F.core τ ∧ m < n ∧
      IsLensDisc F n (F.turnsAt (τ F.μ) m) w ∧ ∀ z, u z = SymmetricProductSpace.mk
        (update (fun j => F.wound (bumpShift n) j (τ j)) F.μ (F.band F.μ (w z))) := by
  obtain ⟨e, he⟩ := hσ
  obtain ⟨-, hW, -, hJ⟩ := id hm
  have havoid := fun r hr h0 => notMem_points_of_le_marked A hf hχ hm (r := r) hr h0
  rw [hl, hu] at hW havoid
  exact exists_isLensDisc F (F.turnsAt_mem_Ioo (he F.μ) hk) hW hJ hne havoid

include A hx hy in
/-- **One orbit at the complex structure.** -/
theorem iUnion_unparametrizedModuli_lens
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ
      (lensMultiplicity F n (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k)))
    {w : ℂ → ℝ × ℝ} (hw : IsLensDisc F n (F.turnsAt (σ F.μ) k) w)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (huw : ∀ z, u z = SymmetricProductSpace.mk
      (update (fun j => F.wound (bumpShift n) j (σ j)) F.μ (F.band F.μ (w z))))
    (hm : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ) :
    (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ
          (lensMultiplicity F n (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k))),
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) StandardDisk.smulI
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ) =
      {{u' | IsTranslate u u'}} := by
  obtain ⟨J, ⟨-, hoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  refine Subset.antisymm (fun O hO => ?_)
    (singleton_subset_iff.2 (mem_iUnion₂.2 ⟨φ, hf, u, hm, rfl⟩))
  obtain ⟨ψ, hψ, u', hm', rfl⟩ := mem_iUnion₂.1 hO
  obtain ⟨hb, ht, -⟩ := hm'.2.choose
  have hxy : x.1 ≠ y.1 := by
    rw [hx, hy]
    exact fun h => F.fallTuple_ne_returnTuple hσ hσ hk hk (eq_of_mk_wound h)
  obtain ⟨τ, m, w', hτ, hmn, hw', huw'⟩ := exists_isLensDisc_of_le_marked A hl hu hσ hk hf
    (fun z hz m hzm => ((hψ z (fun h => Set.disjoint_left.1 hoff hz
      (by rwa [iUnion_union_distrib])) m).1 hzm).le) hm'
    ⟨⟨-I, by simp⟩, ⟨I, by simp⟩, by rwa [hb _ rfl, ht _ rfl]⟩
  have h1 := (hw'.isWhitneyDisk hτ hmn huw').1 ⟨-I, by simp⟩ rfl
  rw [hb _ rfl, hx] at h1
  obtain ⟨rfl, rfl⟩ := F.fallTuple_inj hσ hτ hk hmn (eq_of_mk_wound h1)
  obtain ⟨e, he⟩ := hσ
  obtain ⟨c, hc, hcw⟩ := hw.exists_translate (F.turnsAt_mem_Ioo (he F.μ) hk) hw'
  exact IsTranslate.setOf_eq ⟨c, hc, fun z z' h => by rw [huw, huw', hcw z z.2 z' z'.2 h]⟩

include hx hy in
/-- **The count of a lens.**  For every path near the complex structure the classes with the domain
of a lens have one orbit of discs from the generator where the wound longitude falls to the radius
to the one where it returns. -/
theorem eventually_ncard_lens
    (hw : ∀ m, lensMultiplicity F n (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k) (D.w m) = 0) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
          (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ
            (lensMultiplicity F n (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k))),
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard = 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨φ, hf, hμ, w, u, hlens, huw, hm⟩ := exists_isDomain_lens hl hu hσ hk hx hy
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y ⟨_, A.isPath_complexStructurePath⟩ u
    ⟨hm.2.choose, hm.2.choose_spec.2⟩
  obtain ⟨W, hW⟩ : ∃ W : ℂ → (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d,
      NICE.IsVariationFamily (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u W := by
    obtain ⟨e, he⟩ := id hσ
    obtain ⟨-, ⟨hb, ht, -⟩, -⟩ := id hm
    have h := hlens.exists_isVariationFamily hσ hk (hlens.injOn (F.turnsAt_mem_Ioo (he F.μ) hk))
      huw (hb _ rfl) (ht _ rfl) hsm hends
    rwa [← hl, ← hu] at h
  obtain ⟨h1, h2⟩ := NICE.ncard_eq_one_and_isRegularDisc A hp hp'
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A))
    (iUnion_unparametrizedModuli_lens A hl hu hσ hk hx hy hf hlens huw hm) hW
  refine FarFloer.SuturedNotTaut.eventually_ncard_eq_one A hp hp' hf hw hμ
    (fun χ hχ u' hm' hne ν hν => ?_) h1 h2
  obtain ⟨τ, m, w', hτ, hmn, hw', huw'⟩ :=
    exists_isLensDisc_of_le_marked A hl hu hσ hk hf hχ hm' hne
  obtain ⟨-, hWd, rfl, -⟩ := hm'
  exact ((TR.existsUnique_isMaslovIndex (x := ⟨_, (ends_mem_tori hWd).1⟩)
    (y := ⟨_, (ends_mem_tori hWd).2⟩) _).unique
    (isMaslovIndex_of_isLensDisc hl hu hτ hmn hw' huw' hWd) hν).le

end Diagram

end RefinedNotions.OpenBookClass

end
