import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetWindows
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced
import Canon.Lemmas.SatakeTheory.PointWindow.LiftedPoints
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Descent.OpenClassicalPoints

/-!
# Smooth families of loops through the points of the lattice ambient

Through each point of the lattice ambient of level `N` there is a smooth affine scheme over it that
either avoids the closure of the points with loops of level `N` or consists of loops of level `N`.

## Main results

* `SatakeTheory.MainEquivalence.exists_smooth_range_subset_closure`: smooth affine schemes in the
  closures of points.
* `SatakeTheory.MainEquivalence.exists_smooth_loopPointOver`: smooth families of loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  SatakeTheory.OneLabel
open SatakeTheory.SmoothCrystalsLight (openPoint)

namespace SatakeTheory.MainEquivalence

attribute [local instance] DerivedGeometry.sectionsAlgebra

/-- Over a perfect field, the closure of each point of a scheme of finite type contains the image of
a smooth affine scheme through the point. -/
theorem exists_smooth_range_subset_closure {k : Type u} [Field k] [PerfectField k]
    {T : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType T.hom] (x : T.left) :
    ∃ (B : CommAlgCat.{u} k) (_ : Algebra.Smooth k B) (b : testScheme B ⟶ T),
      x ∈ Set.range b.left ∧ Set.range b.left ⊆ closure {x} := by
  let J := Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
  have : IsReduced J.subscheme := Scheme.isReduced_subscheme_vanishingIdeal _
  let f := J.subschemeι ≫ T.hom
  have : LocallyOfFiniteType f := inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  have hr : Set.range J.subschemeι = closure {x} := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨y, hx⟩ : x ∈ Set.range J.subschemeι := hr ▸ subset_closure rfl
  have : Nonempty J.subscheme := ⟨y⟩
  obtain ⟨z, hz⟩ := f.dense_smoothLocus_of_perfectField.nonempty
  have hy : y ∈ f.smoothLocus := by
    refine (J.subschemeι.isEmbedding.isInducing.specializes_iff.1 ?_).mem_open f.smoothLocus.2 hz
    exact specializes_iff_mem_closure.2 (hx ▸ hr ▸ ⟨z, rfl⟩)
  let S : Over (Spec (CommRingCat.of k)) := Over.mk (f.smoothLocus.ι ≫ f)
  have : Smooth (f.smoothLocus.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← f.smoothLocus.ι.preimage_smoothLocus_eq f,
      Scheme.Opens.ι_preimage_self]
  have : Smooth S.hom := this
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, -⟩ := S.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (⟨y, hy⟩ : S.left)) isOpen_univ
  let i : S ⟶ T := Over.homMk (f.smoothLocus.ι ≫ J.subschemeι) (Category.assoc _ _ _)
  refine ⟨.of k Γ(S.left, W), smooth_sections hW, openPoint hW ≫ i, ?_, ?_⟩
  · obtain ⟨p, hp⟩ : (⟨y, hy⟩ : S.left) ∈ Set.range hW.fromSpec := hW.range_fromSpec ▸ hyW
    exact ⟨p, (congrArg i.left hp).trans hx⟩
  · rintro _ ⟨p, rfl⟩
    exact hr ▸ ⟨_, rfl⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ρ : MatrixRealisation k H} {N : ℕ}

/-- **Smooth families of loops**: each point of the lattice ambient lies on a smooth affine scheme
that avoids the loops of level `N` or is a family of such loops. -/
theorem exists_smooth_loopPointOver (hH : IsReductive k H) (P : BorelTorus k H Λ)
    (x : (ρ.latticeAmbient N k).left) : ∃ (B : CommAlgCat.{u} k) (_ : Algebra.Smooth k B)
      (b : testScheme B ⟶ ρ.latticeAmbient N k), x ∈ Set.range b.left ∧
        (Set.range b.left ⊆ (closure (ρ.levelPoints N Set.univ))ᶜ ∨
          ∃ (g : LoopGroup k H B) (hg : HasLevel ρ N g), loopPointOver hg = b) := by
  obtain ⟨B, hB, b, ⟨p, hp⟩, hb⟩ := exists_smooth_range_subset_closure x
  let i (f : B) : B ⟶ CommAlgCat.of k (Localization.Away f) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away f))
  suffices h : ∃ f : B, f ∉ p.asIdeal ∧
      (Set.range (testHom (i f) ≫ b).left ⊆ (closure (ρ.levelPoints N Set.univ))ᶜ ∨
        ∃ (g : LoopGroup k H (CommAlgCat.of k (Localization.Away f))) (hg : HasLevel ρ N g),
          loopPointOver hg = testHom (i f) ≫ b) by
    obtain ⟨f, hf, h⟩ := h
    have : Algebra.Smooth B (Localization.Away f) := .of_isLocalization_Away f
    refine ⟨_, .comp k B _, _, ?_, h⟩
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away f))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ f]
      exact hf
    exact ⟨q, hp⟩
  by_cases hx : x ∈ closure (ρ.levelPoints N Set.univ)
  · have := isReduced_of_smooth k B
    obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_point hH P (Over.w b)
      (hb.trans (closure_minimal (Set.singleton_subset_iff.2 hx) isClosed_closure)) p
    exact ⟨f, hf, .inr ⟨g, hg, Over.OverMorphism.ext e⟩⟩
  · obtain ⟨_, ⟨f, rfl⟩, hf, h⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show p ∈ b.left ⁻¹' (closure (ρ.levelPoints N Set.univ))ᶜ from (hp ▸ hx : b.left p ∉ _))
        (isClosed_closure.isOpen_compl.preimage b.left.continuous)
    refine ⟨f, hf, .inl ?_⟩
    rintro _ ⟨q, rfl⟩
    exact h ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩)

end SatakeTheory.MainEquivalence
