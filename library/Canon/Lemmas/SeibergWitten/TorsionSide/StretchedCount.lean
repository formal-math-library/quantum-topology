/-
From the count of one datum to the invariants of a structure.
-/
import Canon.Lemmas.SeibergWitten.Chambers.Reduction
import Canon.Lemmas.SeibergWitten.Invariance.Count
import Canon.Lemmas.SeibergWitten.MengTaubes.Assembly
import Canon.Lemmas.SeibergWitten.Reduction.SameDirection

/-!
# The count of one datum determines the invariant

For first Betti number one the count is constant in a chamber, since two perturbations of one
chamber are joined by a path of data off the wall.  So the count of one datum, for instance of a
long stretched neck, is the only value of the invariant of its structure, and every datum in the
chamber has it.  For first Betti number at least two the same holds without chambers.

## Main results

* `SeibergWitten.TorsionSide.exists_count_eq_of_chamber`: two counts of one chamber.
* `SeibergWitten.TorsionSide.isChamberInvariant_iff_eq_of_count`: the invariant from one count.
* `SeibergWitten.TorsionSide.isMonopoleCount_of_isDatum`: the count of every datum.
* `SeibergWitten.TorsionSide.isInvariant_iff_eq_of_count`: first Betti number at least two.
-/

universe u

open Set AlgebraicTopology CategoryTheory Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.TorsionSide

section Congr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

/-- Suitability and counts of equal data are the same. -/
theorem isSuitable_and_isMonopoleCount_congr {e e' : Fin 3 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
    {u u' : (x : M) → TangentSpace I x} {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₁ : e = e') (h₂ : u = u') (h₃ : η = η') (k : ℕ) (n : ℤ) :
    (IsSuitable he u k η ↔ IsSuitable he' u' k η') ∧
      (IsMonopoleCount he u η n ↔ IsMonopoleCount he' u' η' n) := by
  subst h₁ h₂ h₃
  exact ⟨Iff.rfl, Iff.rfl⟩

end Congr

section Chamber

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation I M}
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
  {e e' : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (x : M) → TangentSpace I x} {k : ℕ}
  {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Two counts in one chamber agree**, for all frames of the orientation and all homologous
fields. -/
theorem exists_count_eq_of_chamber (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (huu' : SmoothEulerStructure.Homologous I u u')
    (hη : IsSuitable he u k η) (hp : η ∈ IsChamberInvariant.positiveChamber o he u k t)
    (hη' : IsSuitable he' u' k η')
    (hp' : η' ∈ IsChamberInvariant.positiveChamber o he' u' k t) :
    ∃ n : ℤ, (∀ m : ℤ, IsMonopoleCount he u η m ↔ m = n) ∧
      ∀ m : ℤ, IsMonopoleCount he' u' η' m ↔ m = n := by
  have hu := hη.2.2.2
  have hu' := hη'.2.2.2
  refine Chambers.exists_count_eq_of_mem_positiveChamber o (fun x =>
    det_frameMatrix_pos_of_orientation_eq he he' _ x ((ho x).trans (ho' x).symm))
    hu.1 hu.2 hu'.1 hu'.2 huu' hη hη' hp' fun e'' he'' η'' hpos hs hp'' n n' hn hn' => ?_
  obtain ⟨v, hv, hv0, huv, hdir⟩ := exists_homologous_direction_eq he he'' hpos hu.1 hu.2
  obtain ⟨h5, h6⟩ := isSuitable_and_isMonopoleCount_iff_of_homologous (he := he'')
    finrank_euclideanSpace_fin hu.1 hu.2 hv hv0 huv k η''
  have hp₁ : η'' ∈ IsChamberInvariant.positiveChamber o he'' v k t := by
    rwa [← Chambers.positiveChamber_eq_of_homologous o (fun x => (hpos x).det_pos) hu.1 hu.2 hv
      hv0 huv k]
  obtain ⟨P, hfs, hP, hres, h0, hv₀, hη₀, h1, hv₁, hη₁⟩ :=
    Chambers.exists_pathData_of_mem_positiveChamber o hb ht ho hu.1 hu.2 hpos hv hv0
      (funext hdir) hp hp₁
  obtain ⟨hs₀, hn₀⟩ := isSuitable_and_isMonopoleCount_congr
    (he := P.isFrame 0) (he' := he) h0 hv₀ hη₀ k n
  obtain ⟨hs₁, hn₁⟩ := isSuitable_and_isMonopoleCount_congr
    (he := P.isFrame 1) (he' := he'') h1 hv₁ hη₁ k n'
  exact P.count_eq finrank_euclideanSpace_fin hfs hP hres zero_lt_one (hs₀.2 hη)
    (hs₁.2 (h5.1 hs)) (hn₀.2 hn) (hn₁.2 ((h6 n').1 hn'))

end Chamber

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
  {e e' : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
  {he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (x : M) → TangentSpace (𝓡∂ 3) x} {k : ℕ}
  {η η' : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ}

omit [SecondCountableTopology M] in
/-- **The chamber invariant from one count.** -/
theorem isChamberInvariant_iff_eq_of_count (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t)
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡∂ 3) x))
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hS : SmoothEulerStructure.mk u hu = S)
    (hp : ∀ k, η ∈ IsChamberInvariant.positiveChamber o he u k t)
    (hη : ∀ k, IsSuitable he u k η) {n : ℤ} (hn : IsMonopoleCount he u η n) (m : ℤ) :
    IsChamberInvariant o S t m ↔ m = n := by
  constructor
  · rintro ⟨-, -, η₁, -, e₁, he₁, u₁, hu₁, -, ho₁, -, hS₁, hp₁, hη₁, hm⟩
    obtain ⟨N, hN, hN₁⟩ := exists_count_eq_of_chamber hb ht ho ho₁
      (Quotient.exact (hS.trans hS₁.symm)) (hη 2) (hp 2) (hη₁ 2) (hp₁ 2)
    rw [(hN₁ m).1 hm, (hN n).1 hn]
  · rintro rfl
    exact ⟨inferInstance, ⟨hb, ht⟩, η, g, e, he, u, hu, hg, ho, (hη 0).2.2.2.1, hS, hp, hη, hn⟩

omit [SecondCountableTopology M] in
/-- **The count of every datum in the chamber from one count.** -/
theorem isMonopoleCount_of_isDatum (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t)
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u}
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hS : SmoothEulerStructure.mk u hu = S)
    (hp : ∀ k, η ∈ IsChamberInvariant.positiveChamber o he u k t)
    (hη : ∀ k, IsSuitable he u k η) {n : ℤ} (hn : IsMonopoleCount he u η n)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡∂ 3) x)}
    {l : ℕ} (hD : MengTaubes.IsDatum o S g he' u' l)
    (hp' : η' ∈ IsChamberInvariant.positiveChamber o he' u' l t)
    (hη' : IsSuitable he' u' l η') : IsMonopoleCount he' u' η' n := by
  obtain ⟨ho', -, -, -, ⟨hu', hS'⟩, -⟩ := hD
  obtain ⟨N, hN, hN'⟩ := exists_count_eq_of_chamber hb ht ho ho'
    (Quotient.exact (hS.trans hS'.symm)) (hη l) (hp l) hη' hp'
  exact (hN' n).2 ((hN n).1 hn)

omit [SecondCountableTopology M] in
/-- **The invariant from one count** when the first Betti number is at least two. -/
theorem isInvariant_iff_eq_of_count (hb : 2 ≤ bettiNumber 1 M)
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡∂ 3) x))
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hS : SmoothEulerStructure.mk u hu = S)
    (hη : ∀ k, IsSuitable he u k η) {n : ℤ} (hn : IsMonopoleCount he u η n) (m : ℤ) :
    IsInvariant o S m ↔ m = n := by
  constructor
  · rintro ⟨-, -, η₁, -, e₁, he₁, u₁, hu₁, -, ho₁, hu₁s, hS₁, hη₁, hm⟩
    obtain ⟨N, hN, hN₁⟩ := exists_count_eq_of_two_le_bettiNumber finrank_euclideanSpace_fin hb he₁
      (fun x => det_frameMatrix_pos_of_orientation_eq he he₁ _ x ((ho x).trans (ho₁ x).symm))
      (hη 2).2.2.2.1 (hη 2).2.2.2.2 hu₁s (hη₁ 2).2.2.2.2
      (Quotient.exact (hS.trans hS₁.symm)) (hη 2) (hη₁ 2)
    rw [(hN₁ m).1 hm, (hN n).1 hn]
  · rintro rfl
    exact ⟨inferInstance, lt_of_lt_of_le (by norm_num) hb, η, g, e, he, u, hu, hg, ho,
      (hη 0).2.2.2.1, hS, hη, hn⟩

end SeibergWitten.TorsionSide
