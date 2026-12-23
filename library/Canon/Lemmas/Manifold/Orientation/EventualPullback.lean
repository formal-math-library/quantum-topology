/-
Orientability of a manifold mapped locally diffeomorphically into orientable manifolds by a
family of maps.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Orientability from an eventual family of immersions

Let `F i : M → M' i` be maps into orientable manifolds, indexed along a filter, such that near
every point of `M` the maps are eventually of class `C¹` with bijective differentials.  Then `M`
is orientable: on a connected open set the pulled-back orientations take only two values, so along
an ultrafilter they are eventually constant, and the eventual values are locally constant.

* `Manifold.CarriesOrientation.eq_left`: the orientation carried to a given one is unique.
* `Manifold.IsOrientableB.of_eventually_bijective_mfderiv`: the criterion.
-/

open Set Filter
open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold

/-- A linear map carries at most one orientation to a given orientation. -/
theorem CarriesOrientation.eq_left {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {v w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {L : E →L[ℝ] E'}
    (hv : CarriesOrientation v w' L) (hw : CarriesOrientation w w' L) : v = w := by
  obtain ⟨A, hA, hAv⟩ := hv
  obtain ⟨A', hA', hAw⟩ := hw
  obtain rfl : A = A' := LinearEquiv.ext fun u => (hA u).trans (hA' u).symm
  exact (_root_.Orientation.map (Fin (finrank ℝ E)) A).injective
    ((_root_.Orientation.reindex ℝ E' (finCongr A.finrank_eq)).injective (hAv.trans hAw.symm))

universe u v u'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {ι : Type*} {M' : ι → Type*} [∀ i, TopologicalSpace (M' i)] [∀ i, ChartedSpace H' (M' i)]
  [∀ i, IsManifold I' 1 (M' i)]

/-- A manifold with maps into orientable manifolds that are, near each of its points, eventually
of class `C¹` with bijective differentials is orientable. -/
theorem IsOrientableB.of_eventually_bijective_mfderiv [LocallyConnectedSpace M] {l : Filter ι}
    [l.NeBot] (hM' : ∀ i, IsOrientableB I' (M' i)) (F : ∀ i, M → M' i)
    (hF : ∀ x, ∃ s ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ s,
      ContMDiffAt I I' 1 (F i) y ∧ Function.Bijective (mfderiv I I' (F i) y)) :
    IsOrientableB I M := by
  let o' := fun i => (hM' i).some
  let 𝒰 := Ultrafilter.of l
  have key : ∀ x₀ : M, ∃ O : TopologicalSpace.Opens M, x₀ ∈ O ∧ ∃ oO : Orientation I O,
      ∀ᶠ i in (𝒰 : Filter ι), ∀ y : O,
        CarriesOrientation (E := E) (E' := E') (oO.toFun y) ((o' i).toFun (F i y))
          (mfderiv I I' (F i) y) := by
    intro x₀
    obtain ⟨s, hs, hev⟩ := hF x₀
    let O : TopologicalSpace.Opens M :=
      ⟨connectedComponentIn (interior s) x₀, isOpen_interior.connectedComponentIn⟩
    have hOs : (O : Set M) ⊆ s :=
      (connectedComponentIn_subset _ _).trans interior_subset
    have : PreconnectedSpace O := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    refine ⟨O, mem_connectedComponentIn (mem_interior_iff_mem_nhds.2 hs), ?_⟩
    have hpull : ∀ᶠ i in (𝒰 : Filter ι), ∃ oi : Orientation I O, ∀ y : O,
        CarriesOrientation (E := E) (E' := E') (oi.toFun y) ((o' i).toFun (F i y))
          (mfderiv I I' (F i) y) := by
      filter_upwards [hev.filter_mono (Ultrafilter.of_le l)] with i hi
      have hd : ∀ y : O, mfderiv I I' (F i ∘ Subtype.val) y = mfderiv I I' (F i) (y : M) := by
        intro y
        rw [mfderiv_comp y ((hi y (hOs y.2)).1.mdifferentiableAt one_ne_zero)
          ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)]
        ext v
        exact congrArg (mfderiv I I' (F i) (y : M))
          (DFunLike.congr_fun (mfderiv_opens_subtype_val O y) v)
      have hf : ContMDiff I I' 1 (F i ∘ Subtype.val : O → M' i) := fun y =>
        (hi y (hOs y.2)).1.comp y (contMDiff_subtype_val y)
      have hf' : ∀ y : O, Function.Bijective (mfderiv I I' (F i ∘ Subtype.val : O → M' i) y) :=
        fun y => by
          rw [hd y]
          exact (hi y (hOs y.2)).2
      refine ⟨(o' i).comap _ hf hf', fun y => ?_⟩
      rw [← hd y]
      exact (Orientation.preserves_iff_carriesOrientation _ _ _).1
        (Orientation.preserves_comap (o' i) _ hf hf') y
    obtain ⟨j, oj, -⟩ := hpull.exists
    have hor : ∀ᶠ i in (𝒰 : Filter ι),
        (∀ y : O, CarriesOrientation (E := E) (E' := E') (oj.toFun y) ((o' i).toFun (F i y))
          (mfderiv I I' (F i) y)) ∨
        ∀ y : O, CarriesOrientation (E := E) (E' := E') ((-oj).toFun y) ((o' i).toFun (F i y))
          (mfderiv I I' (F i) y) := by
      filter_upwards [hpull] with i ⟨oi, hi⟩
      rcases Orientation.eq_or_eq_neg oi oj with rfl | rfl
      · exact Or.inl hi
      · exact Or.inr hi
    rcases Ultrafilter.eventually_or.1 hor with h | h
    · exact ⟨oj, h⟩
    · exact ⟨-oj, h⟩
  choose O hxO oO hoO using key
  refine ⟨⟨fun x => (oO x).toFun ⟨x, hxO x⟩, fun x₀ => ?_⟩⟩
  have hagree : ∀ z : O x₀,
      (oO (z : M)).toFun ⟨z, hxO z⟩ = (oO x₀).toFun z := by
    intro z
    obtain ⟨i, h1, h2⟩ := ((hoO (z : M)).and (hoO x₀)).exists
    exact CarriesOrientation.eq_left (E := E) (E' := E') (h1 ⟨z, hxO z⟩) (h2 z)
  rw [← (O x₀).2.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x₀, hxO x₀⟩, Filter.eventually_map]
  filter_upwards [(oO x₀).locally_const ⟨x₀, hxO x₀⟩] with z hz
  obtain ⟨A, hA, hAo⟩ := hz
  refine ⟨A, fun v => (hA v).trans
    (DFunLike.congr_fun (tangentCoordChange_opens (I := I) (O x₀) z ⟨x₀, hxO x₀⟩) v), ?_⟩
  exact (congrArg (_root_.Orientation.map (Fin (finrank ℝ E)) A) (hagree z)).trans hAo

end Manifold
