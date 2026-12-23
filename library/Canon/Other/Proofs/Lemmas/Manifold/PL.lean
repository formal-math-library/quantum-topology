import Canon.Other.Proofs.Manifold.PL.Basic

/-!
# Lemmas on piecewise-linear maps

Pasting of piecewise-affine maps, elementary examples, and the behaviour of piecewise-linear
maps in charts.
-/

open Set Topology
open scoped Manifold

namespace Canon

section Affine

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {s : Set E}

/-- A continuous map which on every point of a set agrees with one of finitely many affine maps
is piecewise linear there. -/
theorem isPiecewiseAffineOn_of_selection (hf : ContinuousOn f s) (A : Set (E →ᴬ[ℝ] F))
    (hA : A.Finite) (h : ∀ y ∈ s, ∃ g ∈ A, f y = g y) : IsPiecewiseAffineOn f s :=
  ⟨hf, fun _ _ ↦ ⟨s, self_mem_nhdsWithin, A, hA, h⟩⟩

theorem isPiecewiseAffineOn_abs (s : Set ℝ) : IsPiecewiseAffineOn (fun x : ℝ ↦ |x|) s := by
  refine isPiecewiseAffineOn_of_selection continuous_abs.continuousOn
    {ContinuousAffineMap.id ℝ ℝ, (-ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap}
    (Set.toFinite _) fun y _ ↦ ?_
  rcases abs_choice y with h | h
  · exact ⟨_, mem_insert _ _, by simpa using h⟩
  · exact ⟨_, mem_insert_of_mem _ rfl, by simpa using h⟩

theorem IsPiecewiseAffineOn.prodMk {g : E → G} (hf : IsPiecewiseAffineOn f s)
    (hg : IsPiecewiseAffineOn g s) : IsPiecewiseAffineOn (fun x ↦ (f x, g x)) s := by
  refine ⟨hf.1.prodMk hg.1, fun x hx ↦ ?_⟩
  obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x hx
  obtain ⟨V, hV, B, hB, hVB⟩ := hg.2 x hx
  refine ⟨U ∩ V, Filter.inter_mem hU hV, image2 (fun a b ↦ a.prod b) A B,
    hA.image2 _ hB, fun y hy ↦ ?_⟩
  obtain ⟨a, ha, hya⟩ := hUA y hy.1
  obtain ⟨b, hb, hyb⟩ := hVB y hy.2
  exact ⟨a.prod b, mem_image2_of_mem ha hb, by simp [hya, hyb]⟩

/-- On an infinite set near a point, a piecewise-linear map agrees with one affine map at
infinitely many points. -/
theorem IsPiecewiseAffineOn.exists_infinite_eqOn (hf : IsPiecewiseAffineOn f s) {x : E}
    (hx : x ∈ s) (hacc : ∀ U ∈ 𝓝[s] x, U.Infinite) :
    ∃ g : E →ᴬ[ℝ] F, {y | f y = g y}.Infinite := by
  obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x hx
  by_contra! h
  refine hacc U hU ((hA.biUnion fun g _ ↦ h g).subset fun y hy ↦ ?_)
  obtain ⟨g, hg, hyg⟩ := hUA y hy
  exact mem_iUnion₂.2 ⟨g, hg, hyg⟩

/-- An affine map commutes with combinations of total weight one over a finite set. -/
theorem affine_map_finsetSum {ι : Type*} (f : E →ᴬ[ℝ] F) (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) (p : ι → E) :
    f (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i • f (p i) := by
  have h : ∀ x, f x = f.contLinear x + f 0 := fun x ↦ congrFun f.decomp x
  simp only [h (∑ i ∈ s, w i • p i), h (p _), map_sum, map_smul, smul_add,
    Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]

end Affine

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E' → M} {s : Set E'}

theorem mem_plGroupoid_iff {e : OpenPartialHomeomorph H H} :
    e ∈ plGroupoid I ↔
      IsPiecewiseAffineOn (I ∘ e ∘ I.symm) (I.symm ⁻¹' e.source ∩ range I) ∧
      IsPiecewiseAffineOn (I ∘ e.symm ∘ I.symm) (I.symm ⁻¹' e.target ∩ range I) :=
  Iff.rfl

/-- The identity of an open set is piecewise linear. -/
theorem ofSet_mem_plGroupoid {u : Set H} (hu : IsOpen u) :
    OpenPartialHomeomorph.ofSet u hu ∈ plGroupoid I := by
  have h : IsPiecewiseAffineOn (I ∘ id ∘ I.symm) (I.symm ⁻¹' u ∩ range I) :=
    ((plPregroupoid I).id_mem).mono (inter_subset_inter_left _ (preimage_mono (subset_univ u)))
  exact mem_plGroupoid_iff.2 ⟨h, h⟩

/-- In a piecewise-linear manifold a piecewise-linear map is piecewise linear in every chart of
the atlas, not only in the preferred ones. -/
theorem IsPLMapOn.isPiecewiseAffineOn_chart [HasGroupoid M (plGroupoid I)]
    (hf : IsPLMapOn I f s) {e : OpenPartialHomeomorph M H} (he : e ∈ atlas H M) :
    IsPiecewiseAffineOn (I ∘ e ∘ f) (s ∩ f ⁻¹' e.source) := by
  refine isPiecewiseAffineOn_of_locally fun x hx ↦ ?_
  obtain ⟨v, hv, hvs⟩ := continuousOn_iff'.1 hf.1 _ (chartAt H (f x)).open_source
  have htrans := (mem_plGroupoid_iff.1 ((plGroupoid I).compatible (chart_mem_atlas H (f x)) he)).1
  refine ⟨v, hv, (hvs.subset ⟨mem_chart_source H (f x), hx.1⟩).1, ?_⟩
  have hsub : s ∩ f ⁻¹' e.source ∩ v ⊆
      s ∩ f ⁻¹' (chartAt H (f x)).source ∩ f ⁻¹' e.source := by
    rintro y ⟨⟨hys, hye⟩, hyv⟩
    exact ⟨⟨hys, (hvs.superset ⟨hyv, hys⟩).1⟩, hye⟩
  refine ((htrans.comp ((hf.2 x hx.1).mono inter_subset_left) ?_).congr ?_).mono hsub
  · rintro y ⟨⟨-, hyc⟩, hye⟩
    refine ⟨?_, mem_range_self _⟩
    simpa [(chartAt H (f x)).left_inv hyc, (chartAt H (f x)).map_source hyc] using hye
  · rintro y ⟨⟨-, hyc⟩, -⟩
    simp [(chartAt H (f x)).left_inv hyc]

theorem isPLMapOn_modelSpace {g : E' → E} :
    IsPLMapOn 𝓘(ℝ, E) g s ↔ IsPiecewiseAffineOn g s := by
  constructor
  · intro h
    refine isPiecewiseAffineOn_of_locally fun x hx ↦ ⟨univ, isOpen_univ, mem_univ x, ?_⟩
    simpa [chartAt_self_eq] using h.2 x hx
  · exact fun h ↦ ⟨h.1, fun x _ ↦ by simpa [chartAt_self_eq] using h⟩

end Manifold

end Canon
