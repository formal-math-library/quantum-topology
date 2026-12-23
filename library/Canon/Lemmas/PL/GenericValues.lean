/-
Generic values of piecewise-linear maps.
-/
import Canon.Lemmas.Checks.PL.PolyhedralPieces

/-!
# Generic values of piecewise-linear maps

A piecewise-linear map `f : E → F` is transverse to all values `c` off countably many proper affine
subspaces of `F`: near a point `x` with `f x = c` there are directions in which `f` moves at unit
speed, the same for all points near `x`.  So the level `{f = c}` has a product neighbourhood.

## Main results

* `PL.exists_countable_forall_exists_section`: such directions exist for these values.
-/

open Set Filter Topology

namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The directions in which none of the functions changes. -/
private def flatDirections (T : Finset (E →ᵃ[ℝ] ℝ)) : Submodule ℝ E := ⨅ g ∈ T, g.linear.ker

omit [FiniteDimensional ℝ E] in
private theorem mem_flatDirections {T : Finset (E →ᵃ[ℝ] ℝ)} {v : E} :
    v ∈ flatDirections T ↔ ∀ g ∈ T, g.linear v = 0 := by
  simp [flatDirections]

private theorem eventually_add_eq {f : E → F} {u : Set E} {S : Finset (Finset (E →ᵃ[ℝ] ℝ))}
    (hS : ∀ y ∈ u, ∃ s ∈ S, y ∈ affinePolyhedron s) {a : Finset (E →ᵃ[ℝ] ℝ) → E →ᵃ[ℝ] F}
    (ha : ∀ s ∈ S, ∀ y ∈ u, y ∈ affinePolyhedron s → f y = a s y) {x : E} (hu : u ∈ 𝓝 x)
    {T : Finset (E →ᵃ[ℝ] ℝ)} (hT : ∀ s ∈ S, ∀ g ∈ s, g x = 0 → g ∈ T) {s₀} (hs₀ : s₀ ∈ S)
    (hx : x ∈ affinePolyhedron s₀) :
    ∀ᶠ q : E × E in 𝓝 (x, 0), q.2 ∈ flatDirections T →
      f (q.1 + q.2) = f q.1 + (a s₀).linear q.2 := by
  have hadd : Tendsto (fun q : E × E => q.1 + q.2) (𝓝 (x, 0)) (𝓝 x) := by
    have h : Continuous fun q : E × E => q.1 + q.2 := by fun_prop
    simpa using h.tendsto (x, (0 : E))
  have hfst : Tendsto (Prod.fst : E × E → E) (𝓝 (x, 0)) (𝓝 x) := continuous_fst.tendsto _
  have hpos : ∀ᶠ z in 𝓝 x, ∀ s ∈ S, ∀ g ∈ s, (0 < g x → 0 < g z) ∧ (g x < 0 → g z < 0) := by
    refine (eventually_all_finset S).2 fun s _ => (eventually_all_finset s).2 fun g _ => ?_
    have hg : Tendsto g (𝓝 x) (𝓝 (g x)) := g.continuous_of_finiteDimensional.tendsto x
    refine Filter.Eventually.and ?_ ?_
    · by_cases h : 0 < g x
      · exact (hg.eventually (lt_mem_nhds h)).mono fun _ h _ => h
      · exact .of_forall fun _ h' => absurd h' h
    · by_cases h : g x < 0
      · exact (hg.eventually (gt_mem_nhds h)).mono fun _ h _ => h
      · exact .of_forall fun _ h' => absurd h' h
  -- the computation at a point `y` near `x`
  have key : ∀ y v : E, y ∈ u → y + v ∈ u →
      (∀ s ∈ S, ∀ g ∈ s, (0 < g x → 0 < g (y + v)) ∧ (g x < 0 → g (y + v) < 0)) →
      v ∈ flatDirections T → ∀ s ∈ S, x ∈ affinePolyhedron s → y ∈ affinePolyhedron s →
        f (y + v) = f y + (a s).linear v := by
    intro y v hy hyv hsign hv s hs hxs hys
    have h : y + v ∈ affinePolyhedron s := fun g hg => by
      rcases (hxs g hg).eq_or_lt with h0 | h0
      · have h1 : g (y + v) = g.linear v + g y := by
          rw [add_comm, ← vadd_eq_add, g.map_vadd, vadd_eq_add]
        rw [h1, mem_flatDirections.1 hv g (hT s hs g hg h0.symm), zero_add]
        exact hys g hg
      · exact ((hsign s hs g hg).1 h0).le
    rw [ha s hs _ hyv h, ha s hs _ hy hys, add_comm, ← vadd_eq_add, (a s).map_vadd, vadd_eq_add,
      add_comm]
  have hsnd : Tendsto (fun q : E × E => x + q.2) (𝓝 (x, 0)) (𝓝 x) := by
    have h : Continuous fun q : E × E => x + q.2 := by fun_prop
    simpa using h.tendsto (x, (0 : E))
  filter_upwards [hfst hu, hadd hu, hsnd hu, hfst.eventually hpos, hadd.eventually hpos,
    hsnd.eventually hpos] with q h1 h2 h3 h4 h5 h6 hq
  obtain ⟨s, hs, hqs⟩ := hS q.1 h1
  have hxs : x ∈ affinePolyhedron s := fun g hg =>
    not_lt.1 fun h => ((h4 s hs g hg).2 h).not_ge (hqs g hg)
  have hxu := mem_of_mem_nhds hu
  rw [key q.1 q.2 h1 h2 h5 hq s hs hxs hqs]
  exact congrArg _ (add_left_cancel
    ((key x q.2 hxu h3 h6 hq s hs hxs hxs).symm.trans (key x q.2 hxu h3 h6 hq s₀ hs₀ hx hx)))

/-- **Generic values.**  Off countably many proper affine subspaces of values a piecewise-linear map
moves, near each point, at unit speed in suitable directions. -/
theorem exists_countable_forall_exists_section [FiniteDimensional ℝ F] {f : E → F}
    (hf : Continuous f) (h : ∀ x, IsAffineSelectionAt id f x) :
    ∃ T : Set (AffineSubspace ℝ F), T.Countable ∧ (∀ L ∈ T, L ≠ ⊤) ∧
      ∀ x, (∀ L ∈ T, f x ∉ L) →
        ∃ v : F →ₗ[ℝ] E, ∀ᶠ y in 𝓝 (x, (0 : F)), f (y.1 + v y.2) = f y.1 + y.2 := by
  classical
  have h' (x : E) : Checks.IsPolyhedralAt f x :=
    (Checks.isAffineSelectionAt_iff_isPolyhedralAt (.of_forall fun _ => hf.continuousAt)).1 (h x)
  choose u hu S hS h' using h'
  choose! a ha using h'
  obtain ⟨t, ht, htu⟩ := TopologicalSpace.countable_cover_nhds fun x => interior_mem_nhds.2 (hu x)
  refine ⟨(⋃ x ∈ t, ((S x ×ˢ ((S x).biUnion id).powerset).image fun p =>
      affineSpan ℝ (a x p.1 '' {y | ∀ g ∈ p.2, g y = 0}) : Finset _)) \ {⊤},
    (ht.biUnion fun _ _ => Finset.countable_toSet _).mono sdiff_subset, fun L hL => hL.2,
    fun x hx => ?_⟩
  obtain ⟨x₀, hx₀, hxu⟩ := mem_iUnion₂.1 (htu.ge (mem_univ x))
  obtain ⟨s, hs, hxs⟩ := hS x₀ x (interior_subset hxu)
  set T := ((S x₀).biUnion id).filter fun g => g x = 0
  have hsurj : (flatDirections T).map (a x₀ s).linear = ⊤ := by
    have h1 : affineSpan ℝ (a x₀ s '' {y | ∀ g ∈ T, g y = 0}) = ⊤ := by
      by_contra hne
      refine hx _ ⟨mem_iUnion₂.2 ⟨x₀, hx₀, Finset.mem_image.2 ⟨(s, T), Finset.mem_product.2
        ⟨hs, Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩, rfl⟩⟩, hne⟩
        (subset_affineSpan ℝ _ ⟨x, fun g hg => (Finset.mem_filter.1 hg).2, ?_⟩)
      exact (ha x₀ s hs x (interior_subset hxu) hxs).symm
    rw [eq_top_iff, ← AffineSubspace.direction_top ℝ F F, ← h1, direction_affineSpan,
      vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨y -ᵥ z, mem_flatDirections.2 fun g hg => ?_, (a x₀ s).linearMap_vsub y z⟩
    rw [g.linearMap_vsub, hy g hg, hz g hg, vsub_self]
  obtain ⟨v, hv⟩ := LinearMap.exists_rightInverse_of_surjective
    ((a x₀ s).linear.domRestrict (flatDirections T)) (by rw [LinearMap.range_domRestrict, hsurj])
  refine ⟨(flatDirections T).subtype ∘ₗ v, ?_⟩
  have h1 := eventually_add_eq (hS x₀) (ha x₀) (mem_interior_iff_mem_nhds.1 hxu) (T := T)
    (fun s hs g hg h0 => Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨s, hs, hg⟩, h0⟩) hs hxs
  have h2 : Tendsto (fun q : E × F => (q.1, ((flatDirections T).subtype ∘ₗ v) q.2)) (𝓝 (x, 0))
      (𝓝 (x, 0)) := by
    have h : Continuous fun q : E × F => (q.1, ((flatDirections T).subtype ∘ₗ v) q.2) :=
      continuous_fst.prodMk ((LinearMap.continuous_of_finiteDimensional _).comp continuous_snd)
    simpa using h.tendsto (x, (0 : F))
  filter_upwards [h2.eventually h1] with q hq
  exact (hq (v q.2).2).trans (congrArg _ (LinearMap.congr_fun hv q.2))

end PL
