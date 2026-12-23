import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement

/-!
# Images of complexes

A map which is affine and injective on each face of a finite complex carries the faces to those of
a complex on the image, provided that two faces over a common point can be moved onto one another.
This covers injective piecewise-affine maps, whose inverses are then piecewise affine, and the
projections of symmetric subdivisions of double covers.
-/

open Set Topology

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : Geometry.SimplicialComplex ℝ E} {f : E → F}

/-- An affine map which is injective on a simplex keeps its vertices affinely independent. -/
theorem affineIndependent_image_of_injOn [DecidableEq F] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {g : E →ᴬ[ℝ] F} (hfg : EqOn f g (convexHull ℝ ↑s))
    (hinj : InjOn f (convexHull ℝ (s : Set E))) :
    AffineIndependent ℝ ((↑) : s.image f → F) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have : IsEmpty ((∅ : Finset E).image f) := by rw [Finset.image_empty]; infer_instance
    exact affineIndependent_of_subsingleton ℝ _
  have key : AffineIndependent ℝ fun v : s ↦ f v := by
    refine (affineIndependent_iff_of_fintype _ _).2 fun w hw hw' i ↦ ?_
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hw'
    let a : E → ℝ := fun v ↦ if h : v ∈ s then w ⟨v, h⟩ else 0
    have ha : ∀ v : s, a v = w v := fun v ↦ dif_pos v.2
    have hN : 0 < (s.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hne.card_pos)
    have hN1 : ∑ _v ∈ s, (s.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hne.card_pos.ne')
    have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ v ∈ s, 0 ≤ (s.card : ℝ)⁻¹ + e * a v := by
      rw [Finset.eventually_all]
      intro v _
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      refine ((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
        |>.eventually_const_lt ?_).mono fun e h ↦ h.le
      simpa using hN
    obtain ⟨e, he, hpos⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and hev).exists
    have ha1 : ∑ v ∈ s, a v = 0 := by
      rw [← Finset.sum_coe_sort]; simp only [ha]; exact hw
    have hsum : ∑ v ∈ s, ((s.card : ℝ)⁻¹ + e * a v) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha1, hN1, mul_zero, add_zero]
    have hag : ∑ v ∈ s, a v • g v = 0 := by
      rw [← Finset.sum_coe_sort]
      refine Eq.trans (Finset.sum_congr rfl fun v _ ↦ ?_) hw'
      rw [ha, hfg (subset_convexHull ℝ _ v.2)]
    have hx := Finset.mem_convexHull'.2 ⟨_, hpos, hsum, rfl⟩
    have hy : ∑ v ∈ s, (s.card : ℝ)⁻¹ • v ∈ convexHull ℝ (s : Set E) :=
      Finset.mem_convexHull'.2 ⟨_, fun _ _ ↦ hN.le, hN1, rfl⟩
    have heq : f (∑ v ∈ s, ((s.card : ℝ)⁻¹ + e * a v) • v) = f (∑ v ∈ s, (s.card : ℝ)⁻¹ • v) := by
      rw [hfg hx, hfg hy, affine_sum_smul g hsum, affine_sum_smul g hN1]
      simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hag]
    have := weights_unique hs (hsum.trans hN1.symm) (hinj hx hy heq) i i.2
    simpa [ha, (Set.mem_Ioi.1 he).ne'] using this
  have h' := key.range
  have hr : range (fun v : s ↦ f v) = ↑(s.image f) := by
    ext y; simp
  rw [hr] at h'
  exact h'

/-- The images of the faces form a finite complex on the image of the space, when the map is
affine and injective on each face and any point of a face over a point of another one lies in a
face with the same image. -/
theorem exists_imageComplex [DecidableEq F] (hK : K.faces.Finite)
    (haff : ∀ s ∈ K.faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ ↑s))
    (hinj : ∀ s ∈ K.faces, InjOn f (convexHull ℝ (s : Set E)))
    (hfib : ∀ s ∈ K.faces, ∀ t ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      ∀ y ∈ convexHull ℝ (t : Set E), f x = f y →
        ∃ t' ∈ K.faces, t'.image f = t.image f ∧ x ∈ convexHull ℝ (t' : Set E)) :
    ∃ K₁ : Geometry.SimplicialComplex ℝ F, K₁.faces = Finset.image f '' K.faces ∧
      K₁.faces.Finite ∧ K₁.space = f '' K.space := by
  classical
  have himg : ∀ s ∈ K.faces,
      f '' convexHull ℝ (s : Set E) = convexHull ℝ ((s.image f : Finset F) : Set F) := by
    intro s hs
    obtain ⟨g, hg⟩ := haff s hs
    rw [hg.image_eq, Finset.coe_image,
      image_congr (fun v hv ↦ hg (subset_convexHull ℝ (s : Set E) hv) : ∀ v ∈ (s : Set E),
        f v = g v)]
    exact (g : E →ᵃ[ℝ] F).image_convexHull _
  refine ⟨{ faces := Finset.image f '' K.faces, isRelLowerSet_faces := ?_, indep := ?_,
            inter_subset_convexHull := ?_ }, rfl, hK.image _, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨(K.nonempty_of_mem_faces hs).image f, fun u hu hne ↦
      ⟨s.filter fun v ↦ f v ∈ u, K.down_closed hs (Finset.filter_subset _ _) ?_, ?_⟩⟩
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hu hy)
      exact ⟨v, Finset.mem_filter.2 ⟨hv, hy⟩⟩
    · ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨v, ⟨_, hv⟩, h⟩ ↦ h ▸ hv, fun hy ↦ ?_⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hu hy)
      exact ⟨v, ⟨hv, hy⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨g, hg⟩ := haff s hs
    exact affineIndependent_image_of_injOn (K.indep hs) hg (hinj s hs)
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ y ⟨hys, hyt⟩
    rw [← himg s hs] at hys
    rw [← himg t ht] at hyt
    obtain ⟨x, hx, rfl⟩ := hys
    obtain ⟨x', hx', hxx⟩ := hyt
    obtain ⟨t', ht', he, hxt'⟩ := hfib s hs t ht x hx x' hx' hxx.symm
    have hmem := K.inter_subset_convexHull hs ht' ⟨hx, hxt'⟩
    rw [← Finset.coe_inter] at hmem
    have hne : (s ∩ t').Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hmem⟩)
    have := (himg _ (K.down_closed hs Finset.inter_subset_left hne)).subset
      (mem_image_of_mem f hmem)
    refine convexHull_mono ?_ this
    rw [← he, ← Finset.coe_inter]
    exact Finset.coe_subset.2 (Finset.image_inter_subset f s t')
  · ext y
    simp only [Geometry.SimplicialComplex.mem_space_iff, mem_image]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
      rw [← himg s hs] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
    · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
      exact ⟨_, ⟨s, hs, rfl⟩, (himg s hs).subset (mem_image_of_mem f hx)⟩

/-- A piecewise-affine map of a finite polyhedron is affine on the faces of a subdivision. -/
theorem exists_subdivision_affineOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hK : K.faces.Finite) (hf : IsPiecewiseAffineOn f K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      ∀ s ∈ K'.faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ ↑s) := by
  obtain ⟨L, hL, haff⟩ := exists_eqOn_of_isSignFace hK hf
  refine ⟨signComplex L K.space, finite_faces_signComplex L K.space,
    isSubdivision_signComplex hL (isBounded_space hK), fun s hs ↦ ?_⟩
  obtain ⟨t, ht, htop⟩ := exists_top_signComplex hs
  obtain ⟨g, hg⟩ := haff t (hs.2.1 t ht).1
  exact ⟨g, fun x hx ↦ hg x (htop x hx)⟩

/-- An injective piecewise-affine map carries a finite polyhedron to one, and has a piecewise-affine
inverse there. -/
theorem exists_inverse_of_injOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hK : K.faces.Finite) (hf : IsPiecewiseAffineOn f K.space) (hinj : InjOn f K.space) :
    ∃ (K₁ : Geometry.SimplicialComplex ℝ F) (g : F → E), K₁.faces.Finite ∧
      K₁.space = f '' K.space ∧ IsPiecewiseAffineOn g (f '' K.space) ∧ LeftInvOn g f K.space := by
  classical
  obtain ⟨K', hK', hsub, haff'⟩ := exists_subdivision_affineOn hK hf
  have hspace : ∀ s ∈ K'.faces, convexHull ℝ (s : Set E) ⊆ K.space := fun s hs ↦
    hsub.space_eq ▸ K'.convexHull_subset_space hs
  obtain ⟨K₁, hfaces, hfin, hK₁⟩ := exists_imageComplex hK' haff'
    (fun s hs ↦ hinj.mono (hspace s hs)) fun s hs t ht x hx y hy h ↦
      ⟨t, ht, rfl, hinj (hspace s hs hx) (hspace t ht hy) h ▸ hy⟩
  rw [hsub.space_eq] at hK₁
  refine ⟨K₁, vertexMap K₁ (Function.invFunOn f K.space), hfin, hK₁,
    hK₁ ▸ isPiecewiseAffineOn_vertexMap hfin _, fun x hx ↦ ?_⟩
  rw [← hsub.space_eq] at hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨g, hg⟩ := haff' s hs
  have hs₁ : s.image f ∈ K₁.faces := hfaces ▸ mem_image_of_mem _ hs
  obtain ⟨a, ha⟩ := exists_affine_interpolation (K₁.indep hs₁) (Function.invFunOn f K.space)
  obtain ⟨w, hw, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hxs
  have hfx : f (∑ v ∈ s, w v • v) ∈ convexHull ℝ ((s.image f : Finset F) : Set F) := by
    rw [hg hxs, affine_sum_smul g hw₁]
    exact (convex_convexHull ℝ _).sum_mem hw hw₁ fun v hv ↦ subset_convexHull ℝ _
      (Finset.mem_coe.2 (hg (subset_convexHull ℝ _ hv) ▸ Finset.mem_image_of_mem f hv))
  have hav : ∀ v ∈ s, (a.comp g) v = v := fun v hv ↦ by
    rw [ContinuousAffineMap.comp_apply, ← hg (subset_convexHull ℝ _ hv),
      ha _ (Finset.mem_image_of_mem f hv)]
    exact hinj.leftInvOn_invFunOn (hspace s hs (subset_convexHull ℝ _ hv))
  rw [vertexMap_eq_affine hs₁ hfx ha, hg hxs, ← ContinuousAffineMap.comp_apply,
    affine_sum_smul (a.comp g) hw₁]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [hav v hv]

end Canon
