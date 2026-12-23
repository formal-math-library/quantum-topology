/-
Homeomorphic 3-manifolds spanned on unit vectors are piecewise linearly homeomorphic.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Main
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete.CapLevel

/-!
# Piecewise affine bijections of manifolds with boundary

Homeomorphic piecewise linear 3-manifolds with boundary, spanned on unit vectors, have
homeomorphic capped spaces off the apexes.  So the capped spaces correspond piecewise affinely,
apexes to apexes, and the parts below a level near one give a piecewise affine bijection of the
manifolds, which is linear on a pair of subdivisions.

Route: the Hauptvermutung for 3-polyhedra with cone points instead of smoothing.

## Main results

* `NormalSurfaces.Haken.exists_piecewiseAffine_bijOn`: the bijection.
* `NormalSurfaces.Haken.exists_subdivisions`: subdivisions with one list of simplices.
-/

open Set Geometry Canon Canon.Ends

namespace NormalSurfaces.Haken

open Capping

variable {N N' : ℕ} [NeZero N] [NeZero N'] {F : Set (Finset (Fin N))}
  {F' : Set (Finset (Fin N'))}

/-- **Homeomorphic manifolds spanned on unit vectors correspond piecewise affinely.** -/
theorem exists_piecewiseAffine_bijOn (hX : IsPLManifoldSet 3 (spanComplex F).space)
    (hX' : IsPLManifoldSet 3 (spanComplex F').space)
    (e : (spanComplex F).space ≃ₜ (spanComplex F').space) :
    ∃ f : (Fin N → ℝ) → Fin N' → ℝ,
      IsPiecewiseAffineBijOn f (spanComplex F).space (spanComplex F').space := by
  classical
  let : LinearOrder (Fin (N + N) → ℝ) := linearOrderOfSTO WellOrderingRel
  let : LinearOrder (Fin (N' + N') → ℝ) := linearOrderOfSTO WellOrderingRel
  obtain ⟨h₁⟩ := nonempty_homeomorph_interior hX
  obtain ⟨h₂⟩ := nonempty_homeomorph_interior hX'
  obtain ⟨_⟩ := nonempty_chartedSpace_punctured hX
  obtain ⟨_⟩ := nonempty_chartedSpace_punctured hX'
  have hb : ∀ x : (spanComplex F).space, (x : Fin N → ℝ) ∈ plBoundary 3 (spanComplex F).space ↔
      (e x : Fin N' → ℝ) ∈ plBoundary 3 (spanComplex F').space := fun x => by
    rw [mem_plBoundary_iff_mem_manifoldBoundary hX, mem_plBoundary_iff_mem_manifoldBoundary hX']
    exact OpenPartialHomeomorph.mem_manifoldBoundary_iff e.toOpenPartialHomeomorph (mem_univ x)
  let eo : ↥((spanComplex F).space \ plBoundary 3 (spanComplex F).space) ≃ₜ
      ↥((spanComplex F').space \ plBoundary 3 (spanComplex F').space) :=
    { toFun := fun x => ⟨e ⟨x.1, x.2.1⟩, (e _).2, fun h => x.2.2 ((hb ⟨x.1, x.2.1⟩).2 h)⟩
      invFun := fun y => ⟨e.symm ⟨y.1, y.2.1⟩, (e.symm _).2, fun h => y.2.2 <| by
        simpa using (hb _).1 h⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp
        (continuous_subtype_val.subtype_mk fun x => x.2.1))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun y => y.2.1))).subtype_mk _ }
  obtain ⟨g, hg, hgV⟩ := exists_bijOn_of_homeomorph (hasConeStars_capComplex hX)
    (hasConeStars_capComplex hX') (h₁.trans (eo.trans h₂.symm))
  have hheight : IsPiecewiseAffineOn (height N') univ :=
    isPiecewiseAffineOn_continuousAffineMap (height N').toContinuousAffineMap _
  have hone' : ∀ a ∈ apexes F', height N' a = 1 := fun a ha => by
    obtain ⟨t, -, v, -, rfl⟩ := mem_apexes.1 ha
    exact height_apex v
  have hlt' : ∀ x ∈ (capComplex F').space, x ∉ apexes F' → height N' x < 1 := fun x hx hxV => by
    obtain ⟨b, hb, s, hs, -, rfl⟩ := exists_capPoint hX' ⟨hx, fun h => hxV (Finset.mem_coe.1 h)⟩
    rw [height_capPoint hb]
    exact hs.2
  obtain ⟨t₁, ht₁, h1⟩ := exists_levelBijection hX
    (φ := height N' ∘ g) (hheight.comp hg.isPiecewiseAffineOn (mapsTo_univ _ _))
    (fun a ha => hone' _ (Finset.mem_coe.1 (hgV.subset (mem_image_of_mem g (Finset.mem_coe.2 ha)))))
    (fun x hx hxV => hlt' _ (hg.bijOn.mapsTo hx) fun h => by
      obtain ⟨a, ha, hax⟩ := hgV.superset (Finset.mem_coe.2 h)
      obtain rfl := hg.bijOn.injOn
        ((capComplex F).convexHull_subset_space (singleton_mem_capComplex (Finset.mem_coe.1 ha))
          (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_singleton_self a)))) hx hax
      exact hxV (Finset.mem_coe.1 ha))
  obtain ⟨t₂, ht₂, h2⟩ := exists_levelBijection hX'
    (φ := height N') (hheight.mono (subset_univ _)) hone' hlt'
  obtain ⟨t, htm, ht⟩ := exists_between (max_lt ht₁ ht₂)
  obtain ⟨-, ψi, -, hψi⟩ := h1 t ((le_max_left _ _).trans_lt htm) ht
  obtain ⟨ψ', -, hψ', -⟩ := h2 t ((le_max_right _ _).trans_lt htm) ht
  have hmid : IsPiecewiseAffineBijOn g {x ∈ (capComplex F).space | (height N' ∘ g) x ≤ t}
      {y ∈ (capComplex F').space | height N' y ≤ t} :=
    ⟨hg.isPiecewiseAffineOn.mono fun x hx => hx.1,
      fun x hx => ⟨hg.bijOn.mapsTo hx.1, hx.2⟩, hg.bijOn.injOn.mono fun x hx => hx.1,
      fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hg.bijOn.surjOn hy.1
        exact ⟨x, ⟨hx, hy.2⟩, rfl⟩⟩
  exact ⟨_, hψ'.comp (hmid.comp hψi)⟩

omit [NeZero N] [NeZero N'] in
/-- A piecewise affine bijection of finite polyhedra is linear on a subdivision within the given
simplices whose image is within those given there. -/
theorem exists_subdivisions {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [DecidableEq E'] {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ E'}
    (hK : K.faces.Finite) (hK' : K'.faces.Finite) {f : E → E'}
    (hf : IsPiecewiseAffineBijOn f K.space K'.space) :
    ∃ (K₁ : SimplicialComplex ℝ E) (K₁' : SimplicialComplex ℝ E'), K₁.faces.Finite ∧
      IsSubdivision K₁ K ∧ K₁'.faces.Finite ∧ IsSubdivision K₁' K' ∧ InjOn f K.space ∧
      K₁'.faces = Finset.image f '' K₁.faces ∧
      ∀ s ∈ K₁.faces, ∃ g : E →ᴬ[ℝ] E', EqOn f g (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨K₂, hK₂, hsub₂, haff⟩ := exists_subdivision_affineOn hK hf.isPiecewiseAffineOn
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull hK'
  choose! g hg using haff
  let Φ : Finset (E →ᴬ[ℝ] ℝ) := hK₂.toFinset.biUnion fun u => L.image fun ℓ => ℓ.comp (g u)
  obtain ⟨K₁, hK₁, hsub₁, hsign, -⟩ := exists_subdivision hK₂ Φ (S := ∅) finite_empty
  have hspace : ∀ s ∈ K₁.faces, convexHull ℝ (s : Set E) ⊆ K.space := fun s hs =>
    (hsub₁.space_eq.trans hsub₂.space_eq) ▸ K₁.convexHull_subset_space hs
  have haff₁ : ∀ s ∈ K₁.faces, ∃ u ∈ K₂.faces, EqOn f (g u) (convexHull ℝ ↑s) := fun s hs => by
    obtain ⟨u, hu, hsu⟩ := hsub₁.exists_face s hs
    exact ⟨u, hu, (hg u hu).mono (convexHull_min hsu (convex_convexHull ℝ _))⟩
  obtain ⟨K₁', hfaces, hfin, hsp⟩ := exists_imageComplex (f := f) hK₁
    (fun s hs => by obtain ⟨u, -, h⟩ := haff₁ s hs; exact ⟨g u, h⟩)
    (fun s hs => hf.bijOn.injOn.mono (hspace s hs))
    fun s hs t ht x hx y hy h =>
      ⟨t, ht, rfl, hf.bijOn.injOn (hspace s hs hx) (hspace t ht hy) h ▸ hy⟩
  refine ⟨K₁, K₁', hK₁, ⟨hsub₁.space_eq.trans hsub₂.space_eq, fun s hs => ?_⟩, hfin,
    ⟨by rw [hsp, hsub₁.space_eq, hsub₂.space_eq, hf.bijOn.image_eq], ?_⟩, hf.bijOn.injOn, hfaces,
    fun s hs => by obtain ⟨u, -, h⟩ := haff₁ s hs; exact ⟨g u, h⟩⟩
  · obtain ⟨u, hu, hsu⟩ := hsub₁.exists_face s hs
    obtain ⟨t, ht, hut⟩ := hsub₂.exists_face u hu
    exact ⟨t, ht, hsu.trans (convexHull_min hut (convex_convexHull ℝ _))⟩
  · rw [hfaces]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu, hsu⟩ := haff₁ s hs
    obtain ⟨x, hx⟩ := openFace_nonempty (K₁.nonempty_of_mem_faces hs)
    have hxs := openFace_subset_convexHull s hx
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1
      (hf.bijOn.mapsTo (hspace s hs hxs))
    refine ⟨t, ht, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨v, hv, rfl⟩
    have hvs := subset_convexHull ℝ (s : Set E) hv
    rw [hsu hvs]
    refine hL t ht _ hxt _ fun ℓ => ?_
    have hℓ : (ℓ.1).comp (g u) ∈ Φ :=
      Finset.mem_biUnion.2 ⟨u, hK₂.mem_toFinset.2 hu, Finset.mem_image_of_mem _ ℓ.2⟩
    by_contra! hne
    set c := (ℓ.1).comp (g u)
    have hne0 : SignType.sign (c v) ≠ 0 := hne.1
    have hne1 : SignType.sign (c v) ≠ SignType.sign (c x) := by
      simpa [signVector, c, hsu hxs] using hne.2
    obtain ⟨y, hys, hy⟩ : ∃ y ∈ openFace s, SignType.sign (c y) = SignType.sign (c v) := by
      rcases lt_or_gt_of_ne (sign_ne_zero.1 hne0) with h | h
      · obtain ⟨y, hys, hy⟩ := exists_mem_openFace_inter hvs
          (isOpen_lt c.continuous continuous_const) h
        exact ⟨y, hys, by rw [sign_neg hy, sign_neg h]⟩
      · obtain ⟨y, hys, hy⟩ := exists_mem_openFace_inter hvs
          (isOpen_lt continuous_const c.continuous) h
        exact ⟨y, hys, by rw [sign_pos hy, sign_pos h]⟩
    exact hne1 (hy.symm.trans (hsign s hs c hℓ y hys x hx))

end NormalSurfaces.Haken
