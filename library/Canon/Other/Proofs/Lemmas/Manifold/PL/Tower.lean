import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.Superlevel
import Mathlib.Topology.Homotopy.Contractible

/-!
# The steps of the tower

A piecewise-affine singular disc has a finite set of points which follows its fibres: two points
with one image are joined, inside their fibre product, to two of the set. A lift to a double cover
either separates two points of the set with one image or factors through the disc, and then gives a
section over its image. The image also has a polyhedral neighbourhood on which a cocycle is a
coboundary as soon as it is one on the image.
-/

open Set Topology Geometry

namespace Canon

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A piecewise-affine map of the square is affine on the faces of some triangulation of it. -/
theorem exists_complex_affineOn [FiniteDimensional ℝ E] {f : (Fin 2 → ℝ) → E}
    (hf : IsPiecewiseAffineOn f (plBall 2)) :
    ∃ T : SimplicialComplex ℝ (Fin 2 → ℝ), T.faces.Finite ∧ T.space = plBall 2 ∧
      ∀ s ∈ T.faces, ∃ g : (Fin 2 → ℝ) →ᴬ[ℝ] E, EqOn f g (convexHull ℝ (s : Set (Fin 2 → ℝ))) := by
  classical
  have hcpt : IsCompact (plBall 2) := isCompact_plBall 2
  have hconv : Convex ℝ (plBall 2) := convex_plBall 2
  obtain ⟨P, hP, hcov, hPg⟩ := hf.exists_polyhedral_cover hconv hcpt
  let c : ℝ → Fin 2 → (Fin 2 → ℝ) →ᴬ[ℝ] ℝ := fun a i ↦ ContinuousAffineMap.const ℝ _ 1 +
    a • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).toContinuousAffineMap
  let Q : Finset ((Fin 2 → ℝ) →ᴬ[ℝ] ℝ) := Finset.univ.image (c 1) ∪ Finset.univ.image (c (-1))
  let L := Q ∪ hP.toFinset.biUnion id
  have hQ : halfSpaceInter Q = plBall 2 := by
    ext y
    simp only [halfSpaceInter, Q, plBall, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, mem_ofPred_eq, abs_le]
    constructor
    · intro h i
      have h₁ := h _ (.inl ⟨i, rfl⟩)
      have h₂ := h _ (.inr ⟨i, rfl⟩)
      simp [c] at h₁ h₂
      constructor <;> linarith
    · rintro h _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp [c] <;> linarith [h i]
  have hU : IsSignClosed L (plBall 2) :=
    hQ ▸ (isSignClosed_halfSpaceInter subset_rfl).mono Finset.subset_union_left
  refine ⟨signComplex L (plBall 2), finite_faces_signComplex _ _,
    hU.space_signComplex hcpt.isBounded, fun s hs ↦ ?_⟩
  obtain ⟨t, ht, htop⟩ := exists_top_signComplex hs
  have hsU : convexHull ℝ (s : Set (Fin 2 → ℝ)) ⊆ plBall 2 :=
    (SimplicialComplex.convexHull_subset_space hs).trans
      (hU.space_signComplex hcpt.isBounded).subset
  obtain ⟨R, hR, htR⟩ := hcov t (hsU (subset_convexHull ℝ _ ht))
  obtain ⟨g, hg⟩ := hPg R hR
  refine ⟨g, fun x hx ↦ hg ⟨hsU hx,
    (isSignClosed_halfSpaceInter fun ℓ hℓ ↦ ?_) t htR x (htop x hx)⟩⟩
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨R, hP.mem_toFinset.2 hR, hℓ⟩)

/-- The set `Z` follows the fibres of `f` on `D`: two points with one image lie in a connected
part of the pairs with one image which also holds a pair from `Z`. -/
def FollowsFibres {X Y : Type*} [TopologicalSpace X] (f : X → Y) (D : Set X) (Z : Finset X) :
    Prop :=
  ∀ x ∈ D, ∀ y ∈ D, f x = f y → ∃ C : Set (X × X), IsPreconnected C ∧ C ⊆ D ×ˢ D ∧
    (∀ p ∈ C, f p.1 = f p.2) ∧ (x, y) ∈ C ∧ ∃ p ∈ C, p.1 ∈ Z ∧ p.2 ∈ Z

/-- The pairs of points of a finite set with one image. -/
def coincidences {X Y : Type*} (f : X → Y) (Z : Finset X) : Set (X × X) :=
  {p | p.1 ∈ Z ∧ p.2 ∈ Z ∧ f p.1 = f p.2}

/-- A map which is affine on the faces of a finite complex has a finite set of points following
its fibres. -/
theorem exists_followsFibres {T : SimplicialComplex ℝ G} (hT : T.faces.Finite) {f : G → E}
    (hf : ∀ s ∈ T.faces, ∃ g : G →ᴬ[ℝ] E, EqOn f g (convexHull ℝ (s : Set G))) :
    ∃ Z : Finset G, FollowsFibres f T.space Z := by
  classical
  let C : Finset G × Finset G → Set (G × G) := fun st ↦
    (convexHull ℝ (st.1 : Set G) ×ˢ convexHull ℝ (st.2 : Set G)) ∩ {p | f p.1 = f p.2}
  let pt : Finset G × Finset G → G × G := fun st ↦
    if h : (C st).Nonempty then h.some else 0
  let S := hT.toFinset ×ˢ hT.toFinset
  refine ⟨S.image (fun st ↦ (pt st).1) ∪ S.image (fun st ↦ (pt st).2), fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
  obtain ⟨g, hg⟩ := hf s hs
  obtain ⟨g', hg'⟩ := hf t ht
  have hmem : (x, y) ∈ C (s, t) := ⟨⟨hxs, hyt⟩, hxy⟩
  have hne : (C (s, t)).Nonempty := ⟨_, hmem⟩
  have hst : (s, t) ∈ S := Finset.mem_product.2 ⟨hT.mem_toFinset.2 hs, hT.mem_toFinset.2 ht⟩
  have hpt : pt (s, t) ∈ C (s, t) := by
    simp only [pt, dif_pos hne]
    exact hne.some_mem
  refine ⟨C (s, t), Convex.isPreconnected ?_, fun p hp ↦
    ⟨SimplicialComplex.convexHull_subset_space hs hp.1.1,
      SimplicialComplex.convexHull_subset_space ht hp.1.2⟩, fun p hp ↦ hp.2, hmem, _, hpt,
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, hst, rfl⟩),
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hst, rfl⟩)⟩
  rintro p ⟨⟨hp₁, hp₂⟩, hp⟩ q ⟨⟨hq₁, hq₂⟩, hq⟩ a b ha hb hab
  have h₁ : a • p.1 + b • q.1 ∈ convexHull ℝ (s : Set G) :=
    convex_convexHull ℝ _ hp₁ hq₁ ha hb hab
  have h₂ : a • p.2 + b • q.2 ∈ convexHull ℝ (t : Set G) :=
    convex_convexHull ℝ _ hp₂ hq₂ ha hb hab
  refine ⟨⟨h₁, h₂⟩, ?_⟩
  change f (a • p.1 + b • q.1) = f (a • p.2 + b • q.2)
  rw [hg h₁, hg' h₂]
  have key : ∀ (g : G →ᴬ[ℝ] E) (u v : G), g (a • u + b • v) = a • g u + b • g v := fun g u v ↦
    Convex.combo_affine_apply (f := (g : G →ᵃ[ℝ] E)) hab
  rw [key, key, ← hg hp₁, ← hg' hp₂, ← hg hq₁, ← hg' hq₂]
  exact congrArg₂ (fun u v ↦ a • u + b • v) hp hq

omit [NormedSpace ℝ G] in
/-- A lift to a double cover of a map with fibres followed by `Z` has its fibres followed by `Z`,
has no new coincidences among `Z`, and factors through the map unless it has fewer. -/
theorem FollowsFibres.lift [FiniteDimensional ℝ E] {V : Finset E} {K : SimplicialComplex ℝ E}
    {c : E → E → ZMod 2} (hc : IsEdgeCocycle K c) (hV : ∀ s ∈ K.faces, s ⊆ V)
    (hK : K.faces.Finite) {f : G → E} {D : Set G} {Z : Finset G} (hZ : FollowsFibres f D Z)
    {g : G → E × (V × ZMod 2 → ℝ)} (hg : ContinuousOn g D)
    (hgm : MapsTo g D (DoubleCover.complex V hc hV).space) (hgf : ∀ x ∈ D, (g x).1 = f x)
    (hZD : ↑Z ⊆ D) :
    FollowsFibres g D Z ∧ coincidences g Z ⊆ coincidences f Z ∧
      (coincidences f Z ⊆ coincidences g Z → ∀ x ∈ D, ∀ y ∈ D, f x = f y → g x = g y) := by
  have hproj : ∀ {x y}, x ∈ D → y ∈ D → g x = g y → f x = f y := fun hx hy h ↦ by
    rw [← hgf _ hx, ← hgf _ hy, h]
  have heq : ∀ C : Set (G × G), IsPreconnected C → C ⊆ D ×ˢ D → (∀ p ∈ C, f p.1 = f p.2) →
      ∀ q ∈ C, g q.1 = g q.2 → ∀ p ∈ C, g p.1 = g p.2 := fun C hC hCD hCf q hq hqg p hp ↦
    DoubleCover.eqOn_of_fst_eq hc hV hK hC (f := fun p : G × G ↦ g p.1)
      (g := fun p : G × G ↦ g p.2) (hg.comp continuousOn_fst fun p hp ↦ (hCD hp).1)
      (hg.comp continuousOn_snd fun p hp ↦ (hCD hp).2) (fun p hp ↦ hgm (hCD hp).1)
      (fun p hp ↦ hgm (hCD hp).2)
      (fun p hp ↦ by rw [hgf _ (hCD hp).1, hgf _ (hCD hp).2, hCf p hp]) hq hqg hp
  refine ⟨fun x hx y hy hxy ↦ ?_, fun p hp ↦ ⟨hp.1, hp.2.1, hproj (hZD hp.1) (hZD hp.2.1) hp.2.2⟩,
    fun hsub x hx y hy hxy ↦ ?_⟩
  · obtain ⟨C, hC, hCD, hCf, hxyC, hp⟩ := hZ x hx y hy (hproj hx hy hxy)
    exact ⟨C, hC, hCD, heq C hC hCD hCf (x, y) hxyC hxy, hxyC, hp⟩
  · obtain ⟨C, hC, hCD, hCf, hxyC, p, hp, hp₁, hp₂⟩ := hZ x hx y hy hxy
    exact heq C hC hCD hCf p hp (hsub ⟨hp₁, hp₂, hCf p hp⟩).2.2 (x, y) hxyC

/-- A map which factors through another one on a compact set induces a continuous map on its
image. -/
theorem exists_continuousOn_factor {X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Y'] [Nonempty X] {D : Set X} (hD : IsCompact D) {f : X → Y}
    (hf : ContinuousOn f D) {g : X → Y'} (hg : ContinuousOn g D)
    (h : ∀ x ∈ D, ∀ y ∈ D, f x = f y → g x = g y) :
    ∃ σ : Y → Y', ContinuousOn σ (f '' D) ∧ ∀ x ∈ D, σ (f x) = g x := by
  have hσ : ∀ x ∈ D, g (Function.invFunOn f D (f x)) = g x := fun x hx ↦
    h _ (Function.invFunOn_mem ⟨x, hx, rfl⟩) x hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  refine ⟨g ∘ Function.invFunOn f D, continuousOn_iff_isClosed.2 fun t ht ↦ ?_, hσ⟩
  obtain ⟨u, hu, htu⟩ := continuousOn_iff_isClosed.1 hg t ht
  refine ⟨f '' (u ∩ D), ((hD.inter_left hu).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, Function.comp_apply, hσ x hx] at hy
    exact ⟨⟨x, htu.subset ⟨hy, hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨?_, hy⟩
    show g _ ∈ t
    rw [hσ x hx.2]
    exact (htu.superset hx).1

omit [NormedSpace ℝ G] [NormedSpace ℝ E] in
/-- Where `ρ` is essential on the injective image of a compact set, its composite with the map is
not null-homotopic. -/
theorem IsEssential.not_nullhomotopic {Y : Type*} [TopologicalSpace Y] {R : Set E} {ρ : C(R, Y)}
    {S : Set G} (hS : IsCompact S) {j : G → E} (hj : ContinuousOn j S) (hinj : InjOn j S)
    (h : IsEssential R ρ (j '' S)) (hjR : ∀ w : S, j w ∈ R) {δ : C(S, Y)}
    (hδ : ∀ w, δ w = ρ ⟨j w, hjR w⟩) : ¬ δ.Nullhomotopic := by
  obtain ⟨hsub, hne⟩ := h
  have := isCompact_iff_compactSpace.1 hS
  have hjc : Continuous fun w : S ↦ (⟨j w, mem_image_of_mem j w.2⟩ : j '' S) :=
    (continuousOn_iff_continuous_domRestrict.1 hj).subtype_mk _
  have hjb : Function.Bijective fun w : S ↦ (⟨j w, mem_image_of_mem j w.2⟩ : j '' S) :=
    ⟨fun a b hab ↦ Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab)),
      fun ⟨_, w, hw, rfl⟩ ↦ ⟨⟨w, hw⟩, rfl⟩⟩
  let e : S ≃ₜ j '' S := hjc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hjb)
  intro hnull
  refine hne ?_
  convert hnull.comp_left (e.symm : C(j '' S, S)) using 1
  ext y
  obtain ⟨w, rfl⟩ := e.surjective y
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, Homeomorph.symm_apply_apply, hδ]
  rfl

/-- The image of a square has a neighbourhood in a polyhedral manifold which is again one, with
the old boundary in its boundary and no new boundary near the image, such that on any triangulation
of it a cocycle is a coboundary if it is one on the image. -/
theorem exists_neighbourhood [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) {n : ℕ} [NeZero n] (hX : IsPLManifoldSet n K.space)
    {f : (Fin 2 → ℝ) → E} (hf : IsPiecewiseAffineOn f (plBall 2))
    (hfm : MapsTo f (plBall 2) K.space) :
    ∃ (K₁ : SimplicialComplex ℝ E) (O : Set E), K₁.faces.Finite ∧
      IsPLManifoldSet n K₁.space ∧ K₁.space ⊆ K.space ∧ MapsTo f (plBall 2) K₁.space ∧
      plBoundary n K.space ∩ K₁.space ⊆ plBoundary n K₁.space ∧ IsOpen O ∧
      f '' plBall 2 ⊆ O ∧ plBoundary n K₁.space ∩ O ⊆ plBoundary n K.space ∧
      ∀ K₂ : SimplicialComplex ℝ E, K₂.faces.Finite → IsSubdivision K₂ K₁ →
        ∀ z : E → E → ZMod 2, IsEdgeCocycle K₂ z → ∀ φ : E → ZMod 2,
        (∀ s ∈ K₂.faces, convexHull ℝ (s : Set E) ⊆ f '' plBall 2 →
          ∀ a ∈ s, ∀ b ∈ s, z a b = φ a + φ b) →
        ∃ ψ : E → ZMod 2, ∀ s ∈ K₂.faces, ∀ a ∈ s, ∀ b ∈ s, z a b = ψ a + ψ b := by
  classical
  obtain ⟨T, hT, hTspace, hTaff⟩ := exists_complex_affineOn hf
  -- the image is a union of hulls of vertex images
  have himage : ⋃ t ∈ Finset.image f '' T.faces, convexHull ℝ (t : Set E) = f '' plBall 2 := by
    rw [← hTspace, biUnion_image, SimplicialComplex.space, image_iUnion₂]
    refine iUnion₂_congr fun s hs ↦ ?_
    obtain ⟨g, hg⟩ := hTaff s hs
    rw [Finset.coe_image, hg.image_eq, (hg.mono (subset_convexHull ℝ _)).image_eq]
    exact (AffineMap.image_convexHull (g : (Fin 2 → ℝ) →ᵃ[ℝ] E) _).symm
  obtain ⟨K', hK', hsub, -, hfull⟩ :=
    exists_subdivision hK ∅ (hT.image (Finset.image f))
  have hfull' := fun s hs ↦ hfull _ subset_rfl s hs
  simp only [himage] at hfull'
  let P : E → ℝ := (f '' plBall 2).indicator fun _ ↦ 1
  have hP : ∀ t ∈ K'.faces, ∀ v ∈ t, P v ≠ 1 / 2 := fun t _ v _ ↦ by
    by_cases hv : v ∈ f '' plBall 2 <;> simp [P, hv]
  obtain ⟨hX₁, hbd⟩ := isPLManifoldSet_superlevel hK' hP fun x hx _ ↦ by
    rw [hsub.space_eq] at hx ⊢
    exact hX x hx
  obtain ⟨K₁, hK₁, hK₁space, -, hK₁full⟩ :=
    exists_triangulation_superlevel hK' P (1 / 2) (S := K'.faces) hK'
  rw [← hK₁space] at hX₁ hbd
  -- the vertex map is one on the image
  have hone : ∀ x ∈ f '' plBall 2, x ∈ K'.space ∧ vertexMap K' P x = 1 := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hx
    have hxK : f w ∈ K'.space := hsub.space_eq ▸ hfm hw
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K' hxK
    have hxs' := openFace_subset_convexHull s hxs
    refine ⟨hxK, ?_⟩
    rw [vertexMap_eq_sum hs hxs', ← (bary_spec hs hxs').2.2.1]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvS : v ∈ f '' plBall 2 :=
      hfull' s hs (.inr ⟨f w, hxs, w, hw, rfl⟩) (subset_convexHull ℝ _ hv)
    simp [P, hvS]
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1
    (isPiecewiseAffineOn_vertexMap hK' P).1 (Ioi (1 / 2)) isOpen_Ioi
  refine ⟨K₁, O, hK₁, hX₁, fun x hx ↦ hsub.space_eq.subset (hK₁space.subset hx).1,
    fun w hw ↦ ?_, ?_, hO, fun x hx ↦ ?_, ?_, fun K₂ hK₂ hsub₂ z hz φ hφ ↦ ?_⟩
  · obtain ⟨h, h1⟩ := hone _ (mem_image_of_mem f hw)
    exact hK₁space.superset ⟨h, by rw [h1]; norm_num⟩
  · rintro x ⟨hx, hx₁⟩
    rw [hbd, hsub.space_eq]
    exact .inr ⟨hx, (hK₁space.subset hx₁).2⟩
  · obtain ⟨h, h1⟩ := hone x hx
    exact (hOeq.subset ⟨by rw [mem_preimage, h1]; norm_num, h⟩).1
  · rintro x ⟨hx, hxO⟩
    rw [hbd, hsub.space_eq] at hx
    refine hx.elim (fun h ↦ absurd (hOeq.superset ⟨hxO, hsub.space_eq ▸ h.1⟩).1 ?_) fun h ↦ h.1
    simp [h.2]
  · have hspace₂ := hsub₂.space_eq.trans hK₁space
    refine exists_coboundary_superlevel hK' hK₂ hspace₂ hz rfl (fun u hu hne ↦ ?_) fun u hu hsA ↦
      hφ u hu (hsA.trans (iUnion₂_subset fun t ⟨ht, htP⟩ ↦ hfull' t ht (.inl fun v hv ↦ ?_)))
    · obtain ⟨t, ht, hut⟩ := hsub₂.exists_openFace_subset hu
      obtain ⟨x, hxu, hxA⟩ := hne
      have htA := hK₁full {t ∈ K'.faces | ∀ v ∈ t, 1 / 2 ≤ P v} (fun t ht ↦ ht.1) t ht
        (.inr ⟨x, hut hxu, hxA⟩)
      exact (convexHull_subset_of_openFace_subset hut).trans htA
    · by_contra hvS
      have := htP v hv
      simp [P, hvS] at this
      norm_num at this

end Canon
