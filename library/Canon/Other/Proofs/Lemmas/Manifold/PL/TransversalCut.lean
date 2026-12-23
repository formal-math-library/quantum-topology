import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscImage
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCurve
import Canon.Other.Proofs.Lemmas.Manifold.PL.TransversalDisc
import Canon.Other.Proofs.Lemmas.Manifold.PL.TwoSheeted

/-!
# The folded disc below a generic disc of a two-sheeted complex

In a two-sheeted complex let a disc be a part, open in it, of the zero set of a map affine on the
faces with generic vertex values. In a fine symmetric subdivision its triangles form, below, a
transversal singular disc whose double curves are the common zeros of the map and its translate.
-/

open Set Topology Geometry
open Canon.TriangleSurface

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {p : F →L[ℝ] E} {τ : F ≃L[ℝ] F}
  {W W₂ : SimplicialComplex ℝ F} {h : F → ℝ} {s : Finset F} {v z : F}

/-- A map with given vertex values takes the mean of the values on combinations inside a face. -/
theorem vertexMap_sum (hs : s ∈ W.faces) {t : Finset F}
    (ht : (t : Set F) ⊆ convexHull ℝ (s : Set F)) {w : F → ℝ} (hw : ∀ a ∈ t, 0 ≤ w a)
    (hw₁ : ∑ a ∈ t, w a = 1) :
    vertexMap W h (∑ a ∈ t, w a • a) = ∑ a ∈ t, w a * vertexMap W h a := by
  obtain ⟨g, hg⟩ := exists_affine_interpolation (W.indep hs) h
  rw [vertexMap_eq_affine hs ((convex_convexHull ℝ _).sum_mem hw hw₁ fun a ha ↦ ht ha) hg,
    affine_sum_smul g hw₁]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [smul_eq_mul, vertexMap_eq_affine hs (ht ha) hg]

/-- A map with given vertex values is affine along segments inside a face. -/
theorem vertexMap_combo (hs : s ∈ W.faces) {x y : F} (hx : x ∈ convexHull ℝ (s : Set F))
    (hy : y ∈ convexHull ℝ (s : Set F)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    vertexMap W h (a • x + b • y) = a * vertexMap W h x + b * vertexMap W h y := by
  obtain ⟨g, hg⟩ := exists_affine_interpolation (W.indep hs) h
  rw [vertexMap_eq_affine hs (convex_convexHull ℝ _ hx hy ha hb hab) hg,
    vertexMap_eq_affine hs hx hg, vertexMap_eq_affine hs hy hg]
  exact Convex.combo_affine_apply (f := (g : F →ᵃ[ℝ] ℝ)) hab

omit [FiniteDimensional ℝ F] in
/-- The map with translated vertex values is the translated map. -/
theorem IsTwoSheeted.vertexMap_comp (h₁ : IsTwoSheeted p τ W) (hz : z ∈ W.space) :
    vertexMap W (fun a ↦ h (τ a)) z = vertexMap W h (τ z) := by
  classical
  obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 hz
  obtain ⟨w, hw, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hzs
  have hinj : InjOn τ s := τ.injective.injOn
  let w' : F → ℝ := fun b ↦ w (τ b)
  have hw'1 : ∑ b ∈ s.image τ, w' b = 1 := by
    rw [Finset.sum_image hinj]; simpa [w', h₁.involutive _] using hw₁
  have hw'0 : ∀ b ∈ s.image τ, 0 ≤ w' b := fun b hb ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    simpa [w', h₁.involutive a] using hw a ha
  have hτ : ∑ b ∈ s.image τ, w' b • b = τ (∑ a ∈ s, w a • a) := by
    rw [Finset.sum_image hinj, map_sum]
    simp [w', h₁.involutive _]
  rw [← hτ, vertexMap_eq_sum hs hzs, vertexMap_eq_sum (h₁.image_mem s hs)
    (Finset.mem_convexHull'.2 ⟨w', hw'0, hw'1, rfl⟩), Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [bary_eq hs hw hw₁, if_pos ha, bary_eq (h₁.image_mem s hs) hw'0 hw'1,
    if_pos (Finset.mem_image_of_mem τ ha)]
  simp [w', h₁.involutive a]

omit [FiniteDimensional ℝ F] in
/-- A face below has a lift through each point over it. -/
theorem IsTwoSheeted.exists_lift [DecidableEq E] (h₁ : IsTwoSheeted p τ W) {κ : Finset E}
    (hκ : κ ∈ Finset.image p '' W.faces) (hv : v ∈ W.space)
    (hvκ : p v ∈ convexHull ℝ (κ : Set E)) :
    ∃ s ∈ W.faces, v ∈ convexHull ℝ (s : Set F) ∧ s.image p = κ := by
  classical
  obtain ⟨s, hs, rfl⟩ := hκ
  obtain ⟨y, hy, hyv⟩ := (image_convexHull_finset (p : F →ₗ[ℝ] E) s).superset hvκ
  rcases h₁.eq_or y (W.convexHull_subset_space hs hy) v hv hyv with rfl | rfl
  · exact ⟨s, hs, hy, rfl⟩
  · refine ⟨s.image τ, h₁.image_mem s hs,
      (image_convexHull_finset (τ : F →ₗ[ℝ] F) s).subset (mem_image_of_mem τ hy), ?_⟩
    rw [Finset.image_image]
    exact Finset.image_congr fun b _ ↦ h₁.map_eq b

variable [FiniteDimensional ℝ E] [DecidableEq E] [DecidableEq F] {K : SimplicialComplex ℝ E}
  {R : Set E} {R' : Set F}
  {j : (Fin 2 → ℝ) → F} {T : Finset (Finset F)}

/-- Below a generic disc of a two-sheeted three-manifold complex, its triangles in a fine symmetric
subdivision form a transversal singular disc. -/
theorem exists_isTransversalDisc_of_cut (hW : W.faces.Finite) (h₁ : IsTwoSheeted p τ W)
    (hX : IsPLManifoldSet 3 W.space) (hP : HasIndependentValues W h fun a ↦ h (τ a))
    (hW₂ : W₂.faces.Finite) (h₂ : IsTwoSheeted p τ W₂) (hsub : IsSubdivision W₂ W)
    (hsign : ∀ s ∈ W₂.faces, ∀ x ∈ openFace s, ∀ y ∈ openFace s,
      SignType.sign (vertexMap W h x) = SignType.sign (vertexMap W h y))
    (hK : K.faces = Finset.image p '' W.faces)
    (hbdK : plBoundary 3 W.space = W.space ∩ p ⁻¹' plBoundary 3 K.space)
    (hp : MapsTo p R' R) (hj : IsPLDiscIn W.space R' j)
    (hrel : ∃ U, IsOpen U ∧ j '' plBall 2 = U ∩ {x | x ∈ W.space ∧ vertexMap W h x = 0})
    (hT : IsDisc T)
    (hsimp : ∀ s, s ∈ simplices T ↔ s ∈ W₂.faces ∧ convexHull ℝ (s : Set F) ⊆ j '' plBall 2)
    (hrim : ⋃ e ∈ boundary T, convexHull ℝ (e : Set F) = j '' plSphere 1)
    (hcover : j '' plBall 2 ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set F)) :
    ∃ σ φ, IsTransversalDisc K R T p σ φ := by
  classical
  obtain ⟨U, hU, hDU⟩ := hrel
  set D := j '' plBall 2 with hD
  set H := vertexMap W h with hHdef
  have hcompact : IsCompact D := (show IsCompact (plBall 2) by
    rw [show plBall 2 = Metric.closedBall (0 : Fin 2 → ℝ) 1 by
      ext y; simp [plBall, pi_norm_le_iff_of_nonneg zero_le_one]]
    exact isCompact_closedBall _ _).image_of_continuousOn hj.isPiecewiseAffineOn.1
  have hDspace : ∀ x ∈ D, x ∈ W.space := fun x hx ↦ (hDU.subset hx).2.1
  have hDzero : ∀ x ∈ D, H x = 0 := fun x hx ↦ (hDU.subset hx).2.2
  -- a convex set of zeros which meets the disc lies in it
  have hclopen : ∀ {C : Set F}, Convex ℝ C → C ⊆ W.space → (∀ x ∈ C, H x = 0) →
      (C ∩ D).Nonempty → C ⊆ D := by
    intro C hC hCs hC0 ⟨x, hxC, hxD⟩ y hy
    by_contra hyD
    obtain ⟨w, hwC, hwU, hwD⟩ := hC.isPreconnected U Dᶜ hU hcompact.isClosed.isOpen_compl
      (fun w _ ↦ (em (w ∈ D)).imp (fun h ↦ (hDU.subset h).1) id)
      ⟨x, hxC, (hDU.subset hxD).1⟩ ⟨y, hy, hyD⟩
    exact hwD (hDU.superset ⟨hwU, hCs hwC, hC0 w hwC⟩)
  -- faces of the fine complex
  have hcoarse : ∀ r ∈ W₂.faces, ∃ s ∈ W.faces,
      convexHull ℝ (r : Set F) ⊆ convexHull ℝ (s : Set F) := fun r hr ↦ by
    obtain ⟨s, hs, hrs⟩ := hsub.exists_face r hr
    exact ⟨s, hs, convexHull_min hrs (convex_convexHull ℝ _)⟩
  have hr_space : ∀ r ∈ W₂.faces, convexHull ℝ (r : Set F) ⊆ W.space := fun r hr ↦
    hsub.space_eq ▸ W₂.convexHull_subset_space hr
  have hτmem : ∀ {r : Finset F} {y : F}, y ∈ convexHull ℝ (r : Set F) →
      τ y ∈ convexHull ℝ ((r.image τ : Finset F) : Set F) := fun {r y} hy ↦
    (image_convexHull_finset (τ : F →ₗ[ℝ] F) r).subset (mem_image_of_mem τ hy)
  have hτsurj : ∀ {r : Finset F} {y : F}, y ∈ convexHull ℝ ((r.image τ : Finset F) : Set F) →
      τ y ∈ convexHull ℝ (r : Set F) := fun {r y} hy ↦ by
    obtain ⟨a, ha, rfl⟩ := (image_convexHull_finset (τ : F →ₗ[ℝ] F) r).superset hy
    show τ (τ a) ∈ _
    rwa [h₁.involutive a]
  have hτopen : ∀ {r : Finset F} {y : F}, y ∈ openFace r → τ y ∈ openFace (r.image τ) :=
    fun {r y} hy ↦ mem_openFace_image (τ : F →ₗ[ℝ] F) hy
  have hsignτ : ∀ r ∈ W₂.faces, ∀ x ∈ openFace r, ∀ y ∈ openFace r,
      SignType.sign (H (τ x)) = SignType.sign (H (τ y)) := fun r hr x hx y hy ↦
    hsign _ (h₂.image_mem r hr) _ (hτopen hx) _ (hτopen hy)
  have hface_zero : ∀ r ∈ W₂.faces, (∀ a ∈ r, H a = 0) →
      ∀ y ∈ convexHull ℝ (r : Set F), H y = 0 := by
    intro r hr h0 y hy
    obtain ⟨s, hs, hrs⟩ := hcoarse r hr
    obtain ⟨w, hw, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hy
    rw [hHdef, vertexMap_sum hs ((subset_convexHull ℝ _).trans hrs) hw hw₁]
    exact Finset.sum_eq_zero fun a ha ↦ by rw [← hHdef, h0 a ha, mul_zero]
  -- vertices, edges and the two sheets
  set V := vertices T with hVdef
  have hTW : ∀ t ∈ T, t ∈ W₂.faces ∧ convexHull ℝ (t : Set F) ⊆ D := fun t ht ↦
    (hsimp t).1 (mem_simplices_self ht (Finset.card_pos.1 (by rw [hT.card_eq t ht]; norm_num)))
  have hV : ∀ a, a ∈ V ↔ {a} ∈ W₂.faces ∧ a ∈ D := fun a ↦ by
    rw [hVdef, mem_vertices]
    refine ⟨fun ⟨t, ht, hat⟩ ↦ ⟨W₂.down_closed (hTW t ht).1 (Finset.singleton_subset_iff.2 hat)
      (Finset.singleton_nonempty a), (hTW t ht).2 (subset_convexHull ℝ _ hat)⟩, fun ⟨ha, haD⟩ ↦ ?_⟩
    have := (hsimp {a}).2 ⟨ha, by simpa using haD⟩
    obtain ⟨-, t, ht, hat⟩ := mem_simplices.1 this
    exact ⟨t, ht, hat (Finset.mem_singleton_self a)⟩
  have hedge : ∀ e, e ∈ edges T ↔ e ∈ W₂.faces ∧ e.card = 2 ∧ convexHull ℝ (e : Set F) ⊆ D :=
    fun e ↦ by
      rw [mem_edges]
      constructor
      · rintro ⟨hc, t, ht, het⟩
        have := (hsimp e).1 (mem_simplices.2 ⟨Finset.card_pos.1 (by omega), t, ht, het⟩)
        exact ⟨this.1, hc, this.2⟩
      · rintro ⟨he, hc, heD⟩
        exact ⟨hc, (mem_simplices.1 ((hsimp e).2 ⟨he, heD⟩)).2⟩
  let dbl : F → Prop := fun a ↦ a ∈ V ∧ τ a ∈ V
  let σ : F → F := fun a ↦ if dbl a then τ a else a
  have hσdbl : ∀ {a}, dbl a → σ a = τ a := fun {a} ha ↦ if_pos ha
  have hdblτ : ∀ {a}, dbl a → dbl (τ a) := fun {a} ha ↦ ⟨ha.2, by rw [h₁.involutive a]; exact ha.1⟩
  have hσinv : Function.Involutive σ := fun a ↦ by
    by_cases ha : dbl a
    · rw [hσdbl ha, hσdbl (hdblτ ha), h₁.involutive a]
    · simp [σ, if_neg ha]
  have hσp : ∀ a, p (σ a) = p a := fun a ↦ by
    by_cases ha : dbl a
    · rw [hσdbl ha, h₁.map_eq]
    · simp [σ, if_neg ha]
  have hinjr : ∀ r ∈ W₂.faces, InjOn p (r : Set F) := fun r hr ↦
    (h₂.injOn hr).mono (subset_convexHull ℝ _)
  have hτne : ∀ r ∈ W₂.faces, r.image τ ≠ r := fun r hr he ↦ by
    obtain ⟨a, ha⟩ := W₂.nonempty_of_mem_faces hr
    have ha' : τ a ∈ r := he ▸ Finset.mem_image_of_mem τ ha
    exact h₂.ne a (W₂.subset_space hr ha) (hinjr r hr ha' ha (h₁.map_eq a))
  have hτimg : ∀ r : Finset F, (r.image τ).image p = r.image p := fun r ↦ by
    rw [Finset.image_image]
    exact Finset.image_congr fun a _ ↦ h₁.map_eq a
  have hσimg : ∀ r : Finset F, (r.image σ).image p = r.image p := fun r ↦ by
    rw [Finset.image_image]
    exact Finset.image_congr fun a _ ↦ hσp a
  have hpartner : ∀ e, e ∈ partners σ T ↔ e ∈ edges T ∧ e.image τ ∈ edges T := by
    intro e
    rw [partners, Finset.mem_filter]
    refine ⟨fun ⟨he, he', hne⟩ ↦ ⟨he, ?_⟩, fun ⟨he, he'⟩ ↦ ?_⟩
    · rcases h₂.eq_or_eq_image ((hedge e).1 he).1 ((hedge _).1 he').1 (hσimg e).symm with
        heq | heq
      · exact absurd heq hne
      · exact heq ▸ he'
    · have heq : e.image σ = e.image τ := Finset.image_congr fun a ha ↦ hσdbl
        ⟨edge_subset_vertices he ha, edge_subset_vertices he' (Finset.mem_image_of_mem τ ha)⟩
      exact ⟨he, heq ▸ he', heq ▸ hτne e ((hedge e).1 he).1⟩
  have hpvert : ∀ {e a}, e ∈ partners σ T → a ∈ e → dbl a := fun {e a} he ha ↦
    ⟨edge_subset_vertices ((hpartner e).1 he).1 ha,
      edge_subset_vertices ((hpartner e).1 he).2 (Finset.mem_image_of_mem τ ha)⟩
  -- the common zeros
  set C := doubleLocus W h fun a ↦ h (τ a) with hCdef
  have hC : ∀ y, y ∈ C ↔ y ∈ W.space ∧ H y = 0 ∧ H (τ y) = 0 := fun y ↦
    ⟨fun hy ↦ ⟨hy.1, hy.2.1, (h₁.vertexMap_comp (h := h) hy.1).symm.trans hy.2.2⟩,
      fun hy ↦ ⟨hy.1, hy.2.1, (h₁.vertexMap_comp (h := h) hy.1).trans hy.2.2⟩⟩
  have hclosed : ∀ r ∈ W₂.faces, (openFace r ∩ C).Nonempty → convexHull ℝ (r : Set F) ⊆ C := by
    rintro r hr ⟨y₀, hy₀, hy₀C⟩ y hy
    obtain ⟨-, e0, e0'⟩ := (hC y₀).1 hy₀C
    have hm := combo_mem_openFace hy hy₀ (l := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    obtain ⟨s, hs, hrs⟩ := hcoarse r hr
    obtain ⟨s', hs', hrs'⟩ := hcoarse _ (h₂.image_mem r hr)
    have hy₀h := openFace_subset_convexHull r hy₀
    refine (hC y).2 ⟨hr_space r hr hy, ?_, ?_⟩
    · have h1 := hsign r hr _ hm _ hy₀
      rw [e0, sign_zero, sign_eq_zero_iff, hHdef, vertexMap_combo hs (hrs hy) (hrs hy₀h)
        (by norm_num) (by norm_num) (by norm_num), ← hHdef, e0] at h1
      linarith
    · have h1 := hsignτ r hr _ hm _ hy₀
      rw [e0', sign_zero, sign_eq_zero_iff, map_add, map_smul, map_smul, hHdef,
        vertexMap_combo hs' (hrs' (hτmem hy)) (hrs' (hτmem hy₀h))
        (by norm_num) (by norm_num) (by norm_num), ← hHdef, e0'] at h1
      linarith
  have hpC : ∀ {v}, dbl v → v ∈ C := fun {v} hv ↦ (hC v).2 ⟨hDspace v ((hV v).1 hv.1).2,
    hDzero v ((hV v).1 hv.1).2, hDzero _ ((hV _).1 hv.2).2⟩
  have hcurve : ∀ {v}, dbl v → ∀ e, e ∈ (partners σ T).filter (v ∈ ·) ↔
      e ∈ W₂.faces ∧ e.card = 2 ∧ v ∈ e ∧ convexHull ℝ (e : Set F) ⊆ C := by
    intro v hv e
    rw [Finset.mem_filter, hpartner, hedge, hedge]
    constructor
    · rintro ⟨⟨⟨he, hec, heD⟩, -, -, heD'⟩, hve⟩
      exact ⟨he, hec, hve, fun y hy ↦ (hC y).2
        ⟨hr_space e he hy, hDzero y (heD hy), hDzero _ (heD' (hτmem hy))⟩⟩
    · rintro ⟨he, hec, hve, heC⟩
      refine ⟨⟨⟨he, hec, hclopen (convex_convexHull ℝ _) (hr_space e he)
          (fun y hy ↦ ((hC y).1 (heC hy)).2.1)
          ⟨v, subset_convexHull ℝ _ hve, ((hV v).1 hv.1).2⟩⟩,
        h₂.image_mem e he, ?_, hclopen (convex_convexHull ℝ _) (hr_space _ (h₂.image_mem e he))
          (fun y hy ↦ ?_) ⟨τ v, hτmem (subset_convexHull ℝ _ hve), ((hV _).1 hv.2).2⟩⟩, hve⟩
      · rw [Finset.card_image_of_injective _ τ.injective, hec]
      · have := ((hC (τ y)).1 (heC (hτsurj hy))).2.2
        rwa [h₁.involutive y] at this
  have hbdvert : ∀ {v}, dbl v → (v ∈ vertices (boundary T) ↔ v ∈ plBoundary 3 W.space) := by
    intro v hv
    obtain ⟨hvW, hvD⟩ := (hV v).1 hv.1
    rw [mem_vertices]
    refine ⟨fun ⟨e, he, hve⟩ ↦ ?_, fun hvb ↦ ?_⟩
    · exact (hj.inter_plBoundary.superset
        (hrim.subset (mem_iUnion₂.2 ⟨e, he, subset_convexHull ℝ _ hve⟩))).2
    · obtain ⟨e, he, hve⟩ := mem_iUnion₂.1 (hrim.superset (hj.inter_plBoundary.subset ⟨hvD, hvb⟩))
      obtain ⟨heK, -, -⟩ := (hedge e).1 (boundary_subset_edges he)
      exact ⟨e, he, face_subset_of_mem hvW heK
        (show v ∈ openFace ({v} : Finset F) by rw [openFace_singleton]; rfl) hve
        (Finset.mem_singleton_self v)⟩
  have hcard : ∀ {v}, dbl v → ((partners σ T).filter (v ∈ ·)).card =
      if v ∈ vertices (boundary T) then 1 else 2 := fun {v} hv ↦ by
    obtain ⟨h1, h2⟩ := card_curve_edges hP hW hX hsub hW₂ hclosed ((hV v).1 hv.1).1 (hpC hv)
      (hcurve hv)
    split_ifs with hb
    · exact h1 ((hbdvert hv).1 hb)
    · exact h2 (mt (hbdvert hv).2 hb)
  have hdouble : ∀ v, v ∈ vertices (partners σ T) ↔ dbl v := fun v ↦ by
    rw [mem_vertices]
    refine ⟨fun ⟨e, he, hve⟩ ↦ hpvert he hve, fun hv ↦ ?_⟩
    obtain ⟨e, he⟩ := Finset.card_pos.1
      (show 0 < ((partners σ T).filter (v ∈ ·)).card by rw [hcard hv]; split_ifs <;> norm_num)
    exact ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩
  -- the functions on the faces below
  let Ψ : Finset F → E →ᴬ[ℝ] ℝ := fun s ↦
    if hh : ∃ a : E →ᴬ[ℝ] ℝ, ∀ b ∈ s, a (p b) = h b then hh.choose else 0
  let φ : F → Finset E → E →ᴬ[ℝ] ℝ := fun v κ ↦
    if hh : ∃ s, s ∈ W.faces ∧ v ∈ convexHull ℝ (s : Set F) ∧ s.image p = κ then Ψ hh.choose else 0
  have hφ : ∀ {s v}, s ∈ W.faces → v ∈ convexHull ℝ (s : Set F) →
      φ v (s.image p) = Ψ s ∧ ∀ y ∈ convexHull ℝ (s : Set F), Ψ s (p y) = H y := by
    intro s v hs hv
    have hh : ∃ s', s' ∈ W.faces ∧ v ∈ convexHull ℝ (s' : Set F) ∧ s'.image p = s.image p :=
      ⟨s, hs, hv, rfl⟩
    refine ⟨?_, fun y hy ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hh.choose_spec
      simp only [φ, dif_pos hh]
      exact congrArg Ψ (h₁.eq_of_image_eq h1 hs h3 h2 hv)
    · obtain ⟨g, hg⟩ := exists_affine_interpolation (W.indep hs) h
      have hex : ∃ a : E →ᴬ[ℝ] ℝ, ∀ b ∈ s, a (p b) = h b := by
        have hpinj : InjOn p (s : Set F) := (h₁.injOn hs).mono (subset_convexHull ℝ _)
        have hind := affineIndependent_image_of_injOn (W.indep hs) (g := p.toContinuousAffineMap)
          (fun _ _ ↦ rfl) (h₁.injOn hs)
        obtain ⟨a, ha⟩ := exists_affine_interpolation hind
          (fun e ↦ h (Function.invFunOn p s e))
        exact ⟨a, fun b hb ↦ by
          rw [ha (p b) (Finset.mem_image_of_mem p hb), hpinj.leftInvOn_invFunOn hb]⟩
      simp only [Ψ, dif_pos hex]
      rw [hHdef, vertexMap_eq_affine hs hy
        (g := hex.choose.comp p.toContinuousAffineMap) fun b hb ↦ hex.choose_spec b hb]
      rfl
  have hφτ : ∀ {s v}, s ∈ W.faces → v ∈ convexHull ℝ (s : Set F) →
      φ (τ v) (s.image p) = Ψ (s.image τ) ∧
        ∀ y ∈ convexHull ℝ (s : Set F), Ψ (s.image τ) (p y) = H (τ y) := by
    intro s v hs hv
    obtain ⟨h1, h2⟩ := hφ (h₁.image_mem s hs) (hτmem hv)
    rw [hτimg] at h1
    exact ⟨h1, fun y hy ↦ by rw [← h₁.map_eq y]; exact h2 _ (hτmem hy)⟩
  have hlift : ∀ {v κ}, v ∈ V → κ ∈ K.faces → p v ∈ convexHull ℝ (κ : Set E) →
      ∃ s ∈ W.faces, v ∈ convexHull ℝ (s : Set F) ∧ s.image p = κ := fun {v κ} hv hκ hvκ ↦
    h₁.exists_lift (hK ▸ hκ) (hDspace v ((hV v).1 hv).2) hvκ
  -- the lift through one vertex of a triangle holds the others over the face
  have hcommon : ∀ {t v x s}, t ∈ T → v ∈ t → x ∈ t → s ∈ W.faces →
      v ∈ convexHull ℝ (s : Set F) → p x ∈ convexHull ℝ ((s.image p : Finset E) : Set E) →
      x ∈ convexHull ℝ (s : Set F) := by
    intro t v x s ht hvt hxt hs hvs hxs
    obtain ⟨r, hr, htr⟩ := hcoarse t (hTW t ht).1
    have hrK : r.image p ∈ K.faces := hK ▸ mem_image_of_mem _ hr
    have hsK : s.image p ∈ K.faces := hK ▸ mem_image_of_mem _ hs
    have hpr : ∀ {y}, y ∈ convexHull ℝ (r : Set F) →
        p y ∈ convexHull ℝ ((r.image p : Finset E) : Set E) :=
      fun {y} hy ↦ (image_convexHull_finset (p : F →ₗ[ℝ] E) r).subset (mem_image_of_mem p hy)
    have hxr := htr (subset_convexHull ℝ _ hxt)
    have hvr := htr (subset_convexHull ℝ _ hvt)
    have hvμ := K.inter_subset_convexHull hrK hsK ⟨hpr hvr,
      (image_convexHull_finset (p : F →ₗ[ℝ] E) s).subset (mem_image_of_mem p hvs)⟩
    have hxμ := K.inter_subset_convexHull hrK hsK ⟨hpr hxr, hxs⟩
    rw [← Finset.coe_inter] at hvμ hxμ
    obtain ⟨hv₁, hi₁, hf₁⟩ := h₁.mem_filter_of_map_mem hr Finset.inter_subset_left hvr hvμ
    obtain ⟨hv₂, hi₂, hf₂⟩ := h₁.mem_filter_of_map_mem hs Finset.inter_subset_right hvs hvμ
    have heq := h₁.eq_of_image_eq hf₁ hf₂ (hi₁.trans hi₂.symm) hv₁ hv₂
    have hx₁ := (h₁.mem_filter_of_map_mem hr Finset.inter_subset_left hxr hxμ).1
    rw [heq] at hx₁
    exact convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) hx₁
  have hvalue : ∀ {t v x κ}, t ∈ T → v ∈ t → x ∈ t → dbl v → κ ∈ K.faces →
      p v ∈ convexHull ℝ (κ : Set E) → p x ∈ convexHull ℝ (κ : Set E) →
      ∃ s ∈ W.faces, v ∈ convexHull ℝ (s : Set F) ∧ x ∈ convexHull ℝ (s : Set F) ∧
        s.image p = κ ∧ φ v κ (p x) = H x ∧ φ (σ v) κ (p x) = H (τ x) := by
    intro t v x κ ht hvt hxt hv hκ hvκ hxκ
    obtain ⟨s, hs, hvs, rfl⟩ := hlift hv.1 hκ hvκ
    have hxs := hcommon ht hvt hxt hs hvs hxκ
    refine ⟨s, hs, hvs, hxs, rfl, ?_, ?_⟩
    · rw [(hφ hs hvs).1, (hφ hs hvs).2 x hxs]
    · rw [hσdbl hv, (hφτ hs hvs).1, (hφτ hs hvs).2 x hxs]
  -- double exactly where the translated map vanishes
  have hzero : ∀ {t v x s}, t ∈ T → v ∈ t → x ∈ t → dbl v → s ∈ W.faces →
      v ∈ convexHull ℝ (s : Set F) → x ∈ convexHull ℝ (s : Set F) →
      (H (τ x) = 0 ↔ dbl x) := by
    intro t v x s ht hvt hxt hv hs hvs hxs
    refine ⟨fun h0 ↦ ?_, fun hx ↦ hDzero _ ((hV _).1 hx.2).2⟩
    have hxV : x ∈ V := mem_vertices.2 ⟨t, ht, hxt⟩
    have hsτ := h₁.image_mem s hs
    have hsubD : segment ℝ (τ v) (τ x) ⊆ D := by
      refine hclopen (convex_segment _ _) (fun y hy ↦ W.convexHull_subset_space hsτ
        ((convex_convexHull ℝ _).segment_subset (hτmem hvs) (hτmem hxs) hy)) ?_
        ⟨τ v, left_mem_segment ℝ _ _, ((hV _).1 hv.2).2⟩
      rintro y ⟨a, b, ha, hb, hab, rfl⟩
      rw [hHdef, vertexMap_combo hsτ (hτmem hvs) (hτmem hxs) ha hb hab, ← hHdef, h0,
        hDzero _ ((hV _).1 hv.2).2, mul_zero, mul_zero, add_zero]
    refine ⟨hxV, (hV _).2 ⟨?_, hsubD (right_mem_segment ℝ _ _)⟩⟩
    simpa using h₂.image_mem {x} ((hV x).1 hxV).1
  obtain ⟨K₂, hK₂, -, -⟩ := h₂.exists_projection hW₂
  have hK₂mem : ∀ t ∈ T, t.image p ∈ K₂.faces := fun t ht ↦ hK₂ ▸ mem_image_of_mem _ (hTW t ht).1
  refine ⟨σ, φ, ?_⟩
  exact
  { toIsFolded :=
      { toIsDisc := hT
        involutive := hσinv
        map_eq := hσp
        injOn_triangle := fun t ht ↦ hinjr t (hTW t ht).1
        injOn_image := fun t ht t' ht' heq ↦ by
          rcases h₂.eq_or_eq_image (hTW t ht).1 (hTW t' ht').1 heq with he | he
          · exact he.symm
          · exfalso
            have h3 := hT.card_eq t ht
            have := (card_le_two_of_subset_doubleLocus hP hW hX hsub (hTW t ht).1 fun y hy ↦
              (hC y).2 ⟨hr_space t (hTW t ht).1 hy, hDzero y ((hTW t ht).2 hy),
                hDzero _ ((hTW t' ht').2 (he ▸ hτmem hy))⟩).1
            omega
        vertex_eq := fun v hv w hw hvw ↦ by
          obtain ⟨hv', hvD⟩ := (hV v).1 hv
          obtain ⟨hw', hwD⟩ := (hV w).1 hw
          rcases h₁.eq_or v (hDspace v hvD) w (hDspace w hwD) hvw with he | he
          · exact .inl he
          · exact .inr (he.trans (hσdbl ⟨hv, he ▸ hw⟩).symm)
        edge_eq := fun e he f hf hef ↦ by
          rcases h₂.eq_or_eq_image ((hedge e).1 he).1 ((hedge f).1 hf).1 hef with heq | heq
          · exact .inl heq
          · refine .inr
              (heq.trans (Finset.image_congr fun a ha ↦ (hσdbl ⟨edge_subset_vertices he ha,
              edge_subset_vertices hf (heq ▸ Finset.mem_image_of_mem τ ha)⟩).symm))
        partners_interior := fun e he hb ↦ by
          obtain ⟨heW, hec, -⟩ := (hedge e).1 ((hpartner e).1 he).1
          obtain ⟨v, hve⟩ := Finset.card_pos.1 (by omega : 0 < e.card)
          have heC := ((hcurve (hpvert he hve) e).1 (Finset.mem_filter.2 ⟨he, hve⟩)).2.2.2
          obtain ⟨q, hq, hq4, -, hopen⟩ :=
            (card_le_two_of_subset_doubleLocus hP hW hX hsub heW heC).2 hec
          obtain ⟨y, hy⟩ := openFace_nonempty (Finset.card_pos.1 (by omega : 0 < e.card))
          have hyb := (hj.inter_plBoundary.superset (hrim.subset
            (mem_iUnion₂.2 ⟨e, hb, openFace_subset_convexHull e hy⟩))).2
          obtain ⟨O, f, hf, hyO⟩ := hX y hyb.1
          exact (pos_of_mem_openFace_of_card hf hq hq4 (hopen hy) hyO).ne'
            ((hf.mem_plBoundary_iff ⟨hyb.1, hyO⟩).1 hyb)
        ne_self := fun v hv ↦ by
          have hd := (hdouble v).1 hv
          rw [hσdbl hd]
          exact h₂.ne v (hsub.space_eq.symm ▸ hDspace v ((hV v).1 hd.1).2)
        card_at := fun v hv ↦ hcard ((hdouble v).1 hv)
        mem_partners := fun v hv hσv hne ↦ (hdouble v).2 <| by
          by_cases hd : dbl v
          · exact hd
          · exact absurd (if_neg hd) hne }
    affineIndependent := fun t ht ↦ by
      let ι : t ↪ (t.image p : Finset E) :=
        ⟨fun x ↦ ⟨p x, Finset.mem_image_of_mem p x.2⟩, fun a b hab ↦
          Subtype.ext (hinjr t (hTW t ht).1 a.2 b.2 (congrArg Subtype.val hab))⟩
      exact (K₂.indep (hK₂mem t ht)).comp_embedding ι
    inter_subset := fun s hs t ht ↦ by
      have := K₂.inter_subset_convexHull (hK₂mem s hs) (hK₂mem t ht)
      rwa [Finset.coe_image, Finset.coe_image, ← Finset.coe_image, ← Finset.coe_image,
        ← Finset.coe_inter, Finset.coe_image, Finset.coe_image] at this
    exists_face := fun t ht ↦ by
      obtain ⟨r, hr, htr⟩ := hcoarse t (hTW t ht).1
      exact ⟨r.image p, hK ▸ mem_image_of_mem _ hr, fun x hx ↦
        (image_convexHull_finset (p : F →ₗ[ℝ] E) r).subset
          (mem_image_of_mem p (htr (subset_convexHull ℝ _ hx)))⟩
    rim_subset := fun e he ↦ by
      have := image_convexHull_finset (p : F →ₗ[ℝ] E) e
      rw [Finset.coe_image] at this
      refine this.superset.trans ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hp (hj.rim_subset (hrim.subset (mem_iUnion₂.2 ⟨e, he, hy⟩)))
    exists_boundary_edge := fun t ht β _ hβb a hat hne hβ ↦ by
      have haW := W₂.down_closed (hTW t ht).1 hat hne
      obtain ⟨y, hy⟩ := openFace_nonempty hne
      have hyt := convexHull_mono (Finset.coe_subset.2 hat) (openFace_subset_convexHull a hy)
      have hpy : p y ∈ convexHull ℝ (β : Set E) := by
        refine convexHull_min ?_ (convex_convexHull ℝ _) ((image_convexHull_finset
          (p : F →ₗ[ℝ] E) a).subset (mem_image_of_mem p (openFace_subset_convexHull a hy)))
        rintro _ hmem
        obtain ⟨x, hxa, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hmem)
        exact hβ x hxa
      have hyD := (hTW t ht).2 hyt
      have hyb : y ∈ plBoundary 3 W.space := hbdK.superset ⟨hDspace y hyD, hβb hpy⟩
      obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 (hrim.superset (hj.inter_plBoundary.subset ⟨hyD, hyb⟩))
      exact ⟨e, he, Finset.image_subset_image
        (face_subset_of_mem haW ((hedge e).1 (boundary_subset_edges he)).1 hy hye)⟩
    exists_direction := fun v hv p₀ q₀ ↦ by
      have hd := (hdouble v).1 hv
      obtain ⟨f, hf, hvf⟩ := exists_face_mem_openFace W (hpC hd).1
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1
        (show 1 < f.card by have := hP.three_le_card hf hvf (hpC hd); omega)
      have hD' := sub_ne_zero.2 (hP.ne f hf a ha b hb hab)
      have hfv : p v ∈ openFace (f.image p) := mem_openFace_image (p : F →ₗ[ℝ] E) hvf
      refine ⟨f.image p, hK ▸ mem_image_of_mem _ hf, hfv,
        ((p₀ * h (τ b) - q₀ * h b) / (h a * h (τ b) - h b * h (τ a))) • (p a - p v) +
        ((q₀ * h a - p₀ * h (τ a)) / (h a * h (τ b) - h b * h (τ a))) • (p b - p v), ?_, ?_⟩
      · have key : ∀ c ∈ f, p c - p v ∈ vectorSpan ℝ (openFace (f.image p)) := fun c hc ↦ by
          have hmid := combo_mem_openFace
            (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem p hc))) hfv
            (l := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
          have := Submodule.smul_mem _ (2 : ℝ) (vsub_mem_vectorSpan ℝ hmid hfv)
          convert this using 1
          rw [vsub_eq_sub]
          module
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (key a ha))
          (Submodule.smul_mem _ _ (key b hb))
      · intro κ hκ hvκ
        obtain ⟨s, hs, hvs, rfl⟩ := hlift hd.1 hκ hvκ
        have hfs := face_subset_of_mem hf hs hvf hvs
        have hlin : ∀ (ψ : E →ᴬ[ℝ] ℝ) x y, ψ.contLinear (x - y) = ψ x - ψ y := fun ψ x y ↦ by
          rw [congrFun ψ.decomp x, congrFun ψ.decomp y]
          simp
        have hval : ∀ {c}, c ∈ f → Ψ s (p c) = h c ∧ Ψ (s.image τ) (p c) = h (τ c) := fun {c} hc ↦
          ⟨by rw [(hφ hs hvs).2 c (subset_convexHull ℝ _ (hfs hc)), hHdef,
              vertexMap_vertex hs (hfs hc)],
            by rw [(hφτ hs hvs).2 c (subset_convexHull ℝ _ (hfs hc)), hHdef,
              vertexMap_vertex (h₁.image_mem s hs) (Finset.mem_image_of_mem τ (hfs hc))]⟩
        have hv0 := (hC v).1 (hpC hd)
        rw [hσdbl hd, (hφ hs hvs).1, (hφτ hs hvs).1]
        simp only [map_add, map_smul, hlin, smul_eq_mul, (hval ha).1, (hval ha).2, (hval hb).1,
          (hval hb).2, (hφ hs hvs).2 v hvs, (hφτ hs hvs).2 v hvs, hv0.2.1, hv0.2.2, sub_zero]
        constructor <;>
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD'] <;> ring
    value_congr := fun v hv κ hκ κ' hκ' x hx hvκ hxκ hvκ' hxκ' ↦ by
      have hd := (hdouble v).1 hv
      obtain ⟨s, hs, hvs, rfl⟩ := hlift hd.1 hκ hvκ
      obtain ⟨s', hs', hvs', rfl⟩ := hlift hd.1 hκ' hvκ'
      have hvμ := K.inter_subset_convexHull hκ hκ' ⟨hvκ, hvκ'⟩
      have hxμ := K.inter_subset_convexHull hκ hκ' ⟨hxκ, hxκ'⟩
      rw [← Finset.coe_inter] at hvμ hxμ
      obtain ⟨hv₁, hi₁, hf₁⟩ := h₁.mem_filter_of_map_mem hs Finset.inter_subset_left hvs hvμ
      obtain ⟨hv₂, hi₂, hf₂⟩ := h₁.mem_filter_of_map_mem hs' Finset.inter_subset_right hvs' hvμ
      have heq := h₁.eq_of_image_eq hf₁ hf₂ (hi₁.trans hi₂.symm) hv₁ hv₂
      rw [← hi₁] at hxμ
      obtain ⟨y, hy, hyx⟩ := (image_convexHull_finset (p : F →ₗ[ℝ] E) _).superset hxμ
      rw [(hφ hs hvs).1, (hφ hs' hvs').1, ← hyx]
      exact ((hφ hs hvs).2 y
        (convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) hy)).trans
        ((hφ hs' hvs').2 y (convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
          (heq ▸ hy))).symm
    value_eq_zero := fun t ht v hvt hv x hxt κ hκ hvκ hxκ ↦ by
      have hd := (hdouble v).1 hv
      obtain ⟨s, hs, hvs, hxs, -, e1, e2⟩ := hvalue ht hvt hxt hd hκ hvκ hxκ
      rw [e1, e2, hdouble]
      exact ⟨hDzero x ((hTW t ht).2 (subset_convexHull ℝ _ hxt)),
        hzero ht hvt hxt hd hs hvs hxs⟩
    sheet_congr := fun t ht v hvt x hxt hv hx κ hκ hvκ hxκ ↦ by
      have hd := (hdouble v).1 hv
      have hdx := (hdouble x).1 hx
      obtain ⟨s, hs, hvs, hxs, rfl, -, -⟩ := hvalue ht hvt hxt hd hκ hvκ hxκ
      rw [hσdbl hd, hσdbl hdx, (hφ hs hvs).1, (hφ hs hxs).1, (hφτ hs hvs).1, (hφτ hs hxs).1]
      exact ⟨rfl, rfl⟩
    mem_partners_of_double := fun t ht v hvt x hxt hvx hv hx ↦ by
      have hd := (hdouble v).1 hv
      have hdx := (hdouble x).1 hx
      have he : ({v, x} : Finset F) ∈ edges T := mem_edges.2 ⟨Finset.card_pair hvx, t, ht,
        Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hxt)⟩
      obtain ⟨heW, -, -⟩ := (hedge _).1 he
      have hemW := h₂.image_mem _ heW
      refine (hpartner _).2 ⟨he, (hedge _).2 ⟨hemW, ?_, ?_⟩⟩
      · rw [Finset.card_image_of_injective _ τ.injective, Finset.card_pair hvx]
      · refine hclopen (convex_convexHull ℝ _) (hr_space _ hemW) (hface_zero _ hemW fun a ha ↦ ?_)
          ⟨τ v, hτmem (subset_convexHull ℝ _ (by simp)), ((hV _).1 hd.2).2⟩
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact hDzero _ ((hV _).1 hd.2).2
        · rw [Finset.mem_singleton.1 hb]
          exact hDzero _ ((hV _).1 hdx.2).2
    exists_off := fun t ht v _ _ ↦ by
      by_contra! hall
      have h3 := hT.card_eq t ht
      have := (card_le_two_of_subset_doubleLocus hP hW hX hsub (hTW t ht).1 fun y hy ↦
        (hC y).2 ⟨hr_space t (hTW t ht).1 hy, hDzero y ((hTW t ht).2 hy),
          hface_zero _ (h₂.image_mem t (hTW t ht).1) (fun a ha ↦ by
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
            exact hDzero _ ((hV _).1 ((hdouble b).1 (hall b hb)).2).2) _ (hτmem hy)⟩).1
      omega
    same_side := fun t ht v hvt hv x hxt y hyt hx hy κ hκ hvκ hxκ hyκ ↦ by
      have hd := (hdouble v).1 hv
      obtain ⟨s, hs, hvs, hxs, rfl, -, ex⟩ := hvalue ht hvt hxt hd hκ hvκ hxκ
      have hys := hcommon ht hvt hyt hs hvs hyκ
      rw [ex, hσdbl hd, (hφτ hs hvs).1, (hφτ hs hvs).2 y hys]
      have hx0 : H (τ x) ≠ 0 := fun h0 ↦ hx ((hdouble x).2 ((hzero ht hvt hxt hd hs hvs hxs).1 h0))
      have hy0 : H (τ y) ≠ 0 := fun h0 ↦ hy ((hdouble y).2 ((hzero ht hvt hyt hd hs hvs hys).1 h0))
      by_contra hneg
      have hlt : H (τ x) * H (τ y) < 0 := (not_lt.1 hneg).lt_of_ne (mul_ne_zero hx0 hy0)
      have hxy : x ≠ y := fun he ↦ by
        rw [he] at hlt
        exact absurd hlt (not_lt.2 (mul_self_nonneg _))
      have heW : ({x, y} : Finset F) ∈ W₂.faces := W₂.down_closed (hTW t ht).1
        (Finset.insert_subset hxt (Finset.singleton_subset_iff.2 hyt)) (Finset.insert_nonempty _ _)
      have hopen : ∀ l : ℝ, 0 < l → l < 1 → (1 - l) • x + l • y ∈ openFace ({x, y} : Finset F) :=
        fun l hl hl1 ↦ ⟨fun z ↦ if z = y then l else 1 - l, fun z _ ↦ by
            dsimp only; split_ifs <;> linarith,
          by rw [Finset.sum_pair hxy]; simp [hxy], by rw [Finset.sum_pair hxy]; simp [hxy]⟩
      have hlin : ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
          H (τ ((1 - l) • x + l • y)) = (1 - l) * H (τ x) + l * H (τ y) := fun l hl hl1 ↦ by
        rw [map_add, map_smul, map_smul, hHdef]
        exact vertexMap_combo (h₁.image_mem s hs) (hτmem hxs) (hτmem hys) (sub_nonneg.2 hl1) hl
          (sub_add_cancel _ _)
      set l₀ := H (τ x) / (H (τ x) - H (τ y))
      have hdiff : H (τ x) - H (τ y) ≠ 0 := fun h0 ↦ by
        rw [sub_eq_zero.1 h0] at hlt
        exact absurd hlt (not_lt.2 (mul_self_nonneg _))
      have hl₀ : 0 < l₀ ∧ l₀ < 1 := by
        rcases lt_or_gt_of_ne hx0 with hneg' | hpos'
        · have : 0 < H (τ y) := by nlinarith
          exact ⟨div_pos_of_neg_of_neg hneg' (by linarith),
            by rw [div_lt_one_of_neg (by linarith)]; linarith⟩
        · have : H (τ y) < 0 := by nlinarith
          exact ⟨div_pos hpos' (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩
      have h1 := hsignτ _ heW _ (hopen _ hl₀.1 hl₀.2) _
        (hopen (l₀ / 2) (by linarith [hl₀.1]) (by linarith [hl₀.2]))
      rw [hlin _ hl₀.1.le hl₀.2.le, show (1 - l₀) * H (τ x) + l₀ * H (τ y) = 0 by
        simp only [l₀]; field_simp; ring, sign_zero, eq_comm, sign_eq_zero_iff,
        hlin _ (by linarith [hl₀.1]) (by linarith [hl₀.2])] at h1
      have h2 : (1 - l₀) * H (τ x) + l₀ * H (τ y) = 0 := by simp only [l₀]; field_simp; ring
      exact hx0 (by linarith)
    opposite_side := fun e he v hve s hs t ht hst hes het x hxs y hyt hx hy κ hκ κ' hκ' hvκ hxκ
        hvκ' hyκ' ↦ by
      have hd := hpvert he hve
      obtain ⟨-, -, -, -, -, -, ex⟩ := hvalue hs (hes hve) hxs hd hκ hvκ hxκ
      obtain ⟨-, -, -, -, -, -, ey⟩ := hvalue ht (het hve) hyt hd hκ' hvκ' hyκ'
      rw [ex, ey]
      obtain ⟨heW, hec, heD⟩ := (hedge e).1 ((hpartner e).1 he).1
      have heC := ((hcurve hd e).1 (Finset.mem_filter.2 ⟨he, hve⟩)).2.2.2
      -- on a triangle at the edge the translated map has the sign of its third vertex
      have hthird : ∀ r ∈ T, e ⊆ r → ∀ a ∈ r, a ∉ vertices (partners σ T) →
          ∀ z ∈ openFace r, ∃ c > 0, H (τ z) = c * H (τ a) := by
        intro r hr her a har ha z hz
        obtain ⟨w, hw, hw₁, rfl⟩ := hz
        have hae : a ∉ e := fun hae ↦ ha ((hdouble a).2 (hpvert he hae))
        obtain rfl : insert a e = r := Finset.eq_of_subset_of_card_le (Finset.insert_subset har her)
          (by rw [Finset.card_insert_of_notMem hae, hT.card_eq r hr]; omega)
        obtain ⟨q, hq, hrq⟩ := hcoarse _ (hTW _ hr).1
        refine ⟨w a, hw a (Finset.mem_insert_self _ _), ?_⟩
        rw [hHdef, ← h₁.vertexMap_comp (h := h) (hr_space _ (hTW _ hr).1
            (Finset.mem_convexHull'.2 ⟨w, fun b hb ↦ (hw b hb).le, hw₁, rfl⟩)),
          vertexMap_sum hq ((subset_convexHull ℝ _).trans hrq) (fun b hb ↦ (hw b hb).le) hw₁,
          Finset.sum_insert hae, h₁.vertexMap_comp (h := h)
            (hr_space _ (hTW _ hr).1 (subset_convexHull ℝ _ (Finset.mem_insert_self a e))),
          Finset.sum_eq_zero fun b hb ↦ ?_, add_zero]
        rw [h₁.vertexMap_comp (h := h) (hr_space _ heW (subset_convexHull ℝ _ hb)),
          ← hHdef, hDzero _ ((hV _).1 (hpvert he hb).2).2, mul_zero]
      obtain ⟨q, hq, hq4, -, hopen⟩ :=
        (card_le_two_of_subset_doubleLocus hP hW hX hsub heW heC).2 hec
      obtain ⟨m, hm⟩ := openFace_nonempty (Finset.card_pos.1 (by omega : 0 < e.card))
      have hmq := hopen hm
      have hmh := openFace_subset_convexHull q hmq
      obtain ⟨-, hm0, hm0'⟩ := (hC m).1 (heC (openFace_subset_convexHull e hm))
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < q.card)
      have hD' := sub_ne_zero.2 (hP.ne q hq a ha b hb hab)
      let d := h a * h (τ b) - h b * h (τ a)
      -- a direction in the tetrahedron along which only the translated map changes
      let η : F → ℝ := fun z ↦ -h b / d * ((if z = a then 1 else 0) - bary W z m) +
        h a / d * ((if z = b then 1 else 0) - bary W z m)
      obtain ⟨-, -, hb1, hb2⟩ := bary_spec hq hmh
      have hη : ∀ g : F → ℝ, ∑ z ∈ q, η z * g z =
          -h b / d * (g a - vertexMap W g m) + h a / d * (g b - vertexMap W g m) := fun g ↦ by
        simp only [η, add_mul, mul_assoc, sub_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          if_pos ha, if_pos hb, vertexMap_eq_sum hq hmh, smul_eq_mul]
      have hη0 : ∑ z ∈ q, η z = 0 := by
        simp [η, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb, hb1]
      have hηh : ∑ z ∈ q, η z * h z = 0 := by
        rw [hη, ← hHdef, hm0]; field_simp; ring
      have hηk : ∑ z ∈ q, η z * h (τ z) = 1 := by
        rw [hη fun z ↦ h (τ z), h₁.vertexMap_comp (W.convexHull_subset_space hq hmh), ← hHdef, hm0']
        simp only [d]
        field_simp
        ring
      have hmD : m ∈ D := heD (openFace_subset_convexHull e hm)
      have hmW : m ∈ W.space := hDspace m hmD
      obtain ⟨O, hO, hmO, hOs⟩ := exists_star_nhds hW₂ heW hm
      have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), m + ε • ∑ z ∈ q, η z • z ∈ U ∩ O ∧
          ∀ z ∈ q, 0 < bary W z m + ε * η z := by
        refine (((continuous_const.add (continuous_id.smul continuous_const)).tendsto (0 : ℝ))
          |>.eventually ((hU.inter hO).mem_nhds ?_)).and ?_
        · simpa using And.intro (hDU.subset hmD).1 hmO
        · rw [Finset.eventually_all]
          intro z hz
          refine ((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ))
            |>.eventually_const_lt ?_
          simpa using (bary_pos_iff hq hmq z).2 hz
      obtain ⟨ε, hε, hεall⟩ := Metric.eventually_nhds_iff.1 hev
      have hnear : ∀ c : ℝ, |c| < ε → c ≠ 0 → ∃ r ∈ T, e ⊆ r ∧ ∃ z ∈ openFace r, H (τ z) = c := by
        intro c hc hc0
        obtain ⟨⟨hzU, hzO⟩, hpos⟩ := hεall (show dist c 0 < ε by simpa using hc)
        set z := m + c • ∑ w ∈ q, η w • w with hzdef
        have hzsum : ∑ w ∈ q, (bary W w m + c * η w) • w = z := by
          simp only [hzdef, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hb2]
        have hz1 : ∑ w ∈ q, (bary W w m + c * η w) = 1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hη0, hb1, mul_zero, add_zero]
        have hzq : z ∈ convexHull ℝ (q : Set F) :=
          Finset.mem_convexHull'.2 ⟨_, fun w hw ↦ (hpos w hw).le, hz1, hzsum⟩
        have hval : ∀ g : F → ℝ,
            vertexMap W g z = vertexMap W g m + c * ∑ w ∈ q, η w * g w := fun g ↦ by
          rw [vertexMap_eq_sum hq hzq, Finset.sum_congr rfl fun w hw ↦ by
            rw [← hzsum, bary_eq hq (fun w hw ↦ (hpos w hw).le) hz1, if_pos hw]]
          simp only [smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
            vertexMap_eq_sum hq hmh]
        have hzW := W.convexHull_subset_space hq hzq
        have hz0 : H z = 0 := by
          rw [hHdef, hval, ← hHdef, hm0, hηh, mul_zero, add_zero]
        have hzc : H (τ z) = c := by
          rw [hHdef, ← h₁.vertexMap_comp hzW, hval, h₁.vertexMap_comp hmW, ← hHdef, hm0', hηk,
            zero_add, mul_one]
        have hzD : z ∈ D := hDU.superset ⟨hzU, hzW, hz0⟩
        obtain ⟨r, hr, her, hzr⟩ := hOs z ⟨hsub.space_eq.symm ▸ hzW, hzO⟩
        obtain ⟨t', ht', hzt'⟩ := mem_iUnion₂.1 (hcover hzD)
        have hrt := face_subset_of_mem hr (hTW t' ht').1 hzr hzt'
        have hrD : convexHull ℝ (r : Set F) ⊆ D :=
          (convexHull_mono (Finset.coe_subset.2 hrt)).trans (hTW t' ht').2
        obtain ⟨-, r', hr', hrr'⟩ := mem_simplices.1 ((hsimp r).2 ⟨hr, hrD⟩)
        have hre : r ≠ e := fun hre ↦ hc0 (by
          rw [← hzc]
          exact ((hC z).1 (heC (hre ▸ openFace_subset_convexHull r hzr))).2.2)
        have : r = r' := by
          refine Finset.eq_of_subset_of_card_le hrr' ?_
          rw [hT.card_eq r' hr']
          have := Finset.card_lt_card (lt_of_le_of_ne her fun he ↦ hre he.symm)
          omega
        subst this
        exact ⟨r, hr', her, z, hzr, hzc⟩
      obtain ⟨r₁, hr₁, her₁, z₁, hz₁, e₁⟩ :=
        hnear (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith) (half_pos hε).ne'
      obtain ⟨r₂, hr₂, her₂, z₂, hz₂, e₂⟩ :=
        hnear (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
          (neg_ne_zero.2 (half_pos hε).ne')
      have hstar : T.filter (e ⊆ ·) = {s, t} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · exact Finset.insert_subset (Finset.mem_filter.2 ⟨hs, hes⟩)
            (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨ht, het⟩))
        · rw [Finset.card_pair hst]
          exact hT.degree_le e ((hpartner e).1 he).1
      have hmem : ∀ {r}, r ∈ T → e ⊆ r → r = s ∨ r = t := fun {r} hr her ↦ by
        have : r ∈ T.filter (e ⊆ ·) := Finset.mem_filter.2 ⟨hr, her⟩
        simpa [hstar] using this
      rcases hmem hr₁ her₁ with rfl | rfl <;> rcases hmem hr₂ her₂ with rfl | rfl
      · obtain ⟨c₁, hc₁, f₁⟩ := hthird _ hs hes x hxs hx z₁ hz₁
        obtain ⟨c₂, hc₂, f₂⟩ := hthird _ hs hes x hxs hx z₂ hz₂
        nlinarith
      · obtain ⟨c₁, hc₁, f₁⟩ := hthird _ hs hes x hxs hx z₁ hz₁
        obtain ⟨c₂, hc₂, f₂⟩ := hthird _ ht het y hyt hy z₂ hz₂
        have hX' : 0 < H (τ x) := pos_of_mul_pos_right (f₁ ▸ e₁.symm ▸ half_pos hε) hc₁.le
        exact mul_neg_of_pos_of_neg hX' (by nlinarith)
      · obtain ⟨c₁, hc₁, f₁⟩ := hthird _ ht het y hyt hy z₁ hz₁
        obtain ⟨c₂, hc₂, f₂⟩ := hthird _ hs hes x hxs hx z₂ hz₂
        have hY' : 0 < H (τ y) := pos_of_mul_pos_right (f₁ ▸ e₁.symm ▸ half_pos hε) hc₁.le
        exact mul_neg_of_neg_of_pos (by nlinarith) hY'
      · obtain ⟨c₁, hc₁, f₁⟩ := hthird _ ht het y hyt hy z₁ hz₁
        obtain ⟨c₂, hc₂, f₂⟩ := hthird _ ht het y hyt hy z₂ hz₂
        nlinarith }

end Canon
