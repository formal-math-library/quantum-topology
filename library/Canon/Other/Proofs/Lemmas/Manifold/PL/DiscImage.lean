import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Components
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex
import Canon.Other.Proofs.Lemmas.Manifold.PL.Superlevel
import Canon.Other.Proofs.Lemmas.Manifold.PL.ThreeManifoldComplex

/-!
# Triangulated discs

The square is a manifold whose boundary is the sphere, and so is each injective piecewise-affine
image of it. Conversely the triangles of a complex on such an image form a disc of triangles whose
boundary edges fill the image of the sphere.
-/

open Set Topology
open Canon.TriangleSurface

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A chart of the square at a given point, folded at the nearest corner, vanishes in its first
coordinate exactly when a coordinate of the point has absolute value one. -/
theorem exists_chart_plBall_two {x : Fin 2 → ℝ} (hx : x ∈ plBall 2) :
    ∃ U T, IsPLChartOn 2 (plBall 2) U T ∧ x ∈ U ∧ (T x 0 = 0 ↔ ∃ i, |x i| = 1) := by
  classical
  let ε : Fin 2 → ℝ := fun i ↦ if x i < 0 then -1 else 1
  have hεcase : ∀ i, ε i = 1 ∨ ε i = -1 := fun i ↦ by simp only [ε]; split_ifs <;> simp
  let a : Fin 2 → (Fin 2 → ℝ) →ᴬ[ℝ] ℝ := fun i ↦ ContinuousAffineMap.const ℝ _ 1 -
    (ε i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).toContinuousAffineMap
  have ha : ∀ i y, a i y = 1 - ε i * y i := fun i y ↦ by simp [a]
  have hax : ∀ i, a i x = 1 - |x i| := fun i ↦ by
    simp only [ha, ε]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.1 h)]; ring
  let U : Set (Fin 2 → ℝ) := {y | ∀ i, a i y < 2}
  let T : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ ![min (a 0 y) (a 1 y), a 0 y - a 1 y]
  let A : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦
    ![y 0 + max (y 1) 0, y 0 + max (-y 1) 0]
  let S : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y i ↦ ε i * (1 - A y i)
  have hA : Continuous A := continuous_pi (Fin.forall_fin_two.2
    ⟨by simp only [A, Matrix.cons_val_zero]; fun_prop,
      by simp only [A, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop⟩)
  let W : Set (Fin 2 → ℝ) := {y | A y 0 < 2 ∧ A y 1 < 2}
  have haS : ∀ i y, a i (S y) = A y i := fun i y ↦ by
    rcases hεcase i with h | h <;> simp only [ha, S, h] <;> ring
  have hball : ∀ y, y ∈ plBall 2 ↔ ∀ i, 0 ≤ a i y ∧ a i y ≤ 2 := fun y ↦ by
    refine forall_congr' fun i ↦ ?_
    rw [ha, abs_le]
    rcases hεcase i with h | h <;> rw [h] <;> constructor <;> intro hy <;> constructor <;>
      linarith [hy.1, hy.2]
  have hTA : ∀ y i, A (T y) i = a i y := fun y ↦ Fin.forall_fin_two.2 <| by
    simp only [A, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases le_total (a 0 y) (a 1 y) with h | h
    · simp [min_eq_left h, max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
    · simp [min_eq_right h, max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
  have hAT : ∀ y, T (S y) = y := fun y ↦ funext <| Fin.forall_fin_two.2 <| by
    simp only [T, haS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, A]
    rcases le_total 0 (y 1) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
      linarith
    · simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      linarith
  refine ⟨U, T, isPLChartOn_of_leftInvOn (S := S) (W := W) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
  · simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (a i).continuous continuous_const
  · exact (isOpen_lt ((continuous_apply 0).comp hA) continuous_const).inter
      (isOpen_lt ((continuous_apply 1).comp hA) continuous_const)
  · refine isPiecewiseAffineOn_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact ((isPiecewiseAffineOn_continuousAffineMap (a 0) _).min
        (isPiecewiseAffineOn_continuousAffineMap (a 1) _)).congr fun y _ ↦ by simp [T]
    · exact (isPiecewiseAffineOn_continuousAffineMap (a 0 - a 1) _).congr fun y _ ↦ by simp [T]
  · exact (continuous_pi fun i ↦
      continuous_const.mul (continuous_const.sub ((continuous_apply i).comp hA))).continuousOn
  · intro y hy
    refine ⟨?_, ?_⟩
    · show A (T y) 0 < 2 ∧ A (T y) 1 < 2
      rw [hTA, hTA]
      exact ⟨hy.2 0, hy.2 1⟩
    · show 0 ≤ min (a 0 y) (a 1 y)
      exact le_min ((hball y).1 hy.1 0).1 ((hball y).1 hy.1 1).1
  · rintro y ⟨⟨h₀, h₁⟩, hy⟩
    refine ⟨(hball _).2 fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [haS]
      refine ⟨?_, ?_⟩
      · fin_cases i <;> simp only [A, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> exact add_nonneg hy (le_max_right _ _)
      · fin_cases i
        exacts [h₀.le, h₁.le]
    · rw [haS]
      fin_cases i
      exacts [h₀, h₁]
  · intro y _
    funext i
    rcases hεcase i with h | h <;> simp only [S, hTA, ha, h] <;> ring
  · exact fun y _ ↦ hAT y
  · intro i
    rw [hax]
    linarith [abs_nonneg (x i)]
  · show min (a 0 x) (a 1 x) = 0 ↔ _
    rw [hax, hax, Fin.exists_fin_two]
    have h₀ := hx 0
    have h₁ := hx 1
    rcases le_total (1 - |x 0|) (1 - |x 1|) with h | h
    · rw [min_eq_left h]
      exact ⟨fun e ↦ .inl (by linarith), fun e ↦ e.elim (fun e ↦ by linarith) fun e ↦ by linarith⟩
    · rw [min_eq_right h]
      exact ⟨fun e ↦ .inr (by linarith), fun e ↦ e.elim (fun e ↦ by linarith) fun e ↦ by linarith⟩

/-- The square is a manifold with the sphere as boundary. -/
theorem isPLManifoldSet_plBall_two :
    IsPLManifoldSet 2 (plBall 2) ∧ plBoundary 2 (plBall 2) = plSphere 1 := by
  refine ⟨fun x hx ↦ ?_, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · obtain ⟨U, T, hT, hxU, -⟩ := exists_chart_plBall_two hx
    exact ⟨U, T, hT, hxU⟩
  · obtain ⟨U, T, hT, hxU, hiff⟩ := exists_chart_plBall_two hx.1
    exact ⟨hx.1, hiff.1 ((hT.mem_plBoundary_iff ⟨hx.1, hxU⟩).1 hx)⟩
  · obtain ⟨U, T, hT, hxU, hiff⟩ := exists_chart_plBall_two hx.1
    exact ⟨hx.1, U, T, hT, hxU, hiff.2 hx.2⟩

/-- A piecewise-affine homeomorphism carries charts and the boundary over. -/
theorem isPLManifoldSet_image {n : ℕ} [NeZero n] {X : Set E} {f : E → F} {g : F → E}
    (hX : IsPLManifoldSet n X) (hf : IsPiecewiseAffineOn f X)
    (hg : IsPiecewiseAffineOn g (f '' X)) (hgf : LeftInvOn g f X) :
    IsPLManifoldSet n (f '' X) ∧ plBoundary n (f '' X) = f '' plBoundary n X := by
  have hgm : MapsTo g (f '' X) X := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [hgf hx]
  have hfg : LeftInvOn f g (f '' X) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hgf hx]
  have there : ∀ {U : Set E} {φ : E → Fin n → ℝ}, IsPLChartOn n X U φ → ∀ x ∈ X ∩ U,
      ∃ V, IsPLChartOn n (f '' X) V (φ ∘ g) ∧ f x ∈ V := by
    intro U φ hφ x hx
    obtain ⟨V, hV, hVeq⟩ := hφ.transfer (W := univ) (W' := univ) isOpen_univ isOpen_univ
      (by rwa [inter_univ]) (by rw [inter_univ]; exact hf.1)
      (by rwa [inter_univ, inter_univ]) (by rw [inter_univ, inter_univ]; exact mapsTo_image f X)
      (by rwa [inter_univ]) (by rwa [inter_univ])
    refine ⟨V, hV, (hVeq.symm.subset ⟨⟨mem_image_of_mem f hx.1, trivial⟩, ?_⟩).2⟩
    show g (f x) ∈ U
    rw [hgf hx.1]
    exact hx.2
  refine ⟨?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨U, φ, hφ, hxU⟩ := hX x hx
    obtain ⟨V, hV, hxV⟩ := there hφ x ⟨hx, hxU⟩
    exact ⟨V, _, hV, hxV⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, V, ψ, hψ, hxV, h0⟩
    obtain ⟨U, φ, hφ, hxU⟩ := hX x hx
    obtain ⟨V', hV', hxV'⟩ := there hφ x ⟨hx, hxU⟩
    have h := (hV'.mem_plBoundary_iff ⟨mem_image_of_mem f hx, hxV'⟩).1
      ⟨mem_image_of_mem f hx, V, ψ, hψ, hxV, h0⟩
    rw [Function.comp_apply, hgf hx] at h
    exact ⟨x, ⟨hx, U, φ, hφ, hxU, h⟩, rfl⟩
  · rintro _ ⟨x, ⟨hx, U, φ, hφ, hxU, h0⟩, rfl⟩
    obtain ⟨V, hV, hxV⟩ := there hφ x ⟨hx, hxU⟩
    exact ⟨mem_image_of_mem f hx, V, _, hV, hxV, by rw [Function.comp_apply, hgf hx]; exact h0⟩

/-- The faces of one triangle form a complex. -/
theorem exists_triangle_complex {t : Finset E} (ht : AffineIndependent ℝ ((↑) : t → E))
    (h3 : t.card = 3) :
    ∃ (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite),
      K.space = convexHull ℝ (t : Set E) ∧ ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) = 1 := by
  classical
  have hne : t.Nonempty := Finset.card_pos.1 (by omega)
  let K : Geometry.SimplicialComplex ℝ E :=
    { faces := {s | s ⊆ t ∧ s.Nonempty}
      isRelLowerSet_faces := fun s hs ↦ ⟨hs.2, fun u hu hne ↦ ⟨hu.trans hs.1, hne⟩⟩
      indep := fun hs ↦ ht.mono (Finset.coe_subset.2 hs.1)
      inter_subset_convexHull := fun hs hu ↦ by
        exact (AffineIndependent.convexHull_inter' (ht.mono
          (Finset.coe_subset.2 (Finset.union_subset hs.1 hu.1)))).ge }
  have hK : K.faces.Finite := t.powerset.finite_toSet.subset fun s hs ↦
    Finset.mem_powerset.2 hs.1
  have hfin : hK.toFinset = t.powerset.filter (·.Nonempty) := by
    ext s
    rw [hK.mem_toFinset, Finset.mem_filter, Finset.mem_powerset]
    rfl
  refine ⟨K, hK, subset_antisymm ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    exact convexHull_mono (Finset.coe_subset.2 hs.1) hxs
  · exact K.convexHull_subset_space (s := t) ⟨subset_rfl, hne⟩
  · rw [hfin]
    refine Eq.trans (Finset.sum_congr rfl fun s hs ↦ ?_)
      ((sum_neg_one_pow_succ_card t).trans (if_neg hne.ne_empty))
    obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 :=
      ⟨s.card - 1, by have := (Finset.mem_filter.1 hs).2.card_pos; omega⟩
    simp [hk, pow_succ]

/-- The square is the space of a finite complex. -/
theorem exists_complex_plBall_two :
    ∃ Q : Geometry.SimplicialComplex ℝ (Fin 2 → ℝ), Q.faces.Finite ∧ Q.space = plBall 2 := by
  classical
  let L : Finset ((Fin 2 → ℝ) →ᴬ[ℝ] ℝ) := (Finset.univ ×ˢ ({1, -1} : Finset ℝ)).image fun p ↦
    ContinuousAffineMap.const ℝ _ 1 -
      (p.2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) p.1).toContinuousAffineMap
  have hball : plBall 2 = halfSpaceInter L := by
    ext y
    simp only [plBall, halfSpaceInter, L, mem_ofPred_eq, Finset.forall_mem_image, Prod.forall,
      Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    simp only [ContinuousAffineMap.coe_sub, ContinuousAffineMap.coe_const, Pi.sub_apply,
      Function.const_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      abs_le]
    exact ⟨fun h i b hb ↦ by rcases hb with rfl | rfl <;> linarith [(h i).1, (h i).2],
      fun h i ↦ ⟨by linarith [h i (-1) (.inr rfl)], by linarith [h i 1 (.inl rfl)]⟩⟩
  have hb : Bornology.IsBounded (plBall 2) := (Metric.isBounded_closedBall (x := 0) (r := 1)).subset
    fun y hy ↦ by rwa [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨_, finite_faces_signComplex L (plBall 2),
    (hball ▸ isSignClosed_halfSpaceInter subset_rfl :
      IsSignClosed L (plBall 2)).space_signComplex hb⟩

variable [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E} {j : (Fin 2 → ℝ) → E}

/-- An injective piecewise-affine image of the square is the space of a finite complex, and the map
has a piecewise-affine inverse there. -/
theorem exists_complex_image_plBall (hj : IsPiecewiseAffineOn j (plBall 2))
    (hinj : InjOn j (plBall 2)) :
    ∃ (K₁ : Geometry.SimplicialComplex ℝ E) (g : E → Fin 2 → ℝ), K₁.faces.Finite ∧
      K₁.space = j '' plBall 2 ∧ IsPiecewiseAffineOn g (j '' plBall 2) ∧
        LeftInvOn g j (plBall 2) := by
  obtain ⟨Q, hQ, hQs⟩ := exists_complex_plBall_two
  obtain ⟨K₁, g, h⟩ := exists_inverse_of_injOn hQ (hQs.symm ▸ hj) (hQs.symm ▸ hinj)
  rw [hQs] at h
  exact ⟨K₁, g, h⟩

/-- A polyhedron which is an injective piecewise-affine image of the square is a surface with the
image of the sphere as boundary, and has Euler sum one. -/
theorem manifold_and_euler_of_image_eq (hK : K.faces.Finite)
    (hj : IsPiecewiseAffineOn j (plBall 2)) (hinj : InjOn j (plBall 2))
    (hspace : j '' plBall 2 = K.space) :
    IsPLManifoldSet 2 K.space ∧ plBoundary 2 K.space = j '' plSphere 1 ∧
      ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) = 1 := by
  classical
  obtain ⟨-, g, -, -, hg, hgj⟩ := exists_complex_image_plBall hj hinj
  rw [hspace] at hg
  obtain ⟨hman, hbd⟩ := isPLManifoldSet_image isPLManifoldSet_plBall_two.1 hj (hspace ▸ hg) hgj
  rw [hspace, isPLManifoldSet_plBall_two.2] at hbd
  refine ⟨hspace ▸ hman, hbd, ?_⟩
  -- compare with one triangle
  let p : Fin 3 → Fin 2 → ℝ := ![0, Pi.single 0 1, Pi.single 1 1]
  have hp : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw h
    rw [Finset.univ.weightedVSub_eq_linear_combination hw] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [p, Fin.sum_univ_three] at h0 h1 hw
    intro i
    fin_cases i <;> simp <;> linarith
  have hT : IsDisc ({Finset.univ} : Finset (Finset (Fin 3))) := by
    refine { toIsSurface := ⟨by decide, by decide, ?_⟩, connected := ⟨by simp, ?_⟩,
             boundary_nonempty := by decide, eulerChar_eq := by decide }
    · intro v s hs _ t ht _
      rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 ht]
    · intro s hs t ht
      rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 ht]
  obtain ⟨j₀, hj₀, -⟩ := hT.exists_bijOn_plBall (g := p)
    (fun t _ ↦ hp.comp_embedding (Function.Embedding.subtype _)) fun s hs t ht ↦ by
      rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 ht, inter_self, Finset.inter_self]
  simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, Finset.coe_univ, image_univ] at hj₀
  have hp' : AffineIndependent ℝ ((↑) : ((Finset.univ : Finset (Fin 3)).image p) → Fin 2 → ℝ) := by
    have h' := hp.range
    rw [show range p = ↑((Finset.univ : Finset (Fin 3)).image p) by simp] at h'
    exact h'
  obtain ⟨K₁, hK₁, hK₁s, hχ⟩ := exists_triangle_complex hp'
    (by rw [Finset.card_image_of_injective _ hp.injective]; rfl)
  rw [Finset.coe_image, Finset.coe_univ, image_univ] at hK₁s
  have hgm : MapsTo g K.space (plBall 2) := by
    rw [← hspace]
    rintro _ ⟨x, hx, rfl⟩
    rwa [hgj hx]
  refine (euler_sum_eq_of_image_space_eq hK hK₁ (hj₀.isPiecewiseAffineOn.comp hg hgm) ?_ ?_).trans
    hχ
  · refine hj₀.bijOn.injOn.comp ?_ hgm
    rw [← hspace]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hgj hx, hgj hy] at h
    rw [h]
  · rw [image_comp, ← hspace, hgj.image_image, hj₀.bijOn.image_eq, hK₁s]

/-- The triangles of a complex on an injective piecewise-affine image of the square form a disc;
its boundary edges fill the image of the sphere and every face lies in a triangle. -/
theorem isDisc_topFaces_of_image_eq [DecidableEq E] (hK : K.faces.Finite)
    (hj : IsPiecewiseAffineOn j (plBall 2)) (hinj : InjOn j (plBall 2))
    (hspace : j '' plBall 2 = K.space) :
    IsDisc (topFaces hK 2) ∧
      ⋃ e ∈ boundary (topFaces hK 2), convexHull ℝ (e : Set E) = j '' plSphere 1 ∧
      simplices (topFaces hK 2) = hK.toFinset := by
  classical
  obtain ⟨hX, hbd, hχ⟩ := manifold_and_euler_of_image_eq hK hj hinj hspace
  set T := topFaces hK 2
  have hS := isSurface_topFaces hK hX
  have htop : ∀ s ∈ K.faces, ∃ t ∈ T, s ⊆ t := fun s hs ↦ by
    obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs)
    obtain ⟨U, φ, hφ, hyU⟩ := hX y (openFace_subset_space hs hy)
    obtain ⟨t, ht, hst⟩ := exists_facet_superset hK hs
    exact ⟨t, (mem_topFaces hK).2 ⟨ht.1, card_facet hK hφ hy hyU ht hst⟩, hst⟩
  have hsimp : simplices T = hK.toFinset := by
    ext s
    rw [mem_simplices, hK.mem_toFinset]
    exact ⟨fun ⟨hne, t, ht, hst⟩ ↦ K.down_closed ((mem_topFaces hK).1 ht).1 hst hne,
      fun hs ↦ ⟨K.nonempty_of_mem_faces hs, htop s hs⟩⟩
  have hedge : ∀ e, e ∈ boundary T ↔ e ∈ K.faces ∧ e.card = 2 ∧ (T.filter (e ⊆ ·)).card = 1 := by
    intro e
    rw [TriangleSurface.mem_boundary, mem_edges]
    refine ⟨fun ⟨⟨hc, t, ht, het⟩, hd⟩ ↦ ⟨K.down_closed ((mem_topFaces hK).1 ht).1 het
      (Finset.card_pos.1 (by omega)), hc, hd⟩, fun ⟨he, hc, hd⟩ ↦ ⟨⟨hc, htop e he⟩, hd⟩⟩
  -- the boundary edges fill the boundary
  have hrim : ⋃ e ∈ boundary T, convexHull ℝ (e : Set E) = plBoundary 2 K.space := by
    refine Subset.antisymm ?_ fun x hx ↦ ?_
    · refine iUnion₂_subset fun e he x hx ↦ ?_
      obtain ⟨hef, hec, hd⟩ := (hedge e).1 he
      obtain ⟨r, hre, hrne, hxr⟩ := exists_mem_openFace hx
      have hrf := K.down_closed hef hre hrne
      obtain ⟨U, φ, hφ, hxU⟩ := hX x (openFace_subset_space hrf hxr)
      obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hd
      have hq' : q ∈ T.filter (e ⊆ ·) := hq.symm ▸ Finset.mem_singleton_self q
      obtain ⟨hqT, heq⟩ := Finset.mem_filter.1 hq'
      obtain ⟨w, hw, rfl⟩ := topFaces_eq_insert hK hqT heq hec
      refine (mem_plBoundary_iff_exists_face hK hφ hrf hxr hxU).2 ⟨e, hef, hre, hec, w, hw,
        ((mem_topFaces hK).1 hqT).1, fun v hv hvf ↦ ?_⟩
      have hmem : insert v e ∈ T.filter (e ⊆ ·) := Finset.mem_filter.2 ⟨(mem_topFaces hK).2
        ⟨hvf, by rw [Finset.card_insert_of_notMem hv, hec]⟩, Finset.subset_insert v e⟩
      rw [hq, Finset.mem_singleton] at hmem
      exact (Finset.mem_insert.1 (hmem ▸ Finset.mem_insert_self v e)).resolve_right hv
    · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx.1
      obtain ⟨U, φ, hφ, hxU⟩ := hX x hx.1
      obtain ⟨e, hef, hse, hec, w, hw, hwf, hu⟩ :=
        (mem_plBoundary_iff_exists_face hK hφ hs hxs hxU).1 hx
      refine mem_iUnion₂.2 ⟨e, (hedge e).2 ⟨hef, hec, ?_⟩,
        convexHull_mono (Finset.coe_subset.2 hse) (openFace_subset_convexHull s hxs)⟩
      refine Finset.card_eq_one.2 ⟨insert w e, Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨(mem_topFaces hK).2
          ⟨hwf, by rw [Finset.card_insert_of_notMem hw, hec]⟩, Finset.subset_insert w e⟩,
          fun q hq ↦ ?_⟩⟩
      obtain ⟨hqT, heq⟩ := Finset.mem_filter.1 hq
      obtain ⟨v, hv, rfl⟩ := topFaces_eq_insert hK hqT heq hec
      rw [hu v hv ((mem_topFaces hK).1 hqT).1]
  have hball : IsPreconnected K.space := by
    rw [← hspace]
    have hconv : Convex ℝ (plBall 2) := fun x hx y hy a b ha hb hab i ↦ by
      have := abs_add_le (a * x i) (b * y i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
        abs_of_nonneg hb] at this ⊢
      nlinarith [mul_le_mul_of_nonneg_left (hx i) ha, mul_le_mul_of_nonneg_left (hy i) hb]
    exact hconv.isPreconnected.image j hj.1
  have hone : (fun _ ↦ 1 : Fin 2 → ℝ) ∈ plSphere 1 := ⟨fun _ ↦ by simp, 0, by simp⟩
  have hbne : (boundary T).Nonempty := by
    obtain ⟨e, he, -⟩ := mem_iUnion₂.1
      (hrim.symm.subset (hbd.symm.subset (mem_image_of_mem j hone)))
    exact ⟨e, he⟩
  obtain ⟨e₀, he₀⟩ := hbne
  obtain ⟨-, t₀, ht₀, -⟩ := mem_edges.1 (TriangleSurface.mem_boundary.1 he₀).1
  refine ⟨{ toIsSurface := hS, connected := ⟨⟨t₀, ht₀⟩, ?_⟩, boundary_nonempty := ⟨e₀, he₀⟩,
            eulerChar_eq := ?_ }, hrim.trans hbd, hsimp⟩
  · intro a ha b hb
    by_contra hab
    let A := component T a
    have hcl : ∀ B : Finset (Finset E), IsClosed (⋃ t ∈ B, convexHull ℝ (t : Set E)) := fun B ↦
      isClosed_biUnion_finset fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ
    have hcov : K.space ⊆ (⋃ t ∈ A, convexHull ℝ (t : Set E)) ∪
        ⋃ t ∈ T \ A, convexHull ℝ (t : Set E) := fun x hx ↦ by
      obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨t, ht, hst⟩ := htop s hs
      have hxt := convexHull_mono (Finset.coe_subset.2 hst) hxs
      by_cases htA : t ∈ A
      · exact .inl (mem_iUnion₂.2 ⟨t, htA, hxt⟩)
      · exact .inr (mem_iUnion₂.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, htA⟩, hxt⟩)
    have hne : ∀ t ∈ T, (convexHull ℝ (t : Set E) ∩ K.space).Nonempty := fun t ht ↦ by
      obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ((mem_topFaces hK).1 ht).1
      exact ⟨v, subset_convexHull ℝ _ hv,
        K.subset_space ((mem_topFaces hK).1 ht).1 hv⟩
    obtain ⟨x, -, hx₁, hx₂⟩ := (isPreconnected_closed_iff.1 hball) _ _ (hcl _) (hcl _) hcov
      (by
        obtain ⟨x, hx, hxK⟩ := hne a ha
        exact ⟨x, hxK, mem_iUnion₂.2 ⟨a, mem_component.2 ⟨ha, .refl⟩, hx⟩⟩)
      (by
        obtain ⟨x, hx, hxK⟩ := hne b hb
        exact ⟨x, hxK, mem_iUnion₂.2 ⟨b,
          Finset.mem_sdiff.2 ⟨hb, fun h ↦ hab (mem_component.1 h).2⟩, hx⟩⟩)
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx₁
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx₂
    obtain ⟨hsT, has⟩ := mem_component.1 hs
    obtain ⟨htT, htA⟩ := Finset.mem_sdiff.1 ht
    have hmem := K.inter_subset_convexHull ((mem_topFaces hK).1 hsT).1
      ((mem_topFaces hK).1 htT).1 ⟨hxs, hxt⟩
    obtain ⟨v, hvs, hvt⟩ : ((s : Set E) ∩ t).Nonempty := convexHull_nonempty_iff.1 ⟨x, hmem⟩
    exact htA (mem_component.2
      ⟨htT, has.trans (reflTransGen_adj_true (hS.star_connected v s hsT hvs t htT hvt))⟩)
  · rw [← neg_inj, ← alternatingCount_simplices_triangles hS.card_eq, alternatingCount, hsimp]
    refine Eq.trans ?_ (congrArg Neg.neg hχ)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by
      have := (K.nonempty_of_mem_faces (hK.mem_toFinset.1 hs)).card_pos
      omega⟩
    simp [hk, pow_succ]

end Canon
