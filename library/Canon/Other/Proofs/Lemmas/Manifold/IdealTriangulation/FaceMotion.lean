import Canon.Other.Proofs.Lemmas.Manifold.IdealPolygon.Chords
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.RimMatching
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.StraightDisc
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.InteriorDiscArcs

/-!
# Motions of a face between two systems of arcs

Two subsets of the surface that meet a straightened face in disjoint arcs, smooth inside and each
between two different sides, and agree near the boundary of the face are carried onto each other
inside the face by a compactly supported family of diffeomorphisms of the open face.

## Main declarations

* `Canon.IdealTriangulation.StraightDisc.exists_faceMotion`
-/

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

open PlaneCurves

/-- An arc across the disc, smooth inside, read backwards. -/
lemma PlaneCurves.IsInteriorSmoothDiscArc.reverse {u : ℝ → ℂ} (hu : IsInteriorSmoothDiscArc u) :
    IsInteriorSmoothDiscArc fun t => u (1 - t) := by
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨hu.toIsDiscArc.reverse,
    hu.contDiffOn.comp (contDiff_const.sub contDiff_id).contDiffOn hmem, fun t ht => ?_,
    fun t₀ ht₀ => ?_⟩
  · rw [deriv_comp_const_sub u 1 t]
    exact neg_ne_zero.2 (hu.deriv_ne _ (hmem t ht))
  · have h : Tendsto (fun t : ℝ => 1 - t) (𝓝[Ioo 0 1] t₀) (𝓝[Ioo 0 1] (1 - t₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto t₀).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall hmem⟩
    filter_upwards [h.eventually (hu.eventually_transverse (1 - t₀)
      (by rcases ht₀ with rfl | rfl <;> simp))] with t ht
    rw [deriv_comp_const_sub (fun x => Complex.normSq (u x)) 1 t]
    exact neg_ne_zero.2 ht

namespace IdealTriangulation.StraightDisc

variable {S : MarkedSurface} {T : IdealTriangulation S} {f : Fin T.numFaces}
  (D : T.StraightDisc f)

/-- Two sets that meet the face in systems of disjoint smooth arcs between different sides and
agree on an open set containing the boundary of the face differ inside it by a motion of the open
face with compact support. -/
theorem exists_faceMotion {n n' : ℕ} {u : Fin n → ℝ → ℂ} {v : Fin n' → ℝ → ℂ}
    (hu : ∀ i, IsInteriorSmoothDiscArc (u i)) (hv : ∀ i, IsInteriorSmoothDiscArc (v i))
    (hdu : Pairwise (Disjoint on fun i => u i '' Icc 0 1))
    (hdv : Pairwise (Disjoint on fun i => v i '' Icc 0 1))
    (hus : ∀ i, ∃ k l, k ≠ l ∧ D.toFun (u i 0) ∈ stdTriangleSide k ∧
      D.toFun (u i 1) ∈ stdTriangleSide l)
    (hvs : ∀ i, ∃ k l, k ≠ l ∧ D.toFun (v i 0) ∈ stdTriangleSide k ∧
      D.toFun (v i 1) ∈ stdTriangleSide l)
    {X Y W : Set S.carrier} (hX : ⋃ i, u i '' Icc 0 1 = closedBall 0 1 ∩ D.disc ⁻¹' X)
    (hY : ⋃ i, v i '' Icc 0 1 = closedBall 0 1 ∩ D.disc ⁻¹' Y) (hW : IsOpen W)
    (hsub : D.disc '' sphere 0 1 ⊆ W) (hXY : X ∩ W = Y ∩ W) :
    ∃ (Ψ : ℝ × ℝ → S.punctured) (g : ℝ → ℝ × ℝ → ℝ × ℝ) (C : Set (ℝ × ℝ)),
      IsOpenEmbedding Ψ ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Ψ ∧
      (∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ q)) ∧
      range (fun q => (Ψ q : S.carrier)) = T.openFace f ∧
      ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => g q.1 q.2) ∧ IsCompact C ∧
      (∀ s q, q ∉ C → g s q = q) ∧ (∀ q, g 0 q = q) ∧ (∀ s, Bijective (g s)) ∧
      (∀ s q, Bijective (fderiv ℝ (g s) q)) ∧
      ∀ q, (Ψ (g 1 q) : S.carrier) ∈ Y ↔ (Ψ q : S.carrier) ∈ X := by
  classical
  have hXY' : ∀ z, D.disc z ∈ W → (D.disc z ∈ X ↔ D.disc z ∈ Y) := fun z hz =>
    ⟨fun h => (hXY.subset ⟨h, hz⟩).1, fun h => (hXY.superset ⟨h, hz⟩).1⟩
  -- the same ends
  have hend : ∀ {m : ℕ} (w : Fin m → ℝ → ℂ), (∀ i, IsInteriorSmoothDiscArc (w i)) →
      ∀ Z : Set S.carrier, ⋃ i, w i '' Icc 0 1 = closedBall 0 1 ∩ D.disc ⁻¹' Z →
      ⋃ i, ({w i 0, w i 1} : Set ℂ) = sphere 0 1 ∩ D.disc ⁻¹' Z := by
    intro m w hw Z hZ
    ext z
    constructor
    · simp only [mem_iUnion]
      rintro ⟨i, rfl | rfl⟩
      · exact ⟨by simp [(hw i).norm_zero],
          (hZ.subset (mem_iUnion.2 ⟨i, mem_image_of_mem _ (by simp)⟩)).2⟩
      · exact ⟨by simp [(hw i).norm_one],
          (hZ.subset (mem_iUnion.2 ⟨i, mem_image_of_mem _ (by simp)⟩)).2⟩
    · rintro ⟨hz, hzZ⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hZ.superset ⟨sphere_subset_closedBall hz, hzZ⟩)
      refine mem_iUnion.2 ⟨i, ?_⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (mem_ball_zero_iff.1 ((hw i).mapsTo h))
          (not_lt.2 (mem_sphere_zero_iff_norm.1 hz).ge)
  obtain ⟨e, he⟩ := exists_equiv_discArcs_ends D.continuousOn D.injOn D.image_ball
    D.image_closedBall (fun i => (hu i).toIsDiscArc) (fun i => (hv i).toIsDiscArc) hdu hdv hus hvs
    (by
      rw [hend u hu X hX, hend v hv Y hY]
      exact Set.ext fun z => and_congr_right fun hz => hXY' z (hsub (mem_image_of_mem _ hz)))
  -- the second system directed like the first
  set v' : Fin n → ℝ → ℂ := fun i =>
    if v (e i) 0 = u i 0 ∧ v (e i) 1 = u i 1 then v (e i) else fun t => v (e i) (1 - t)
  have hv' : ∀ i, IsInteriorSmoothDiscArc (v' i) ∧ v' i '' Icc 0 1 = v (e i) '' Icc 0 1 ∧
      v' i 0 = u i 0 ∧ v' i 1 = u i 1 := fun i => by
    by_cases h : v (e i) 0 = u i 0 ∧ v (e i) 1 = u i 1
    · simp only [v', if_pos h]
      exact ⟨hv _, trivial, h.1, h.2⟩
    · obtain ⟨h0, h1⟩ := (he i).resolve_left h
      simp only [v', if_neg h, sub_zero, sub_self]
      exact ⟨(hv _).reverse, image_comp_one_sub _, h1, h0⟩
  have hvU : ⋃ i, v' i '' Icc 0 1 = ⋃ j, v j '' Icc 0 1 := by
    rw [iUnion_congr fun i => (hv' i).2.1]
    exact e.surjective.iUnion_comp fun j => v j '' Icc 0 1
  -- near the circle the systems agree
  obtain ⟨ρ, hρ, hρK⟩ := exists_lt_subset_ball
    (s := closedBall (0 : ℂ) 1 ∩ D.disc ⁻¹' Wᶜ)
    (D.continuousOn_disc.preimage_isClosed_of_isClosed isClosed_closedBall hW.isClosed_compl)
    (r := 1) (x := (0 : ℂ)) fun z hz => mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hz.1).lt_of_ne fun h =>
        hz.2 (hsub (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h))))
  have hset : (⋃ i, u i '' Icc 0 1) \ closedBall 0 ρ = (⋃ i, v' i '' Icc 0 1) \ closedBall 0 ρ := by
    rw [hvU, hX, hY]
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage]
    refine and_congr_left fun hzρ => and_congr_right fun hz => hXY' z ?_
    by_contra hzW
    exact hzρ (ball_subset_closedBall (hρK ⟨hz, hzW⟩))
  obtain ⟨M, K, hK, hKb, hMfix, hM⟩ := exists_motion_interiorDiscArcs hu (fun i => (hv' i).1) hdu
    (fun i j hij => by
      show Disjoint (v' i '' Icc 0 1) (v' j '' Icc 0 1)
      rw [(hv' i).2.1, (hv' j).2.1]
      exact hdv (e.injective.ne hij))
    (fun i => (hv' i).2.2.1) (fun i => (hv' i).2.2.2) hρ hset
  have hMU : M.toFun 1 '' (⋃ i, u i '' Icc 0 1) = ⋃ j, v j '' Icc 0 1 := by
    rw [image_iUnion, iUnion_congr fun i => hM i, hvU]
  -- in the plane of the open face
  obtain ⟨Ψ, hΨo, hΨs, hΨd, hΨ⟩ := D.exists_plane
  have hMfix' : ∀ τ, ∀ x ∉ K, M.invFun τ x = x := fun τ x hx => by
    conv_lhs => rw [← hMfix τ x hx]
    exact M.left_inv τ x
  have hball : ∀ (A B : ℝ → ℂ → ℂ), (∀ τ x, B τ (A τ x) = x) → (∀ τ, ∀ x ∉ K, B τ x = x) →
      ∀ τ, ∀ x ∈ ball (0 : ℂ) 1, A τ x ∈ ball (0 : ℂ) 1 := fun A B hBA hB τ x hx => by
    by_contra hn
    have := hBA τ x
    rw [hB τ _ fun h => hn (hKb h)] at this
    exact hn (by rw [this]; exact hx)
  have hb₁ := hball M.toFun M.invFun M.left_inv hMfix'
  have hb₂ := hball M.invFun M.toFun M.right_inv hMfix
  set g : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q => planeDiscInv (M.toFun s (planeDisc q))
  set g' : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q => planeDiscInv (M.invFun s (planeDisc q))
  have hsm : ∀ A : ℝ → ℂ → ℂ, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × ℂ => A q.1 q.2) → (∀ τ, ∀ x ∈ ball (0 : ℂ) 1, A τ x ∈ ball (0 : ℂ) 1) →
      ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => planeDiscInv (A q.1 (planeDisc q.2)) := by
    intro A hA hAb
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hA
    exact contDiffOn_planeDiscInv.comp_contDiff
      (hA.contDiff.comp (contDiff_fst.prodMk (contDiff_planeDisc.comp contDiff_snd)))
      fun q => hAb _ _ (planeDisc_mem q.2)
  have hgd : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => g q.1 q.2 := hsm _ M.contMDiff_toFun hb₁
  have hgd' : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => g' q.1 q.2 := hsm _ M.contMDiff_invFun hb₂
  have hl : ∀ s q, g' s (g s q) = q := fun s q => by
    show planeDiscInv (M.invFun s (planeDisc (planeDiscInv (M.toFun s (planeDisc q))))) = q
    rw [planeDisc_planeDiscInv (hb₁ s _ (planeDisc_mem q)), M.left_inv, planeDiscInv_planeDisc]
  have hr : ∀ s q, g s (g' s q) = q := fun s q => by
    show planeDiscInv (M.toFun s (planeDisc (planeDiscInv (M.invFun s (planeDisc q))))) = q
    rw [planeDisc_planeDiscInv (hb₂ s _ (planeDisc_mem q)), M.right_inv, planeDiscInv_planeDisc]
  have hd : ∀ s q, Bijective (fderiv ℝ (g s) q) := fun s q => by
    have h1 : DifferentiableAt ℝ (g s) q :=
      (hgd.comp (contDiff_prodMk_right s)).differentiable (by simp) q
    have h2 : DifferentiableAt ℝ (g' s) (g s q) :=
      (hgd'.comp (contDiff_prodMk_right s)).differentiable (by simp) (g s q)
    have hid := (h2.hasFDerivAt.comp q h1.hasFDerivAt).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq (Eventually.of_forall (hl s)))
    have hi : Injective (fderiv ℝ (g s) q) := fun a b h => by
      simpa [h] using (DFunLike.congr_fun hid a).symm.trans
        ((congrArg _ h).trans (DFunLike.congr_fun hid b))
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ (g s) q).toLinearMap) hi⟩
  refine ⟨Ψ, g, planeDiscInv '' K, hΨo, hΨs, hΨd, ?_, hgd,
    hK.image_of_continuousOn (contDiffOn_planeDiscInv.continuousOn.mono hKb),
    fun s q hq => ?_, fun q => ?_,
    fun s => ⟨LeftInverse.injective (hl s), RightInverse.surjective (hr s)⟩, hd, fun q => ?_⟩
  · ext x
    constructor
    · rintro ⟨q, rfl⟩
      show (Ψ q : S.carrier) ∈ T.openFace f
      rw [hΨ]
      exact D.disc_mem_openFace (planeDisc_mem q)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := D.image_ball.superset hy
      exact ⟨planeDiscInv z, (hΨ _).trans (by rw [planeDisc_planeDiscInv hz]; rfl)⟩
  · show planeDiscInv (M.toFun s (planeDisc q)) = q
    rw [hMfix s _ fun h => hq ⟨_, h, planeDiscInv_planeDisc q⟩, planeDiscInv_planeDisc]
  · show planeDiscInv (M.toFun 0 (planeDisc q)) = q
    rw [M.zero, planeDiscInv_planeDisc]
  · rw [hΨ, hΨ, show planeDisc (g 1 q) = M.toFun 1 (planeDisc q) from
      planeDisc_planeDiscInv (hb₁ 1 _ (planeDisc_mem q))]
    have h1 : ∀ {z : ℂ} {Z : Set S.carrier}, z ∈ ball (0 : ℂ) 1 →
        (z ∈ closedBall (0 : ℂ) 1 ∩ D.disc ⁻¹' Z ↔ D.disc z ∈ Z) := fun hz =>
      and_iff_right (ball_subset_closedBall hz)
    rw [← h1 (hb₁ 1 _ (planeDisc_mem q)), ← hY, ← hMU,
      (LeftInverse.injective (M.left_inv 1)).mem_set_image, hX, h1 (planeDisc_mem q)]

end IdealTriangulation.StraightDisc

end Canon

end
