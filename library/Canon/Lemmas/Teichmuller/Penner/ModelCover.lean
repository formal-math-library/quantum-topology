/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FareySet.LiftUnique
import Canon.Lemmas.FareySet.CornerFan
import Canon.Lemmas.FareySet.FareyUnique
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.FareySet.LiftedDisc
import Canon.Lemmas.Surface.IdealRealization.CuspConnected

/-!
# The universal cover of a triangulation on a Farey set as a union of ideal triangles

Let `T` be an ideal triangulation on a Farey set with cover `p : E → S` of a Hausdorff surface.
The space glued from all lifted faces, one ideal triangle for each, is homeomorphic to `E` over
the surface and equivariantly, the neighbourhoods of every cusp corresponding.

## Main statements

* `FareySet.IdealTriangulation.exists_homeomorph_modelCover`: the identification.
-/

open Filter Topology Surface Surface.IdealRealization

namespace FareySet

namespace IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- **The universal cover is glued from the lifted faces** of any triangulation of the surface
whose faces lift to the faces of `T`. -/
theorem exists_homeomorph_modelCover_of [IsFareyAction G C] (T : IdealTriangulation G p cusp ι)
    {n : ℕ} (T₀ : Surface.IdealTriangulation S (Fin n) ι) {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G T.label T₀.side π) (h5 : HasFaceLifts p cusp T.label T₀ π) :
    ∃ (c0 : Fin n → C × C × C)
      (hsec : IsFaceSection G T.label c0) (Θ : IdealRealization (liftedSide G c0) ≃ₜ E),
      (∀ v x y, IsCorner T.label v x y →
        ∃ (q : G × Fin n) (k : Fin 3), cornerAt (q.1 • c0 q.2) k = (v, x, y)) ∧
      (∀ f k, T.label (cornerSide (c0 f) k) = some (T₀.side f k)) ∧
      (∀ q z, p (Θ (IdealRealization.mk _ q z)) = T₀.faceMap q.2 z) ∧
      (∀ (g : G) x, Θ (g • x) = g • Θ x) ∧
      ∀ c, map Θ (hsec.isVertexLabelling.cusp c) = cusp c := by
  obtain ⟨h1, h2, h3, h4⟩ := hπ
  obtain ⟨c0, hcorner, hat, hside, huniq⟩ := exists_section_of_corner_map (G := G) π h1 h2 h3 h4
  have hsec : IsFaceSection G T.label c0 :=
    { label_smul := T.label_smul
      not_crosses := T.not_crosses
      isCorner := hcorner
      injective := fun g g' f f' k k' e => by
        obtain ⟨q, -, hq⟩ := huniq _ _ _
          (isCorner_cornerAt (p := g • c0 f) (isCorner_smul T.label_smul g (hcorner f)) k)
        simpa using (hq (g, f, k) rfl).trans (hq (g', f', k') e.symm).symm }
  have hcov : IsTranslateCover T₀.side (liftedSide G c0) :=
    isTranslateCover_liftedSide T.label_smul T.exists_smul_eq T.label_eq_none_of_isDiag hside
  have hV := hsec.isVertexLabelling
  have hsurj : ∀ v x y : C, IsCorner T.label v x y →
      ∃ (q : G × Fin n) (k : Fin 3), cornerAt (q.1 • c0 q.2) k = (v, x, y) := by
    intro v x y hc
    obtain ⟨⟨g, f, k⟩, hq, -⟩ := huniq v x y hc
    exact ⟨(g, f), k, hq⟩
  have hproj : ∀ (q : G × Fin n) (x : idealTriangle), ∃ f : Fin n,
      hcov.proj (IdealRealization.mk (liftedSide G c0) q x) = IdealRealization.mk T₀.side f x :=
    fun q _ => ⟨q.2, rfl⟩
  set pX : IdealRealization (liftedSide G c0) → S := T₀.toHomeomorph ∘ hcov.proj with hpX
  have hpXq : IsQuotientCoveringMap pX G :=
    (hcov.isQuotientCoveringMap (smul_mk_liftedSide c0) T₀.sideLeTwo).homeomorph_comp
      T₀.toHomeomorph
  -- the lift of every face to the glued space
  have hmodel : ∀ v x y : C, IsCorner T.label v x y → ∃ (q : G × Fin n) (k : Fin 3),
      π (v, x, y) = (q.2, k) ∧ cornerAt (q.1 • c0 q.2) k = (v, x, y) := by
    intro v x y hc
    obtain ⟨⟨g, f, k⟩, hq, -⟩ := huniq v x y hc
    refine ⟨(g, f), k, ?_, hq⟩
    rw [← hat f k]
    refine ((h4 _ _ _ v x y (isCorner_cornerAt (hcorner f) k) hc).2 ⟨g, ?_⟩).symm
    rw [← cornerAt_smul]
    exact hq
  have hLX : HasFaceLifts pX hV.cusp T.label T₀ π := by
    intro v x y hc
    obtain ⟨q, k, hπq, hq⟩ := hmodel v x y hc
    rw [hπq]
    exact ⟨IdealRealization.mk (liftedSide G c0) q, continuous_mk _ _, fun z => rfl,
      hV.tendsto_mk_cusp (f := q) (congrArg Prod.fst hq),
      hV.tendsto_mk_cusp (f := q) (congrArg (fun q : C × C × C => q.2.1) hq),
      hV.tendsto_mk_cusp (f := q) (congrArg (fun q : C × C × C => q.2.2) hq)⟩
  have hn : Nonempty (Fin n) := by
    obtain ⟨a, b, c, hab, -⟩ := T.exists_three
    obtain ⟨v, x, y, hc, -⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three a
    exact ⟨(π (v, x, y)).1⟩
  have : SimplyConnectedSpace (IdealRealization (liftedSide G c0)) :=
    simplyConnectedSpace_liftedSide T.label_eq_none_of_isDiag T.not_crosses T.finite_crosses
      T.exists_crosses (fun g f => isCorner_smul T.label_smul g (hcorner f)) huniq
  obtain ⟨φ, r, Φ, Θ, hφπ, -, hΦ, hΘp, hΘG, -, hΘL⟩ :=
    exists_homeomorph_lift_faceMap_of_corner_maps hpXq (fun c d hcd => hV.disjoint_cusp hcd)
      (fun g c => hsec.map_smul_cusp g c) T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp
      T.label_smul T.label_eq_none_of_isDiag T.not_crosses T.finite_crosses T.exists_crosses
      T₀ T₀ π π h1 h2 h3 h4 hLX h1 h2 h3 h4 h5
  have hfr : ∀ f, φ f = f ∧ r f = 0 := by
    intro f
    obtain ⟨v, x, y, hc, e⟩ := h3 (f, 0)
    have := hφπ v x y hc
    rw [e] at this
    simp only [Prod.mk.injEq, zero_add] at this
    exact ⟨this.1.symm, this.2.symm⟩
  refine ⟨c0, hsec, Θ, hsurj, hside, fun q z => ?_, hΘG, fun c => ?_⟩
  · rw [hΘp]
    change Φ (T₀.faceMap q.2 z) = _
    rw [hΦ, (hfr _).1, (hfr _).2]
    congr 1
    apply Subtype.ext
    funext i
    rw [rotateTriangle_apply, sub_zero]
  -- a corner at the cusp `c`
  obtain ⟨x, y, hc⟩ : ∃ x y : C, IsCorner T.label c x y := by
    obtain ⟨v, x, y, hvxy, hc⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three c
    rcases hc with rfl | rfl | rfl
    · exact ⟨x, y, hvxy⟩
    · exact ⟨y, v, isCorner_next hvxy⟩
    · exact ⟨v, x, isCorner_next (isCorner_next hvxy)⟩
  obtain ⟨q, k, hπq, hq⟩ := hmodel c x y hc
  have : (hV.cusp c).NeBot := hV.cusp_neBot ⟨q, k, congrArg Prod.fst hq⟩
  have hco : Tendsto pX (hV.cusp c) (cocompact S) :=
    T₀.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp (hV.tendsto_cusp hproj c)
  -- the image of the neighbourhoods of a cusp of the glued space
  have hto : Tendsto Θ (hV.cusp c) (cusp c) := by
    obtain ⟨d, hd⟩ := T.exists_le_cusp (map Θ (hV.cusp c)) map_neBot (by
      rw [tendsto_map'_iff]
      refine (Φ.isClosedEmbedding.tendsto_cocompact.comp hco).congr fun e => ?_
      simp [hΘp]) (by
      intro A hA
      obtain ⟨B, hB, hBA, hBc⟩ := hsec.exists_isPreconnected_mem_cusp T.finite_crosses
        T.exists_crosses hsurj c _ hA
      exact ⟨Θ '' B, image_mem_map hB, Set.image_subset_iff.2 hBA,
        hBc.image _ Θ.continuous.continuousOn⟩)
    have hLq := (hΘL c x y hc).2 (IdealRealization.mk (liftedSide G c0) q) (continuous_mk _ _)
      (fun z => by rw [hπq]; rfl)
      (by rw [hπq]; exact hV.tendsto_mk_cusp (f := q) (congrArg Prod.fst hq))
      (by rw [hπq]; exact hV.tendsto_mk_cusp (f := q) (congrArg (fun q : C × C × C => q.2.1) hq))
    have h' : Tendsto (fun z => Θ (IdealRealization.mk (liftedSide G c0) q z))
        (vertexFilter k) (cusp c) := by
      have := hLq.1
      rwa [hπq] at this
    have h'' : Tendsto (fun z => Θ (IdealRealization.mk (liftedSide G c0) q z))
        (vertexFilter k) (cusp d) :=
      (tendsto_map.mono_right hd).comp (hV.tendsto_mk_cusp (f := q) (congrArg Prod.fst hq))
    have := neBot_vertexFilter k
    rcases eq_or_ne c d with rfl | hne
    · exact hd
    · exact absurd h'' (h'.not_tendsto (T.disjoint_cusp _ _ hne))
  refine le_antisymm hto ?_
  -- the preimage of the neighbourhoods of a cusp of `E`
  have := T.cusp_neBot c
  obtain ⟨d, hd⟩ := hV.exists_le_cusp hproj (l := map Θ.symm (cusp c)) (by
    intro A hA
    obtain ⟨B, hB, hBA, hBc⟩ := T.exists_isPreconnected_cusp c _ hA
    exact ⟨Θ.symm '' B, image_mem_map hB, Set.image_subset_iff.2 hBA,
      hBc.image _ Θ.symm.continuous.continuousOn⟩) (by
    rw [tendsto_map'_iff]
    refine ((T₀.toHomeomorph.symm.isClosedEmbedding.tendsto_cocompact.comp
      (Φ.symm.isClosedEmbedding.tendsto_cocompact.comp (T.tendsto_cusp c)))).congr fun e => ?_
    have := hΘp (Θ.symm e)
    rw [Homeomorph.apply_symm_apply] at this
    simp [this, hpX])
  have hd' : cusp c ≤ map Θ (hV.cusp d) := by
    have := map_mono (m := Θ) hd
    rwa [map_map, Homeomorph.self_comp_symm, map_id] at this
  rcases eq_or_ne c d with rfl | hne
  · exact hd'
  · exfalso
    -- `cusp c` lies in the images of the neighbourhoods of `c` and of `d`
    have h1' : map Θ.symm (cusp c) ≤ hV.cusp d := hd
    have h2' : (map Θ.symm (map Θ (hV.cusp c))) ≤ hV.cusp d := (map_mono hto).trans h1'
    rw [map_map, Homeomorph.symm_comp_self, map_id] at h2'
    exact ‹(hV.cusp c).NeBot›.ne (le_bot_iff.1 ((hV.disjoint_cusp hne) le_rfl h2'))

/-- **The universal cover is glued from the lifted faces.** -/
theorem exists_homeomorph_modelCover [IsFareyAction G C] (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι) (c0 : Fin n → C × C × C)
      (hsec : IsFaceSection G T.label c0) (Θ : IdealRealization (liftedSide G c0) ≃ₜ E),
      (∀ v x y, IsCorner T.label v x y →
        ∃ (q : G × Fin n) (k : Fin 3), cornerAt (q.1 • c0 q.2) k = (v, x, y)) ∧
      (∀ f k, T.label (cornerSide (c0 f) k) = some (T₀.side f k)) ∧
      (∀ q z, p (Θ (IdealRealization.mk _ q z)) = T₀.faceMap q.2 z) ∧
      (∀ (g : G) x, Θ (g • x) = g • Θ x) ∧
      ∀ c, map Θ (hsec.isVertexLabelling.cusp c) = cusp c := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  exact ⟨n, T₀, T.exists_homeomorph_modelCover_of T₀ ⟨h1, h2, h3, h4⟩ h5⟩

end IdealTriangulation

end FareySet
