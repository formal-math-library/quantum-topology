import Canon.Other.Proofs.Lemmas.Manifold.PL.Polygon

/-!
# Extending a parametrisation of a polygon by one triangle

A parametrisation by a model polygon with one more vertex extends over a triangle attached along
the two sides at that vertex, and the square parametrises every model polygon.
-/

open Set

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Precomposition of a piecewise-affine bijection with the weights of a model triangle. -/
theorem IsPiecewiseAffineBijOn.comp_parabolaWeights {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {f : (Fin 3 → ℝ) → E} {D : Set (Fin 3 → ℝ)} {t : Set E}
    (hD : D ⊆ stdSimplex ℝ (Fin 3)) (hf : IsPiecewiseAffineBijOn f D t) :
    IsPiecewiseAffineBijOn (f ∘ parabolaWeights a b c)
      (modelPolygon {a, b, c} ∩ parabolaWeights a b c ⁻¹' D) t := by
  refine hf.comp (IsPiecewiseAffineBijOn.of_affine _ ?_)
  have h := bijOn_parabolaWeights hab hac hbc
  refine ⟨fun z hz ↦ hz.2, h.injOn.mono inter_subset_left, fun w hw ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := h.surjOn (hD hw)
  exact ⟨z, ⟨hz, hw⟩, rfl⟩

/-- An affine parametrisation of a triangle by a part of the standard simplex that a stretch maps
onto the simplex. -/
theorem IsPiecewiseAffineBijOn.of_stretch {D : Set (Fin 3 → ℝ)}
    {σ : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 3 → ℝ)} (hσ : BijOn σ D (stdSimplex ℝ (Fin 3)))
    {p : Fin 3 → E} (hp : AffineIndependent ℝ p) :
    IsPiecewiseAffineBijOn (simplexMap p ∘ σ) D (convexHull ℝ (range p)) :=
  (IsPiecewiseAffineBijOn.of_affine _ (bijOn_simplexMap hp)).comp
    (IsPiecewiseAffineBijOn.of_affine _ hσ)

/-- The range of three points of the parabola. -/
theorem range_parabola (a b c : ℝ) :
    range ![parabolaVertex a, parabolaVertex b, parabolaVertex c] =
      parabolaVertex '' {a, b, c} := by
  ext z
  simp [image_insert_eq]
  tauto

/-- A point of the segment between two vertices in weights. -/
theorem simplexMap_lineMap (p : Fin 3 → E) (i j : Fin 3) (θ : ℝ) :
    simplexMap p (AffineMap.lineMap ((Pi.single i (1 : ℝ) : Fin 3 → ℝ)) (Pi.single j 1) θ) =
      AffineMap.lineMap (p i) (p j) θ := by
  have h := (simplexMap p : (Fin 3 → ℝ) →ᵃ[ℝ] E).apply_lineMap
    ((Pi.single i (1 : ℝ) : Fin 3 → ℝ)) (Pi.single j 1) θ
  simp only [ContinuousAffineMap.coe_toAffineMap] at h
  rw [h]
  congr 1 <;> simp [Pi.single_apply, ite_smul]

/-- The weights of a point of a side of a model triangle. -/
theorem parabolaWeights_lineMap {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i j : Fin 3) (θ : ℝ) :
    parabolaWeights a b c (AffineMap.lineMap
      (![parabolaVertex a, parabolaVertex b, parabolaVertex c] i)
      (![parabolaVertex a, parabolaVertex b, parabolaVertex c] j) θ) =
      AffineMap.lineMap ((Pi.single i (1 : ℝ) : Fin 3 → ℝ)) (Pi.single j 1) θ := by
  rw [← simplexMap_lineMap]
  refine parabolaWeights_simplexMap hab hac hbc ?_
  simp [AffineMap.lineMap_apply_module, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- A point of a model triangle is the weighted sum of its vertices. -/
theorem simplexMap_parabolaWeights {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {z : Fin 2 → ℝ} (hz : z ∈ modelPolygon {a, b, c}) :
    simplexMap ![parabolaVertex a, parabolaVertex b, parabolaVertex c] (parabolaWeights a b c z) =
      z := by
  obtain ⟨w, hw, rfl⟩ :=
    (bijOn_simplexMap (affineIndependent_parabola hab hac hbc)).surjOn
      (show z ∈ convexHull ℝ (range _) by rw [range_parabola]; exact hz)
  rw [parabolaWeights_simplexMap hab hac hbc hw.2]

/-- The three vertices of a triangle with one more between two of them. -/
theorem modelPolygon_four {a q b o : ℝ} (haq : a < q) (hqb : q < b) (hbo : b < o) :
    modelPolygon {a, q, b, o} = modelPolygon {q, b, o} ∪ modelPolygon {a, q, o} ∧
      modelPolygon {q, b, o} ∩ modelPolygon {a, q, o} ⊆
        segment ℝ (parabolaVertex q) (parabolaVertex o) := by
  have h₁ : {c ∈ ({a, q, b, o} : Set ℝ) | q ≤ c ∧ c ≤ o} = {q, b, o} := by
    ext c
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    grind
  have h₂ : {c ∈ ({a, q, b, o} : Set ℝ) | c ≤ q ∨ o ≤ c} = {a, q, o} := by
    ext c
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    grind
  have hqo : q < o := hqb.trans hbo
  refine ⟨?_, ?_⟩
  · have := modelPolygon_eq_union (S := {a, q, b, o}) (a := q) (b := o) (by simp) (by simp) hqo
    rwa [h₁, h₂] at this
  · have := modelPolygon_inter_subset (S := ({a, q, b, o} : Set ℝ)) hqo
    rwa [h₁, h₂] at this

/-- The polygon without its first vertex and the triangle at that vertex. -/
theorem modelPolygon_first {S : Set ℝ} {a b o : ℝ} (ha : a ∈ S) (hb : b ∈ S) (ho : o ∈ S)
    (hab : a < b) (hbo : b < o) (hS : ∀ c ∈ S, c = a ∨ b ≤ c ∧ c ≤ o) :
    modelPolygon S = modelPolygon (S \ {a}) ∪ modelPolygon {a, b, o} ∧
      modelPolygon (S \ {a}) ∩ modelPolygon {a, b, o} ⊆
        segment ℝ (parabolaVertex b) (parabolaVertex o) := by
  have h₁ : {c ∈ S | b ≤ c ∧ c ≤ o} = S \ {a} := by
    ext c
    simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
    refine ⟨fun h ↦ ⟨h.1, fun e ↦ ?_⟩, fun h ↦ ⟨h.1, (hS c h.1).resolve_left h.2⟩⟩
    linarith [h.2.1]
  have h₂ : {c ∈ S | c ≤ b ∨ o ≤ c} = {a, b, o} := by
    ext c
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases hS c h.1 with e | e
      · exact Or.inl e
      · rcases h.2 with h' | h'
        · exact Or.inr (Or.inl (le_antisymm h' e.1))
        · exact Or.inr (Or.inr (le_antisymm e.2 h'))
    · rintro (rfl | rfl | rfl)
      exacts [⟨ha, Or.inl hab.le⟩, ⟨hb, Or.inl le_rfl⟩, ⟨ho, Or.inr le_rfl⟩]
  refine ⟨?_, ?_⟩
  · have := modelPolygon_eq_union hb ho hbo
    rwa [h₁, h₂] at this
  · have := modelPolygon_inter_subset (S := S) hbo
    rwa [h₁, h₂] at this

/-- A polygon with a vertex added between the first two. -/
theorem modelPolygon_insert {S : Set ℝ} {a q b o : ℝ} (ha : a ∈ S) (hb : b ∈ S) (ho : o ∈ S)
    (haq : a < q) (hqb : q < b) (hbo : b < o) (hS : ∀ c ∈ S, c = a ∨ b ≤ c ∧ c ≤ o) :
    modelPolygon (insert q S) =
      modelPolygon (S \ {a}) ∪ (modelPolygon {q, b, o} ∪ modelPolygon {a, q, o}) ∧
      modelPolygon (S \ {a}) ∩ (modelPolygon {q, b, o} ∪ modelPolygon {a, q, o}) ⊆
        segment ℝ (parabolaVertex b) (parabolaVertex o) := by
  have h₁ : {c ∈ insert q S | b ≤ c ∧ c ≤ o} = S \ {a} := by
    ext c
    simp only [mem_ofPred_eq, mem_sdiff, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨Or.inr h.1, (hS c h.1).resolve_left h.2⟩⟩
    rintro ⟨rfl | hc, h₁, h₂⟩
    · linarith
    · exact ⟨hc, fun e ↦ by linarith⟩
  have h₂ : {c ∈ insert q S | c ≤ b ∨ o ≤ c} = {a, q, b, o} := by
    ext c
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | hc, h⟩
      · exact Or.inr (Or.inl rfl)
      · rcases hS c hc with e | e
        · exact Or.inl e
        · rcases h with h' | h'
          · exact Or.inr (Or.inr (Or.inl (le_antisymm h' e.1)))
          · exact Or.inr (Or.inr (Or.inr (le_antisymm e.2 h')))
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨Or.inr ha, Or.inl (haq.trans hqb).le⟩, ⟨Or.inl rfl, Or.inl hqb.le⟩,
        ⟨Or.inr hb, Or.inl le_rfl⟩, ⟨Or.inr ho, Or.inr le_rfl⟩]
  have hmem : b ∈ insert q S := Or.inr hb
  have hmem' : o ∈ insert q S := Or.inr ho
  refine ⟨?_, ?_⟩
  · have := modelPolygon_eq_union hmem hmem' hbo
    rwa [h₁, h₂, (modelPolygon_four haq hqb hbo).1] at this
  · have := modelPolygon_inter_subset (S := insert q S) hbo
    rwa [h₁, h₂, (modelPolygon_four haq hqb hbo).1] at this

variable {S : Set ℝ} {a q b o : ℝ}

/-- The polygon less the part of a first triangle around its short side is carried onto the
polygon with one more vertex, without moving the polygon opposite the first vertex. -/
theorem exists_bijOn_modelPolygon_insert (hfin : S.Finite) (ha : a ∈ S) (hb : b ∈ S) (ho : o ∈ S)
    (haq : a < q) (hqb : q < b) (hbo : b < o) (hS : ∀ c ∈ S, c = a ∨ b ≤ c ∧ c ≤ o) :
    ∃ ψ, IsPiecewiseAffineBijOn ψ
        (modelPolygon (S \ {a}) ∪
          (modelPolygon {a, b, o} ∩ parabolaWeights a b o ⁻¹' (centralPiece 0 ∪ centralPiece 1)))
        (modelPolygon (insert q S)) ∧
      EqOn ψ id (modelPolygon (S \ {a})) ∧
      EqOn ψ (simplexMap ![parabolaVertex q, parabolaVertex b, parabolaVertex o] ∘
          centralStretch 0 ∘ parabolaWeights a b o)
        (modelPolygon {a, b, o} ∩ parabolaWeights a b o ⁻¹' centralPiece 0) ∧
      EqOn ψ (simplexMap ![parabolaVertex a, parabolaVertex q, parabolaVertex o] ∘
          centralStretch 1 ∘ parabolaWeights a b o)
        (modelPolygon {a, b, o} ∩ parabolaWeights a b o ⁻¹' centralPiece 1) := by
  have hab : a < b := haq.trans hqb
  have i₀ := affineIndependent_parabola hqb.ne (hqb.trans hbo).ne hbo.ne
  have i₁ := affineIndependent_parabola haq.ne (hab.trans hbo).ne (hqb.trans hbo).ne
  have f₀ := IsPiecewiseAffineBijOn.of_stretch (bijOn_centralStretch 0) i₀
  have f₁ := IsPiecewiseAffineBijOn.of_stretch (bijOn_centralStretch 1) i₁
  rw [range_parabola, ← modelPolygon] at f₀ f₁
  obtain ⟨g, hg, hg₀, hg₁⟩ := IsPiecewiseAffineBijOn.exists_union (isClosed_centralPiece 0)
    (isClosed_centralPiece 1) f₀ f₁ (fun w ⟨h₀, h₁⟩ ↦ by
      have e : w 0 = w 1 := le_antisymm (h₀.2 1) (h₁.2 0)
      funext i
      fin_cases i <;> simp [Fin.sum_univ_three, centralStretch_apply, parabolaVertex, e])
    (by
      intro z hz
      obtain ⟨s, hs, rfl⟩ : z ∈ AffineMap.lineMap (parabolaVertex q) (parabolaVertex o) ''
          Icc (0 : ℝ) 1 := by
        rw [← segment_eq_image_lineMap]; exact (modelPolygon_four haq hqb hbo).2 hz
      obtain ⟨w, hw, hwe⟩ := (bijOn_centralStretch 0).surjOn
        ((convex_stdSimplex ℝ (Fin 3)).lineMap_mem (single_mem_stdSimplex ℝ 0)
          (single_mem_stdSimplex ℝ 2) hs)
      have h₁ := congrFun hwe 1
      simp [centralStretch_apply, AffineMap.lineMap_apply_module, sub_eq_zero] at h₁
      refine ⟨w, ⟨hw, hw.1, fun i ↦ h₁ ▸ hw.2 i⟩, ?_⟩
      show simplexMap _ (centralStretch 0 w) = _
      rw [hwe, simplexMap_lineMap]
      rfl)
  have hN : IsClosed (modelPolygon {a, b, o} ∩
      parabolaWeights a b o ⁻¹' (centralPiece 0 ∪ centralPiece 1)) :=
    (isClosed_modelPolygon (Set.toFinite _)).inter
      (((isClosed_centralPiece 0).union (isClosed_centralPiece 1)).preimage
        (parabolaWeights a b o).continuous)
  have hg' := IsPiecewiseAffineBijOn.comp_parabolaWeights hab.ne (hab.trans hbo).ne hbo.ne
    (union_subset (fun w hw ↦ hw.1) fun w hw ↦ hw.1) hg
  have hid : IsPiecewiseAffineBijOn id (modelPolygon (S \ {a})) (modelPolygon (S \ {a})) :=
    IsPiecewiseAffineBijOn.of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _)
  have hbo' : ∀ z ∈ segment ℝ (parabolaVertex b) (parabolaVertex o),
      z ∈ modelPolygon {a, b, o} ∧ parabolaWeights a b o z ∈ centralPiece 0 ∧
        parabolaWeights a b o z 0 = 0 := by
    intro z hz
    rw [← modelPolygon_pair] at hz
    have hz' : z ∈ modelPolygon {a, b, o} := modelPolygon_mono (by simp) hz
    have hmem := (bijOn_parabolaWeights hab.ne (hab.trans hbo).ne hbo.ne).mapsTo hz'
    rw [modelPolygon_pair, segment_eq_image_lineMap] at hz
    obtain ⟨θ, -, rfl⟩ := hz
    have hw := parabolaWeights_lineMap hab.ne (hab.trans hbo).ne hbo.ne 1 2 θ
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
      Matrix.tail_cons, Matrix.head_cons] at hw
    have h₀ : parabolaWeights a b o (AffineMap.lineMap (parabolaVertex b) (parabolaVertex o) θ) 0
        = 0 := by
      rw [hw]; simp [AffineMap.lineMap_apply_module]
    exact ⟨hz', ⟨hmem, fun i ↦ h₀.le.trans (hmem.1 i)⟩, h₀⟩
  have hid' : EqOn (g ∘ parabolaWeights a b o) id
      (segment ℝ (parabolaVertex b) (parabolaVertex o)) := fun z hz ↦ by
    obtain ⟨hz', hw, h₀⟩ := hbo' z hz
    show g (parabolaWeights a b o z) = z
    rw [hg₀ hw]
    conv_rhs => rw [← simplexMap_parabolaWeights hab.ne (hab.trans hbo).ne hbo.ne hz']
    funext i
    fin_cases i <;>
      simp [Fin.sum_univ_three, centralStretch_apply, parabolaVertex, h₀]
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := IsPiecewiseAffineBijOn.exists_union
    (isClosed_modelPolygon (hfin.subset fun _ h ↦ h.1)) hN hid hg'
    (fun z hz ↦ (hid' ((modelPolygon_first ha hb ho hab hbo hS).2 ⟨hz.1, hz.2.1⟩)).symm)
    (fun z hz ↦ by
      have hz' := (modelPolygon_insert ha hb ho haq hqb hbo hS).2 hz
      exact ⟨z, ⟨hz.1, (hbo' z hz').1, Or.inl (hbo' z hz').2.1⟩, rfl⟩)
  rw [← (modelPolygon_insert ha hb ho haq hqb hbo hS).1] at hψ
  exact ⟨ψ, hψ, hψ₁, fun z hz ↦ (hψ₂ ⟨hz.1, Or.inl hz.2⟩).trans (hg₀ hz.2),
    fun z hz ↦ (hψ₂ ⟨hz.1, Or.inr hz.2⟩).trans (hg₁ hz.2)⟩

/-- A triangle attached along the two sides at the added vertex is absorbed: a parametrisation by
the polygon with the added vertex gives one by the polygon without it. -/
theorem exists_bijOn_attach (hfin : S.Finite) (ha : a ∈ S) (hb : b ∈ S) (ho : o ∈ S)
    (haq : a < q) (hqb : q < b) (hbo : b < o) (hS : ∀ c ∈ S, c = a ∨ b ≤ c ∧ c ≤ o)
    {φ : (Fin 2 → ℝ) → E} {X : Set E}
    (hφ : IsPiecewiseAffineBijOn φ (modelPolygon (insert q S)) X) {A B C : E}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hAC : ∀ θ ∈ Icc (0 : ℝ) 1, φ (AffineMap.lineMap (parabolaVertex a) (parabolaVertex q) θ) =
      AffineMap.lineMap A C θ)
    (hCB : ∀ θ ∈ Icc (0 : ℝ) 1, φ (AffineMap.lineMap (parabolaVertex q) (parabolaVertex b) θ) =
      AffineMap.lineMap C B θ)
    (hX : X ∩ convexHull ℝ (range ![A, B, C]) ⊆ segment ℝ A C ∪ segment ℝ C B) :
    ∃ j, IsPiecewiseAffineBijOn j (modelPolygon S) (X ∪ convexHull ℝ (range ![A, B, C])) ∧
      EqOn j φ (modelPolygon (S \ {a})) ∧
      EqOn j φ (segment ℝ (parabolaVertex a) (parabolaVertex o)) ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, j (AffineMap.lineMap (parabolaVertex a) (parabolaVertex b) θ) =
        AffineMap.lineMap A B θ := by
  have hab : a < b := haq.trans hqb
  have hao : a < o := hab.trans hbo
  obtain ⟨ψ, hψ, hψR, hψ₀, hψ₁⟩ :=
    exists_bijOn_modelPolygon_insert hfin ha hb ho haq hqb hbo hS
  let W := parabolaWeights a b o
  have hW := bijOn_parabolaWeights hab.ne hao.ne hbo.ne
  have hW' : ∀ z ∈ modelPolygon {a, b, o},
      W z ∈ centralPiece 0 ∪ centralPiece 1 ∪ centralPiece 2 := by
    intro z hz
    obtain ⟨k, -, hk⟩ := (Finset.univ : Finset (Fin 3)).exists_min_image (W z) Finset.univ_nonempty
    have : W z ∈ centralPiece k := ⟨hW.mapsTo hz, fun i ↦ hk i (Finset.mem_univ i)⟩
    fin_cases k
    exacts [Or.inl (Or.inl this), Or.inl (Or.inr this), Or.inr this]
  have f₂ := IsPiecewiseAffineBijOn.comp_parabolaWeights hab.ne hao.ne hbo.ne (fun w hw ↦ hw.1)
    (IsPiecewiseAffineBijOn.of_stretch (bijOn_centralStretch 2) hABC)
  have hφψ := hφ.comp hψ
  -- the images of the two sides at the centre
  have hside : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ z ∈ modelPolygon {a, b, o},
      (W z = ![(θ / 3 + (1 - θ)), θ / 3, θ / 3] →
        φ (ψ z) = AffineMap.lineMap A C θ) ∧
      (W z = ![(1 - θ) / 3, ((1 - θ) / 3 + θ), (1 - θ) / 3] →
        φ (ψ z) = AffineMap.lineMap C B θ) := by
    refine fun θ hθ z hz ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · have h₁ : W z ∈ centralPiece 1 := ⟨hW.mapsTo hz, fun i ↦ by
        rw [hw]
        fin_cases i <;> simp <;> linarith [hθ.1, hθ.2]⟩
      rw [hψ₁ ⟨hz, h₁⟩, ← hAC θ hθ]
      congr 1
      show simplexMap _ (centralStretch 1 (W z)) = _
      rw [hw]
      funext i
      fin_cases i <;> simp [Fin.sum_univ_three, centralStretch_apply, parabolaVertex,
        AffineMap.lineMap_apply_module] <;> first | ring1 | (left; ring1)
    · have h₁ : W z ∈ centralPiece 0 := ⟨hW.mapsTo hz, fun i ↦ by
        rw [hw]
        fin_cases i <;> simp <;> linarith [hθ.1, hθ.2]⟩
      rw [hψ₀ ⟨hz, h₁⟩, ← hCB θ hθ]
      congr 1
      show simplexMap _ (centralStretch 0 (W z)) = _
      rw [hw]
      funext i
      fin_cases i <;> simp [Fin.sum_univ_three, centralStretch_apply, parabolaVertex,
        AffineMap.lineMap_apply_module] <;> first | ring1 | (left; ring1)
  have hagree : EqOn (φ ∘ ψ) (simplexMap ![A, B, C] ∘ centralStretch 2 ∘ W)
      ((modelPolygon (S \ {a}) ∪
          (modelPolygon {a, b, o} ∩ W ⁻¹' (centralPiece 0 ∪ centralPiece 1))) ∩
        (modelPolygon {a, b, o} ∩ W ⁻¹' centralPiece 2)) := by
    rintro z ⟨hz, hzN, hz₂⟩
    have hz' : W z ∈ centralPiece 0 ∪ centralPiece 1 := by
      rcases hz with hzR | hzN'
      · refine Or.inl ⟨hW.mapsTo hzN, ?_⟩
        have hseg := (modelPolygon_first ha hb ho hab hbo hS).2 ⟨hzR, hzN⟩
        rw [segment_eq_image_lineMap] at hseg
        obtain ⟨s, -, rfl⟩ := hseg
        have hw := parabolaWeights_lineMap hab.ne hao.ne hbo.ne 1 2 s
        simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
          Matrix.tail_cons, Matrix.head_cons] at hw
        intro i
        show W _ 0 ≤ W _ i
        have h₀ : W (AffineMap.lineMap (parabolaVertex b) (parabolaVertex o) s) 0 = 0 := by
          show parabolaWeights a b o _ 0 = 0
          rw [hw]; simp [AffineMap.lineMap_apply_module]
        exact h₀.le.trans ((hW.mapsTo hzN).1 i)
      · exact hzN'.2
    show φ (ψ z) = simplexMap ![A, B, C] (centralStretch 2 (W z))
    have hsum := (hW.mapsTo hzN).2
    rw [Fin.sum_univ_three] at hsum
    change W z 0 + W z 1 + W z 2 = 1 at hsum
    rcases hz' with h | h
    · have e : W z 0 = W z 2 := le_antisymm (h.2 2) (hz₂.2 0)
      rw [((hside (W z 1 - W z 2) ⟨by linarith [hz₂.2 1],
        by linarith [h.1.1 0, h.1.1 2]⟩ z hzN).2 (by
          funext i; fin_cases i <;> simp <;> linarith))]
      simp [Fin.sum_univ_three, centralStretch_apply, AffineMap.lineMap_apply_module, e]
      rw [add_comm]
      congr 2
      linarith
    · have e : W z 1 = W z 2 := le_antisymm (h.2 2) (hz₂.2 1)
      rw [((hside (3 * W z 2) ⟨by linarith [h.1.1 2], by linarith [h.2 0]⟩ z hzN).1 (by
          funext i; fin_cases i <;> simp <;> linarith))]
      simp [Fin.sum_univ_three, centralStretch_apply, AffineMap.lineMap_apply_module, e]
      congr 1
      linarith
  obtain ⟨j, hj, hj₁, hj₂⟩ := IsPiecewiseAffineBijOn.exists_union
    ((isClosed_modelPolygon (hfin.subset fun _ h ↦ h.1)).union
      ((isClosed_modelPolygon (Set.toFinite _)).inter
        (((isClosed_centralPiece 0).union (isClosed_centralPiece 1)).preimage W.continuous)))
    ((isClosed_modelPolygon (Set.toFinite _)).inter
      ((isClosed_centralPiece 2).preimage W.continuous))
    hφψ f₂ hagree (by
      intro x hx
      rcases hX hx with hx' | hx' <;> rw [segment_eq_image_lineMap] at hx' <;>
        obtain ⟨θ, hθ, rfl⟩ := hx'
      · obtain ⟨z, hz, hzw⟩ := hW.surjOn
          (show ![(θ / 3 + (1 - θ)), θ / 3, θ / 3] ∈ stdSimplex ℝ (Fin 3) from
            ⟨fun i ↦ by fin_cases i <;> simp <;> linarith [hθ.1, hθ.2],
              by simp [Fin.sum_univ_three]; ring⟩)
        refine ⟨z, ⟨Or.inr ⟨hz, Or.inr ⟨hW.mapsTo hz, fun i ↦ ?_⟩⟩, hz, hW.mapsTo hz, fun i ↦ ?_⟩,
          (hside θ hθ z hz).1 hzw⟩ <;>
        · show parabolaWeights a b o z _ ≤ parabolaWeights a b o z i
          rw [hzw]
          fin_cases i <;> simp <;> linarith [hθ.1, hθ.2]
      · obtain ⟨z, hz, hzw⟩ := hW.surjOn
          (show ![(1 - θ) / 3, ((1 - θ) / 3 + θ), (1 - θ) / 3] ∈ stdSimplex ℝ (Fin 3) from
            ⟨fun i ↦ by fin_cases i <;> simp <;> linarith [hθ.1, hθ.2],
              by simp [Fin.sum_univ_three]; ring⟩)
        refine ⟨z, ⟨Or.inr ⟨hz, Or.inl ⟨hW.mapsTo hz, fun i ↦ ?_⟩⟩, hz, hW.mapsTo hz, fun i ↦ ?_⟩,
          (hside θ hθ z hz).2 hzw⟩ <;>
        · show parabolaWeights a b o z _ ≤ parabolaWeights a b o z i
          rw [hzw]
          fin_cases i <;> simp <;> linarith [hθ.1, hθ.2])
  have hcover : modelPolygon (S \ {a}) ∪
        (modelPolygon {a, b, o} ∩ W ⁻¹' (centralPiece 0 ∪ centralPiece 1)) ∪
        (modelPolygon {a, b, o} ∩ W ⁻¹' centralPiece 2) = modelPolygon S := by
    rw [(modelPolygon_first ha hb ho hab hbo hS).1, union_assoc, ← inter_union_distrib_left,
      ← preimage_union]
    congr 1
    exact inter_eq_left.2 hW'
  rw [hcover] at hj
  refine ⟨j, hj, fun z hz ↦ ?_, fun z hz ↦ ?_, fun θ hθ ↦ ?_⟩
  · exact (hj₁ (Or.inl hz)).trans (congrArg φ (hψR hz))
  · have hzN : z ∈ modelPolygon {a, b, o} := by
      rw [← modelPolygon_pair] at hz; exact modelPolygon_mono (by simp [insert_subset_iff]) hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    have hw := parabolaWeights_lineMap hab.ne hao.ne hbo.ne 0 2 s
    simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons] at hw
    have h₁ : W (AffineMap.lineMap (parabolaVertex a) (parabolaVertex o) s) ∈ centralPiece 1 :=
      ⟨hW.mapsTo hzN, fun i ↦ by
        show parabolaWeights a b o _ _ ≤ parabolaWeights a b o _ i
        rw [hw]
        fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> linarith [hs.1, hs.2]⟩
    refine (hj₁ (Or.inr ⟨hzN, Or.inr h₁⟩)).trans ?_
    show φ (ψ _) = _
    rw [hψ₁ ⟨hzN, h₁⟩]
    congr 1
    show simplexMap _ (centralStretch 1 (parabolaWeights a b o _)) = _
    rw [hw]
    funext i
    fin_cases i <;> simp [Fin.sum_univ_three, centralStretch_apply, parabolaVertex,
      AffineMap.lineMap_apply_module]
  · have hzN : AffineMap.lineMap (parabolaVertex a) (parabolaVertex b) θ ∈
        modelPolygon {a, b, o} :=
      modelPolygon_mono (S := {a, b}) (by simp [insert_subset_iff])
        (by rw [modelPolygon_pair, segment_eq_image_lineMap]; exact ⟨θ, hθ, rfl⟩)
    have hw := parabolaWeights_lineMap hab.ne hao.ne hbo.ne 0 1 θ
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hw
    have h₂ : W (AffineMap.lineMap (parabolaVertex a) (parabolaVertex b) θ) ∈ centralPiece 2 :=
      ⟨hW.mapsTo hzN, fun i ↦ by
        show parabolaWeights a b o _ _ ≤ parabolaWeights a b o _ i
        rw [hw]
        fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> linarith [hθ.1, hθ.2]⟩
    refine (hj₂ ⟨hzN, h₂⟩).trans ?_
    show simplexMap _ (centralStretch 2 (parabolaWeights a b o _)) = _
    rw [hw]
    simp [Fin.sum_univ_three, centralStretch_apply, AffineMap.lineMap_apply_module]

end Canon
