import Canon.Lemmas.SSet.HornStdSimplex

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SSet.HornStdSimplex

namespace DiagonalNotCocartesian

/-- The diagonal edge `(0 → 1, 0 → 1)` of `Δ[1] × Δ[1]` is not coCartesian for the first
projection followed by any map `r`: the horn with edges `(0 → 1, 0 → 1)` and `(0 → 1, 0 → 0)` has
no filler, whatever the simplex below it. -/
theorem not_isCocartesianEdge_fst_comp_diagonal {S : SSet.{u}} (r : Δ[1] ⟶ S) :
    ¬ SSet.IsCocartesianEdge (fst (Δ[1] : SSet.{u}) Δ[1] ≫ r)
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (𝟙 Δ[1]))) := by
  intro hc
  have hw : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ lift (𝟙 Δ[1]) (𝟙 Δ[1]) =
      SSet.stdSimplex.δ 1 ≫
        lift (𝟙 Δ[1]) (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) := by
    rw [comp_lift, comp_lift, stdSimplex_δ_one_comp_const_zero]
  have he : SSet.horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) =
      SSet.yonedaEquiv SSet.horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  have sq : CommSq (SSet.horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι (fst _ _)
      (SSet.stdSimplex.map (SimplexCategory.σ 1)) := ⟨by
    apply SSet.horn₂₀.isPushout.hom_ext
    · rw [SSet.horn₂₀.isPushout.inl_desc_assoc, SSet.horn.ι_ι_assoc, lift_fst,
        CosimplicialObject.δ]
      erw [← Functor.map_comp]
      rw [← SSet.stdSimplex.map_id]
      congr 1
      ext i : 3
      fin_cases i <;> rfl
    · rw [SSet.horn₂₀.isPushout.inr_desc_assoc, SSet.horn.ι_ι_assoc, lift_fst,
        CosimplicialObject.δ]
      erw [← Functor.map_comp]
      rw [← SSet.stdSimplex.map_id]
      congr 1
      ext i : 3
      fin_cases i <;> rfl⟩
  have sq' : CommSq (SSet.horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι (fst _ _ ≫ r)
      (SSet.stdSimplex.map (SimplexCategory.σ 1) ≫ r) :=
    ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 _ _
    (by rw [he, ← SSet.yonedaEquiv_comp, SSet.horn₂₀.isPushout.inl_desc]) sq'
  refine not_exists_fill_hornTwoZeroOne ⟨l ≫ snd _ _, ?_⟩
  rw [← Category.assoc, hl]
  apply SSet.horn₂₀.isPushout.hom_ext
  · rw [SSet.horn₂₀.isPushout.inl_desc_assoc, hornTwoZeroOne, SSet.horn₂₀.isPushout.inl_desc,
      lift_snd]
  · rw [SSet.horn₂₀.isPushout.inr_desc_assoc, hornTwoZeroOne, SSet.horn₂₀.isPushout.inr_desc,
      lift_snd]

/-- CoCartesian edges pass along an isomorphism of the source: if `i e` is `p`-coCartesian, then
`e` is `(i ≫ p)`-coCartesian. -/
theorem isCocartesianEdge_iso_comp {C C' X : SSet.{u}} (i : C ⟶ C') [IsIso i] (p : C' ⟶ X)
    (e : C _⦋1⦌) (h : SSet.IsCocartesianEdge p (i.app _ e)) :
    SSet.IsCocartesianEdge (i ≫ p) e := by
  intro n σ τ hσ sq
  obtain ⟨⟨l⟩⟩ := h n (σ ≫ i) τ (by rw [← hσ]; rfl)
    ⟨by rw [Category.assoc, sq.w]⟩
  exact ⟨⟨CommSq.LiftStruct.mk (l.l ≫ inv i)
    (by rw [← Category.assoc, l.fac_left, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
    (by rw [Category.assoc, IsIso.inv_hom_id_assoc, l.fac_right])⟩⟩

end DiagonalNotCocartesian
