import Canon.Models.ChaoticNerve.Falsifier

universe u

noncomputable section

namespace SSet.ChaoticNerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

/-- The vertices of an edge are its endpoints. -/
theorem vtx_edge {X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) (j : Fin 2) :
    vtx (n := op ⦋1⦌) j e.edge = ![a, b] j :=
  match j with
  | 0 => (vtx_zero_eq_δ_one _).trans e.src_eq
  | 1 => (vtx_one_eq_δ_zero _).trans e.tgt_eq

/-- The vertices of a composition triangle. -/
theorem vtx_compStruct {X : SSet.{u}} {a b c : X _⦋0⦌} {f : Edge a b} {g : Edge b c}
    {h : Edge a c} (τ : Edge.CompStruct f g h) (k : Fin 3) :
    vtx (n := op ⦋2⦌) k τ.simplex = ![a, b, c] k :=
  match k with
  | 0 => (vtx_map (SimplexCategory.δ (2 : Fin 3)).op 0 τ.simplex).symm.trans
      ((congrArg (vtx 0) τ.d₂).trans (vtx_edge f 0))
  | 1 => (vtx_map (SimplexCategory.δ (2 : Fin 3)).op 1 τ.simplex).symm.trans
      ((congrArg (vtx 1) τ.d₂).trans (vtx_edge f 1))
  | 2 => (vtx_map (SimplexCategory.δ (0 : Fin 3)).op 1 τ.simplex).symm.trans
      ((congrArg (vtx 1) τ.d₀).trans (vtx_edge g 1))

/-- The vertices of the degenerate triangle `s₁ e`. -/
theorem vtx_σ_one {X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) (k : Fin 3) :
    vtx (n := op ⦋2⦌) k (X.σ 1 e.edge) = ![a, b, b] k :=
  match k with
  | 0 => (vtx_map (SimplexCategory.σ (1 : Fin 2)).op 0 e.edge).trans (vtx_edge e 0)
  | 1 => (vtx_map (SimplexCategory.σ (1 : Fin 2)).op 1 e.edge).trans (vtx_edge e 1)
  | 2 => (vtx_map (SimplexCategory.σ (1 : Fin 2)).op 2 e.edge).trans (vtx_edge e 1)

/-- The vertices of the degenerate triangle `s₀ e`. -/
theorem vtx_σ_zero {X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) (k : Fin 3) :
    vtx (n := op ⦋2⦌) k (X.σ 0 e.edge) = ![a, a, b] k :=
  match k with
  | 0 => (vtx_map (SimplexCategory.σ (0 : Fin 2)).op 0 e.edge).trans (vtx_edge e 0)
  | 1 => (vtx_map (SimplexCategory.σ (0 : Fin 2)).op 1 e.edge).trans (vtx_edge e 0)
  | 2 => (vtx_map (SimplexCategory.σ (0 : Fin 2)).op 2 e.edge).trans (vtx_edge e 1)

/-- The span `x ⟵ x'' ⟶ y''` sends the endpoints of the edge `{0, 1}` to `x''` and `x`. -/
theorem hornSpan_endpt_ι₀₁ {X : SSet.{u}} {x'' x y'' : X _⦋0⦌} (g'' : Edge x'' x)
    (f'' : Edge x'' y'') (j : Fin 2) :
    (hornSpan g'' f'').app _ (endpt horn₂₀.ι₀₁ j) = ![x'', x] j := by
  change (horn₂₀.ι₀₁ ≫ hornSpan g'' f'').app _ (stdSimplex.obj₀Equiv.symm j) = _
  rw [hornSpan, IsPushout.inl_desc]
  exact (yonedaEquiv_symm_app_vertex _ _).trans (vtx_edge g'' j)

/-- The span `x ⟵ x'' ⟶ y''` sends the endpoints of the edge `{0, 2}` to `x''` and `y''`. -/
theorem hornSpan_endpt_ι₀₂ {X : SSet.{u}} {x'' x y'' : X _⦋0⦌} (g'' : Edge x'' x)
    (f'' : Edge x'' y'') (j : Fin 2) :
    (hornSpan g'' f'').app _ (endpt horn₂₀.ι₀₂ j) = ![x'', y''] j := by
  change (horn₂₀.ι₀₂ ≫ hornSpan g'' f'').app _ (stdSimplex.obj₀Equiv.symm j) = _
  rw [hornSpan, IsPushout.inr_desc]
  exact (yonedaEquiv_symm_app_vertex _ _).trans (vtx_edge f'' j)

/-- The cospan `x ⟶ y ⟵ y''` sends the endpoints of the edge `{0, 2}` to `x` and `y`. -/
theorem hornCospan_endpt_ι₀₂ {X : SSet.{u}} {x y'' y : X _⦋0⦌} (f : Edge x y)
    (g : Edge y'' y) (j : Fin 2) :
    (hornCospan f g).app _ (endpt horn₂₂.ι₀₂ j) = ![x, y] j := by
  change (horn₂₂.ι₀₂ ≫ hornCospan f g).app _ (stdSimplex.obj₀Equiv.symm j) = _
  rw [hornCospan, IsPushout.inl_desc]
  exact (yonedaEquiv_symm_app_vertex _ _).trans (vtx_edge f j)

/-- The cospan `x ⟶ y ⟵ y''` sends the endpoints of the edge `{1, 2}` to `y''` and `y`. -/
theorem hornCospan_endpt_ι₁₂ {X : SSet.{u}} {x y'' y : X _⦋0⦌} (f : Edge x y)
    (g : Edge y'' y) (j : Fin 2) :
    (hornCospan f g).app _ (endpt horn₂₂.ι₁₂ j) = ![y'', y] j := by
  change (horn₂₂.ι₁₂ ≫ hornCospan f g).app _ (stdSimplex.obj₀Equiv.symm j) = _
  rw [hornCospan, IsPushout.inr_desc]
  exact (yonedaEquiv_symm_app_vertex _ _).trans (vtx_edge g j)

/-- H9 from H5 and H6: every square in a chaotic simplicial set is a pushout square. -/
theorem h_pushoutSq_of (h5 : H_coconeInitial.{u}) (h6 : H_coconeApex.{u}) :
    H_pushoutSq.{u} := by
  intro Y hY x'' x y'' y f'' g g'' f h τ₁ τ₂
  obtain ⟨c, hc⟩ := h6 (hornSpan g'' f'') hY y
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ := h_coconeSquareVtx c horn₂₀.ι₀₁
  obtain ⟨⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩⟩ := h_coconeSquareVtx c horn₂₀.ι₀₂
  refine ⟨c, hY.simplex_ext fun k => ?_, hY.simplex_ext fun k => ?_,
    hY.simplex_ext fun k => ?_, hY.simplex_ext fun k => ?_, h5 _ hY c⟩
  · rw [vtx_compStruct]
    match k with
    | 0 => exact b0.trans (hornSpan_endpt_ι₀₁ g'' f'' 0)
    | 1 => exact b1.trans (hornSpan_endpt_ι₀₁ g'' f'' 1)
    | 2 => exact b2.trans hc
  · rw [vtx_σ_one]
    match k with
    | 0 => exact a0.trans (hornSpan_endpt_ι₀₁ g'' f'' 0)
    | 1 => exact a1.trans hc
    | 2 => exact a2.trans hc
  · rw [vtx_compStruct]
    match k with
    | 0 => exact d0.trans (hornSpan_endpt_ι₀₂ g'' f'' 0)
    | 1 => exact d1.trans (hornSpan_endpt_ι₀₂ g'' f'' 1)
    | 2 => exact d2.trans hc
  · rw [vtx_σ_one]
    match k with
    | 0 => exact c0.trans (hornSpan_endpt_ι₀₂ g'' f'' 0)
    | 1 => exact c1.trans hc
    | 2 => exact c2.trans hc

/-- H8 from the cone duals of H5 and H6: every square in a chaotic simplicial set is a pullback
square. -/
theorem h_pullbackSq_of (hT : H_coneTerminal.{u}) (hA : H_coneApex.{u}) :
    H_pullbackSq.{u} := by
  intro Y hY x'' x y'' y f'' g g'' f h τ₁ τ₂
  obtain ⟨c, hc⟩ := hA (hornCospan f g) hY x''
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ := h_coneSquareVtx c horn₂₂.ι₀₂
  obtain ⟨⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩⟩ := h_coneSquareVtx c horn₂₂.ι₁₂
  refine ⟨c, hY.simplex_ext fun k => ?_, hY.simplex_ext fun k => ?_,
    hY.simplex_ext fun k => ?_, hY.simplex_ext fun k => ?_, hT _ hY c⟩
  · rw [vtx_compStruct]
    match k with
    | 0 => exact a0.trans hc
    | 1 => exact a1.trans (hornCospan_endpt_ι₀₂ f g 0)
    | 2 => exact a2.trans (hornCospan_endpt_ι₀₂ f g 1)
  · rw [vtx_σ_zero]
    match k with
    | 0 => exact b0.trans hc
    | 1 => exact b1.trans hc
    | 2 => exact b2.trans (hornCospan_endpt_ι₀₂ f g 1)
  · rw [vtx_compStruct]
    match k with
    | 0 => exact c0.trans hc
    | 1 => exact c1.trans (hornCospan_endpt_ι₁₂ f g 0)
    | 2 => exact c2.trans (hornCospan_endpt_ι₁₂ f g 1)
  · rw [vtx_σ_zero]
    match k with
    | 0 => exact d0.trans hc
    | 1 => exact d1.trans hc
    | 2 => exact d2.trans (hornCospan_endpt_ι₁₂ f g 1)

end SSet.ChaoticNerve
