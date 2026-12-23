import Canon.Models.NerveFiberConeEdge

universe u

noncomputable section

namespace NerveFiberLegs

open CategoryTheory Limits Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SimplicialCategory NervePushout

variable {C : Type u} [SmallCategory C] {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y}

/-- The legs of an `n`-simplex of the cone space at the apex end `0`. -/
theorem coneSimplexLegs_face_zero_gen {K : SSet.{u}} {p : K ⟶ nerve C} {n : ℕ}
    (e : (coneSpace p) _⦋n⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ coneSimplexLegs e =
      snd _ _ ≫ snd _ _ ≫
        SSet.yonedaEquiv.symm ((pullback.snd _ _ : coneSpace p ⟶ _).app _ e) := by
  rw [coneSimplexLegs_face]
  have h := congrArg (· ≫ fst _ _) (coneSimplexLegs_cond e)
  simp only [Category.assoc, lift_fst] at h
  rw [h]
  show (expSHom _ _).Φ (uncurry (_ ≫ curry _)) = _
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, whiskerLeft_snd,
    (expSHom _ _).nat, expSHom_toEHom, whiskerLeft_snd]

/-- The legs of an `n`-simplex of the cone space at the diagram end `1`. -/
theorem coneSimplexLegs_face_one_gen {K : SSet.{u}} {p : K ⟶ nerve C} {n : ℕ}
    (e : (coneSpace p) _⦋n⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[n])) ≫ coneSimplexLegs e = snd _ _ ≫ fst _ _ ≫ p := by
  rw [coneSimplexLegs_face]
  have h := congrArg (· ≫ snd _ _) (coneSimplexLegs_cond e)
  simp only [Category.assoc, lift_snd, comp_const] at h
  rw [h, ← comp_const (stdSimplex.isTerminalObj₀.from _),
    show (const (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)) :
        (Δ[0] : SSet.{u}) ⟶ _) =
        SSet.yonedaEquiv.symm (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)) from
        SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]),
    (expIhom _ _).nat, diagramVertex, Equiv.symm_apply_apply]
  show (expSHom _ _).Φ (_ ≫ uncurry (curry _)) = _
  rw [uncurry_curry, ← Category.assoc, ← Category.assoc, (expSHom _ _).nat, expSHom_toEHom,
    whiskerLeft_snd, whiskerLeft_fst]

/-- The apex edge of an edge of the cone space between pullback cones. -/
def coneApexEdge {s s' : PullbackCone f g}
    (E : (coneSpace (hornCospan.{u} (edgeOf f) (edgeOf g))).Edge (coneVertex s')
      (coneVertex s)) :
    (nerve C).Edge (nerveEquiv.symm s'.pt) (nerveEquiv.symm s.pt) :=
  by
  refine Edge.mk ((pullback.snd _ _ :
    coneSpace (hornCospan.{u} (edgeOf f) (edgeOf g)) ⟶ _).app _ E.edge) ?_ ?_
  · rw [δ_app, E.src_eq]
    exact coneApex_coneVertex s'
  · rw [δ_app, E.tgt_eq]
    exact coneApex_coneVertex s

/-- The apex edge `m` of an edge into the cone of `s` satisfies `m ≫ s.π = s'.π`. -/
theorem coneApexEdge_comp {s s' : PullbackCone f g}
    (E : (coneSpace (hornCospan.{u} (edgeOf f) (edgeOf g))).Edge (coneVertex s')
      (coneVertex s))
    (v : (Λ[2, 2] : SSet.{u}) _⦋0⦌) {X : C}
    (hv : (hornCospan.{u} (edgeOf f) (edgeOf g)).app _ v = nerveEquiv.symm X)
    (φ : s.pt ⟶ X) (φ' : s'.pt ⟶ X)
    (hφ : ComposableArrows.mk₁ (s.π.app (cospanObj (stdSimplex.obj₀Equiv v.1))) =
      (ComposableArrows.mk₁ φ : ComposableArrows C 1))
    (hφ' : ComposableArrows.mk₁ (s'.π.app (cospanObj (stdSimplex.obj₀Equiv v.1))) =
      (ComposableArrows.mk₁ φ' : ComposableArrows C 1)) :
    nerve.homEquiv (coneApexEdge E) ≫ φ = φ' := by
  let Λ' := (Λ[2, 2] : SSet.{u})
  let G := coneSimplexLegs E.edge
  let T₁ : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])) _⦋2⦌ :=
    ((Δ[1] : SSet.{u}).σ 0 NervePushout.ι₁,
      (Λ'.σ 0 (Λ'.σ 0 v), (Δ[1] : SSet.{u}).σ 1 NervePushout.ι₁))
  let T₂ : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])) _⦋2⦌ :=
    ((Δ[1] : SSet.{u}).σ 1 NervePushout.ι₁,
      (Λ'.σ 0 (Λ'.σ 0 v), (Δ[1] : SSet.{u}).σ 0 NervePushout.ι₁))
  have e01 : ((Δ[1] : SSet.{u}).σ 0 v₀) =
      (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))).app _ t₁ :=
    SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have e11 : ((Δ[1] : SSet.{u}).σ 0 v₁) =
      (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))).app _ t₁ :=
    SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have hsrc : G.app _ (NervePushout.ι₁, (Λ'.σ 0 v, (Δ[1] : SSet.{u}).σ 0 v₀)) =
      ComposableArrows.mk₁ φ' := by
    rw [e01, ← hφ', ← coneVertex_leg s' v, ← E.src_eq]
    exact congrArg (fun H => H.app _ ((NervePushout.ι₁, (Λ'.σ 0 v, t₁)) : ConeShape.{u} _⦋1⦌))
      (coneSimplexLegs_map (SimplexCategory.δ 1) E.edge).symm
  have htgt : G.app _ (NervePushout.ι₁, (Λ'.σ 0 v, (Δ[1] : SSet.{u}).σ 0 v₁)) =
      ComposableArrows.mk₁ φ := by
    rw [e11, ← hφ, ← coneVertex_leg s v, ← E.tgt_eq]
    exact congrArg (fun H => H.app _ ((NervePushout.ι₁, (Λ'.σ 0 v, t₁)) : ConeShape.{u} _⦋1⦌))
      (coneSimplexLegs_map (SimplexCategory.δ 0) E.edge).symm
  have hap : G.app _ ((Δ[1] : SSet.{u}).σ 0 v₀, (Λ'.σ 0 v, NervePushout.ι₁)) =
      ComposableArrows.mk₁ (nerve.homEquiv (coneApexEdge E)) := by
    rw [← edge_mk₁, ← const_app_one v₀ t₁]
    refine (congrArg (fun H => H.app _ ((t₁, (Λ'.σ 0 v, NervePushout.ι₁)) :
      ((Δ[0] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])) _⦋1⦌)) (coneSimplexLegs_face_zero_gen E.edge)).trans ?_
    exact yonedaEquiv_symm_app_ι₁ (A := nerve C) ((pullback.snd _ _ :
      coneSpace (hornCospan.{u} (edgeOf f) (edgeOf g)) ⟶ _).app _ E.edge)
  have hdia : G.app _ ((Δ[1] : SSet.{u}).σ 0 v₁, (Λ'.σ 0 v, NervePushout.ι₁)) =
      ComposableArrows.mk₁ (𝟙 X) := by
    rw [← const_app_one v₁ t₁, ← nerve.σ_zero_nerveEquiv_symm, ← hv]
    refine (congrArg (fun H => H.app _ ((t₁, (Λ'.σ 0 v, NervePushout.ι₁)) :
      ((Δ[0] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])) _⦋1⦌)) (coneSimplexLegs_face_one_gen E.edge)).trans ?_
    exact NatTrans.naturality_apply (hornCospan.{u} (edgeOf f) (edgeOf g))
      (SimplexCategory.σ (0 : Fin 1)).op v
  have f2T1 : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])).δ 2 T₁ =
      ((Δ[1] : SSet.{u}).σ 0 v₀, (Λ'.σ 0 v, NervePushout.ι₁)) :=
    Prod.ext ((sδσ₂₀' (X := (Δ[1] : SSet.{u})) NervePushout.ι₁).trans (congrArg _ δ_one_ι₁))
      (Prod.ext ((sδσ₂₀' (X := Λ') (Λ'.σ 0 v)).trans (congrArg _ (δ_σ_zero 1 v)))
        (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₂₁ NervePushout.ι₁))
  have f0T1 : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])).δ 0 T₁ =
      (NervePushout.ι₁, (Λ'.σ 0 v, (Δ[1] : SSet.{u}).σ 0 v₁)) :=
    Prod.ext (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₀₀ NervePushout.ι₁)
      (Prod.ext (map_map_id (X := Λ') _ _ sδσ₀₀ (Λ'.σ 0 v))
        ((sδσ₀₁' (X := (Δ[1] : SSet.{u})) NervePushout.ι₁).trans (congrArg _ δ_zero_ι₁)))
  have f2T2 : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])).δ 2 T₂ =
      (NervePushout.ι₁, (Λ'.σ 0 v, (Δ[1] : SSet.{u}).σ 0 v₀)) :=
    Prod.ext (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₂₁ NervePushout.ι₁)
      (Prod.ext ((sδσ₂₀' (X := Λ') (Λ'.σ 0 v)).trans (congrArg _ (δ_σ_zero 1 v)))
        ((sδσ₂₀' (X := (Δ[1] : SSet.{u})) NervePushout.ι₁).trans (congrArg _ δ_one_ι₁)))
  have f0T2 : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])).δ 0 T₂ =
      ((Δ[1] : SSet.{u}).σ 0 v₁, (Λ'.σ 0 v, NervePushout.ι₁)) :=
    Prod.ext ((sδσ₀₁' (X := (Δ[1] : SSet.{u})) NervePushout.ι₁).trans (congrArg _ δ_zero_ι₁))
      (Prod.ext (map_map_id (X := Λ') _ _ sδσ₀₀ (Λ'.σ 0 v))
        (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₀₀ NervePushout.ι₁))
  have f1 : ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])).δ 1 T₁ = ((Δ[1] : SSet.{u}) ⊗ (Λ' ⊗ Δ[1])).δ 1 T₂ :=
    Prod.ext ((map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₁₀ NervePushout.ι₁).trans
        (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₁₁ NervePushout.ι₁).symm)
      (Prod.ext rfl ((map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₁₁ NervePushout.ι₁).trans
        (map_map_id (X := (Δ[1] : SSet.{u})) _ _ sδσ₁₀ NervePushout.ι₁).symm))
  have h₁ := nerve_δ₁_eq (σ := G.app _ T₁)
    ((δ_app G 2 T₁).trans ((congrArg (G.app _) f2T1).trans hap))
    ((δ_app G 0 T₁).trans ((congrArg (G.app _) f0T1).trans htgt))
  have h₂ := nerve_δ₁_eq (σ := G.app _ T₂)
    ((δ_app G 2 T₂).trans ((congrArg (G.app _) f2T2).trans hsrc))
    ((δ_app G 0 T₂).trans ((congrArg (G.app _) f0T2).trans hdia))
  have h₁₂ : (nerve C).δ 1 (G.app _ T₁) = (nerve C).δ 1 (G.app _ T₂) :=
    (δ_app G 1 T₁).trans ((congrArg (G.app _) f1).trans (δ_app G 1 T₂).symm)
  have := mk₁_inj (h₁.symm.trans (h₁₂.trans h₂))
  rwa [Category.comp_id] at this

/-- The cospan at the vertex `0` is `x`. -/
theorem hornCospan_app_cv₀ :
    (hornCospan.{u} (edgeOf f) (edgeOf g)).app _ cv₀ = nerveEquiv.symm x := by
  rw [← δ_app, hornCospan_app_ι₀₂]
  exact (edgeOf f).src_eq

/-- The cospan at the vertex `1` is `y''`. -/
theorem hornCospan_app_cv₁ :
    (hornCospan.{u} (edgeOf f) (edgeOf g)).app _ cv₁ = nerveEquiv.symm y'' := by
  rw [← δ_app, hornCospan_app_ι₁₂]
  exact (edgeOf g).src_eq

/-- The cone of a limit pullback cone of `C` is a limit cone of `nerve C`. -/
theorem isLimitCone_coneVertex (s : PullbackCone f g) (hs : IsLimit s) :
    IsLimitCone (coneVertex s) := by
  refine isHomTerminal_of_esep (esep_coneSpace _ (esep_nerve C)) _ (fun w E E' => ?_)
    (fun w => ?_)
  · obtain ⟨s', rfl⟩ : ∃ s' : PullbackCone f g, coneVertex s' = w :=
      ⟨_, coneVertex_coneOfVertex w⟩
    apply coneSpace_edge_ext
    have hm : nerve.homEquiv (coneApexEdge E) = nerve.homEquiv (coneApexEdge E') :=
      PullbackCone.IsLimit.hom_ext hs
        ((coneApexEdge_comp E cv₀ hornCospan_app_cv₀ s.fst s'.fst rfl rfl).trans
          (coneApexEdge_comp E' cv₀ hornCospan_app_cv₀ s.fst s'.fst rfl rfl).symm)
        ((coneApexEdge_comp E cv₁ hornCospan_app_cv₁ s.snd s'.snd rfl rfl).trans
          (coneApexEdge_comp E' cv₁ hornCospan_app_cv₁ s.snd s'.snd rfl rfl).symm)
    exact (edge_mk₁ (coneApexEdge E)).trans ((congrArg ComposableArrows.mk₁ hm).trans
      (edge_mk₁ (coneApexEdge E')).symm)
  · obtain ⟨s', rfl⟩ : ∃ s' : PullbackCone f g, coneVertex s' = w :=
      ⟨_, coneVertex_coneOfVertex w⟩
    exact ⟨coneEdge s' s (hs.lift s') (NatTrans.ext (funext fun j => hs.fac s' j))⟩

end NerveFiberLegs
