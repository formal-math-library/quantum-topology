import Canon.Models.NerveFiberConeLegs

universe u

noncomputable section

namespace NerveFiberLegs

open CategoryTheory Limits Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SimplicialCategory NervePushout

variable {C : Type u} [SmallCategory C] {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y}

/-- The legs of `coneVertex s` are `coneLegsMap` of its functor. -/
theorem coneSimplexLegs_coneVertex (s : PullbackCone f g) :
    coneSimplexLegs (coneVertex s) = coneLegsMap (coneFunctor s) := by
  rw [coneSimplexLegs, coneVertex, ← SSet.yonedaEquiv_comp, pullback.lift_fst,
    Equiv.symm_apply_apply]
  exact expSHom_coneLegs s

/-- The apex of `coneVertex s` is the apex of `s`. -/
theorem coneApex_coneVertex (s : PullbackCone f g) :
    coneApex (coneVertex s) = nerveEquiv.symm s.pt := by
  rw [coneApex, coneVertex, ← SSet.yonedaEquiv_comp, pullback.lift_snd]
  exact SSet.yonedaEquiv.apply_symm_apply _

/-- The vertex `0` of `Λ[2, 2]`. -/
abbrev cv₀ : (Λ[2, 2] : SSet.{u}) _⦋0⦌ := (Λ[2, 2] : SSet.{u}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₀₂)

/-- The vertex `1` of `Λ[2, 2]`. -/
abbrev cv₁ : (Λ[2, 2] : SSet.{u}) _⦋0⦌ := (Λ[2, 2] : SSet.{u}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₁₂)

/-- The vertex `2` of `Λ[2, 2]`. -/
abbrev cv₂ : (Λ[2, 2] : SSet.{u}) _⦋0⦌ := (Λ[2, 2] : SSet.{u}).δ 0 (SSet.yonedaEquiv horn₂₂.ι₀₂)

/-- `Λ[2, 2]` has the three vertices `0, 1, 2`. -/
theorem horn₂₂_vertex (v : (Λ[2, 2] : SSet.{u}) _⦋0⦌) : v = cv₀ ∨ v = cv₁ ∨ v = cv₂ := by
  obtain ⟨w, hw⟩ := v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
  fin_cases i
  · exact Or.inl (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl))
  · exact Or.inr (Or.inl (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)))
  · exact Or.inr (Or.inr (Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)))

/-- The cone functor from the apex to the cospan is the leg. -/
theorem coneFunctor_leg (s : PullbackCone f g) (j : WalkingCospan)
    (φ : ((0 : Fin 2), j) ⟶ ((1 : Fin 2), j)) : (coneFunctor s).map φ = s.π.app j := by
  obtain ⟨φ₁, φ₂⟩ := φ
  obtain rfl : φ₂ = 𝟙 _ := Subsingleton.elim _ _
  exact Category.comp_id _

/-- The cone functor is the identity of the apex at the apex. -/
theorem coneFunctor_apex (s : PullbackCone f g) (j j' : WalkingCospan)
    (φ : ((0 : Fin 2), j) ⟶ ((0 : Fin 2), j')) : (coneFunctor s).map φ = 𝟙 s.pt := by
  obtain ⟨φ₁, φ₂⟩ := φ
  obtain rfl : φ₁ = 𝟙 _ := Subsingleton.elim _ _
  exact (Category.id_comp _).trans rfl

/-- The cone functor on the first arm of the cospan is `f`. -/
theorem coneFunctor_inl (s : PullbackCone f g)
    (φ : ((1 : Fin 2), WalkingCospan.left) ⟶ ((1 : Fin 2), WalkingCospan.one)) :
    (coneFunctor s).map φ = f := by
  obtain ⟨φ₁, φ₂⟩ := φ
  obtain rfl : φ₁ = 𝟙 _ := Subsingleton.elim _ _
  obtain rfl : φ₂ = WalkingCospan.Hom.inl := Subsingleton.elim _ _
  exact (Category.id_comp _).trans rfl

/-- The cone functor on the second arm of the cospan is `g`. -/
theorem coneFunctor_inr (s : PullbackCone f g)
    (φ : ((1 : Fin 2), WalkingCospan.right) ⟶ ((1 : Fin 2), WalkingCospan.one)) :
    (coneFunctor s).map φ = g := by
  obtain ⟨φ₁, φ₂⟩ := φ
  obtain rfl : φ₁ = 𝟙 _ := Subsingleton.elim _ _
  obtain rfl : φ₂ = WalkingCospan.Hom.inr := Subsingleton.elim _ _
  exact (Category.id_comp _).trans rfl

/-- The leg of `coneVertex s` at a vertex of the horn is the leg of `s`. -/
theorem coneVertex_leg (s : PullbackCone f g) (v : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    (coneSimplexLegs (coneVertex s)).app _
      ((ι₁, ((Λ[2, 2] : SSet.{u}).σ 0 v, t₁)) : ConeShape.{u} _⦋1⦌) =
      ComposableArrows.mk₁ (s.π.app (cospanObj (stdSimplex.obj₀Equiv v.1))) := by
  rw [coneSimplexLegs_coneVertex]
  exact (coneLegsMap_app_one _ _).trans (congrArg ComposableArrows.mk₁ (coneFunctor_leg s _ _))

/-- A vertex of the cone space of a diagram in a nerve is determined by its apex and legs. -/
theorem coneSpace_vertex_ext {K : SSet.{u}} {p : K ⟶ nerve C} {d d' : (coneSpace p) _⦋0⦌}
    (ha : coneApex d = coneApex d')
    (hl : ∀ x : K _⦋0⦌, (coneSimplexLegs d).app _
      ((ι₁, (K.σ 0 x, t₁)) : ((Δ[1] : SSet.{u}) ⊗ (K ⊗ Δ[0])) _⦋1⦌) =
        (coneSimplexLegs d').app _ (ι₁, (K.σ 0 x, t₁))) : d = d' := by
  have hG : coneSimplexLegs d = coneSimplexLegs d' := by
    refine nerve_hom_ext_faces₀ _ _ (fun v k => ?_) hl
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact (coneSimplexLegs_app_zero d k).trans
        ((congrArg _ ha).trans (coneSimplexLegs_app_zero d' k).symm)
    · exact (coneSimplexLegs_app_one d k).trans (coneSimplexLegs_app_one d' k).symm
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [← yonedaEquiv_symm_app_eq, ← yonedaEquiv_symm_app_eq]
    exact (expIhom K _).Φ.injective ((expSHom Δ[1] _).Φ.injective hG)
  · rw [← yonedaEquiv_symm_app_eq, ← yonedaEquiv_symm_app_eq]
    exact congrArg SSet.yonedaEquiv.symm ha

/-- The cospan object at a vertex of the horn. -/
theorem cospanObj_cv {i : Fin 3} {v : (Λ[2, 2] : SSet.{u}) _⦋0⦌}
    (h : v.1 = stdSimplex.obj₀Equiv.symm i) :
    cospanObj (stdSimplex.obj₀Equiv v.1) = cospanObj i := by
  rw [h]
  exact congrArg cospanObj (stdSimplex.obj₀Equiv.{u}.apply_symm_apply i)

/-- `cv₀` is the vertex `0`. -/
theorem cv₀_val : (cv₀.{u}).1 = stdSimplex.obj₀Equiv.symm 0 :=
  SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl

/-- `cv₁` is the vertex `1`. -/
theorem cv₁_val : (cv₁.{u}).1 = stdSimplex.obj₀Equiv.symm 1 :=
  SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl

/-- `cv₂` is the vertex `2`. -/
theorem cv₂_val : (cv₂.{u}).1 = stdSimplex.obj₀Equiv.symm 2 :=
  SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl

/-- Every vertex of the cone space of a cospan in `nerve C` is the cone of a pullback cone. -/
theorem coneVertex_coneOfVertex
    (d : (coneSpace (hornCospan.{u} (edgeOf f) (edgeOf g))) _⦋0⦌) :
    coneVertex (coneOfVertex d) = d := by
  refine coneSpace_vertex_ext ((coneApex_coneVertex _).trans
    (nerveEquiv.symm_apply_apply _)) fun v => ?_
  rw [coneVertex_leg]
  rcases horn₂₂_vertex v with rfl | rfl | rfl
  · rw [cospanObj_cv cv₀_val]
    refine (edge_mk₁ (coneLegSrc d hornCospan_app_ι₀₂)).symm.trans ?_
    exact (δ_app (coneSimplexLegs d) 2 (triTwo (SSet.yonedaEquiv horn₂₂.ι₀₂))).trans
      (congrArg _ (triTwo_δ₂ _))
  · rw [cospanObj_cv cv₁_val]
    refine (edge_mk₁ (coneLegSrc d hornCospan_app_ι₁₂)).symm.trans ?_
    exact (δ_app (coneSimplexLegs d) 2 (triTwo (SSet.yonedaEquiv horn₂₂.ι₁₂))).trans
      (congrArg _ (triTwo_δ₂ _))
  · rw [cospanObj_cv cv₂_val]
    refine ((congrArg ComposableArrows.mk₁ (PullbackCone.condition_one _)).trans
      ((congrArg ComposableArrows.mk₁ (coneLeg_comm d hornCospan_app_ι₀₂)).trans
        (edge_mk₁ (coneLegTgt d hornCospan_app_ι₀₂)).symm)).trans ?_
    exact coneTriOne_δ₀ d (SSet.yonedaEquiv horn₂₂.ι₀₂)

end NerveFiberLegs
