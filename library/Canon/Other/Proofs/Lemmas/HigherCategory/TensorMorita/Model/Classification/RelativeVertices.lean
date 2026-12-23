import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSet.BoundaryColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DiscreteFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PairingLift
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.SpecialHorn

/-!
# Vertices of discrete fibrations of Segal spaces

A discrete fibration of discretely fibrant Segal spaces gives an inner fibration of vertices
which lifts horns of index `0` with invertible first edge: fillers below are unique up to a path
fixing the horn, along which fillers above are moved.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.SimplicialSpace

variable {X Y : SimplicialSpace.{u}} {F : X ⟶ Y}

/-- The vertices of a discrete fibration of discretely fibrant Segal spaces form an inner
fibration. -/
theorem IsDiscreteFibration.innerFibration_levelVerticesMap (hF : IsDiscreteFibration F)
    (hX : X.IsDiscretelyFibrant) (hY : Y.IsDiscretelyFibrant) (sX : X.IsSegalSpace)
    (sY : Y.IsSegalSpace) : SSet.InnerFibration (levelVerticesMap F) := by
  refine ⟨fun _ _ _ ⟨i, h₀, hn⟩ ↦ ⟨fun {u v} sq ↦ ?_⟩⟩
  have hin := SSet.innerAnodyneExtensions.horn_ι h₀ hn
  obtain ⟨l, h, h'⟩ := exists_lift_of_rlp_relativeRestriction
    (rlp_relativeRestriction hF hX hY _ (restrictionEquivalences_of_innerAnodyne hX sX hin)
      (restrictionEquivalences_of_innerAnodyne hY sY hin)) u v sq.w
  exact CommSq.HasLift.mk' ⟨l, h, h'⟩

/-- A point is lifted along a relative restriction which is a Kan fibration if a point over the
same restriction is joined to it by a path fixing that. -/
theorem exists_lift_of_path (hF : IsDiscreteFibration F) {K L : SSet.{u}} (c : K ⟶ L) [Mono c]
    (τ : L ⟶ X.levelVertices) (v : L ⟶ Y.levelVertices)
    (γ : (Δ[1] : SSet.{u}) ⟶ mapSpace (discreteSpace L) Y)
    (h₀ : SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 2)) ≫ γ =
      SSet.yonedaEquiv.symm (mapPoint (τ ≫ levelVerticesMap F)))
    (h₁ : SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 2)) ≫ γ =
      SSet.yonedaEquiv.symm (mapPoint v))
    (hγ : γ ≫ mapSpace.precomp (discreteSpaceMap c) Y =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫
        SSet.yonedaEquiv.symm (mapPoint (c ≫ τ ≫ levelVerticesMap F))) :
    ∃ l : L ⟶ X.levelVertices, c ≫ l = c ≫ τ ∧ l ≫ levelVerticesMap F = v := by
  have := hF c inferInstance
  let δ₁ := SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 2))
  have : HasLiftingProperty δ₁ (relativeRestriction F c) := by
    have := (SSet.modelCategoryQuillen.fibration_iff (relativeRestriction F c)).1 inferInstance _
      (horn_ι_mem_J 1 (0 : Fin 2))
    let h₁₀ := SSet.horn.ι.{u} (0 : Fin 2) 1 (by decide)
    refine ⟨fun {a b} sq ↦ ?_⟩
    have sq' : CommSq (SSet.stdSimplex.isTerminalObj₀.from _ ≫ a)
        (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι (relativeRestriction F c) b := ⟨by
      refine SSet.horn.hom_ext _ _ fun j hj ↦ ?_
      obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
      rw [← SSet.horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      refine congrArg SSet.yonedaEquiv ?_
      rw [← Category.assoc, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp, sq.w,
        SSet.horn.ι_ι_assoc]
      rfl⟩
    refine CommSq.HasLift.mk' ⟨sq'.lift, ?_, sq'.fac_right⟩
    have := h₁₀ ≫= sq'.fac_left
    rwa [← Category.assoc, ← Category.assoc, SSet.horn.ι_ι,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (h₁₀ ≫ _) (𝟙 _), Category.id_comp] at this
  let γ' : (Δ[1] : SSet.{u}) ⟶
      pullback (mapSpace.precomp (discreteSpaceMap c) Y) (discretePostcomp F K) :=
    pullback.lift γ (SSet.stdSimplex.isTerminalObj₀.from _ ≫
      SSet.yonedaEquiv.symm (mapPoint (c ≫ τ))) (by
        rw [hγ, Category.assoc]
        refine congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective ?_)
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          postcomp_mapPoint, Category.assoc])
  have sq : CommSq (SSet.yonedaEquiv.symm (mapPoint τ)) δ₁ (relativeRestriction F c) γ' := ⟨by
    refine pullback.hom_ext ?_ ?_
    · simp only [δ₁, γ', relativeRestriction, Category.assoc, pullback.lift_fst]
      refine Eq.trans ?_ h₀.symm
      exact SSet.yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          postcomp_mapPoint])
    · simp only [δ₁, γ', relativeRestriction, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _),
        Category.id_comp]
      exact SSet.yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          precomp_mapPoint])⟩
  let δ₀ := SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 2))
  have e₁ := δ₀ ≫= (sq.fac_right =≫ pullback.fst _ _)
  have e₂ := δ₀ ≫= (sq.fac_right =≫ pullback.snd _ _)
  simp only [γ', relativeRestriction, Category.assoc, pullback.lift_fst, pullback.lift_snd]
    at e₁ e₂
  rw [← Category.assoc δ₀ (SSet.stdSimplex.isTerminalObj₀.from _),
    SSet.stdSimplex.isTerminalObj₀.hom_ext (δ₀ ≫ _) (𝟙 _), Category.id_comp] at e₂
  refine exists_lift_of_mapPoint (SSet.yonedaEquiv (δ₀ ≫ sq.lift)) ?_ ?_
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).trans (e₁.trans h₁))).trans (Equiv.apply_symm_apply _ _))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).trans e₂)).trans (Equiv.apply_symm_apply _ _))

/-- The vertices of a discrete fibration of discretely fibrant Segal spaces lift horns of index
`0` whose first edge is an equivalence. -/
theorem IsDiscreteFibration.hasEquivalenceHornLifts_levelVerticesMap
    (hF : IsDiscreteFibration F) (hX : X.IsDiscretelyFibrant) (hY : Y.IsDiscretelyFibrant)
    (sX : X.IsSegalSpace) (sY : Y.IsSegalSpace) :
    SSet.HasEquivalenceHornLifts (levelVerticesMap F) := fun n σ v w h ↦ by
  let ι := (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι
  let e : SSet.stdSimplex.{u}.obj ⦋1⦌ ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    SSet.yonedaEquiv.symm (SSet.hornFirstEdge n)
  have he : e ≫ ι = SSet.stdSimplex.{u}.map (firstEdge n) := by
    simp only [e, ι]
    rw [SSet.yonedaEquiv_symm_comp]
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    rw [SSet.yonedaEquiv_map]
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    fin_cases k <;> rfl
  have hσ : ∀ {Z : SimplicialSpace.{u}} (s : (Λ[n + 2, 0] : SSet.{u}) ⟶ Z.levelVertices),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app _ (SSet.hornFirstEdge n))) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ s))) := fun s hs ↦ by
    simp only [e]
    rwa [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
  obtain ⟨τ, hτ⟩ := exists_filler_horn_zero hX sX σ e he (hσ σ h)
  subst hτ
  have hrlp := rlp_fillersSpace_horn_zero hY sY ((ι ≫ τ) ≫ levelVerticesMap F) e he
    (hσ _ (SSet.isEquivalenceEdge_mk'_app h _))
  let Q : SSet.{u} := pullback (mapSpace.precomp (discreteSpaceMap ι) Y)
    (SSet.yonedaEquiv.symm (mapPoint ((ι ≫ τ) ≫ levelVerticesMap F)))
  let pt : ∀ g : (Δ[n + 2] : SSet.{u}) ⟶ Y.levelVertices,
      ι ≫ g = (ι ≫ τ) ≫ levelVerticesMap F → ((Δ[0] : SSet.{u}) ⟶ Q) := fun g hg ↦
    pullback.lift (SSet.yonedaEquiv.symm (mapPoint g)) (𝟙 _) (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, precomp_mapPoint, hg]))
  let p₀ := pt (τ ≫ levelVerticesMap F) (Category.assoc _ _ _).symm
  let p₁ := pt v w.symm
  obtain ⟨φ, hφ⟩ := BoundaryColimit.exists_desc_one ![p₁, p₀]
  have := hrlp (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u})).ι (inferInstanceAs (Mono _))
  have sq : CommSq φ (∂Δ[1] : SSet.Subcomplex (Δ[1] : SSet.{u})).ι
      (pullback.snd (mapSpace.precomp (discreteSpaceMap ι) Y)
        (SSet.yonedaEquiv.symm (mapPoint ((ι ≫ τ) ≫ levelVerticesMap F))))
      (SSet.stdSimplex.isTerminalObj₀.from _) := ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hl : ∀ j, SSet.stdSimplex.δ j ≫ sq.lift = ![p₁, p₀] j := fun j ↦ by
    rw [← SSet.boundary.ι_ι, Category.assoc, sq.fac_left]
    exact hφ j
  exact exists_lift_of_path hF ι τ v (sq.lift ≫ pullback.fst _ _)
    ((Category.assoc _ _ _).symm.trans ((hl 1 =≫ _).trans (pullback.lift_fst _ _ _)))
    ((Category.assoc _ _ _).symm.trans ((hl 0 =≫ _).trans (pullback.lift_fst _ _ _)))
    (by rw [Category.assoc, pullback.condition, sq.fac_right_assoc, Category.assoc])

end Canon.SimplicialSpace
