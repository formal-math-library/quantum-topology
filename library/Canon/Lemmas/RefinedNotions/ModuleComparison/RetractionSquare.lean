import Canon.Lemmas.RefinedNotions.ModuleComparison.Underlying

/-!
# The action of an algebra on a module as a value

A module over `⟨1⟩` has at the inclusion `⟨1⟩ ⟶ ⟨2⟩` of the second position the pair of the algebra
and its underlying object.  The retractions of this inclusion give maps of this pair to the
underlying object: the projection and the action.

## Main definitions and results

* `RefinedNotions.retractionSquare`: a retraction as an edge of semi-inert maps.
* `RefinedNotions.IsModuleComparison.exists_retraction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions

/-- The second position of `⟨2⟩`. -/
def secondPosition : FinPtd.SemiInertArrow.{u} :=
  FinPtd.SemiInertArrow.mk (m := FinPtd.of 1) (n := FinPtd.of 2) (fun _ => some 1)
    fun i i' _ _ => Subsingleton.elim (α := Fin 1) i i'

/-- A retraction of the second position, as an edge from it to the identity. -/
def retractionSquare (g : FinPtd.of.{u} 2 ⟶ FinPtd.of 1) (hg : g (1 : Fin 2) = some (0 : Fin 1)) :
    semiInertArrows.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ (ObjectProperty.homMk (Arrow.homMk (𝟙 _) g (by
    funext i
    exact (congrArg some (Subsingleton.elim (α := Fin 1) _ _)).trans hg.symm)) :
      secondPosition ⟶ FinPtd.SemiInertArrow.mk (𝟙 (FinPtd.of 1)) (FinPtd.isSemiInert_id _))

variable (g : FinPtd.of.{u} 2 ⟶ FinPtd.of 1) (hg : g (1 : Fin 2) = some (0 : Fin 1))

theorem source_retractionSquare :
    semiInertArrows.source.app _ (retractionSquare g hg) = NFin.{u}.σ 0 (NFin.pt 1) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem target_retractionSquare :
    semiInertArrows.target.app _ (retractionSquare g hg) = (nerve.edgeMk g).edge :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem δ_zero_retractionSquare : semiInertArrows.{u}.δ 0 (retractionSquare g hg) =
    semiInertArrows.diagonal.app _ (NFin.pt 1) :=
  ComposableArrows.ext₀ rfl

theorem δ_one_retractionSquare : semiInertArrows.{u}.δ 1 (retractionSquare g hg) =
    nerveEquiv.symm secondPosition :=
  ComposableArrows.ext₀ rfl

variable {X S C : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}} {U : S ⊗ NFin.{u} ⟶ X}
  {q : C ⟶ NFin.{u}} {R : X ⟶ C} {Φ : S ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})}
  {Ψ : X ⟶ commutativeModules q}
  {Γ : (matchedPairs (p ≫ snd _ _) semiInertArrows.source : SSet.{u}) ⊗ Δ[1] ⟶ X}

/-- The values of the module of a single object `y` at the retractions are those of `R` at
coCartesian edges out of one object, the pair of the unit and `y`. -/
theorem IsModuleComparison.exists_retraction (h : IsModuleComparison p U q R Φ Ψ Γ)
    (hp : InnerFibration p) {s : S _⦋0⦌} {y : X _⦋0⦌} (hy : p.app _ y = (s, NFin.pt 1)) :
    ∃ w : X _⦋0⦌, ∀ (g : FinPtd.of.{u} 2 ⟶ FinPtd.of 1) (hg : g (1 : Fin 2) = some (0 : Fin 1)),
      ∃ b : X _⦋1⦌, IsCoCartesianEdge p b ∧ p.app _ b = (S.σ 0 s, (nerve.edgeMk g).edge) ∧
        X.δ 1 b = w ∧ X.δ 0 b = (ι₁ ≫ atIdentity Γ).app _ y ∧ ∀ hs, R.app _ b =
          commutativeModules.value ((commutativeModules q).σ 0 (Ψ.app _ y)) (retractionSquare g hg)
            hs := by
  have := quasicategory_tensor_NFin S
  have hw : (y, nerveEquiv.symm secondPosition.{u}) ∈
      (matchedPairs (p ≫ snd _ _) semiInertArrows.source).obj (op ⦋0⦌) :=
    (congrArg Prod.snd hy).trans (ComposableArrows.ext₀ rfl)
  refine ⟨(ι₁ ≫ Γ).app _ ⟨(y, nerveEquiv.symm secondPosition), hw⟩, fun g hg => ?_⟩
  have hσ : p.app _ (X.σ 0 y) = (S.σ 0 s, NFin.{u}.σ 0 (NFin.pt 1)) :=
    (σ_naturality_apply p 0 y).trans (congrArg ((S ⊗ NFin.{u}).σ 0) hy)
  have hx : (X.σ 0 y, retractionSquare g hg) ∈
      (matchedPairs (p ≫ snd _ _) semiInertArrows.source).obj (op ⦋1⦌) :=
    (congrArg Prod.snd hσ).trans (source_retractionSquare g hg).symm
  refine ⟨(ι₁ ≫ Γ).app _ ⟨(X.σ 0 y, retractionSquare g hg), hx⟩,
    isCoCartesianEdge_app_end hp Γ _ ?_ h.isCoCartesianEdge, ?_, ?_, ?_, ?_⟩
  · rw [h.start]
    exact isCoCartesianEdge_σ hp y
  · refine (congrArg (fun φ => φ.app (op ⦋1⦌) ⟨(X.σ 0 y, retractionSquare g hg), hx⟩)
      ((Category.assoc ι₁ Γ p).trans ((congrArg (ι₁ ≫ ·) h.push_comp).trans
        (ι₁_along _ _ _)))).trans (congrArg₂ Prod.mk (congrArg Prod.fst hσ) ?_)
    exact (congrArg (fun φ => φ.app (op ⦋1⦌) (retractionSquare g hg)) ι₁_arrowPath).trans
      (target_retractionSquare g hg)
  · exact (δ_naturality_apply (ι₁ ≫ Γ) 1 _).symm.trans (congrArg ((ι₁ ≫ Γ).app _)
      (Subtype.ext (congrArg₂ Prod.mk (δ_comp_σ_succ_apply 0 y) (δ_one_retractionSquare g hg))))
  · refine (δ_naturality_apply (ι₁ ≫ Γ) 0 _).symm.trans ((congrArg ((ι₁ ≫ Γ).app _)
      (Subtype.ext (congrArg₂ Prod.mk (δ_comp_σ_self_apply 0 y) ?_))).trans
        (congrArg (fun φ => φ.app _ y) (ι₁_comp_assoc (identityPairs _) Γ)).symm)
    exact (δ_zero_retractionSquare g hg).trans (congrArg (semiInertArrows.diagonal.app _)
      (congrArg Prod.snd hy).symm)
  · rw [← σ_naturality_apply]
    exact fun hs => (h.value_eq _ _ _ hs hx).symm

end RefinedNotions
