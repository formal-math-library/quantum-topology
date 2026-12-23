import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.PathArrow

/-!
# The arrow of a path, in any universe

In every simplicial space the arrow along a path of objects is invertible, with the arrow along the
same path, read backwards, as inverse on both sides.  Along a constant path it is the identity.

## Main definitions

* `StandardForms.AnySize.pathMap P`: a point of a path space as a map from the interval.
* `StandardForms.AnySize.pathHoArrow S γ`: the arrow along the path `γ`.

## Main results

* `StandardForms.AnySize.pathHoArrow_isIso`
* `StandardForms.AnySize.pathHoArrow_const`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace StandardForms.AnySize

/-- A point of a path space as a map from the interval. -/
def pathMap {Z : SSet.{w}} (P : (pathSpace Z) _⦋0⦌) : Δ[1] ⟶ Z :=
  lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm P)

/-- The invertible arrow along a path of objects. -/
def pathHoArrow (S : SimplicialObject SSet.{w}) (γ : Δ[1] ⟶ S _⦋0⦌) : HoArrow S :=
  have h : ∀ f : (Δ[0] : SSet.{w}) ⟶ S _⦋0⦌, f = SSet.const (SSet.yonedaEquiv f) := fun f =>
    (SSet.yonedaEquiv.symm_apply_apply f).symm.trans (SSet.yonedaEquiv_symm_zero _)
  ⟨SSet.yonedaEquiv (intervalVertex 0 ≫ γ), SSet.yonedaEquiv (intervalVertex 1 ≫ γ),
    SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint S
      ((S.σ 0).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 0 ≫ γ)))
      (SSet.const (SSet.yonedaEquiv (intervalVertex 0 ≫ γ))) γ
      ((SSet.comp_const _ _).trans (congrArg SSet.const (mapSpace.edgeSource_σ S _).symm))
      (SSet.comp_const _ _)
      ((h _).trans
        (congrArg SSet.const (mapSpace.edgeTarget_σ S _).symm))
      (h _)))⟩

/-- The map of the interval given by a point of a path space has the ends of the path. -/
theorem intervalVertex_pathMap {Z : SSet.{w}} (P : (pathSpace Z) _⦋0⦌) (i : Fin 2) :
    SSet.yonedaEquiv (intervalVertex i ≫ pathMap P) = (pathSpace.ev Z i).app _ P := by
  have h : intervalVertex i ≫ pathMap P = SSet.yonedaEquiv.symm P ≫ pathSpace.ev Z i := by
    rw [pathSpace.comp_ev, pathMap, pathSpace.incl, ← Category.assoc]
    congr 1
    ext : 1
    · rw [Category.assoc, lift_fst, Category.comp_id, lift_fst]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The ends of the image of a path. -/
theorem yonedaEquiv_pathMap_comp {Z Z' : SSet.{w}} (P : (pathSpace Z) _⦋0⦌) (i : Fin 2)
    (φ : Z ⟶ Z') :
    SSet.yonedaEquiv (intervalVertex i ≫ pathMap P ≫ φ) =
      φ.app _ ((pathSpace.ev Z i).app _ P) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp, intervalVertex_pathMap]

/-- The arrow of a path is invertible. -/
theorem pathHoArrow_isIso (S : SimplicialObject SSet.{w}) (γ : Δ[1] ⟶ S _⦋0⦌) :
    (pathHoArrow S γ).IsIso := by
  let x := SSet.yonedaEquiv (intervalVertex 0 ≫ γ)
  let y := SSet.yonedaEquiv (intervalVertex 1 ≫ γ)
  have hc : ∀ f : (Δ[0] : SSet.{w}) ⟶ S _⦋0⦌, f = SSet.const (SSet.yonedaEquiv f) := fun f =>
    (SSet.yonedaEquiv.symm_apply_apply f).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have h₀ : intervalVertex 0 ≫ γ = SSet.const x := hc _
  have h₁ : intervalVertex 1 ≫ γ = SSet.const y := hc _
  let σx := (S.σ 0).app (op ⦋0⦌) x
  let τ := (S.σ 0).app (op ⦋0⦌) σx
  have hτ : ∀ j : Fin 3, triangleVertex S τ j = x := fun j => by
    have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.σ (0 : Fin 2) ≫
        SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    simp only [triangleVertex, τ, σx, SimplicialObject.σ, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, ← op_comp, h, op_id, S.map_id]
    rfl
  have k₀ : ∀ j, intervalVertex 0 ≫ (SSet.const x : Δ[1] ⟶ S _⦋0⦌) =
      SSet.const (triangleVertex S τ j) := fun j => by rw [SSet.comp_const, hτ]
  have k₁ : intervalVertex 1 ≫ (SSet.const x : Δ[1] ⟶ S _⦋0⦌) = SSet.const x :=
    SSet.comp_const _ _
  have g₀ : ∀ j, intervalVertex 0 ≫ γ = SSet.const (triangleVertex S τ j) := fun j => by
    rw [h₀, hτ]
  have s : edgeSource S σx = x := mapSpace.edgeSource_σ S x
  have t : edgeTarget S σx = x := mapSpace.edgeTarget_σ S x
  let g : SSet.π₀ (mapSpace S y x) := SSet.π₀.mk (SSet.yonedaEquiv
    (mapSpace.pathPoint S σx γ (SSet.const x) (h₀.trans (congrArg SSet.const s.symm)) h₁
      ((SSet.comp_const _ _).trans (congrArg SSet.const t.symm)) k₁))
  refine ⟨⟨⟨y, x, g⟩, x, y, x, _, g, _,
    ⟨SSet.yonedaEquiv (compSpace.pathPoint S τ (SSet.const x) γ (SSet.const x)
      (k₀ 0) k₁ (g₀ 1) h₁ (k₀ 2) k₁), ?_, ?_, ?_⟩, rfl, rfl, rfl⟩,
    ⟨y, x, g⟩, y, x, y, g, _, _,
    ⟨SSet.yonedaEquiv (compSpace.pathPoint S τ γ (SSet.const x) γ
      (g₀ 0) h₁ (k₀ 1) k₁ (g₀ 2) h₁), ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_first S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 2) _ _ _ _ _ _ _ _))))
  · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_second S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 0) _ _ _ _ _ _ _ _))))
  · refine congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_composite S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 1) _ _ _ _ _ _
          ((SSet.comp_const _ _).trans (congrArg SSet.const s.symm))
          ((SSet.comp_const _ _).trans (congrArg SSet.const t.symm))))).trans ?_))
    exact mapSpace.yonedaEquiv_pathPoint_const S _ s t
  · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_first S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 2) _ _ _ _ _ _ _ _))))
  · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_second S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 0) _ _ _ _ _ _ _ _))))
  · refine (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_composite S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 1) _ _ _ _ _ _
          (h₀.trans (congrArg SSet.const s.symm)) (h₀.trans (congrArg SSet.const t.symm))))))).trans
      ?_
    exact SSet.π₀.sound (edgeOfEndpoints (mapSpace.pathEdge S γ h₁)
      (mapSpace.vertex_zero_comp_pathEdge S γ h₀ h₁) (mapSpace.vertex_one_comp_pathEdge S γ h₁))

/-- The arrow along a constant path is the identity. -/
theorem pathHoArrow_const (S : SimplicialObject SSet.{w}) (z : (S _⦋0⦌) _⦋0⦌) :
    pathHoArrow S (SSet.const z) = HoArrow.id z := by
  have h : ∀ i, SSet.yonedaEquiv (intervalVertex i ≫ (SSet.const z : Δ[1] ⟶ S _⦋0⦌)) = z :=
    fun i => (congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans (SSet.yonedaEquiv_const _)
  have key : ∀ (a b : (S _⦋0⦌) _⦋0⦌) (ha : a = z) (hb : b = z) h₁ h₂ h₃ h₄,
      (⟨a, b, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint S (x := a) (y := b)
        ((S.σ 0).app (op ⦋0⦌) a) (SSet.const a) (SSet.const z) h₁ h₂ h₃ h₄))⟩ : HoArrow S) =
        HoArrow.id z := by
    rintro a b rfl rfl h₁ h₂ h₃ h₄
    rw [mapSpace.yonedaEquiv_pathPoint_const S _ (mapSpace.edgeSource_σ S b)
      (mapSpace.edgeTarget_σ S b), ← mapSpace.idPoint_eq_point]
    rfl
  exact key _ _ (h 0) (h 1) _ _ _ _

/-- The arrow along the image of a constant path is the identity. -/
theorem pathHoArrow_const_comp (S : SimplicialObject SSet.{w}) {Z : SSet.{w}} (z : Z _⦋0⦌)
    (f : Z ⟶ S _⦋0⦌) :
    pathHoArrow S ((SSet.const z : Δ[1] ⟶ Z) ≫ f) = HoArrow.id (f.app _ z) :=
  (congrArg (pathHoArrow S) (SSet.const_comp z f)).trans (pathHoArrow_const S _)

end StandardForms.AnySize
