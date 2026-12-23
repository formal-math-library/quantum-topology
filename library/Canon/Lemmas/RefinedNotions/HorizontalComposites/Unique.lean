import Canon.HigherCat.Adjoints
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalSpace
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.Suspension

/-!
# Horizontal composites are unique if the objects form a set

In a bisimplicial space `Y` a 2-morphism `γ` is a horizontal composite of `α` and `β` when the three
are faces of one arrow of the homotopy category of `Y_{2,•}`. Such an arrow also glues the paths on
which `α` and `β` move the object between them, and another gluing can give another composite. If
any two objects are joined by at most one path up to homotopy, there is only one gluing, and the
composite is unique.

## Main results

* `RefinedNotions.HorizontalComposites.exists_isHomotopyPullback_mapSpace`: in a Segal space `Y` the
  arrows between two triangles are the pairs of 2-morphisms with a gluing of their middle paths.
* `RefinedNotions.HorizontalComposites.eq_of_isHorizontalComposite`: uniqueness of composites.
* `RefinedNotions.HorizontalComposites.eq_of_isHorizontalComposite_of_discrete`: the case in which the
  objects form a set.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace RefinedNotions.HorizontalComposites

/-- The product of two homotopy pullback squares of Kan complexes is one. -/
theorem isHomotopyPullback_tensorHom {X X₁ X₂ X₀ Y Y₁ Y₂ Y₀ : SSet.{u}}
    {pX : X ⟶ X₁} {qX : X ⟶ X₂} {iX : X₁ ⟶ X₀} {jX : X₂ ⟶ X₀}
    {pY : Y ⟶ Y₁} {qY : Y ⟶ Y₂} {iY : Y₁ ⟶ Y₀} {jY : Y₂ ⟶ Y₀}
    (sX : IsHomotopyPullback pX qX iX jX) (sY : IsHomotopyPullback pY qY iY jY)
    [SSet.KanComplex X] [SSet.KanComplex X₁] [SSet.KanComplex X₂] [SSet.KanComplex X₀]
    [SSet.KanComplex Y] [SSet.KanComplex Y₁] [SSet.KanComplex Y₂] [SSet.KanComplex Y₀] :
    IsHomotopyPullback (pX ⊗ₘ pY) (qX ⊗ₘ qY) (iX ⊗ₘ iY) (jX ⊗ₘ jY) := by
  have hT := SSet.stdSimplex.isTerminalObj₀.{u}
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have h := IsHomotopyPullback.hoPullback_map sX sY
    (isHomotopyPullback_id_left (𝟙 (Δ[0] : SSet.{u})))
    (f := hT.from X) (f₁ := hT.from X₁) (f₂ := hT.from X₂) (f₀ := hT.from X₀)
    (g := hT.from Y) (g₁ := hT.from Y₁) (g₂ := hT.from Y₂) (g₀ := hT.from Y₀)
    (hT.hom_ext _ _) (hT.hom_ext _ _) (hT.hom_ext _ _) (hT.hom_ext _ _)
    (hT.hom_ext _ _) (hT.hom_ext _ _) (hT.hom_ext _ _) (hT.hom_ext _ _)
  exact h.of_isIso (hoPullbackIsoTensor hT _ _).hom (hoPullbackIsoTensor hT _ _).hom
    (hoPullbackIsoTensor hT _ _).hom (hoPullbackIsoTensor hT _ _).hom
    (hoPullback_map_comp_hoPullbackIsoTensor_hom hT hT _ _ _ _ _)
    (hoPullback_map_comp_hoPullbackIsoTensor_hom hT hT _ _ _ _ _)
    (hoPullback_map_comp_hoPullbackIsoTensor_hom hT hT _ _ _ _ _)
    (hoPullback_map_comp_hoPullbackIsoTensor_hom hT hT _ _ _ _ _)

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The middle vertex of a triangle is the first vertex of its last edge and the last vertex of its
first edge. -/
theorem δ_one_δ_zero (n : SimplexCategoryᵒᵖ) (s : ((Y _⦋2⦌).obj n) _⦋0⦌) :
    ((Y.δ (1 : Fin 2)).app n).app (op ⦋0⦌) (((Y.δ (0 : Fin 3)).app n).app (op ⦋0⦌) s) =
      ((Y.δ (0 : Fin 2)).app n).app (op ⦋0⦌) (((Y.δ (2 : Fin 3)).app n).app (op ⦋0⦌) s) := by
  have h : Y.δ (2 : Fin 3) ≫ Y.δ (0 : Fin 2) = Y.δ (0 : Fin 3) ≫ Y.δ (1 : Fin 2) :=
    Y.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _)
  exact (congrArg (fun φ : Y _⦋2⦌ ⟶ Y _⦋0⦌ => (φ.app n).app (op ⦋0⦌) s) h).symm

/-- **Arrows between triangles.** If the first direction of `Y` satisfies the Segal condition, the
space of arrows of `Y_{2,•}` from a triangle `s` to a triangle `t` is the homotopy fibre product of
the spaces of 2-morphisms between their first and between their last edges, over the space of paths
between their middle vertices. -/
theorem exists_isHomotopyPullback_mapSpace
    (hY : ∀ b : ℕ, IsSegalSpace (Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋b⦌)))
    (s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌) :
    ∃ j : mapSpace (Y _⦋1⦌) (((Y.δ (0 : Fin 3)).app (op ⦋0⦌)).app (op ⦋0⦌) s)
          (((Y.δ (0 : Fin 3)).app (op ⦋0⦌)).app (op ⦋0⦌) t) ⟶
        mapSpace (Y _⦋0⦌)
          (((Y.δ (0 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌)
            (((Y.δ (2 : Fin 3)).app (op ⦋0⦌)).app (op ⦋0⦌) s))
          (((Y.δ (0 : Fin 2)).app (op ⦋0⦌)).app (op ⦋0⦌)
            (((Y.δ (2 : Fin 3)).app (op ⦋0⦌)).app (op ⦋0⦌) t)),
      IsHomotopyPullback (mapSpace.map (Y.δ (2 : Fin 3)) s t) (mapSpace.map (Y.δ (0 : Fin 3)) s t)
        (mapSpace.map (Y.δ (0 : Fin 2)) _ _) j := by
  have kan (a b : ℕ) : SSet.KanComplex ((Y _⦋a⦌) _⦋b⦌) := (hY b).1 a
  have sq (b : ℕ) : IsHomotopyPullback ((Y.δ (2 : Fin 3)).app (op ⦋b⦌))
      ((Y.δ (0 : Fin 3)).app (op ⦋b⦌)) ((Y.δ (0 : Fin 2)).app (op ⦋b⦌))
      ((Y.δ (1 : Fin 2)).app (op ⦋b⦌)) :=
    FurtherTheory.FusionLoops.HigherCat.IsSegalSpace.isHomotopyPullback_δ (hY b)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kan 0 0; have := kan 0 1; have := kan 1 0; have := kan 1 1; have := kan 2 0
  have := kan 2 1
  have k2 (a : ℕ) : SSet.KanComplex ((Y _⦋a⦌) _⦋0⦌ ⊗ (Y _⦋a⦌) _⦋0⦌) := by
    have := kan a 0
    exact kanComplex_tensor _ _
  have := k2 0; have := k2 1; have := k2 2
  have hZ := isHomotopyPullback_tensorHom (sq 0) (sq 0)
  refine ⟨hoPullback.map ((Y.δ (1 : Fin 2)).app (op ⦋1⦌)) (𝟙 Δ[0])
      ((Y.δ (1 : Fin 2)).app (op ⦋0⦌) ⊗ₘ (Y.δ (1 : Fin 2)).app (op ⦋0⦌)) ?_ ?_,
    IsHomotopyPullback.hoPullback_map (sq 1) (isHomotopyPullback_id_left (𝟙 (Δ[0] : SSet.{u}))) hZ
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · ext : 1 <;> simp [← NatTrans.naturality]
  · ext : 1 <;> simp [SSet.const_comp, δ_one_δ_zero]
  · ext : 1 <;> simp [← NatTrans.naturality]
  · ext : 1 <;> simp [← NatTrans.naturality]
  · ext : 1 <;> simp [← NatTrans.naturality]
  · ext : 1 <;> simp [← NatTrans.naturality]
  · ext : 1 <;> simp [SSet.const_comp]
  · ext : 1 <;> simp [SSet.const_comp]
  · ext : 1 <;> simp [SSet.const_comp]
  · ext : 1 <;> simp [SSet.const_comp, δ_one_δ_zero]

/-- If two arrows with the same ends have the same image, the images of their classes agree. -/
theorem mapπ₀_eq_of_map_eq {X X' : SimplicialObject SSet.{u}} {φ : X ⟶ X'} {x y : (X _⦋0⦌) _⦋0⦌}
    {u v : SSet.π₀ (mapSpace X x y)}
    (h : HoArrow.map φ ⟨x, y, u⟩ = HoArrow.map φ ⟨x, y, v⟩) :
    SSet.mapπ₀ (mapSpace.map φ x y) u = SSet.mapπ₀ (mapSpace.map φ x y) v := by
  unfold HoArrow.map at h
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2

/-- **Horizontal composites are unique** if the first direction of `Y` satisfies the Segal condition
and any two objects of `Y` are joined by at most one path up to homotopy: the space of paths between
them is empty or contractible. -/
theorem eq_of_isHorizontalComposite
    (hY : ∀ b : ℕ, IsSegalSpace (Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋b⦌)))
    (h₀ : ∀ y y' : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌, Nonempty ((mapSpace (Y _⦋0⦌) y y') _⦋0⦌) →
      IsWeakEquivalence (toUnit (mapSpace (Y _⦋0⦌) y y')))
    {s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {α β γ γ' : HoArrow (Y _⦋1⦌)}
    (h : AdmitsAdjoints.IsHorizontalComposite Y s t α β γ)
    (h' : AdmitsAdjoints.IsHorizontalComposite Y s t α β γ') : γ = γ' := by
  obtain ⟨⟨s, t, w⟩, rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨⟨s', t', w'⟩, hs, ht, hα, hβ, rfl⟩ := h'
  obtain rfl : s' = s := hs
  obtain rfl : t' = t := ht
  have hα' := mapπ₀_eq_of_map_eq hα
  have hβ' := mapπ₀_eq_of_map_eq hβ
  obtain ⟨x, rfl⟩ := w.mk_surjective
  obtain ⟨x', rfl⟩ := w'.mk_surjective
  obtain ⟨j, hj⟩ := exists_isHomotopyPullback_mapSpace hY s' t'
  have kan (a b : ℕ) : SSet.KanComplex ((Y _⦋a⦌) _⦋b⦌) := (hY b).1 a
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have km (a : ℕ) (y y' : ((Y _⦋a⦌) _⦋0⦌) _⦋0⦌) : SSet.KanComplex (mapSpace (Y _⦋a⦌) y y') := by
    have := kan a 0
    have := kan a 1
    have := kanComplex_tensor ((Y _⦋a⦌) _⦋0⦌) ((Y _⦋a⦌) _⦋0⦌)
    exact kanComplex_hoPullback _ _
  have := km 1; have := km 0
  have hw := (isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit
    (h₀ _ _ ⟨(mapSpace.map (Y.δ (0 : Fin 2)) _ _).app (op ⦋0⦌)
      ((mapSpace.map (Y.δ (2 : Fin 3)) s' t').app (op ⦋0⦌) x)⟩) hj).bijective_mapπ₀.1
    (a₁ := SSet.π₀.mk x) (a₂ := SSet.π₀.mk x') (π₀_mk_prod_eq hα'.symm hβ'.symm)
  rw [hw]

/-- If the objects form a set `D`, the space of paths between two of them is empty or
contractible. -/
theorem isWeakEquivalence_toUnit_mapSpace {X : SimplicialObject SSet.{u}} {D : Type u}
    (e : X ≅ (Functor.const SimplexCategoryᵒᵖ).obj (discrete.obj D)) (x y : (X _⦋0⦌) _⦋0⦌)
    (h : Nonempty ((mapSpace X x y) _⦋0⦌)) : IsWeakEquivalence (toUnit (mapSpace X x y)) := by
  obtain ⟨v⟩ := h
  have h₀ : HasConstantPaths (X _⦋0⦌) := .of_mono (e.hom.app (op ⦋0⦌)) (hasConstantPaths_discrete D)
  have hi : IsIso (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := by
    have : IsIso (((Functor.const SimplexCategoryᵒᵖ).obj (discrete.obj D)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := inferInstanceAs (IsIso (𝟙 (discrete.obj D)))
    rw [(IsIso.eq_comp_inv _).2 (e.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)]
    infer_instance
  have hf : Mono (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) :=
    ⟨fun a b h => by simpa [cancel_mono] using congrArg (· ≫ fst _ _) h⟩
  have hu {K : SSet.{u}} (a b : K ⟶ mapSpace X x y) : a = b := by
    refine (cancel_mono (pullbackIsoHoPullback (h₀.tensor h₀) _ _).inv).1
      (Limits.pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [← cancel_mono (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))]
    simp only [Category.assoc, Limits.pullback.condition]
    simp only [← Category.assoc]
    exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : IsIso (toUnit (mapSpace X x y)) := ⟨SSet.const v, hu _ _, toUnit_unique _ _⟩
  exact isWeakEquivalence_of_isIso _

/-- **Horizontal composites are unique if the objects form a set** `D`, as in a double nerve, and
the first direction of `Y` satisfies the Segal condition. -/
theorem eq_of_isHorizontalComposite_of_discrete
    (hY : ∀ b : ℕ, IsSegalSpace (Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋b⦌)))
    {D : Type u} (e : Y _⦋0⦌ ≅ (Functor.const SimplexCategoryᵒᵖ).obj (discrete.obj D))
    {s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {α β γ γ' : HoArrow (Y _⦋1⦌)}
    (h : AdmitsAdjoints.IsHorizontalComposite Y s t α β γ)
    (h' : AdmitsAdjoints.IsHorizontalComposite Y s t α β γ') : γ = γ' :=
  eq_of_isHorizontalComposite hY (isWeakEquivalence_toUnit_mapSpace e) h h'

end RefinedNotions.HorizontalComposites
