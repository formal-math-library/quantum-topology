import Canon.Other.Proofs.HigherCategory.SegalSpace.ImageEdge

/-!
# The classes of the sides of a triangle and of degenerate edges

In the homotopy category of a Segal space the image of the long side of a triangle is the composite
of the images of the short ones, and that of a degenerate edge is an identity.

## Main results

* `Canon.SimplicialSpace.HomotopyCategory.imageEdge_triangle`,
  `Canon.SimplicialSpace.HomotopyCategory.imageEdge_degenerate`.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.SimplicialSpace

/-- The point given by a simplex over its own vertices restricts to that given by its face. -/
theorem vertexFibre.reindex_ofSimplex {X : SimplicialSpace} {a b : SimplexCategory}
    {x : Fin (b.len + 1) → (X _⦋0⦌) _⦋0⦌} {x' : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌} (θ : a ⟶ b)
    (h : ∀ i, x' i = x (θ.toOrderHom i)) (σ : (X.obj (op b)) _⦋0⦌)
    (hσ : ∀ i, x i = (X.map (SimplexCategory.const ⦋0⦌ b i).op).app _ σ)
    (hθ : ∀ i, x' i = (X.map (SimplexCategory.const ⦋0⦌ a i).op).app _ ((X.map θ.op).app _ σ)) :
    (vertexFibre.reindex θ h).app _ (vertexFibre.ofSimplex σ hσ) =
      vertexFibre.ofSimplex ((X.map θ.op).app _ σ) hθ :=
  VertexFibreSimplex.ext rfl (funext fun i ↦ by
    show CartesianMonoidalCategory.fst _ _ ≫ SSet.const (x (θ.toOrderHom i)) = _
    rw [← h i]
    rfl)

namespace HomotopyCategory

variable {X Y : SimplicialSpace} {hY : Y.IsSegalSpace}

/-- The image of the long side of a triangle is the composite of those of the short sides. -/
theorem imageEdge_triangle (F : X ⟶ Y) (τ : (X _⦋2⦌) _⦋0⦌) (h h₀ h₁) :
    imageEdge hY F ((X.map (SimplexCategory.δ (2 : Fin 3)).op).app _ τ) ≫ eqToHom h ≫
        imageEdge hY F ((X.map (SimplexCategory.δ (0 : Fin 3)).op).app _ τ) =
      eqToHom h₀ ≫ imageEdge hY F ((X.map (SimplexCategory.δ (1 : Fin 3)).op).app _ τ) ≫
        eqToHom h₁ := by
  have key : ∀ (T : (Y _⦋2⦌) _⦋0⦌) (x₂ x₀ x₁ : (Y _⦋1⦌) _⦋0⦌),
      x₂ = (Y.map (SimplexCategory.δ (2 : Fin 3)).op).app _ T →
      x₀ = (Y.map (SimplexCategory.δ (0 : Fin 3)).op).app _ T →
      x₁ = (Y.map (SimplexCategory.δ (1 : Fin 3)).op).app _ T →
      ∀ (a b b' c a' c' : (Y _⦋0⦌) _⦋0⦌)
        (k₂ : ∀ i, ![a, b] i = (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) x₂)
        (k₀ : ∀ i, ![b', c] i = (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) x₀)
        (k₁ : ∀ i, ![a', c'] i = (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) x₁)
        (hb : (⟨b⟩ : HomotopyCategory Y hY) = ⟨b'⟩) (ha : (⟨a⟩ : HomotopyCategory Y hY) = ⟨a'⟩)
        (hc : (⟨c'⟩ : HomotopyCategory Y hY) = ⟨c⟩),
        CategoryStruct.comp (X := (⟨a⟩ : HomotopyCategory Y hY)) (Y := ⟨b⟩)
            (SSet.π₀.mk (vertexFibre.ofSimplex (b := ⦋1⦌) x₂ k₂))
            (CategoryStruct.comp (eqToHom hb) (Z := ⟨c⟩)
              (SSet.π₀.mk (vertexFibre.ofSimplex (b := ⦋1⦌) x₀ k₀))) =
          CategoryStruct.comp (eqToHom ha) (CategoryStruct.comp (Y := ⟨c'⟩)
            (SSet.π₀.mk (vertexFibre.ofSimplex (b := ⦋1⦌) x₁ k₁)) (eqToHom hc)) := by
    rintro T _ _ _ rfl rfl rfl a b b' c a' c' k₂ k₀ k₁ hb ha hc
    obtain rfl : b = b' := congrArg HomotopyCategory.pt hb
    obtain rfl : a = a' := congrArg HomotopyCategory.pt ha
    obtain rfl : c' = c := congrArg HomotopyCategory.pt hc
    have hv : ∀ i, ![a, b, c'] i =
        (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app (op ⦋0⦌) T := fun i ↦ by
      fin_cases i
      · exact (k₂ 0).trans (vertexFibre.const_map_apply _ _ _ _)
      · exact (k₂ 1).trans (vertexFibre.const_map_apply _ _ _ _)
      · exact (k₀ 1).trans (vertexFibre.const_map_apply _ _ _ _)
    have h := HomClass.comp_triangle hY (x := a) (y := b) (z := c')
      (SSet.π₀.mk (vertexFibre.ofSimplex (b := ⦋2⦌) T hv)) (𝟙 ⦋2⦌) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg₂ (HomClass.comp hY)
        (congrArg SSet.π₀.mk (vertexFibre.reindex_ofSimplex _ _ T hv k₂)).symm
        (congrArg SSet.π₀.mk (vertexFibre.reindex_ofSimplex _ _ T hv k₀)).symm
    · exact congrArg SSet.π₀.mk (vertexFibre.reindex_ofSimplex _ _ T hv k₁)
  exact key ((F.app (op ⦋2⦌)).app _ τ) _ _ _
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality _) _) τ)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality _) _) τ)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality _) _) τ)
    _ _ _ _ _ _ _ _ _ h h₀ h₁

/-- The image of a degenerate edge is the identity of the image of its object. -/
theorem imageEdge_degenerate (F : X ⟶ Y) (w : (X _⦋0⦌) _⦋0⦌) :
    ∃ h, imageEdge hY F ((X.map (SimplexCategory.σ (0 : Fin 1)).op).app _ w) = eqToHom h := by
  have key : ∀ (W : (Y _⦋0⦌) _⦋0⦌) (x : (Y _⦋1⦌) _⦋0⦌),
      x = (Y.map (SimplexCategory.σ (0 : Fin 1)).op).app _ W → ∀ (a b : (Y _⦋0⦌) _⦋0⦌)
        (k : ∀ i, ![a, b] i = (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) x),
        a = W → b = W → ∃ h, (show (⟨a⟩ : HomotopyCategory Y hY) ⟶ ⟨b⟩ from
          SSet.π₀.mk (vertexFibre.ofSimplex (b := ⦋1⦌) x k)) = eqToHom h := by
    rintro W _ rfl a b k ha hb
    obtain rfl := ha
    obtain rfl := hb
    exact ⟨rfl, (congrArg SSet.π₀.mk
      (vertexFibre.reindex_ofSimplex (SimplexCategory.σ (0 : Fin 1)) _ _ _ k)).symm⟩
  have hF : ∀ i, (F.app (op ⦋0⦌)).app (op ⦋0⦌) ((X.vertexMap ⦋1⦌ i).app _
      ((X.map (SimplexCategory.σ (0 : Fin 1)).op).app _ w)) = (F.app (op ⦋0⦌)).app _ w := fun i ↦ by
    refine congrArg ((F.app (op ⦋0⦌)).app (op ⦋0⦌))
      ((vertexFibre.const_map_apply (SimplexCategory.σ (0 : Fin 1)) _ (op ⦋0⦌) w).trans ?_)
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ _) (𝟙 _), op_id, X.map_id]
    rfl
  exact key ((F.app (op ⦋0⦌)).app _ w) _
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality _) _) w) _ _ _ (hF 0) (hF 1)

end HomotopyCategory

end Canon.SimplicialSpace
