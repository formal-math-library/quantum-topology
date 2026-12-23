/-
3-simplices of the simplicial set of locally presentable linear categories.
-/
import Canon.Lemmas.InfinityCat.CoherentTriangleFaces
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.PrOperad.CellMap.Cells

/-!
# 3-simplices of the simplicial set of locally presentable linear categories

Four 2-simplices of `PrTensor.PrOp k` on the vertices of a tetrahedron carry four natural
isomorphisms.  They are the faces of a 3-simplex exactly when the two composites of these
isomorphisms agree.

* `PrTensor.PrOp.exists_three_simplex_iff`.
-/

universe w

open CategoryTheory Simplicial Opposite FactorizationHomology.Bridge

namespace PrTensor.PrOp

open PrOp.Fam

variable {k : Type w} [CommRing k] {X₀ X₁ X₂ X₃ : PrOp.Fam.{w} k}

/-- A 2-simplex with the edges of `f`, `g` and `h` is the 2-simplex of an isomorphism. -/
theorem exists_eq_triangle {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂} {h : X₀ ⟶ X₂} {S : (PrOp.{w} k) _⦋2⦌}
    (h₂ : (PrOp.{w} k).δ 2 S = edge f) (h₀ : (PrOp.{w} k).δ 0 S = edge g)
    (h₁ : (PrOp.{w} k).δ 1 S = edge h) : ∃ a : h ⟶ f ≫ g, S = triangle f g a := by
  obtain ⟨e, he, rfl⟩ := CoherentNerve.exists_eq_triangle f g S h₂ h₀
  have h1' := (Equiv.symm_apply_eq _).1
    (edge_injective ((CoherentNerve.δ_one_triangle f g e he).symm.trans h₁))
  have hA : (e : ComposableArrows (X₀ ⟶ X₂) 1).obj 0 = h :=
    congrArg (fun s : ComposableArrows (X₀ ⟶ X₂) 0 => s.obj 0) (h1'.trans (homEquiv'_eq h))
  have hB : (e : ComposableArrows (X₀ ⟶ X₂) 1).obj 1 = f ≫ g :=
    congrArg (fun s : ComposableArrows (X₀ ⟶ X₂) 0 => s.obj 0) (he.trans (homEquiv'_eq (f ≫ g)))
  obtain ⟨A, B, a, rfl⟩ := ComposableArrows.mk₁_surjective (C := X₀ ⟶ X₂) e
  obtain rfl : A = h := hA
  obtain rfl : B = f ≫ g := hB
  exact ⟨a, rfl⟩

/-- The triangle of a face of a 3-simplex, read in the 3-simplex. -/
theorem tri_face {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂} {h : X₀ ⟶ X₂} {a : h ⟶ f ≫ g}
    (σ : (PrOp.{w} k) _⦋3⦌) (l : Fin 4) (hσ : (PrOp.{w} k).δ l σ = triangle f g a) :
    (⟨X₀, X₁, X₂, f, g, h, a⟩ : Tri k) =
      (OrderData.ofFunctor (show EnrichedFunctor SSet.{w + 1}
        (SimplicialThickening (ULift.{w + 1} (Fin 4))) (PrOp.Fam.{w} k) from σ)).tri
          (i := ⟨(SimplexCategory.δ l).toOrderHom 0⟩) (j := ⟨(SimplexCategory.δ l).toOrderHom 1⟩)
          (l := ⟨(SimplexCategory.δ l).toOrderHom 2⟩)
          ((SimplexCategory.δ l).toOrderHom.monotone (by decide : (0 : Fin 3) ≤ 1))
          ((SimplexCategory.δ l).toOrderHom.monotone (by decide : (1 : Fin 3) ≤ 2)) := by
  refine (OrderData.tri_ofFunctor_triangle f g a).symm.trans ?_
  rw [← hσ]
  exact congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 3)) =>
      D.tri (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩) (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2))
    (OrderData.ofFunctor_comp (k := k) _ (SimplexCategory.δ l).toOrderHom.uliftMap)

variable {f₀₁ : X₀ ⟶ X₁} {f₁₂ : X₁ ⟶ X₂} {f₂₃ : X₂ ⟶ X₃} {f₀₂ : X₀ ⟶ X₂} {f₁₃ : X₁ ⟶ X₃}
  {f₀₃ : X₀ ⟶ X₃}

/-- The isomorphisms of the faces of a 3-simplex satisfy the equation of four vertices. -/
theorem app_comp_map_eq_of_three_simplex {a : f₀₂ ⟶ f₀₁ ≫ f₁₂} {b : f₁₃ ⟶ f₁₂ ≫ f₂₃}
    {c : f₀₃ ⟶ f₀₂ ≫ f₂₃} {d : f₀₃ ⟶ f₀₁ ≫ f₁₃} (σ : (PrOp.{w} k) _⦋3⦌)
    (h₃ : (PrOp.{w} k).δ 3 σ = triangle f₀₁ f₁₂ a) (h₀ : (PrOp.{w} k).δ 0 σ = triangle f₁₂ f₂₃ b)
    (h₁ : (PrOp.{w} k).δ 1 σ = triangle f₀₂ f₂₃ c) (h₂ : (PrOp.{w} k).δ 2 σ = triangle f₀₁ f₁₃ d)
    (x : X₀.total) :
    c.1.hom.app x ≫ (Hom.functor f₂₃).map (a.1.hom.app x) =
      d.1.hom.app x ≫ b.1.hom.app ((Hom.functor f₀₁).obj x) :=
  Tri.cocycle_of_eq _ (tri_face σ 3 h₃) (tri_face σ 0 h₀) (tri_face σ 1 h₁) (tri_face σ 2 h₂) x

/-- **The 3-simplices**: the 2-simplices of four isomorphisms are the faces of a 3-simplex exactly
when the composites of the isomorphisms agree. -/
theorem exists_three_simplex_iff (a : f₀₂ ⟶ f₀₁ ≫ f₁₂) (b : f₁₃ ⟶ f₁₂ ≫ f₂₃)
    (c : f₀₃ ⟶ f₀₂ ≫ f₂₃) (d : f₀₃ ⟶ f₀₁ ≫ f₁₃) :
    (∃ σ : (PrOp.{w} k) _⦋3⦌, (PrOp.{w} k).δ 3 σ = triangle f₀₁ f₁₂ a ∧
        (PrOp.{w} k).δ 0 σ = triangle f₁₂ f₂₃ b ∧ (PrOp.{w} k).δ 1 σ = triangle f₀₂ f₂₃ c ∧
          (PrOp.{w} k).δ 2 σ = triangle f₀₁ f₁₃ d) ↔
      ∀ x, c.1.hom.app x ≫ (Hom.functor f₂₃).map (a.1.hom.app x) =
        d.1.hom.app x ≫ b.1.hom.app ((Hom.functor f₀₁).obj x) := by
  refine ⟨fun ⟨σ, h₃, h₀, h₁, h₂⟩ => app_comp_map_eq_of_three_simplex σ h₃ h₀ h₁ h₂, fun H => ?_⟩
  obtain ⟨σ, h₀, h₂, h₃⟩ := SSet.exists_tetrahedron₁ (triangle f₁₂ f₂₃ b) (triangle f₀₁ f₁₃ d)
    (triangle f₀₁ f₁₂ a) (by rw [δ_two_triangle, δ_zero_triangle])
    (by rw [δ_one_triangle, δ_zero_triangle]) (by rw [δ_two_triangle, δ_two_triangle])
  obtain ⟨c', hc'⟩ := exists_eq_triangle (f := f₀₂) (g := f₂₃) (h := f₀₃)
    (S := (PrOp.{w} k).δ 1 σ)
    ((SSet.δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) σ).symm.trans
      ((congrArg _ h₃).trans (δ_one_triangle _ _ _)))
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 3)) (j := 0) le_rfl σ).trans
      ((congrArg _ h₀).trans (δ_zero_triangle _ _ _)))
    ((SSet.δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl σ).symm.trans
      ((congrArg _ h₂).trans (δ_one_triangle _ _ _)))
  refine ⟨σ, h₃, h₀, ?_, h₂⟩
  obtain rfl : c' = c := hom₂_ext (NatTrans.ext (funext fun x => (cancel_mono
    ((Hom.functor f₂₃).map (a.1.hom.app x))).1
      ((app_comp_map_eq_of_three_simplex σ h₃ h₀ hc' h₂ x).trans (H x).symm)))
  exact hc'

end PrTensor.PrOp
