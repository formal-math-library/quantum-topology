/-
Strings of arrows over a string of arrows.
-/
import Canon.Lemmas.StatementNotions.SegalTricategory.StringAxioms
import Canon.Lemmas.StatementNotions.SegalTricategory.StringMaps

/-!
# Strings of arrows over a string of arrows

The strings of arrows with the cells of a tricategory over them form a bicategory. A 1-cell from `S`
to `S'` consists of 2-morphisms from the arrows of `S` to those of `S'`, with the constraints of `S`
over those of `S'`.

* `StatementNotions.SegalTricategory.ArrowString.Coherent`: the cells of the tricategory lie over a
  string.
* `StatementNotions.SegalTricategory.ArrowString.Over`: the 1-cells.
* `StatementNotions.SegalTricategory.ArrowString.Over.Cell`: the 2-cells.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b z z' : B} {u : a ⟶ b} {y : b ⟶ z} {x : a ⟶ z}

/-- The image of a triangle. -/
def pushTri (n : u ≫ y ≅ x) (r : z ⟶ z') {x' : a ⟶ z'} (i : x ≫ r ≅ x') : u ≫ y ≫ r ≅ x' :=
  (α_ u y r).symm ≪≫ whiskerRightIso n r ≪≫ i

theorem pushTri_isPush (n : u ≫ y ≅ x) (r : z ⟶ z') {x' : a ⟶ z'} (i : x ≫ r ≅ x') :
    IsPush r n (pushTri n r i) i (Iso.refl _) := by
  simp [IsPush, pushTri]

end CategoryTheory.Bicategory

namespace StatementNotions.SegalTricategory.ArrowString

/-- A string of arrows is *coherent* if the cells of the tricategory lie over it. -/
structure Coherent {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {n : ℕ} {v : Fin (n + 1) → 𝒯.Obj}
    (S : ArrowString 𝒯.associator 𝒯.leftUnitor 𝒯.rightUnitor v) : Prop where
  pentagonator : S.PentagonatorOver 𝒯.pentagonator
  middleUnit : S.MiddleUnitOver 𝒯.middleUnit
  leftUnit : S.LeftUnitOver 𝒯.leftUnit

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}
  {associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d)}
  {leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b))}
  {rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))}
  {n : ℕ} {v : Fin (n + 1) → Obj}

/-- A string of arrows *over* another one: its arrows have 2-morphisms to those of the other one,
and its constraints lie over those of the other one. -/
structure Over (S S' : ArrowString associator leftUnitor rightUnitor v) where
  /-- The 2-morphisms. -/
  app {i j : Fin (n + 1)} (ij : i ≤ j) : S.arr i j ij ⟶ S'.arr i j ij
  /-- The comparisons of composites lie over each other. -/
  χ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    S.χ ij jk ≫ app (ij.trans jk) ≅ S'.fold ij jk (app ij) (app jk)
  /-- The comparisons of identities lie over each other. -/
  ι (i : Fin (n + 1)) : S.ι i ≫ app (le_refl i) ≅ S'.ι i
  /-- The comparisons with the associator lie over each other. -/
  ω {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
    TriangleComm
      (compTri (S'.assoc ij jk kl (app ij) (app jk) (app kl))
        (compTri (tensorTri (S'.χ ij (jk.trans kl)) (λ_ (app ij)) (χ jk kl)) (χ ij (jk.trans kl))))
      (compTri (tensorTri (S'.χ (ij.trans jk) kl) (χ ij jk) (λ_ (app kl))) (χ (ij.trans jk) kl))
      (S.ω ij jk kl).hom
  /-- The comparisons with the left unitor lie over each other. -/
  γ {i j : Fin (n + 1)} (ij : i ≤ j) :
    TriangleComm (compTri (tensorTri (S'.χ le_rfl ij) (ι i) (λ_ (app ij))) (χ le_rfl ij))
      (leftTri leftUnitor (S'.γ ij) (app ij)) (S.γ ij).hom
  /-- The comparisons with the right unitor lie over each other. -/
  δ {i j : Fin (n + 1)} (ij : i ≤ j) :
    TriangleComm (compTri (tensorTri (S'.χ ij le_rfl) (λ_ (app ij)) (ι j)) (χ ij le_rfl))
      (rightTri rightUnitor (S'.δ ij) (app ij)) (S.δ ij).hom

namespace Over

variable {S S' S'' : ArrowString associator leftUnitor rightUnitor v}

/-- The 2-cells between strings over a string. -/
@[ext]
structure Cell (M N : Over S S') where
  /-- The 3-morphisms. -/
  app {i j : Fin (n + 1)} (ij : i ≤ j) : M.app ij ⟶ N.app ij
  /-- They respect the comparisons of composites. -/
  χ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    S.χ ij jk ◁ app (ij.trans jk) ≫ (N.χ ij jk).hom =
      (M.χ ij jk).hom ≫ (comp (v i) (v j) (v k)).map₂ (app ij ×ₘ app jk) ▷ S'.χ ij jk
  /-- They respect the comparisons of identities. -/
  ι (i : Fin (n + 1)) : S.ι i ◁ app (le_refl i) ≫ (N.ι i).hom = (M.ι i).hom

/-- A string lies over itself. -/
def refl (S : ArrowString associator leftUnitor rightUnitor v) : Over S S where
  app _ := 𝟙 _
  χ _ _ := compositeTri _
  ι _ := ρ_ _
  ω ij jk kl := assoc_triangleComm associator (S.ω ij jk kl)
  γ ij := left_triangleComm leftUnitor (S.γ ij)
  δ ij := right_triangleComm rightUnitor (S.δ ij)

/-- The comparisons of composites lie over the string. -/
theorem χ_triangleComm (M : Over S S') {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    TriangleComm (compTri (M.χ ij jk) (ρ_ (M.app (ij.trans jk))))
      (compTri (tensorTri (S'.χ ij jk) (ρ_ (M.app ij)) (ρ_ (M.app jk))) (compositeTri (S'.χ ij jk)))
      (M.χ ij jk).hom := by
  rw [compTri_compositeTri]
  simp [TriangleComm, compTri]

/-- The comparisons of identities lie over the string. -/
theorem ι_triangleComm (M : Over S S') (i : Fin (n + 1)) :
    TriangleComm (compTri (M.ι i) (ρ_ (M.app (le_refl i)))) (ρ_ (S'.ι i)) (M.ι i).hom := by
  simp [TriangleComm, compTri]

/-- A string over another one maps to it. -/
def toMap (M : Over S S') : Map S S' where
  app := M.app
  χ ij jk := (M.χ ij jk).symm
  ι i := unitTri (S'.ι i) ≪≫ (M.ι i).symm
  ω_comm ij jk kl := by
    have h {i j k} (ij : i ≤ j) (jk : j ≤ k) := M.χ_triangleComm ij jk
    have h' := M.ω ij jk kl
    exact eq_of_over (y := 𝟙 _)
      (n := compTri (tensorTri (S'.χ (ij.trans jk) kl) (tensorTri (S'.χ ij jk) (ρ_ (M.app ij))
          (ρ_ (M.app jk))) (ρ_ (M.app kl))) (compTri (S'.assoc ij jk kl (𝟙 _) (𝟙 _) (𝟙 _))
            (compTri (tensorTri (S'.χ ij (jk.trans kl)) (λ_ (𝟙 _)) (compositeTri (S'.χ jk kl)))
              (compositeTri (S'.χ ij (jk.trans kl))))))
      (n' := compTri (compTri (tensorTri (S'.χ (ij.trans jk) kl) (M.χ ij jk) (λ_ (M.app kl)))
        (M.χ (ij.trans jk) kl)) (ρ_ (M.app _)))
      (IsEquivalence.id _)
  γ_comm {i j} ij := by
    have h := M.χ_triangleComm (le_refl i) ij
    have h₁ := M.ι_triangleComm i
    have h₂ : TriangleComm (compTri (unitTri (S'.ι i)) (ρ_ (S'.ι i))) (ρ_ (S'.ι i))
        (unitTri (S'.ι i)).hom := by simp [TriangleComm, compTri]
    have h' := M.γ ij
    exact eq_of_over (y := 𝟙 _)
      (n := compTri (tensorTri (S'.χ (le_refl i) ij) (unitTri (S'.ι i)) (ρ_ (M.app ij)))
        (compTri (tensorTri (S'.χ (le_refl i) ij) (ρ_ (S'.ι i)) (λ_ (𝟙 _)))
          (compositeTri (S'.χ (le_refl i) ij))))
      (n' := compTri (leftTri leftUnitor (S'.γ ij) (M.app ij)) (ρ_ (M.app ij)))
      (IsEquivalence.id _)
  δ_comm {i j} ij := by
    have h := M.χ_triangleComm ij (le_refl j)
    have h₁ := M.ι_triangleComm j
    have h₂ : TriangleComm (compTri (unitTri (S'.ι j)) (ρ_ (S'.ι j))) (ρ_ (S'.ι j))
        (unitTri (S'.ι j)).hom := by simp [TriangleComm, compTri]
    have h' := M.δ ij
    exact eq_of_over (y := 𝟙 _)
      (n := compTri (tensorTri (S'.χ ij (le_refl j)) (ρ_ (M.app ij)) (unitTri (S'.ι j)))
        (compTri (tensorTri (S'.χ ij (le_refl j)) (λ_ (𝟙 _)) (ρ_ (S'.ι j)))
          (compositeTri (S'.χ ij (le_refl j)))))
      (n' := compTri (rightTri rightUnitor (S'.δ ij) (M.app ij)) (ρ_ (M.app ij)))
      (IsEquivalence.id _)

theorem unitIso_toMap (N : Over S' S'') (i : Fin (n + 1)) : unitIso (N.toMap.ι i) = N.ι i := by
  ext
  simp [unitIso, toMap]

/-- Composites. -/
def trans (M : Over S S') (N : Over S' S'') : Over S S'' where
  app ij := M.app ij ≫ N.app ij
  χ ij jk := pushTri (M.χ ij jk) (N.app _) (foldIso (N.χ ij jk).symm (Iso.refl _) (Iso.refl _))
  ι i := pushTri (M.ι i) (N.app _) (N.ι i)
  ω ij jk kl := IsPush.triangleComm
    ((N.toMap.assoc_isPush (Iso.refl _) (Iso.refl _) (Iso.refl _)).comp
      ((tensorTri_isPush (N.toMap.χ _ _) (IsPush.refl (Iso.refl _)) (pushTri_isPush _ _ _)).comp
        (pushTri_isPush _ _ _)))
    ((tensorTri_isPush (N.toMap.χ _ _) (pushTri_isPush _ _ _) (IsPush.refl (Iso.refl _))).comp
        (pushTri_isPush _ _ _)) (M.ω ij jk kl)
  γ ij := IsPush.triangleComm
    ((tensorTri_isPush (N.toMap.χ _ _) (pushTri_isPush _ _ _) (IsPush.refl (Iso.refl _))).comp
        (pushTri_isPush _ _ _)) (N.unitIso_toMap _ ▸ N.toMap.left_isPush (Iso.refl _)) (M.γ ij)
  δ ij := IsPush.triangleComm
    ((tensorTri_isPush (N.toMap.χ _ _) (IsPush.refl (Iso.refl _)) (pushTri_isPush _ _ _)).comp
        (pushTri_isPush _ _ _)) (N.unitIso_toMap _ ▸ N.toMap.right_isPush (Iso.refl _)) (M.δ ij)

end Over

end StatementNotions.SegalTricategory.ArrowString
