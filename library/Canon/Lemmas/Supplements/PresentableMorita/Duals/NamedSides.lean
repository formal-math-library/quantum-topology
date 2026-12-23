import Canon.Lemmas.Supplements.PresentableMorita.Duals.FamilyBicategory

/-!
# Triangles with named sides

In the homotopy bicategory of a simplicial infinity-category with the Segal condition a triangle
compares the composite of its short sides with its long side.  Here the sides have names, so that
the simplices over them need not be spelled out.

## Main definitions and results

* `Supplements.HasSides t p q r`: the triangle `t` has the sides `p`, `q` and `r`.
* `Supplements.FamilyBicat.sideIso`: the comparison given by a triangle.
* `Supplements.FamilyBicat.sideIso_naturality`: it is natural in the triangle.
* `Supplements.FamilyBicat.sideIso_associator`: the faces of a 3-simplex give the associator.
-/

universe u

open CategoryTheory CategoryTheory.Prod Simplicial Opposite CobordismLurie LabelledSimplex
open InfinityCat

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}} {a b c d : Φ _⦋0⦌ _⦋0⦌}

/-- The triangle `t` has the short sides `p` and `q` and the long side `r`. -/
structure HasSides (t : Φ _⦋2⦌ _⦋0⦌) (p : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌)
    (q : (arrowsBetween Φ b c : SSet.{u}) _⦋0⦌) (r : (arrowsBetween Φ a c : SSet.{u}) _⦋0⦌) :
    Prop where
  first : (Φ.δ 2).app _ t = p.1
  second : (Φ.δ 0).app _ t = q.1
  long : (Φ.δ 1).app _ t = r.1

/-- A vertex of a face. -/
theorem δ_vertexOf (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    Φ.δ i ≫ vertexOf Φ n j = vertexOf Φ (n + 1) (i.succAbove j) := by
  refine (Φ.map_comp _ _).symm.trans (congrArg (fun θ => Φ.map (Quiver.Hom.op θ)) ?_)
  exact SimplexCategory.const_comp _ _ _

/-- The ends of an arrow from `a` to `b`. -/
theorem arrowsBetween_ι_vertexOf (a b : Φ _⦋0⦌ _⦋0⦌) (j : Fin 2) :
    (arrowsBetween Φ a b).ι ≫ vertexOf Φ 1 j = SSet.const (![a, b] j) :=
  simplicesWith_ι_vertexOf 1 ![a, b] j

/-- Triangles with short sides from `a` to `b` and from `b` to `c` have these vertices. -/
theorem range_le_triangles {K : SSet.{u}} {E : K ⟶ Φ _⦋2⦌}
    {e₁ : K ⟶ (arrowsBetween Φ a b : SSet.{u})} {e₂ : K ⟶ (arrowsBetween Φ b c : SSet.{u})}
    (h₁ : E ≫ Φ.δ 2 = e₁ ≫ (arrowsBetween Φ a b).ι)
    (h₂ : E ≫ Φ.δ 0 = e₂ ≫ (arrowsBetween Φ b c).ι) :
    SSet.Subcomplex.range E ≤ simplicesWith Φ 2 ![a, b, c] := by
  have k₁ (j : Fin 2) : E ≫ vertexOf Φ 2 ((2 : Fin 3).succAbove j) = SSet.const (![a, b] j) := by
    rw [← δ_vertexOf, ← Category.assoc, h₁, Category.assoc, arrowsBetween_ι_vertexOf]
    rfl
  have k₂ (j : Fin 2) : E ≫ vertexOf Φ 2 ((0 : Fin 3).succAbove j) = SSet.const (![b, c] j) := by
    rw [← δ_vertexOf, ← Category.assoc, h₂, Category.assoc, arrowsBetween_ι_vertexOf]
    rfl
  refine range_le_simplicesWith_iff.2 fun j => ?_
  fin_cases j
  · exact k₁ 0
  · exact k₁ 1
  · exact k₂ 1

/-- A simplex of triangles with short sides from `a` to `b` and from `b` to `c` has these
vertices. -/
theorem mem_triangles {m : ℕ} {E : Φ _⦋2⦌ _⦋m⦌} (e₁ : (arrowsBetween Φ a b : SSet.{u}) _⦋m⦌)
    (e₂ : (arrowsBetween Φ b c : SSet.{u}) _⦋m⦌) (h₁ : (Φ.δ 2).app _ E = e₁.1)
    (h₂ : (Φ.δ 0).app _ E = e₂.1) : E ∈ (simplicesWith Φ 2 ![a, b, c]).obj (op ⦋m⦌) := by
  have key (i : Fin 3) {p q : Φ _⦋0⦌ _⦋0⦌} (e : (arrowsBetween Φ p q : SSet.{u}) _⦋m⦌)
      (h : (Φ.δ i).app _ E = e.1) : SSet.yonedaEquiv.symm E ≫ Φ.δ i =
        SSet.yonedaEquiv.symm e ≫ (arrowsBetween Φ p q).ι :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg ((Φ.δ i).app _) (SSet.yonedaEquiv.apply_symm_apply E)).trans (h.trans
        (((SSet.yonedaEquiv_comp _ _).trans (congrArg ((arrowsBetween Φ p q).ι.app _)
          (SSet.yonedaEquiv.apply_symm_apply e))).symm))))
  exact range_le_triangles (key 2 e₁ h₁) (key 0 e₂ h₂) _
    ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.yonedaEquiv.apply_symm_apply E⟩

namespace FamilyBicat

variable {hΦ : IsSegalFamily Φ} {p p' : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌}
  {q q' : (arrowsBetween Φ b c : SSet.{u}) _⦋0⦌} {r r' : (arrowsBetween Φ a c : SSet.{u}) _⦋0⦌}
  {t t' : Φ _⦋2⦌ _⦋0⦌}

/-- A triangle with named sides, as a triangle with given vertices. -/
def ofSides (h : HasSides t p q r) : (triangles a b c) _⦋0⦌ :=
  ⟨t, mem_triangles p q h.first h.second⟩

/-- The first side is a face. -/
theorem firstSide_ι : firstSide a b c ≫ (arrowsBetween Φ a b).ι =
    (simplicesWith Φ 2 ![a, b, c]).ι ≫ Φ.δ 2 :=
  congrArg (fun θ => (simplicesWith Φ 2 ![a, b, c]).ι ≫ Φ.map (Quiver.Hom.op θ))
    (by decide : SimplexCategory.mkOfLe (0 : Fin 3) 1 (Fin.zero_le _) = SimplexCategory.δ 2)

/-- The second side is a face. -/
theorem secondSide_ι : secondSide a b c ≫ (arrowsBetween Φ b c).ι =
    (simplicesWith Φ 2 ![a, b, c]).ι ≫ Φ.δ 0 :=
  congrArg (fun θ => (simplicesWith Φ 2 ![a, b, c]).ι ≫ Φ.map (Quiver.Hom.op θ))
    (by decide : SimplexCategory.mkOfLe (1 : Fin 3) 2 (Fin.le_last _) = SimplexCategory.δ 0)

/-- The long side is a face. -/
theorem longSide_ι : longSide a b c ≫ (arrowsBetween Φ a c).ι =
    (simplicesWith Φ 2 ![a, b, c]).ι ≫ Φ.δ 1 :=
  congrArg (fun θ => (simplicesWith Φ 2 ![a, b, c]).ι ≫ Φ.map (Quiver.Hom.op θ))
    (by decide : SimplexCategory.mkOfLe (0 : Fin 3) 2 (Fin.zero_le _) = SimplexCategory.δ 1)

/-- The first side of a triangle with named sides. -/
theorem firstSide_ofSides (h : HasSides t p q r) : (firstSide a b c).app _ (ofSides h) = p :=
  Subtype.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app firstSide_ι _) _).trans h.first)

/-- The second side of a triangle with named sides. -/
theorem secondSide_ofSides (h : HasSides t p q r) : (secondSide a b c).app _ (ofSides h) = q :=
  Subtype.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app secondSide_ι _) _).trans h.second)

/-- The long side of a triangle with named sides. -/
theorem longSide_ofSides (h : HasSides t p q r) : (longSide a b c).app _ (ofSides h) = r :=
  Subtype.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app longSide_ι _) _).trans h.long)

/-- A degenerate arrow is an identity. -/
theorem arrow_eq_id {x : (arrowsBetween Φ a a : SSet.{u}) _⦋0⦌} (hx : x.1 = (Φ.σ 0).app _ a) :
    arrow hΦ x = 𝟙 (show FamilyBicat hΦ from a) := by
  refine congrArg (arrow hΦ) (Subtype.ext (hx.trans ?_))
  exact congrArg (fun θ => (Φ.map (Quiver.Hom.op θ)).app _ a)
    (Subsingleton.elim (SimplexCategory.σ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))

/-- The class of a degenerate edge is an identity. -/
theorem cell_id (p : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌) : cell hΦ (SSet.Edge.id p) = 𝟙 _ :=
  SSet.Truncated.HomotopyCategory.homMk_id _

variable (hΦ) in
/-- The composite of the short sides of a triangle is its long side. -/
def sideIso (h : HasSides t p q r) : arrow hΦ p ≫ arrow hΦ q ≅ arrow hΦ r :=
  eqToIso (congrArg₂ (fun x y => arrow hΦ x ≫ arrow hΦ y) (firstSide_ofSides h).symm
    (secondSide_ofSides h).symm) ≪≫ triangleIso hΦ (ofSides h) ≪≫
      eqToIso (congrArg (arrow hΦ) (longSide_ofSides h))

open Bicategory

/-- The comparison is natural in the triangle. -/
theorem sideIso_naturality (h : HasSides t p q r) (h' : HasSides t' p' q' r') (E : SSet.Edge t t')
    (e₁ : SSet.Edge p p') (e₂ : SSet.Edge q q') (e₃ : SSet.Edge r r')
    (h₁ : (Φ.δ 2).app _ E.edge = e₁.edge.1) (h₂ : (Φ.δ 0).app _ E.edge = e₂.edge.1)
    (h₃ : (Φ.δ 1).app _ E.edge = e₃.edge.1) :
    cell hΦ e₁ ▷ arrow hΦ q ≫ arrow hΦ p' ◁ cell hΦ e₂ ≫ (sideIso hΦ h').hom =
      (sideIso hΦ h).hom ≫ cell hΦ e₃ := by
  have key : ∀ {T T' : (triangles a b c) _⦋0⦌} (F : SSet.Edge T T')
      (hp : (firstSide a b c).app _ T = p) (hq : (secondSide a b c).app _ T = q)
      (hr : (longSide a b c).app _ T = r) (hp' : (firstSide a b c).app _ T' = p')
      (hq' : (secondSide a b c).app _ T' = q') (hr' : (longSide a b c).app _ T' = r'),
      (F.map (firstSide a b c)).edge = e₁.edge → (F.map (secondSide a b c)).edge = e₂.edge →
      (F.map (longSide a b c)).edge = e₃.edge →
      cell hΦ e₁ ▷ arrow hΦ q ≫ arrow hΦ p' ◁ cell hΦ e₂ ≫
        (eqToIso (congrArg₂ (fun x y => arrow hΦ x ≫ arrow hΦ y) hp'.symm hq'.symm) ≪≫
          triangleIso hΦ T' ≪≫ eqToIso (congrArg (arrow hΦ) hr')).hom =
      (eqToIso (congrArg₂ (fun x y => arrow hΦ x ≫ arrow hΦ y) hp.symm hq.symm) ≪≫
          triangleIso hΦ T ≪≫ eqToIso (congrArg (arrow hΦ) hr)).hom ≫ cell hΦ e₃ := by
    intro T T' F hp hq hr hp' hq' hr' k₁ k₂ k₃
    subst hp hq hr hp' hq' hr'
    obtain rfl : F.map (firstSide a b c) = e₁ := SSet.Edge.ext k₁
    obtain rfl : F.map (secondSide a b c) = e₂ := SSet.Edge.ext k₂
    obtain rfl : F.map (longSide a b c) = e₃ := SSet.Edge.ext k₃
    simpa using triangleIso_naturality hΦ F
  let E' : SSet.Edge (ofSides h) (ofSides h') := SSet.Edge.mk
    ⟨E.edge, mem_triangles e₁.edge e₂.edge h₁ h₂⟩ (Subtype.ext E.src_eq) (Subtype.ext E.tgt_eq)
  have k₁ : (E'.map (firstSide a b c)).edge = e₁.edge :=
    Subtype.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app firstSide_ι _) _).trans h₁)
  have k₂ : (E'.map (secondSide a b c)).edge = e₂.edge :=
    Subtype.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app secondSide_ι _) _).trans h₂)
  have k₃ : (E'.map (longSide a b c)).edge = e₃.edge :=
    Subtype.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app longSide_ι _) _).trans h₃)
  exact key E' (firstSide_ofSides h) (secondSide_ofSides h) (longSide_ofSides h)
    (firstSide_ofSides h') (secondSide_ofSides h') (longSide_ofSides h') k₁ k₂ k₃

/-- Folding along a triangle of a simplex. -/
theorem fold_eqToHom {t : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌)} {ea : pair a b ⟶ t} {eb : pair b c ⟶ t}
    {ec : pair a c ⟶ t} (s : TriangleOn ea eb ec)
    (ω : (simplicesWith Φ t.len t.vert : SSet.{u}) _⦋0⦌)
    {p : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌} {q : (arrowsBetween Φ b c : SSet.{u}) _⦋0⦌}
    {r : (arrowsBetween Φ a c : SSet.{u}) _⦋0⦌} {T : Φ _⦋2⦌ _⦋0⦌}
    (hT : (Φ.map s.map.1.op).app _ ω.1 = T) (h : HasSides T p q r)
    (hp : arrow hΦ p = (pr (familyDiagram Φ) ea).obj (simplexObj ω))
    (hq : arrow hΦ q = (pr (familyDiagram Φ) eb).obj (simplexObj ω))
    (hr : arrow hΦ r = (pr (familyDiagram Φ) ec).obj (simplexObj ω)) :
    hΦ.isSegalDiagram.fold s (eqToHom hp) (eqToHom hq) = (sideIso hΦ h).hom ≫ eqToHom hr := by
  obtain ⟨f, rfl, rfl, rfl⟩ := s
  subst hT
  have e : ∀ {X X' : level (familyDiagram Φ) (pair a b)} {Y Y' : level (familyDiagram Φ) (pair b c)}
      (h₁ : X = X') (h₂ : Y = Y'),
      (hΦ.isSegalDiagram.compFunctor a b c).map (eqToHom h₁ ×ₘ eqToHom h₂) =
        eqToHom (congrArg₂ (fun p q => (hΦ.isSegalDiagram.compFunctor a b c).obj (p, q))
          h₁ h₂) := by
    intro X X' Y Y' h₁ h₂
    subst h₁ h₂
    exact (hΦ.isSegalDiagram.compFunctor a b c).map_id _
  rw [IsSegalDiagram.fold, e]
  simp only [IsSegalDiagram.splitIso, IsSegalDiagram.cmp, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app, Iso.symm_hom, eqToIso.inv, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Category.assoc, sideIso]
  rw [eqToHom_trans_assoc]
  exact congrArg (fun k => _ ≫ (triangleIso hΦ (ofSides h)).hom ≫ k)
    (eqToHom_trans (congrArg (arrow hΦ) (longSide_ofSides h)) hr).symm

/-- **The faces of a 3-simplex give the associator.** -/
theorem sideIso_associator {w : Φ _⦋3⦌ _⦋0⦌} {p : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌}
    {q : (arrowsBetween Φ b c : SSet.{u}) _⦋0⦌} {r : (arrowsBetween Φ c d : SSet.{u}) _⦋0⦌}
    {x : (arrowsBetween Φ a c : SSet.{u}) _⦋0⦌} {y : (arrowsBetween Φ b d : SSet.{u}) _⦋0⦌}
    {z : (arrowsBetween Φ a d : SSet.{u}) _⦋0⦌} (h₃ : HasSides ((Φ.δ 3).app _ w) p q x)
    (h₁ : HasSides ((Φ.δ 1).app _ w) x r z) (h₀ : HasSides ((Φ.δ 0).app _ w) q r y)
    (h₂ : HasSides ((Φ.δ 2).app _ w) p y z) :
    (sideIso hΦ h₃).hom ▷ arrow hΦ r ≫ (sideIso hΦ h₁).hom =
      (α_ (arrow hΦ p) (arrow hΦ q) (arrow hΦ r)).hom ≫
        arrow hΦ p ◁ (sideIso hΦ h₀).hom ≫ (sideIso hΦ h₂).hom := by
  have k (i : Fin 4) (j : Fin 3) {θ : ⦋1⦌ ⟶ ⦋3⦌}
      (hθ : θ = SimplexCategory.δ j ≫ SimplexCategory.δ i) :
      (Φ.map θ.op).app _ w = (Φ.δ j).app _ ((Φ.δ i).app _ w) :=
    (congrArg (fun θ => (Φ.map (Quiver.Hom.op θ)).app _ w) hθ).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.map_comp _ _) _) w)
  have hw : w ∈ (simplicesWith Φ 3 ![a, b, c, d]).obj (op ⦋0⦌) := by
    have v (i : Fin 4) (j : Fin 3) : (vertexOf Φ 3 (i.succAbove j)).app _ w =
        (vertexOf Φ 2 j).app _ ((Φ.δ i).app _ w) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (δ_vertexOf 2 i j).symm _) w
    have m₃ := mem_simplicesWith_iff.1 (mem_triangles p q h₃.first h₃.second)
    have m₀ := mem_simplicesWith_iff.1 (mem_triangles q r h₀.first h₀.second)
    refine mem_simplicesWith_iff.2 fun j => ?_
    fin_cases j
    · exact (v 3 0).trans (m₃ 0)
    · exact (v 3 1).trans (m₃ 1)
    · exact (v 3 2).trans (m₃ 2)
    · exact (v 0 2).trans (m₀ 2)
  let ω : (simplicesWith Φ (quadruple a b c d).len (quadruple a b c d).vert : SSet.{u}) _⦋0⦌ :=
    ⟨w, hw⟩
  have obj {a' b' : Φ _⦋0⦌ _⦋0⦌} (e : pair a' b' ⟶ quadruple a b c d)
      {p : (arrowsBetween Φ a' b' : SSet.{u}) _⦋0⦌} (h : (Φ.map e.1.op).app _ w = p.1) :
      arrow hΦ p = (pr (familyDiagram Φ) e).obj (simplexObj ω) :=
    congrArg (arrow hΦ) (Subtype.ext h.symm)
  have hp := obj (quadEdge₀₁ a b c d) ((k 3 2 (by ext i; fin_cases i <;> rfl)).trans h₃.first)
  have hq := obj (quadEdge₁₂ a b c d) ((k 3 0 (by ext i; fin_cases i <;> rfl)).trans h₃.second)
  have hr := obj (quadEdge₂₃ a b c d) ((k 0 0 (by ext i; fin_cases i <;> rfl)).trans h₀.second)
  have hx := obj (quadEdge₀₂ a b c d) ((k 3 1 (by ext i; fin_cases i <;> rfl)).trans h₃.long)
  have hy := obj (quadEdge₁₃ a b c d) ((k 0 1 (by ext i; fin_cases i <;> rfl)).trans h₀.long)
  have hz := obj (quadEdge₀₃ a b c d) ((k 1 1 (by ext i; fin_cases i <;> rfl)).trans h₁.long)
  have face (i : Fin 4) {θ : ⦋2⦌ ⟶ ⦋3⦌} (hθ : θ = SimplexCategory.δ i) :
      (Φ.map θ.op).app _ w = (Φ.δ i).app _ w :=
    congrArg (fun θ => (Φ.map (Quiver.Hom.op θ)).app _ w) hθ
  have e₃ := fold_eqToHom (hΦ := hΦ) (IsSegalDiagram.face₀₁₂ a b c d) ω
    (face 3 (by ext i; fin_cases i <;> rfl)) h₃ hp hq hx
  have e₀ := fold_eqToHom (hΦ := hΦ) (IsSegalDiagram.face₁₂₃ a b c d) ω
    (face 0 (by ext i; fin_cases i <;> rfl)) h₀ hq hr hy
  have e₁ := fold_eqToHom (hΦ := hΦ) (IsSegalDiagram.face₀₂₃ a b c d) ω
    (face 1 (by ext i; fin_cases i <;> rfl)) h₁ hx hr hz
  have e₂ := fold_eqToHom (hΦ := hΦ) (IsSegalDiagram.face₀₁₃ a b c d) ω
    (face 2 (by ext i; fin_cases i <;> rfl)) h₂ hp hy hz
  have := hΦ.isSegalDiagram.assocIso_fold (IsSegalDiagram.face₀₁₂ a b c d)
    (IsSegalDiagram.face₁₂₃ a b c d) (IsSegalDiagram.face₀₂₃ a b c d)
    (IsSegalDiagram.face₀₁₃ a b c d) (W := simplexObj ω)
    (eqToHom hp) (eqToHom hq) (eqToHom hr)
  rw [e₃, e₀] at this
  have k₂ := hΦ.isSegalDiagram.map_comp_fold (IsSegalDiagram.face₀₁₃ a b c d) (𝟙 (arrow hΦ p))
    (sideIso hΦ h₀).hom (eqToHom hp) (eqToHom hy)
  have k₁ := hΦ.isSegalDiagram.map_comp_fold (IsSegalDiagram.face₀₂₃ a b c d)
    (sideIso hΦ h₃).hom (𝟙 (arrow hΦ r)) (eqToHom hx) (eqToHom hr)
  rw [Category.id_comp, e₂] at k₂
  rw [Category.id_comp, e₁] at k₁
  rw [← k₂, ← k₁] at this
  refine (cancel_mono (eqToHom hz)).1 ((Category.assoc _ _ _).trans (this.symm.trans ?_))
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

end FamilyBicat

end Supplements

end
