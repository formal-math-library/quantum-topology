/-
Equivalent objects of a Segal space in its homotopy 2-category.
-/
import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.CobordismLurie.FirstHoCat.HoCat
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.SimplexFaces
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.HoCat
import Canon.StatementNotions.HomotopyOneCategory

/-!
# Equivalent objects in the homotopy 2-category

Objects in one path component of an n-fold Segal space are equivalent in its homotopy 2-category, and
so are equivalent objects of a 2-fold Segal space.

## Main results

* `StatementNotions.HomotopyBicategory.equivalent_of_π₀_mk_eq`
* `StatementNotions.HomotopyBicategory.equivalent_of_isEquivalentObj`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open CobordismLurie.HomotopyBicategory

namespace StatementNotions.HomotopyBicategory

/-- The two sides of a composition witness compose to its composite. -/
theorem nonempty_comp_iso {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
    (a b c : HomotopyBicategory X hX) (t : (X.compSpace a.obj b.obj c.obj).Obj) :
    Nonempty ((show a ⟶ b from homMk (objMap (X.compFirst a.obj b.obj c.obj) t)) ≫
        (show b ⟶ c from homMk (objMap (X.compSecond a.obj b.obj c.obj) t)) ≅
      (show a ⟶ c from homMk (objMap (X.compComposite a.obj b.obj c.obj) t))) := by
  rw [← simplexMap_edge₀₁, ← simplexMap_edge₁₂, ← simplexMap_edge₀₂]
  exact ⟨((isSegalDiagram_simplexDiagram hX).pairIso a.obj b.obj c.obj).app
    (⟨t⟩ : FirstHoCat (simplexSpace X ![a.obj, b.obj, c.obj]) (isSegalSpace_simplexSpace hX _))⟩

/-- A composition witness whose composite lies in the component of an identity shows that its sides
compose to it. -/
theorem homMk_comp_eq_id {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
    (a b : HomotopyBicategory X hX) (t : (X.compSpace a.obj b.obj a.obj).Obj)
    (h : (SSet.π₀.mk (objMap (X.compComposite a.obj b.obj a.obj) t) :
      SSet.π₀ ((X.homSpace a.obj a.obj).obj (op (zeroIndex (n + 1))))) =
        SSet.π₀.mk (X.idHom a.obj)) :
    HomotopyOneCategory.homMk (show a ⟶ b from homMk (objMap (X.compFirst a.obj b.obj a.obj) t)) ≫
        HomotopyOneCategory.homMk
          (show b ⟶ a from homMk (objMap (X.compSecond a.obj b.obj a.obj) t)) =
      𝟙 (⟨a⟩ : HomotopyOneCategory (HomotopyBicategory X hX)) := by
  obtain ⟨i⟩ := nonempty_comp_iso a b a t
  have := kanComplex_simplexSpace hX ![a.obj, a.obj] (op (zeroIndex (n + 1)))
  obtain ⟨j⟩ := FirstHoCat.nonempty_iso_of_π₀_eq (Y := simplexSpace X ![a.obj, a.obj])
    (h := isSegalSpace_simplexSpace hX _)
    (a := ⟨objMap (X.compComposite a.obj b.obj a.obj) t⟩) (b := ⟨X.idHom a.obj⟩) h
  refine Quotient.sound ⟨i ≪≫ j ≪≫ eqToIso ?_⟩
  rw [← arrow_id]
  rfl

/-- Objects in one path component are equivalent. -/
theorem equivalent_of_π₀_mk_eq {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
    {a b : HomotopyBicategory X hX}
    (h : (SSet.π₀.mk a.obj : SSet.π₀ (X.obj (op (zeroIndex (n + 2))))) = SSet.π₀.mk b.obj) :
    Bicategory.Equivalent _ a b := by
  have := hX.1.kanComplex_obj 0 (zeroIndex (n + 2))
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ h
  obtain ⟨f, g, t, t', h₁, h₂, h₃, h₁', h₂', ⟨e⟩⟩ := exists_inverse_arrows_of_edge X.zeroSlice
    (γ.map (X.map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op))
  have l₃ : objMap (X.compComposite a.obj b.obj a.obj) t = X.idHom a.obj :=
    h₃.trans (X.idHom_eq_idPoint a.obj).symm
  have k := homMk_comp_eq_id a b t (congrArg SSet.π₀.mk l₃)
  have k' := homMk_comp_eq_id b a t' ((SSet.π₀.sound e).trans
    (congrArg SSet.π₀.mk (X.idHom_eq_idPoint b.obj).symm))
  have l₁ : objMap (X.compFirst a.obj b.obj a.obj) t = objMap (X.compSecond b.obj a.obj b.obj) t' :=
    h₁.trans h₂'.symm
  have l₂ : objMap (X.compSecond a.obj b.obj a.obj) t = objMap (X.compFirst b.obj a.obj b.obj) t' :=
    h₂.trans h₁'.symm
  rw [← l₁, ← l₂] at k'
  exact HomotopyOneCategory.nonempty_iso_iff_equivalent.1 ⟨_, _, k, k'⟩

variable {W : NUpleSimplicialSpace.{u} 2} {hW : IsNFoldSegal W}

/-- Arrows in one class are isomorphic 1-morphisms. -/
theorem nonempty_homMk_iso (a b : HomotopyBicategory (n := 0) W hW)
    {p q : (W.homSpace a.obj b.obj).Obj}
    (h : Quot.mk (IsEquivalentObj (W.homSpace a.obj b.obj)) p = Quot.mk _ q) :
    Nonempty ((show a ⟶ b from homMk p) ≅ homMk q) := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel p q h =>
    obtain ⟨i⟩ :=
      FurtherTheory.FusionLoops.HigherCat.HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj h
    let T := FirstHoCat.toHoCat (Y := simplexSpace W ![a.obj, b.obj])
      (h := isSegalSpace_simplexSpace hW ![a.obj, b.obj])
    have : T.IsEquivalence := FirstHoCat.isEquivalence_toHoCat
    exact ⟨T.preimageIso (X := ⟨p⟩) (Y := ⟨q⟩) i⟩
  | refl p => exact ⟨Iso.refl _⟩
  | symm p q h ih => exact ih.map Iso.symm
  | trans p q r h h' ih ih' => exact ih.elim fun i => ih'.map i.trans

/-- The class of a composition witness whose composite is the class of an identity. -/
theorem oneMk_comp_eq_id {a b : HomotopyBicategory (n := 0) W hW} {p : (W.homSpace a.obj b.obj).Obj}
    {q : (W.homSpace b.obj a.obj).Obj} (t : (W.compSpace a.obj b.obj a.obj).Obj)
    (h : Quot.mk (IsEquivalentObj _) (objMap (W.compFirst a.obj b.obj a.obj) t) = Quot.mk _ p)
    (h' : Quot.mk (IsEquivalentObj _) (objMap (W.compSecond a.obj b.obj a.obj) t) = Quot.mk _ q)
    (h'' : Quot.mk (IsEquivalentObj _) (objMap (W.compComposite a.obj b.obj a.obj) t) =
      Quot.mk _ (W.idHom a.obj)) :
    HomotopyOneCategory.homMk (show a ⟶ b from homMk p) ≫
        HomotopyOneCategory.homMk (show b ⟶ a from homMk q) =
      𝟙 (⟨a⟩ : HomotopyOneCategory (HomotopyBicategory (n := 0) W hW)) := by
  rw [← HomotopyOneCategory.homMk_eq_iff.2 (nonempty_homMk_iso a b h),
    ← HomotopyOneCategory.homMk_eq_iff.2 (nonempty_homMk_iso b a h')]
  refine (HomotopyOneCategory.homMk_eq_iff.2 (nonempty_comp_iso a b a t)).trans ?_
  refine (HomotopyOneCategory.homMk_eq_iff.2 (nonempty_homMk_iso a a h'')).trans ?_
  rw [← arrow_id]
  rfl

/-- Equivalent objects are equivalent in the homotopy 2-category. -/
theorem equivalent_of_isEquivalentObj {a b : HomotopyBicategory (n := 0) W hW}
    (h : IsEquivalentObj W a.obj b.obj) : Bicategory.Equivalent _ a b := by
  obtain ⟨u, v, ⟨t, h₁, h₂, h₃⟩, ⟨t', h₁', h₂', h₃'⟩⟩ := h
  obtain ⟨p, rfl⟩ := Quot.exists_rep u
  obtain ⟨q, rfl⟩ := Quot.exists_rep v
  exact HomotopyOneCategory.nonempty_iso_iff_equivalent.1
    ⟨_, _, oneMk_comp_eq_id t h₁ h₂ h₃, oneMk_comp_eq_id t' h₁' h₂' h₃'⟩

end StatementNotions.HomotopyBicategory
