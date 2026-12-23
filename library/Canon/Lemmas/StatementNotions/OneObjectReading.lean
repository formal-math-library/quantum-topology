/-
Monoidal functors from readings of simplices with one label.
-/
import Canon.HigherCat.SegalFunctor
import Canon.Lemmas.StatementNotions.GammaReading
import Canon.Lemmas.StatementNotions.HomotopyBicategory.SimplexReading
import Mathlib.CategoryTheory.Bicategory.End

/-!
# Monoidal functors from readings of simplices with one label

A diagram of categories over `Γ` restricts to the simplices with one label. A reading of these
simplices in a bicategory makes the functor on arrows monoidal, to the endomorphisms of the value of
the label.

## Main results

* `StatementNotions.SimplexReading.nonempty_monoidal`
-/

universe v u v' u' w'

open CategoryTheory Bicategory Opposite MonoidalCategory Simplicial HigherCat
open HigherCat.SegalDiagram CobordismLurie CobordismLurie.LabelledSimplex

namespace StatementNotions

/-- The morphisms of `Γ` of simplices with one label. -/
abbrev oneLabel : (LabelledSimplex PUnit.{1})ᵒᵖ ⥤ SegalGamma :=
  Functor.op { obj s := ⦋s.len⦌, map f := f.1 } ⋙ SegalGamma.ofSimplex

/-- The simplex with `m` arrows and one label. -/
abbrev loops (m : ℕ) : LabelledSimplex PUnit.{1} := ⟨m, fun _ => ⟨⟩⟩

/-- Equalities before and after a natural isomorphism change no component. -/
theorem eqToIso_trans_app_heq {A B : Type*} [Category A] [Category B] {F F' G G' : A ⥤ B}
    (h : F = F') (η : F' ≅ G') (h' : G' = G) (X : A) :
    (eqToIso h ≪≫ η ≪≫ eqToIso h').hom.app X ≍ η.hom.app X := by
  subst h h'
  simp

namespace SimplexReading

variable {P : SegalGamma ⥤ Cat.{v, u}} {W : Type w'} [Bicategory.{v', u'} W]
  (S : SimplexReading (oneLabel ⋙ P) W)

/-- The functor on arrows. -/
abbrev onLoops : gammaLevel P 1 ⥤ (S.obj ⟨⟩ ⟶ S.obj ⟨⟩) :=
  S.edge (loops 1) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1)

section Simplex

variable {m : ℕ} {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k)

/-- The edge on two vertices of a simplex with one label. -/
abbrev edgeOn : loops 1 ⟶ loops m :=
  onVertices (loops m) (m := 1) (SimplexCategory.mkOfLe i j ij).toOrderHom

/-- The triangle on three vertices of a simplex with one label. -/
abbrev triangleOn : loops 2 ⟶ loops m :=
  onVertices (loops m) (m := 2) (SimplexCategory.mkOfLeComp i j k ij jk).toOrderHom

/-- The edges of a simplex, through morphisms of `Γ`. -/
theorem gammaPr_onLoops {a : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (h : a = oneLabel.map (edgeOn ij).op) : gammaPr P a ⋙ S.onLoops = S.edge (loops m) ij := by
  subst h
  exact S.edge_restrict (loops m) _ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1)

end Simplex

/-- The values of arrows, with the comparisons of composites and identities. -/
def gammaReading : GammaReading P S.onLoops where
  comp :=
    let G₀₁ := S.edge (loops 2) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
    let G₁₂ := S.edge (loops 2) (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)
    eqToIso (congrArg₂ (fun F G => F.prod' G ⋙ tensor (S.obj ⟨⟩ ⟶ S.obj ⟨⟩))
        (S.gammaPr_onLoops _ (SegalGamma.hom_ext (by decide)))
        (S.gammaPr_onLoops _ (SegalGamma.hom_ext (by decide)))) ≪≫
      (NatIso.ofComponents (S.glue (loops 2) _ _) (S.glue_natural (loops 2) _ _) :
        G₀₁.prod' G₁₂ ⋙ tensor (S.obj ⟨⟩ ⟶ S.obj ⟨⟩) ≅ _) ≪≫
      eqToIso (S.gammaPr_onLoops _ (SegalGamma.hom_ext (by decide))).symm
  unit := eqToIso rfl ≪≫
    NatIso.ofComponents (fun T => S.unit (loops 0) (0 : Fin 1) T)
      (fun φ => (Category.id_comp _).trans (S.unit_natural (loops 0) (0 : Fin 1) φ).symm) ≪≫
      eqToIso (S.gammaPr_onLoops _ (SegalGamma.hom_ext (by decide))).symm

section Values

variable {m : ℕ} {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) (T : gammaLevel P m)

/-- The value of an edge. -/
theorem onLoops_obj {a : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (h : a = oneLabel.map (edgeOn ij).op) :
    S.onLoops.obj ((gammaPr P a).obj T) = (S.edge (loops m) ij).obj T :=
  Functor.congr_obj (S.gammaPr_onLoops ij h) T

/-- The comparison of composites at a triangle. -/
theorem split_heq {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (d : GammaSplit a b c)
    (h : d.map = oneLabel.map (triangleOn ij jk).op) :
    (S.gammaReading.split d T).hom ≍ (S.glue (loops m) ij jk T).hom := by
  refine (S.gammaReading.split_heq d T).trans ((eqToIso_trans_app_heq _ _ _ _).trans ?_)
  rw [h]
  exact S.glue_restrict (loops m) (m := 2) _ (i := (0 : Fin 3)) (j := (1 : Fin 3))
    (k := (2 : Fin 3)) (by decide) (by decide) T

/-- The comparison of the identity at a vertex. -/
theorem base_heq (i : Fin (m + 1)) :
    (S.gammaReading.base T).hom ≍ (S.unit (loops m) i T).hom := by
  refine (S.gammaReading.base_heq T).trans ((eqToIso_trans_app_heq _ _ _ _).trans ?_)
  rw [show gammaToZero m = oneLabel.map (onVertices (loops m) (m := 0) (OrderHom.const _ i)).op from
    SegalGamma.hom_ext fun _ => Subsingleton.elim (α := Fin 1) _ _]
  exact S.unit_restrict (loops m) (m := 0) _ (0 : Fin 1) T

end Values

/-- **The functor on arrows is monoidal.** -/
theorem nonempty_monoidal (hP : SegalDiagram P) :
    letI := hP.monoidalCategory
    Nonempty S.onLoops.Monoidal := by
  refine S.gammaReading.nonempty_monoidal hP (fun T => Eq.symm ?_) (fun T => ?_) fun T => ?_
  · exact assoc_congr
      (S.onLoops_obj (i := 0) (j := 1) (by decide) T (SegalGamma.hom_ext (by decide)))
      (S.onLoops_obj (i := 1) (j := 2) (by decide) T (SegalGamma.hom_ext (by decide)))
      (S.onLoops_obj (i := 2) (j := 3) (by decide) T (SegalGamma.hom_ext (by decide)))
      (S.onLoops_obj (i := 0) (j := 2) (by decide) T (SegalGamma.hom_ext (by decide)))
      (S.onLoops_obj (i := 1) (j := 3) (by decide) T (SegalGamma.hom_ext (by decide)))
      (S.onLoops_obj (i := 0) (j := 3) (by decide) T (SegalGamma.hom_ext (by decide)))
      (S.split_heq _ _ T _ (SegalGamma.hom_ext (by decide)))
      (S.split_heq _ _ T _ (SegalGamma.hom_ext (by decide)))
      (S.split_heq _ _ T _ (SegalGamma.hom_ext (by decide)))
      (S.split_heq _ _ T _ (SegalGamma.hom_ext (by decide))) (S.assoc (loops 3) _ _ _ T)
  · exact left_congr
      (S.onLoops_obj (i := 0) (j := 0) (by decide) T (SegalGamma.hom_ext (by decide)))
      (S.onLoops_obj (i := 0) (j := 1) (by decide) T (SegalGamma.hom_ext (by decide)))
      (S.base_heq T 0) (S.split_heq _ _ T _ (SegalGamma.hom_ext (by decide)))
      (S.left (loops 1) _ T)
  · exact right_congr
      (S.onLoops_obj (i := 1) (j := 1) (by decide) T (SegalGamma.hom_ext (by decide)))
      (S.onLoops_obj (i := 0) (j := 1) (by decide) T (SegalGamma.hom_ext (by decide)))
      (S.base_heq T 1) (S.split_heq _ _ T _ (SegalGamma.hom_ext (by decide)))
      (S.right (loops 1) _ T)

end SimplexReading

end StatementNotions
