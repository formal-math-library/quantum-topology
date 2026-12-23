/-
Complete Segal spaces of maps into simplicial diagrams of quasicategories.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalRows
import Canon.Lemmas.Checks.Proofs.HigherCat.InvertibleArrows

/-!
# Complete Segal spaces of maps into simplicial diagrams

For a simplicial diagram `V` of quasicategories the cores of the maps out of a simplicial set form a
simplicial space. It is a complete Segal space when some squares of simplicial sets become homotopy
pullback squares, among them one with the products `V₀ × V₀` and `V₁ × V₁`. So completeness passes
through all constructions that keep such squares.

## Main definitions and results

* `SSet.fibreDiagram`: the fibres of a diagram over a fixed base.
* `SSet.isIso_lift_fibreOverMap`: the fibres of a fibre product.
* `HigherCat.isCompleteSegalSpace_comp_coreMaps_iff`: completeness as a square.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open HigherCat.Bridge (coreMaps)

namespace SSet

section Fibres

variable {C : Type*} [Category* C] {V : C ⥤ SSet.{u}} {N : SSet.{u}}

/-- The fibres over a vertex of a diagram over a fixed base. -/
noncomputable def fibreDiagram (p : V ⟶ (Functor.const C).obj N) (s : N _⦋0⦌) : C ⥤ SSet.{u} where
  obj c := (fibre (S := N) (p.app c : V.obj c ⟶ N) s : SSet.{u})
  map f := fibreOverMap (V.map f) ((p.naturality f).trans (Category.comp_id _)) s
  map_id c := (cancel_mono (Subcomplex.ι _)).1 (by simp)
  map_comp f g := (cancel_mono (Subcomplex.ι _)).1 (by simp)

variable {P A B : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ N} {q : B ⟶ N}

/-- The fibres of a fibre product are the products of the fibres. -/
theorem isIso_lift_fibreOverMap (sq : IsPullback a b p q) {r : P ⟶ N} (ha : a ≫ p = r)
    (hb : b ≫ q = r) (s : N _⦋0⦌) : IsIso (lift (fibreOverMap a ha s) (fibreOverMap b hb s)) := by
  subst ha
  have h : fst (fibre p s : SSet.{u}) (fibre q s : SSet.{u}) ≫ (fibre p s).ι ≫ p =
      snd (fibre p s : SSet.{u}) (fibre q s : SSet.{u}) ≫ (fibre q s).ι ≫ q := by
    rw [fibre_ι_comp, fibre_ι_comp, comp_const, comp_const]
  let r : (fibre p s : SSet.{u}) ⊗ (fibre q s : SSet.{u}) ⟶ P :=
    sq.lift (fst _ _ ≫ (fibre p s).ι) (snd _ _ ≫ (fibre q s).ι) (by simpa using h)
  have hr : Subcomplex.range r ≤ fibre (a ≫ p) s := range_le_fibre _ _ _ (by
    rw [IsPullback.lift_fst_assoc, Category.assoc, fibre_ι_comp, comp_const])
  refine ⟨Subcomplex.lift r hr, ?_, ?_⟩
  · refine (cancel_mono (fibre (a ≫ p) s).ι).1 (sq.hom_ext ?_ ?_)
    · simp [r]
    · simp [r]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (cancel_mono (fibre p s).ι).1 ?_
      simp [r]
    · refine (cancel_mono (fibre q s).ι).1 ?_
      simp [r]

end Fibres

end SSet

namespace HigherCat

open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open HomotopicalAlgebra SSet.modelCategoryQuillen

/-- The core of the maps into a product is the product of the cores. -/
theorem isIso_lift_coreMaps (K A B : SSet.{u}) [Quasicategory A] [Quasicategory B] :
    IsIso (lift ((coreMaps K).map (fst A B)) ((coreMaps K).map (snd A B))) := by
  let t := stdSimplex.isTerminalObj₀.{u}
  have := kanComplex_stdSimplex_zero.{u}
  have : InnerFibration (t.from B) := (quasicategory_iff_of_isTerminal _ t).1 inferInstance
  have : Fibration (InfinityCat.coreMap ((ihom K).map (t.from B))) :=
    fibration_coreMap_ihom_map (t.from B) (fun x e _ _ => ⟨B.σ 0 x,
      ConcreteCategory.congr_hom (B.δ_comp_σ_succ (i := 0)) x, SSet.stdSimplex.ext _ _
        fun _ => Subsingleton.elim (α := Fin 1) _ _, isEquivalenceEdge_σ x⟩) K
  have sq : IsPullback (fst A B) (snd A B) (t.from A) (t.from B) :=
    .of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B) t
  have sq' : IsPullback ((coreMaps K).map (fst A B)) ((coreMaps K).map (snd A B))
      ((coreMaps K).map (t.from A)) ((coreMaps K).map (t.from B)) :=
    InfinityCat.isPullback_coreMap (sq.map (ihom K))
  have hext {T : SSet.{u}} (x y : T ⟶ (coreMaps K).obj Δ[0]) : x = y := by
    refine (cancel_mono (InfinityCat.core _).ι).1 (MonoidalClosed.uncurry_injective (t.hom_ext _ _))
  exact ⟨sq'.lift (fst _ _) (snd _ _) (hext _ _), sq'.hom_ext (by simp) (by simp),
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)⟩

/-- The edges of a totally degenerate tetrahedron are degenerate. -/
theorem map_const_comp_map (V : SimplicialObject SSet.{u}) (f : ⦋1⦌ ⟶ ⦋3⦌) :
    V.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op ≫ V.map f.op = V.σ 0 :=
  (V.map_comp _ _).symm.trans (congrArg (fun k => V.map (Quiver.Hom.op k)) (Subsingleton.elim _ _))

/-- The two opposite edges of a totally degenerate tetrahedron are degenerate. -/
theorem map_const_comp_lift (V : SimplicialObject SSet.{u}) :
    V.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op ≫
      lift (V.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op)
        (V.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op) =
      lift (𝟙 (V _⦋0⦌)) (𝟙 (V _⦋0⦌)) ≫ (V.σ 0 ⊗ₘ V.σ 0) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [map_const_comp_map]

variable {V : SimplicialObject SSet.{u}} {K : SSet.{u}}

/-- The cores of the maps into a simplicial diagram of quasicategories form a complete Segal space,
if they form a Segal space, exactly when they make a square of simplicial sets a homotopy pullback
square. -/
theorem isCompleteSegalSpace_comp_coreMaps_iff [∀ a, Quasicategory (V.obj a)]
    (hV : IsSegalSpace (V ⋙ coreMaps K)) :
    IsCompleteSegalSpace (V ⋙ coreMaps K) ↔ IsHomotopyPullback
      ((coreMaps K).map (V.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op))
      ((coreMaps K).map (lift (𝟙 (V _⦋0⦌)) (𝟙 (V _⦋0⦌))))
      ((coreMaps K).map (lift (V.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op)
        (V.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op)))
      ((coreMaps K).map (V.σ 0 ⊗ₘ V.σ 0)) := by
  rw [Checks.InvertibleArrows.isCompleteSegalSpace_iff hV]
  have h (a : SimplexCategoryᵒᵖ) : IsWeakEquivalence
      (lift ((coreMaps K).map (fst (V.obj a) (V.obj a))) ((coreMaps K).map (snd _ _))) :=
    have := isIso_lift_coreMaps K (V.obj a) (V.obj a)
    isWeakEquivalence_of_isIso _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (h _) (h _) ?_ ?_ ?_ ?_ ?_ ?_).symm
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp [← Functor.map_comp]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [← Functor.map_comp]
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp [← Functor.map_comp, SimplicialObject.σ]
  · rw [← Functor.map_comp, ← Functor.map_comp, map_const_comp_lift]
  · exact map_const_comp_lift _

end HigherCat
