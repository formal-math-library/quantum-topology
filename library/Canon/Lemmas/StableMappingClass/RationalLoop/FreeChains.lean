import Canon.Lemmas.StableMappingClass.RationalLoop.RankTheorem
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# The free simplicial vector space of a simplicial set

Maps of simplicial sets act on the homology of the free simplicial vector space; homotopic maps
act equally.

## Main definitions

* `StableMappingClass.RationalLoop.freeS`: the free simplicial vector space functor.
* `StableMappingClass.RationalLoop.Homotopic`: homotopy of maps, made an equivalence relation.
* `StableMappingClass.RationalLoop.mapH`: the induced map on rational homology.
-/

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory TensorProduct

noncomputable section

namespace StableMappingClass.RationalLoop

/-- The free simplicial rational vector space of a simplicial set. -/
abbrev freeS : SSet.{0} ⥤ SMod :=
  (SimplicialObject.whiskering _ _).obj (ModuleCat.free ℚ)

/-- The map on rational homology of a map of simplicial sets. -/
abbrev mapH {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    homol (freeS.obj X) n →ₗ[ℚ] homol (freeS.obj Y) n :=
  homolMap (freeS.map f) n

/-- Induced maps compose. -/
theorem mapH_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    mapH (f ≫ g) n = mapH g n ∘ₗ mapH f n := by
  rw [mapH, Functor.map_comp, homolMap_comp]

/-- The identity induces the identity. -/
theorem mapH_id (X : SSet.{0}) (n : ℕ) : mapH (𝟙 X) n = LinearMap.id := by
  rw [mapH, CategoryTheory.Functor.map_id, homolMap_id]

/-- Homotopy of maps, as an equivalence relation. -/
def Homotopic {X Y : SSet.{0}} : (X ⟶ Y) → (X ⟶ Y) → Prop :=
  Relation.EqvGen fun f g => Nonempty (SSet.Homotopy f g)

namespace Homotopic

variable {X Y Z : SSet.{0}}

/-- A map is homotopic to itself. -/
@[refl]
theorem refl (f : X ⟶ Y) : Homotopic f f := Relation.EqvGen.refl f

/-- Homotopy is symmetric. -/
theorem symm {f g : X ⟶ Y} (h : Homotopic f g) : Homotopic g f := Relation.EqvGen.symm _ _ h

/-- Homotopy is transitive. -/
theorem trans {f g k : X ⟶ Y} (h : Homotopic f g) (h' : Homotopic g k) : Homotopic f k :=
  Relation.EqvGen.trans _ _ _ h h'

/-- A homotopy gives homotopic maps. -/
theorem of_map {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y) (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g) :
    Homotopic f g :=
  Relation.EqvGen.rel _ _ ⟨{ h := H, h₀ := h₀, h₁ := h₁, rel := by ext n x; exact x.1.2.elim }⟩

/-- Equal maps are homotopic. -/
theorem of_eq {f g : X ⟶ Y} (h : f = g) : Homotopic f g := h ▸ refl f

/-- Homotopy is preserved by composing after. -/
theorem comp_right {f g : X ⟶ Y} (h : Homotopic f g) (k : Y ⟶ Z) : Homotopic (f ≫ k) (g ≫ k) := by
  induction h with
  | rel a b hab =>
    obtain ⟨H⟩ := hab
    exact of_map (H.h ≫ k) (by simp) (by simp)
  | refl => exact refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Homotopy is preserved by composing before. -/
theorem comp_left {f g : Y ⟶ Z} (k : X ⟶ Y) (h : Homotopic f g) : Homotopic (k ≫ f) (k ≫ g) := by
  induction h with
  | rel a b hab =>
    obtain ⟨H⟩ := hab
    exact of_map (k ▷ Δ[1] ≫ H.h) (by simp) (by simp)
  | refl => exact refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Pairing respects homotopy in the first map. -/
theorem lift_left {f g : X ⟶ Y} (h : Homotopic f g) (k : X ⟶ Z) :
    Homotopic (lift f k) (lift g k) := by
  induction h with
  | rel a b hab =>
    obtain ⟨H⟩ := hab
    refine of_map (lift H.h (fst X Δ[1] ≫ k)) ?_ ?_ <;> ext <;> simp
  | refl => exact refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Pairing respects homotopy in the second map. -/
theorem lift_right (k : X ⟶ Y) {f g : X ⟶ Z} (h : Homotopic f g) :
    Homotopic (lift k f) (lift k g) := by
  induction h with
  | rel a b hab =>
    obtain ⟨H⟩ := hab
    refine of_map (lift (fst X Δ[1] ≫ k) H.h) ?_ ?_ <;> ext <;> simp
  | refl => exact refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Homotopic maps induce equal maps on homology. -/
theorem mapH_eq {f g : X ⟶ Y} (h : Homotopic f g) (n : ℕ) : mapH f n = mapH g n := by
  induction h with
  | rel a b hab =>
    obtain ⟨H⟩ := hab
    exact homolMap_eq_of_homotopy (H.toSimplicialObjectHomotopy.whiskerRight (ModuleCat.free ℚ)) n
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Homotopic

/-- The free simplicial vector space of a product is the tensor product. -/
def freeTensor (X Y : SSet.{0}) : freeS.obj X ⊗ freeS.obj Y ≅ freeS.obj (X ⊗ Y) :=
  NatIso.ofComponents (fun n => ModuleCat.FreeMonoidal.μIso ℚ (X.obj n) (Y.obj n)) fun {a b} φ => by
    exact Functor.LaxMonoidal.μ_natural (ModuleCat.free ℚ) (X.map φ) (Y.map φ)

/-- The product isomorphism is natural. -/
theorem freeTensor_natural {X X' Y Y' : SSet.{0}} (f : X ⟶ X') (g : Y ⟶ Y') :
    (freeS.map f ⊗ₘ freeS.map g) ≫ (freeTensor X' Y').hom =
      (freeTensor X Y).hom ≫ freeS.map (f ⊗ₘ g) :=
  NatTrans.ext (funext fun n =>
    Functor.LaxMonoidal.μ_natural (ModuleCat.free ℚ) (f.app n) (g.app n))

/-- The sum of the coefficients of a combination. -/
def coeffSum (T : Type) : (ModuleCat.free ℚ).obj T ⟶ ModuleCat.of ℚ ℚ :=
  ModuleCat.freeDesc (↾fun _ => (1 : ℚ))

/-- The sum of the coefficients of a basis element is one. -/
theorem coeffSum_mk {T : Type} (x : T) : (coeffSum T).hom (ModuleCat.freeMk x) = 1 :=
  ModuleCat.freeDesc_apply _ x

/-- The sum of the coefficients does not change under a map of the basis. -/
theorem map_coeffSum {S T : Type} (f : S ⟶ T) :
    (ModuleCat.free ℚ).map f ≫ coeffSum T = coeffSum S :=
  ModuleCat.free_hom_ext fun x => by
    show (coeffSum T).hom ((ModuleCat.free ℚ).map f (ModuleCat.freeMk x)) = (coeffSum S).hom _
    rw [ModuleCat.free_map_apply]
    exact (coeffSum_mk _).trans (coeffSum_mk x).symm

/-- A simplex as an element of the free simplicial vector space. -/
def simplexElt {X : SSet.{0}} {n : SimplexCategoryᵒᵖ} (x : X.obj n) : (freeS.obj X).obj n :=
  ModuleCat.freeMk x

/-- A map sends a simplex to its image. -/
theorem map_simplexElt {X Y : SSet.{0}} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    ((freeS.map f).app n).hom (simplexElt x) = simplexElt (f.app n x) :=
  ModuleCat.free_map_apply _ _

/-- A structure map of a free simplicial vector space on a simplex. -/
theorem map_simplexElt_face (L : SSet.{0}) {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : L.obj n) :
    ((freeS.obj L).map φ).hom (simplexElt x) = simplexElt (L.map φ x) :=
  ModuleCat.free_map_apply _ _

/-- The simplices span. -/
theorem freeS_ext {X : SSet.{0}} {n : SimplexCategoryᵒᵖ} {M : ModuleCat.{0} ℚ}
    {f g : (freeS.obj X).obj n ⟶ M} (h : ∀ x, f.hom (simplexElt x) = g.hom (simplexElt x)) :
    f = g :=
  ModuleCat.free_hom_ext h

/-- A tensor product of maps on pure tensors. -/
theorem tensorHom_app_tmul {M M' N N' : SMod} (f : M ⟶ M') (g : N ⟶ N') (n : SimplexCategoryᵒᵖ)
    (u : M.obj n) (v : N.obj n) :
    ((f ⊗ₘ g).app n).hom (u ⊗ₜ[ℚ] v) = (f.app n).hom u ⊗ₜ[ℚ] (g.app n).hom v := rfl

/-- The product isomorphism on simplices. -/
theorem freeTensor_hom_tmul {X Y : SSet.{0}} (n : SimplexCategoryᵒᵖ) (u : X.obj n) (v : Y.obj n) :
    ((freeTensor X Y).hom.app n).hom (simplexElt u ⊗ₜ[ℚ] simplexElt v) =
      simplexElt (X := X ⊗ Y) (u, v) :=
  ModuleCat.FreeMonoidal.μIso_hom_freeMk_tmul_freeMk ℚ u v

/-- The inverse of the product isomorphism on simplices. -/
theorem freeTensor_inv_simplexElt {X Y : SSet.{0}} (n : SimplexCategoryᵒᵖ) (u : X.obj n)
    (v : Y.obj n) :
    ((freeTensor X Y).inv.app n).hom (simplexElt (X := X ⊗ Y) (u, v)) =
      simplexElt u ⊗ₜ[ℚ] simplexElt v :=
  ModuleCat.FreeMonoidal.μIso_inv_freeMk ℚ _

/-- The augmentation to the constant object `ℚ`. -/
def augment (X : SSet.{0}) : freeS.obj X ⟶ 𝟙_ SMod where
  app n := coeffSum (X.obj n)
  naturality _ _ φ := (map_coeffSum (X.map φ)).trans (Category.comp_id _).symm

/-- The augmentation of a simplex is one. -/
theorem augment_simplexElt {X : SSet.{0}} (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    ((augment X).app n).hom (simplexElt x) = (1 : ℚ) :=
  coeffSum_mk x

/-- The reduced free simplicial vector space. -/
abbrev reduced (X : SSet.{0}) : SMod := kerObj (augment X)

/-- A map followed by subtracting the constant map at a vertex lands in the reduced part. -/
def reduce {L X : SSet.{0}} (b c : L ⟶ X) : freeS.obj L ⟶ reduced X :=
  kerLift (augment X) (freeS.map b - freeS.map c) (by
    refine NatTrans.ext (funext fun n => ?_)
    show ((freeS.map b).app n - (freeS.map c).app n) ≫ coeffSum (X.obj n) = 0
    refine Eq.trans (Preadditive.sub_comp _ _ _) (sub_eq_zero.2 ?_)
    exact (map_coeffSum (b.app n)).trans (map_coeffSum (c.app n)).symm)

/-- The reduced difference of two maps on a simplex. -/
theorem incl_reduce_simplexElt {L X : SSet.{0}} (b c : L ⟶ X) (n : SimplexCategoryᵒᵖ)
    (x : L.obj n) :
    ((kerIncl (augment X)).app n).hom (((reduce b c).app n).hom (simplexElt x)) =
      simplexElt (b.app n x) - simplexElt (c.app n x) :=
  congrArg₂ (· - ·) (map_simplexElt b n x) (map_simplexElt c n x)

end StableMappingClass.RationalLoop
