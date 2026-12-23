/-
Systems of restrictions to smaller opens.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Systems of restrictions to smaller opens

An assignment of a smaller open `j U` to every open `U`, monotone in `U`, gives an exact endofunctor
of modules, the sections of `M` over `j U`.  For assignments indexed by the finite subsets of a set,
with smaller opens for larger subsets, these form a system; its alternating Čech complexes are
resolutions of modules.

## Main definitions

* `FurtherTheory.PushforwardAdjunction.shrink`: opens and weights with a smaller open.
* `FurtherTheory.PushforwardAdjunction.shrinkSystem`: the system.
-/

open CategoryTheory CategoryTheory.Linear Limits AlgebraicGeometry

open AlgebraicGeometry.GradedRingDiagram

noncomputable section

namespace FurtherTheory.PushforwardAdjunction

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- A morphism of opens and weights, restricted to smaller opens. -/
def shrinkHom {A B : X.Site} {U V : P} (hB : B.pos ≤ V) (h : A.pos ≤ B.pos → U ≤ V) (f : A ⟶ B) :
    (⟨U, A.wt⟩ : X.Site) ⟶ ⟨V, B.wt⟩ :=
  ⟨X.res hB f.1, res_mem_piece hB f.2.1, fun hn => by rw [f.2.2 fun h' => hn (h h'), map_zero]⟩

theorem shrinkHom_comp {A B D : X.Site} {U V W : P} (hB : B.pos ≤ V) (h : A.pos ≤ B.pos → U ≤ V)
    (hD : D.pos ≤ W) (h' : B.pos ≤ D.pos → V ≤ W) (h'' : A.pos ≤ D.pos → U ≤ W) (f : A ⟶ B)
    (g : B ⟶ D) : shrinkHom hB h f ≫ shrinkHom hD h' g = shrinkHom hD h'' (f ≫ g) := by
  by_cases hBD : B.pos ≤ D.pos
  · refine Subtype.ext ((Site.compVal_eq (shrinkHom hB h f).2.2 _ (h' hBD)).trans ?_)
    refine Eq.trans ?_ (congrArg (X.res hD) (Site.compVal_eq f.2.2 g.1 hBD)).symm
    show X.res (h' hBD) (X.res hB f.1) * X.res hD g.1 = X.res hD (X.res hBD f.1 * g.1)
    rw [map_mul, X.res_trans, X.res_trans]
  · obtain rfl : g = 0 := Subtype.ext (g.2.2 hBD)
    have h0 {A B : X.Site} {U V : P} (hB : B.pos ≤ V) (h : A.pos ≤ B.pos → U ≤ V) :
        shrinkHom hB h (0 : A ⟶ B) = 0 := Subtype.ext (map_zero _)
    rw [h0, comp_zero, comp_zero, h0]

theorem shrinkHom_id {A : X.Site} {U : P} (h : A.pos ≤ U) :
    shrinkHom h (fun _ => le_rfl) (𝟙 A) = 𝟙 (⟨U, A.wt⟩ : X.Site) :=
  Subtype.ext (map_one (X.res h))

theorem shrinkHom_self {A B : X.Site} (f : A ⟶ B) : shrinkHom (le_refl B.pos) id f = f :=
  Subtype.ext (X.res_self _ f.1)

/-- A morphism given by the function one is invertible if its opens lie in each other. -/
theorem isIso_of_val_eq_one {A B : X.Site} (f : A ⟶ B) (hf : f.1 = 1) (hAB : A.pos ≤ B.pos)
    (hBA : B.pos ≤ A.pos) (hwt : A.wt = B.wt) : IsIso f := by
  let g : B ⟶ A := ⟨1, by rw [hwt, sub_self]; exact one_mem_piece _, fun h => absurd hBA h⟩
  refine ⟨g, Subtype.ext ?_, Subtype.ext ?_⟩
  · refine (Site.compVal_eq f.2.2 g.1 hBA).trans ?_
    rw [hf, map_one]
    exact one_mul _
  · refine (Site.compVal_eq g.2.2 f.1 hAB).trans ?_
    rw [hf, mul_one]
    exact map_one _

section Shrink

variable (j : P → P) (hj : Monotone j) (hle : ∀ U, U ≤ j U)

/-- Opens and weights, with the smaller open `j U` for `U`. -/
def shrink : X.Site ⥤ X.Site where
  obj A := ⟨j A.pos, A.wt⟩
  map f := shrinkHom (hle _) (fun h => hj h) f
  map_id A := shrinkHom_id (hle A.pos)
  map_comp f g := (shrinkHom_comp _ _ _ _ _ f g).symm

instance : (shrink (X := X) j hj hle).Additive where
  map_add := Subtype.ext (map_add _ _ _)

instance : (shrink (X := X) j hj hle).Linear ℂ where
  map_smul _ _ := Subtype.ext (map_smul _ _ _)

variable {j hj hle} {j' : P → P} {hj' : Monotone j'} {hle' : ∀ U, U ≤ j' U}

/-- A change of the smaller opens. -/
def shrinkTrans (h : ∀ U, j U ≤ j' U) : shrink (X := X) j hj hle ⟶ shrink j' hj' hle' where
  app A := shrinkHom (hle' A.pos) (fun _ => h A.pos) (𝟙 A)
  naturality A B f :=
    (shrinkHom_comp (hle B.pos) (fun h' => hj h') (hle' B.pos) (fun _ => h B.pos)
      (fun h' => (hj h').trans (h B.pos)) f (𝟙 B)).trans <|
    (congrArg (shrinkHom _ _) ((Category.comp_id f).trans (Category.id_comp f).symm)).trans
      (shrinkHom_comp (hle' A.pos) (fun _ => h A.pos) (hle' B.pos) (fun h' => hj' h')
        (fun h' => (hj h').trans (h B.pos)) (𝟙 A) f).symm

theorem shrinkTrans_id : shrinkTrans (fun U => le_refl (j U)) = 𝟙 (shrink (X := X) j hj hle) :=
  NatTrans.ext <| funext fun A => shrinkHom_id (hle A.pos)

theorem shrinkTrans_comp {j'' : P → P} {hj'' : Monotone j''} {hle'' : ∀ U, U ≤ j'' U}
    (h : ∀ U, j U ≤ j' U) (h' : ∀ U, j' U ≤ j'' U) :
    shrinkTrans (X := X) (hj := hj) (hle := hle) (hj' := hj') (hle' := hle') h ≫
      shrinkTrans (hj' := hj'') (hle' := hle'') h' = shrinkTrans fun U => (h U).trans (h' U) :=
  NatTrans.ext <| funext fun A =>
    (shrinkHom_comp (hle' A.pos) (fun _ => h A.pos) (hle'' A.pos) (fun _ => h' A.pos)
      (fun _ => (h A.pos).trans (h' A.pos)) (𝟙 A) (𝟙 A)).trans
        (congrArg (shrinkHom _ _) (Category.comp_id _))

/-- The change is invertible at an open on which the smaller opens lie in each other. -/
theorem isIso_shrinkTrans_app (h : ∀ U, j U ≤ j' U) (A : X.Site) (hA : j' A.pos ≤ j A.pos) :
    IsIso ((shrinkTrans (X := X) (hj := hj) (hle := hle) (hj' := hj') (hle' := hle') h).app A) :=
  isIso_of_val_eq_one _ (map_one (X.res (hle' A.pos))) (h A.pos) hA rfl

variable (hj hle) in
/-- Restriction to the smaller opens. -/
def toShrink : 𝟭 X.Site ⟶ shrink j hj hle where
  app A := shrinkHom (hle A.pos) (fun _ => hle A.pos) (𝟙 A)
  naturality A B f :=
    (congrArg (· ≫ shrinkHom (hle B.pos) _ (𝟙 B)) (shrinkHom_self f).symm).trans <|
    (shrinkHom_comp (le_refl B.pos) id (hle B.pos) (fun _ => hle B.pos)
      (fun h' => h'.trans (hle B.pos)) f (𝟙 B)).trans <|
    (congrArg (shrinkHom _ _) ((Category.comp_id f).trans (Category.id_comp f).symm)).trans
      (shrinkHom_comp (hle A.pos) (fun _ => hle A.pos) (hle B.pos) (fun h' => hj h')
        (fun h' => h'.trans (hle B.pos)) (𝟙 A) f).symm

end Shrink

section System

variable {ι : Type} (J : Finset ι → P → P) (hJ : ∀ S, Monotone (J S)) (hle : ∀ S U, U ≤ J S U)
  (hmono : ∀ {S T}, S ⊆ T → ∀ U, J S U ≤ J T U)

/-- The system of restrictions of a module. -/
def shrinkSystemObj (M : X.Modules) : Finset ι ⥤ X.Modules where
  obj S := (RightModule.restrict (k := ℂ) (shrink (J S) (hJ S) (hle S))).obj M
  map h := ObjectProperty.homMk (Functor.whiskerRight (shrinkTrans (hmono (leOfHom h))) M.obj)
  map_id _ := ObjectProperty.hom_ext _ <|
    (congrArg (Functor.whiskerRight · M.obj) shrinkTrans_id).trans (Functor.whiskerRight_id _)
  map_comp h h' := ObjectProperty.hom_ext _ <|
    (congrArg (Functor.whiskerRight · M.obj) (shrinkTrans_comp (hmono (leOfHom h))
      (hmono (leOfHom h'))).symm).trans (Functor.whiskerRight_comp _ _ _)

/-- **The system of restrictions to smaller opens.** -/
def shrinkSystem : X.Modules ⥤ Finset ι ⥤ X.Modules where
  obj := shrinkSystemObj J hJ hle hmono
  map φ :=
    { app := fun S => (RightModule.restrict (k := ℂ) (shrink (J S) (hJ S) (hle S))).map φ
      naturality := fun _ _ _ => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
        φ.hom.naturality _ }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (shrinkSystem (X := X) J hJ hle hmono).Additive where
  map_add := rfl

instance (S : Finset ι) : PreservesFiniteLimits
    (shrinkSystem (X := X) J hJ hle hmono ⋙ (evaluation (Finset ι) X.Modules).obj S) :=
  inferInstanceAs (PreservesFiniteLimits
    (RightModule.restrict (k := ℂ) (shrink (X := X) (J S) (hJ S) (hle S))))

instance (S : Finset ι) : PreservesFiniteColimits
    (shrinkSystem (X := X) J hJ hle hmono ⋙ (evaluation (Finset ι) X.Modules).obj S) :=
  inferInstanceAs (PreservesFiniteColimits
    (RightModule.restrict (k := ℂ) (shrink (X := X) (J S) (hJ S) (hle S))))

/-- The map from a module to the value of its system at the empty set. -/
def shrinkUnit : 𝟭 X.Modules ⟶
    shrinkSystem J hJ hle hmono ⋙ (evaluation (Finset ι) X.Modules).obj ∅ where
  app M := ObjectProperty.homMk (Functor.whiskerRight (toShrink (hJ ∅) (hle ∅)) M.obj)
  naturality _ _ φ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    (φ.hom.naturality _).symm

end System

end FurtherTheory.PushforwardAdjunction

end
