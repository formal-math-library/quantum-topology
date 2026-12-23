import Canon.Lemmas.StatementNotions.EtaleCohomology.GysinExt
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedMapComparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedTriangulated
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Right derived functors on sequences of four terms

Let `0 ⟶ X ⟶ Y₀ ⟶ Y₁ ⟶ M ⟶ 0` be exact and let `F ⟶ 𝟭` be a morphism from an additive functor. If
the right derived functor of `F` vanishes at `Y₀` and `Y₁` and does not change `M`, then its value
at `X` is `M`, in degree two. This is natural in the exact sequence.

## Main definitions

* `WebsterWilliamson.plusBoundary`: the connecting map of a short exact sequence.
* `WebsterWilliamson.rightDerivedSingleShiftIso`: the values of a right derived functor at the outer
  terms of a short exact sequence.
* `WebsterWilliamson.rightDerivedDegreeTwoIso`: the value of a right derived functor at the first
  term of a sequence of four terms.

## Main results

* `WebsterWilliamson.rightDerivedDegreeTwoIso_naturality`
-/

open CategoryTheory Limits DerivedCategory Abelian Pretriangulated

noncomputable section

namespace WebsterWilliamson

section

variable {C : Type*} [Category* C] [HasShift C ℤ] {W W' Q Q' N N' M M' : C}

/-- Two isomorphisms up to a shift by one give an isomorphism up to a shift by two. -/
def shiftTwoIso (e : Q ≅ W⟦(1 : ℤ)⟧) (e' : N ≅ Q⟦(1 : ℤ)⟧) (τ : N ≅ M) : W ≅ M⟦(-2 : ℤ)⟧ :=
  (shiftFunctorCompIsoId C (2 : ℤ) (-2) (by norm_num)).symm.app W ≪≫
    (shiftFunctor C (-2 : ℤ)).mapIso ((shiftFunctorAdd' C (1 : ℤ) 1 2 (by norm_num)).app W ≪≫
      (shiftFunctor C (1 : ℤ)).mapIso e.symm ≪≫ e'.symm ≪≫ τ)

theorem shiftTwoIso_naturality {e₁ : Q ≅ W⟦(1 : ℤ)⟧} {e₁' : N ≅ Q⟦(1 : ℤ)⟧} {τ₁ : N ≅ M}
    {e₂ : Q' ≅ W'⟦(1 : ℤ)⟧} {e₂' : N' ≅ Q'⟦(1 : ℤ)⟧} {τ₂ : N' ≅ M'} {w : W ⟶ W'} {q : Q ⟶ Q'}
    {n : N ⟶ N'} {m : M ⟶ M'} (h : e₁.hom ≫ w⟦(1 : ℤ)⟧' = q ≫ e₂.hom)
    (h' : e₁'.hom ≫ q⟦(1 : ℤ)⟧' = n ≫ e₂'.hom) (hτ : n ≫ τ₂.hom = τ₁.hom ≫ m) :
    w ≫ (shiftTwoIso e₂ e₂' τ₂).hom = (shiftTwoIso e₁ e₁' τ₁).hom ≫ m⟦(-2 : ℤ)⟧' := by
  have h₁ : e₁.inv ≫ q = w⟦(1 : ℤ)⟧' ≫ e₂.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₂ : e₁'.inv ≫ n = q⟦(1 : ℤ)⟧' ≫ e₂'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₃ := (shiftFunctorAdd' C (1 : ℤ) 1 2 (by norm_num)).hom.naturality w
  have h₄ := (shiftFunctorCompIsoId C (2 : ℤ) (-2) (by norm_num)).inv.naturality w
  have h₅ : w⟦(2 : ℤ)⟧' ≫ ((shiftFunctorAdd' C (1 : ℤ) 1 2 (by norm_num)).app W' ≪≫
      (shiftFunctor C (1 : ℤ)).mapIso e₂.symm ≪≫ e₂'.symm ≪≫ τ₂).hom =
    ((shiftFunctorAdd' C (1 : ℤ) 1 2 (by norm_num)).app W ≪≫
      (shiftFunctor C (1 : ℤ)).mapIso e₁.symm ≪≫ e₁'.symm ≪≫ τ₁).hom ≫ m := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
    rw [← hτ, reassoc_of% h₂, ← Functor.map_comp_assoc, h₁, Functor.map_comp, Category.assoc,
      ← reassoc_of% h₃]
  rw [shiftTwoIso, shiftTwoIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
    Functor.mapIso_hom, ← Functor.map_comp, ← h₅, Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄).trans (Category.assoc _ _ _))

end

section

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {S S' : ShortComplex A}
  (hS : S.ShortExact) (hS' : S'.ShortExact)

/-- The connecting map of a short exact sequence of objects in degree zero. -/
def plusBoundary : (Plus.singleFunctor A 0).obj S.X₃ ⟶
    ((Plus.singleFunctor A 0).obj S.X₁)⟦(1 : ℤ)⟧ :=
  Plus.ι.preimage (X := (Plus.singleFunctor A 0).obj S.X₃)
    (Y := ((Plus.singleFunctor A 0).obj S.X₁)⟦(1 : ℤ)⟧)
    (hS.singleδ ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app ((Plus.singleFunctor A 0).obj S.X₁))

theorem map_plusBoundary : Plus.ι.map (plusBoundary hS) =
    hS.singleδ ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app ((Plus.singleFunctor A 0).obj S.X₁) :=
  Plus.ι.map_preimage _

theorem plusBoundary_naturality (φ : S ⟶ S') :
    plusBoundary hS ≫ ((Plus.singleFunctor A 0).map φ.τ₁)⟦(1 : ℤ)⟧' =
      (Plus.singleFunctor A 0).map φ.τ₃ ≫ plusBoundary hS' := by
  refine Plus.ι.map_injective ?_
  have h := (ShortComplex.ShortExact.singleTriangle.map hS hS' φ).comm₃
  have h' := (Plus.ι.commShiftIso (1 : ℤ)).inv.naturality ((Plus.singleFunctor A 0).map φ.τ₁)
  rw [Functor.map_comp, Functor.map_comp, map_plusBoundary, map_plusBoundary]
  exact (Category.assoc _ _ _).trans <| (congrArg (hS.singleδ ≫ ·) h'.symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h).trans (Category.assoc _ _ _)

/-- A short exact sequence of objects in degree zero is a distinguished triangle of bounded below
complexes. -/
theorem plusTriangle_distinguished : Triangle.mk ((Plus.singleFunctor A 0).map S.f)
    ((Plus.singleFunctor A 0).map S.g) (plusBoundary hS) ∈ distTriang (DerivedCategory.Plus A) := by
  refine (Plus.ι.map_distinguished_iff _).1 (isomorphic_distinguished _
    hS.singleTriangle_distinguished _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · let X₁ := (Plus.singleFunctor A 0).obj S.X₁
    have h₁ {Z : DerivedCategory A} (δ : Z ⟶ (Plus.ι.obj X₁)⟦(1 : ℤ)⟧) :
        ((δ ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app X₁) ≫
          (Plus.ι.commShiftIso (1 : ℤ)).hom.app X₁) ≫ (𝟙 (Plus.ι.obj X₁))⟦(1 : ℤ)⟧' =
            𝟙 Z ≫ δ := by simp
    exact (congrArg (fun x ↦ (x ≫ _) ≫ _) (map_plusBoundary hS)).trans (h₁ hS.singleδ)

variable [EnoughInjectives A] (F : A ⥤ A) [F.Additive]

/-- If a right derived functor vanishes on the middle term of a short exact sequence, its values at
the outer terms agree up to a shift. -/
def rightDerivedSingleShiftIso
    (h : IsZero (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj S.X₂))) :
    F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj S.X₃) ≅
      (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj S.X₁))⟦(1 : ℤ)⟧ :=
  let _ := F.rightDerivedPlusCommShift
  have := F.isTriangulated_rightDerivedFunctorPlus
  @asIso _ _ _ _ _ ((Triangle.isZero₂_iff_isIso₃ _
    (F.rightDerivedFunctorPlus.map_distinguished _ (plusTriangle_distinguished hS))).1 h)

theorem rightDerivedSingleShiftIso_naturality
    {h : IsZero (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj S.X₂))}
    {h' : IsZero (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj S'.X₂))}
    (φ : S ⟶ S') : (rightDerivedSingleShiftIso hS F h).hom ≫
        (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor A 0).map φ.τ₁))⟦(1 : ℤ)⟧' =
      F.rightDerivedFunctorPlus.map ((Plus.singleFunctor A 0).map φ.τ₃) ≫
        (rightDerivedSingleShiftIso hS' F h').hom := by
  let _ := F.rightDerivedPlusCommShift
  let G := F.rightDerivedFunctorPlus
  change (G.map (plusBoundary hS) ≫ (G.commShiftIso (1 : ℤ)).hom.app _) ≫ _ =
    _ ≫ G.map (plusBoundary hS') ≫ (G.commShiftIso (1 : ℤ)).hom.app _
  rw [Category.assoc, ← Category.assoc (G.map _) (G.map _), ← G.map_comp,
    ← plusBoundary_naturality hS hS' φ, G.map_comp, Category.assoc]
  exact congrArg (G.map _ ≫ ·) ((G.commShiftIso (1 : ℤ)).hom.naturality _).symm

end

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [EnoughInjectives A]
  {F : A ⥤ A} [F.Additive] (ι : F ⟶ 𝟭 A)

open StatementNotions.EtaleCohomology (TwoExtension)

section

variable {X Y₀ Y₁ M : A} {f : X ⟶ Y₀} {g : Y₀ ⟶ Y₁} {q : Y₁ ⟶ M} {w : f ≫ g = 0} {w' : g ≫ q = 0}
  (hf : (ShortComplex.mk f g w).Exact) (hg : (ShortComplex.mk g q w').Exact) [hi : Mono f]
  [hq : Epi q]
  (h₀ : IsZero (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj Y₀)))
  (h₁ : IsZero (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj Y₁)))
  (hM : IsIso ((derivedMap ι ≫ (rightDerivedIdIso A).hom).app ((Plus.singleFunctor A 0).obj M)))

/-- Let `0 ⟶ X ⟶ Y₀ ⟶ Y₁ ⟶ M ⟶ 0` be exact. If the right derived functor of `F` vanishes at `Y₀`
and `Y₁` and does not change `M`, then its value at `X` is `M` in degree two. -/
def rightDerivedDegreeTwoIso : F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj X) ≅
    ((Plus.singleFunctor A 0).obj M)⟦(-2 : ℤ)⟧ :=
  shiftTwoIso (rightDerivedSingleShiftIso (TwoExtension.ofExact₂ hf hg).shortExact_left F h₀)
    (rightDerivedSingleShiftIso (TwoExtension.ofExact₂ hf hg).shortExact_right F h₁)
    (@asIso _ _ _ _ _ hM)

variable {X' Y₀' Y₁' M' : A} {f' : X' ⟶ Y₀'} {g' : Y₀' ⟶ Y₁'} {q' : Y₁' ⟶ M'} {v : f' ≫ g' = 0}
  {v' : g' ≫ q' = 0} (hf' : (ShortComplex.mk f' g' v).Exact)
  (hg' : (ShortComplex.mk g' q' v').Exact) [hi' : Mono f'] [hq' : Epi q']
  (h₀' : IsZero (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj Y₀')))
  (h₁' : IsZero (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj Y₁')))
  (hM' : IsIso ((derivedMap ι ≫ (rightDerivedIdIso A).hom).app ((Plus.singleFunctor A 0).obj M')))

/-- The isomorphism is natural in the exact sequence. -/
theorem rightDerivedDegreeTwoIso_naturality {x : X ⟶ X'} {a : Y₀ ⟶ Y₀'} {b : Y₁ ⟶ Y₁'} {m : M ⟶ M'}
    (hxa : f ≫ a = x ≫ f') (hab : g ≫ b = a ≫ g') (hbm : q ≫ m = b ≫ q') :
    F.rightDerivedFunctorPlus.map ((Plus.singleFunctor A 0).map x) ≫
        (rightDerivedDegreeTwoIso ι hf' hg' h₀' h₁' hM').hom =
      (rightDerivedDegreeTwoIso ι hf hg h₀ h₁ hM).hom ≫
        ((Plus.singleFunctor A 0).map m)⟦(-2 : ℤ)⟧' := by
  obtain ⟨φ, e₁, e₂⟩ := TwoExtension.exists_map (E := .ofExact₂ hf hg) (E' := .ofExact₂ hf' hg')
    (a := a) (b := b) hxa (by
      refine ((Category.assoc _ _ _).symm.trans ?_).trans
        (congrArg (a ≫ ·) (kernel.lift_ι _ _ _).symm)
      exact (congrArg (· ≫ b) (kernel.lift_ι _ _ _)).trans hab)
  exact shiftTwoIso_naturality
    (rightDerivedSingleShiftIso_naturality (TwoExtension.ofExact₂ hf hg).shortExact_left
      (TwoExtension.ofExact₂ hf' hg').shortExact_left F ⟨x, a, φ, hxa.symm, e₁⟩)
    (rightDerivedSingleShiftIso_naturality (TwoExtension.ofExact₂ hf hg).shortExact_right
      (TwoExtension.ofExact₂ hf' hg').shortExact_right F ⟨φ, b, m, e₂, hbm.symm⟩)
    ((derivedMap ι ≫ (rightDerivedIdIso A).hom).naturality ((Plus.singleFunctor A 0).map m))

end

end WebsterWilliamson
